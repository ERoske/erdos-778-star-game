"""cubic_plain.py - the star game on ALL connected cubic graphs with at most NMAX dots, by a plain full search.

Nothing clever happens here on purpose: every position is searched to the end, and only then the rule is applied exactly as it is
stated (Alice wins if and only if the largest red degree is larger than the largest blue degree). At every finished board the program
also tests Lemma 1 of the text: Alice wins if and only if there is a red claw and no blue claw.

usage:  python cubic_plain.py 12        (about half a minute; needs numpy and numba, and 400 MB of memory for 12 dots)
"""
import sys
import time
from itertools import permutations

import numpy as np
from numba import njit


# ---- all connected cubic graphs with n dots, up to isomorphism (the numbers must be 1, 2, 5, 19, 85 for n = 4, 6, 8, 10, 12)

def vertex_invariants(adj):
    n = len(adj)
    inv = []
    for v in range(n):
        dist = [-1] * n
        dist[v] = 0
        q = [v]
        for x in q:
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    q.append(y)
        prof = [0] * n
        for d in dist:
            prof[d] += 1
        tri = sum(1 for a in adj[v] for b in adj[v] if a < b and b in adj[a])
        # number of 4-cycles through v
        c4 = 0
        nb = adj[v]
        for i in range(3):
            for j in range(i + 1, 3):
                a, b = nb[i], nb[j]
                c4 += sum(1 for w in adj[a] if w != v and w in adj[b])
        inv.append((tuple(prof), tri, c4))
    return inv


def canon(adj):
    """Smallest list of relabelled edges over breadth-first labellings; roots and ties are taken by vertex invariants."""
    n = len(adj)
    inv = vertex_invariants(adj)
    best = [None]

    def finish(order):
        lab = [0] * n
        for i, v in enumerate(order):
            lab[v] = i
        es = []
        for v in range(n):
            for w in adj[v]:
                if v < w:
                    a, b = lab[v], lab[w]
                    es.append((a, b) if a < b else (b, a))
        es.sort()
        t = tuple(es)
        if best[0] is None or t < best[0]:
            best[0] = t

    def rec(order, pos, seen):
        if pos == len(order):
            if len(order) == n:
                finish(order)
            return
        v = order[pos]
        new = [w for w in adj[v] if w not in seen]
        if not new:
            rec(order, pos + 1, seen)
            return
        new.sort(key=lambda w: inv[w])
        # all orders that are sorted by inv (permute inside equal groups)
        groups = []
        for w in new:
            if groups and inv[groups[-1][0]] == inv[w]:
                groups[-1].append(w)
            else:
                groups.append([w])

        def expand(gi, acc):
            if gi == len(groups):
                s2 = set(seen)
                s2.update(acc)
                rec(order + acc, pos + 1, s2)
                return
            for p in permutations(groups[gi]):
                expand(gi + 1, acc + list(p))
        expand(0, [])

    mn = min(inv)
    for r in range(n):
        if inv[r] == mn:
            rec([r], 0, {r})
    return best[0]


def generate(n):
    """All connected simple cubic graphs on n vertices, up to isomorphism, as adjacency lists."""
    adj = [[] for _ in range(n)]
    found = {}

    def ok_edge(v, w):
        return len(adj[w]) < 3 and w not in adj[v]

    def add(v, w):
        adj[v].append(w)
        adj[w].append(v)

    def rem(v, w):
        adj[v].remove(w)
        adj[w].remove(v)

    def rec(p, nxt):
        # p = vertex being completed, nxt = next fresh label
        if p == n:
            if nxt == n:
                a2 = [list(x) for x in adj]
                c = canon(a2)
                if c not in found:
                    found[c] = a2
            return
        need = 3 - len(adj[p])
        if need == 0:
            rec(p + 1, nxt)
            return
        cands = [w for w in range(p + 1, nxt) if ok_edge(p, w)]
        # choose a subset S of cands, then k = need - |S| fresh vertices
        def choose(i, chosen):
            k = need - len(chosen)
            if k == 0 or i == len(cands):
                if k <= n - nxt:
                    for w in chosen:
                        add(p, w)
                    for j in range(k):
                        add(p, nxt + j)
                    rec(p + 1, nxt + k)
                    for j in range(k):
                        rem(p, nxt + j)
                    for w in chosen:
                        rem(p, w)
                return
            if len(chosen) < need:
                choose(i + 1, chosen + [cands[i]])
            choose(i + 1, chosen)
        choose(0, [])

    add(0, 1); add(0, 2); add(0, 3)
    rec(1, 4)
    return list(found.values())


def edges_of(adj):
    return [(v, w) for v in range(len(adj)) for w in adj[v] if v < w]


# ---- the full search; a position is a number with one digit 0 (free), 1 (red), 2 (blue) per line

@njit(cache=True)
def solve(m, n, eu, ev):
    """Depth-first search. Returns (1 if Alice wins or 2 if Bob wins, number of positions, number of boards against Lemma 1)."""
    pw = np.ones(m + 1, dtype=np.int64)
    for i in range(1, m + 1):
        pw[i] = pw[i - 1] * 3
    memo = np.zeros(pw[m], dtype=np.int8)
    col = np.zeros(m, dtype=np.int64)
    # explicit stack
    st_idx = np.zeros(m + 2, dtype=np.int64)
    st_mv = np.zeros(m + 2, dtype=np.int64)
    st_res = np.zeros(m + 2, dtype=np.int8)   # 0 = no winning child found yet
    depth = 0
    nred = 0
    nblue = 0
    npos = 0
    bad = 0
    rdeg = np.zeros(n, dtype=np.int64)
    bdeg = np.zeros(n, dtype=np.int64)
    result = 0
    while True:
        idx = st_idx[depth]
        free_left = m - nred - nblue
        if free_left == 0:
            # terminal: raw rule
            for v in range(n):
                rdeg[v] = 0
                bdeg[v] = 0
            for i in range(m):
                if col[i] == 1:
                    rdeg[eu[i]] += 1
                    rdeg[ev[i]] += 1
                elif col[i] == 2:
                    bdeg[eu[i]] += 1
                    bdeg[ev[i]] += 1
            mr = 0
            mb = 0
            rc = False
            bc = False
            for v in range(n):
                if rdeg[v] > mr:
                    mr = rdeg[v]
                if bdeg[v] > mb:
                    mb = bdeg[v]
                if rdeg[v] == 3:
                    rc = True
                if bdeg[v] == 3:
                    bc = True
            alice = mr > mb
            claw = rc and (not bc)
            if alice != claw:
                bad += 1
            r = np.int8(1) if alice else np.int8(2)
            memo[idx] = r
            npos += 1
            # pop
            if depth == 0:
                result = r
                break
            depth -= 1
            # undo the move that led here
            e = st_mv[depth] - 1
            if col[e] == 1:
                nred -= 1
            else:
                nblue -= 1
            col[e] = 0
            mover = np.int8(1) if nred == nblue else np.int8(2)
            if r == mover:
                st_res[depth] = mover
            continue
        # non-terminal: who moves?
        alice_moves = nred == nblue
        mover = np.int8(1) if alice_moves else np.int8(2)
        if st_res[depth] == mover or st_mv[depth] >= m:
            # node finished
            r = mover if st_res[depth] == mover else (np.int8(2) if mover == 1 else np.int8(1))
            memo[idx] = r
            npos += 1
            st_res[depth] = 0
            st_mv[depth] = 0
            if depth == 0:
                result = r
                break
            depth -= 1
            e = st_mv[depth] - 1
            if col[e] == 1:
                nred -= 1
            else:
                nblue -= 1
            col[e] = 0
            mover2 = np.int8(1) if nred == nblue else np.int8(2)
            if r == mover2:
                st_res[depth] = mover2
            continue
        # try next move
        e = st_mv[depth]
        st_mv[depth] = e + 1
        if col[e] != 0:
            continue
        c = 1 if alice_moves else 2
        child = idx + c * pw[e]
        mr_ = memo[child]
        if mr_ != 0:
            if mr_ == mover:
                st_res[depth] = mover
            continue
        col[e] = c
        if c == 1:
            nred += 1
        else:
            nblue += 1
        depth += 1
        st_idx[depth] = child
        st_mv[depth] = 0
        st_res[depth] = 0
    return result, npos, bad


def play(adj):
    """Alice moves first on the empty board."""
    E = edges_of(adj)
    m = len(E)
    eu = np.array([a for a, b in E], dtype=np.int64)
    ev = np.array([b for a, b in E], dtype=np.int64)
    return solve(m, len(adj), eu, ev)


if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    surprises = 0
    for n in range(4, nmax + 1, 2):
        graphs = generate(n)
        t = time.time()
        alice = lemma = positions = 0
        for g in graphs:
            r, npos, bad = play(g)
            alice += r == 1
            lemma += bad
            positions += npos
            surprises += (r == 1) + bad
            if r == 1:
                print('  ALICE WINS:', edges_of(g), flush=True)
        print('n = %2d: %2d connected cubic graphs, Bob wins %2d, Alice wins %d, boards against Lemma 1: %d, %d positions, %.0f s'
              % (n, len(graphs), len(graphs) - alice, alice, lemma, positions, time.time() - t), flush=True)
    sys.exit(surprises > 0)
