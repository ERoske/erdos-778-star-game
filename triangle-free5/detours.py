"""Section 8 of the note: the deletion process and the graphs Gamma_i on real graphs.

The program makes random 5-regular graphs without triangles (some of them consist of blocks with few edges between them)
and runs the process of the proof of Proposition 8 with a small L, so that true and false steps both occur.
B is the set of the vertices at distance at most 1 from a random edge, and W is the rest.  It checks
  - whenever (G2) fails: two of the four vertices y_i are not joined by a short path (this is (18)),
  - after every step: both parts S and T have at least 4 vertices, and at most beta + 12 i vertices are damaged,
  - at the end: m >= m_0 + M - F and Sigma <= beta + 10 M,
  - Gamma_0: edges - vertices + components = F, and there is no cycle of length at most L.
The size condition of Proposition 8 does not hold for these graphs (it would need far more vertices): this is a test of the
bookkeeping in the proof, not of the proposition.

    python detours.py SEED GRAPHS [1]       the 1 is a deliberate mistake (a wrong edge in the graphs Gamma_i)

Exit code: 0 everything holds, 1 something failed.
"""
import random
import sys
from collections import deque


def random_graph(n, rng, blocks=None):
    """5-regular without triangles, made by switching pairs of edges."""
    for _ in range(200):
        if blocks:
            block = [i for i, size in enumerate(blocks) for _ in range(size)]
            edges, left = [], []
            for i in range(len(blocks)):
                points = [v for v in range(n) if block[v] == i for _ in range(5)]
                rng.shuffle(points)
                k = rng.choice([2, 4, 6])
                k += (len(points) - k) % 2
                left += points[:k]
                points = points[k:]
                edges += [(points[j], points[j + 1]) for j in range(0, len(points), 2)]
            rng.shuffle(left)
            if len(left) % 2:
                continue
            edges += [(left[j], left[j + 1]) for j in range(0, len(left), 2)]
        else:
            points = [v for v in range(n) for _ in range(5)]
            rng.shuffle(points)
            edges, block = [(points[j], points[j + 1]) for j in range(0, len(points), 2)], [0] * n
        adj = [dict() for _ in range(n)]                       # neighbor -> multiplicity

        def add(a, b, s):
            adj[a][b] = adj[a].get(b, 0) + s
            adj[b][a] = adj[b].get(a, 0) + s
            if adj[a][b] == 0:
                del adj[a][b]
            if a != b and adj[b].get(a) == 0:
                del adj[b][a]

        for a, b in edges:
            add(a, b, 1)

        def bad(a, b):                                         # loop, double edge, or on a triangle
            if a == b or adj[a].get(b, 0) > 1:
                return True
            return any(x != b and b in adj[x] for x in adj[a])

        edges = [list(e) for e in edges]
        for _ in range(30):
            wrong = [i for i, (a, b) in enumerate(edges) if bad(a, b)]
            if not wrong:
                return [set(x) for x in adj]
            for i in wrong:
                a, b = edges[i]
                for _ in range(60):
                    j = rng.randrange(len(edges))
                    c, d = edges[j]
                    if j == i:
                        continue
                    if blocks and sorted((block[a], block[b])) != sorted((block[c], block[d])):
                        continue
                    if rng.random() < .5:
                        c, d = d, c
                    if blocks and not (block[a] == block[c] or block[b] == block[d]):
                        continue
                    if c == d or c in (a, b) or d in (a, b):
                        continue
                    add(a, b, -1), add(c, d, -1), add(a, d, 1), add(c, b, 1)
                    if not bad(a, d) and not bad(c, b):
                        edges[i], edges[j] = [a, d], [c, b]
                        break
                    add(a, d, -1), add(c, b, -1), add(a, b, 1), add(c, d, 1)
    return None


def distance(adj, s, t, without, limit, without_edge=None):
    dist, queue = {s: 0}, deque([s])
    while queue:
        x = queue.popleft()
        if dist[x] >= limit:
            break
        for y in adj[x]:
            if y in dist or y in without or (without_edge and {x, y} == without_edge):
                continue
            dist[y] = dist[x] + 1
            if y == t:
                return dist[y]
            queue.append(y)
    return None


def components(vertices, adj):
    seen, out = set(), []
    for v in vertices:
        if v not in seen:
            c = [v]
            seen.add(v)
            for x in c:
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y)
                        c.append(y)
            out.append(c)
    return out


def no_short_cycle(adj, L):
    for s in adj:
        dist, parent, queue = {s: 0}, {s: None}, deque([s])
        while queue:
            x = queue.popleft()
            if 2 * dist[x] + 1 > L:
                break
            for y in adj[x]:
                if y == parent[x]:
                    continue
                if y in dist:
                    if dist[x] + dist[y] + 1 <= L:
                        return False
                else:
                    dist[y], parent[y] = dist[x] + 1, x
                    queue.append(y)
    return True


def process(n, L, rng, blocks, mistake):
    G = random_graph(n, rng, blocks)
    if G is None:
        return None
    assert all(len(a) == 5 for a in G)
    a = rng.randrange(n)
    b = rng.choice(sorted(G[a]))
    B = {a, b} | G[a] | G[b]
    W = [v for v in range(n) if v not in B]
    H = {v: {x for x in G[v] if x not in B} for v in W}        # the current graph G_i
    beta = sum(len(G[v] & B) for v in W)
    GW = {v: set(H[v]) for v in W}                             # G[W]
    m0 = sum(len(c) >= 3 for c in components(W, H))
    steps, M, F = [], 0, 0
    edges = [(u, v) for u in W for v in H[u]]
    rng.shuffle(edges)
    for u, v in edges:
        if u not in H or v not in H or any(x not in H or len(H[x]) < 5 for x in G[u] | G[v]):
            continue                                           # a damaged vertex in N[u] or N[v]
        fails = None
        ys = [y for y in G[v] if y != u]
        for w in G[u]:                                         # does (G2) fail?
            if w == v:
                continue
            near = {(i, j): distance(GW, ys[i], ys[j], {v, w}, L) is not None for i in range(4) for j in range(4) if i != j}

            def has_property(j):                               # the property of the index j in (G2)
                return all(any(l != k and near[j, l] and distance(GW, ys[j], ys[l], {v, w, ys[k]}, L) is not None
                               for l in range(4) if l != j) for k in range(4) if k != j)

            if not any(has_property(j) for j in range(4)):
                apart = [pair for pair in near if not near[pair]]
                assert apart, '(18) is wrong'
                i, j = rng.choice(apart)
                fails = ('G2', u, v, w, ys[i], ys[j])
                break
        if not fails or rng.random() < .5:                     # does (G1) fail?  (60 edges cd near uv)
            near = set()
            for x in G[u] | G[v]:
                near |= G[x]
            cds = [(c, d) for c in near | G[u] | G[v] for d in G[c] if c < d and not {c, d} & {u, v}]
            rng.shuffle(cds)
            for c, d in cds[:60]:
                if distance(GW, u, v, {c, d}, L, {u, v}) is None:
                    fails = ('G1', u, v, c, d)
                    break
        if not fails:
            continue
        M += 1
        C = set(components([u], H)[0])
        if fails[0] == 'G1':
            deleted = [x for x in fails[3:5] if x in C]
            H[u].discard(v)
            H[v].discard(u)
            y, y2, new = u, v, [(u, v)]
        else:
            deleted = [v, fails[3]]
            y, y2 = fails[4], fails[5]
            new = [(v, y), (v, y2)]
        saved = {x: set(H[x]) for x in deleted}
        for x in deleted:
            for z in H[x]:
                if z in H:
                    H[z].discard(x)
            del H[x]
        S = set(components([y], H)[0])
        false = y2 in S
        T = S if false else set(components([y2], H)[0])
        assert len(S) >= 4 and len(T) >= 4, 'a part with fewer than 4 vertices'
        F += false
        steps.append((fails, false, deleted, new, saved))
        assert sum(v2 not in H or len(H[v2]) < 5 for v2 in W) <= beta + 12 * M, 'too many damaged vertices'
    big = [set(c) for c in components(list(H), H) if len(c) >= 3]
    sigma = sum(z not in c for c in big for x in c for z in G[x])
    assert len(big) >= m0 + M - F, 'too few big components'
    assert sigma <= beta + 10 * M, 'Sigma is too large'

    # the graphs Gamma_M, ..., Gamma_0
    gamma, parent = {v: set() for v in H}, {v: v for v in W}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def join(x, z):                                            # add xz if it joins different components
        if find(x) != find(z):
            parent[find(x)] = find(z)
            gamma[x].add(z)
            gamma[z].add(x)

    for x in list(H):
        for z in H[x]:
            join(x, z)
    for fails, false, deleted, new, saved in reversed(steps):
        for x in deleted:
            gamma[x], H[x] = set(), set()
        if false:
            for x, z in new:
                if find(x) != find(z):
                    parent[find(x)] = find(z)
                gamma[x].add(z)
                gamma[z].add(x)
        if mistake and deleted:
            x = deleted[0]
            z = next(iter(G[x]))
            if z in gamma and z not in gamma[x]:
                gamma[x].add(z)
                gamma[z].add(x)
        for x in deleted:
            for z in saved[x]:
                if z in H:
                    join(x, z)
        if fails[0] == 'G1':
            join(fails[1], fails[2])
    assert len(gamma) == len(W)
    number = sum(len(x) for x in gamma.values()) // 2
    assert number - len(W) + len(components(list(gamma), gamma)) == F, 'wrong number of edges in Gamma_0'
    assert no_short_cycle(gamma, L), 'short cycle in Gamma_0'
    return M, F, sum(s[0][0] == 'G2' for s in steps)


if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    mistake = len(sys.argv) > 3
    rng = random.Random(seed)
    graphs = steps = false_steps = second = 0
    for _ in range(count):
        L = rng.choice([3, 4, 5])
        if rng.random() < .5:
            n, blocks = rng.choice([300, 600, 1000, 1500]), None
        else:
            blocks = [rng.choice([24, 30, 40, 60, 100]) for _ in range(rng.randrange(6, 20))]
            n, L = sum(blocks), rng.choice([4, 5, 6, 8])
        try:
            result = process(n, L, rng, blocks, mistake)
        except AssertionError as problem:
            print('seed', seed, 'FAILED:', problem)
            sys.exit(1)
        if result:
            graphs, steps, false_steps, second = graphs + 1, steps + result[0], false_steps + result[1], second + result[2]
    print('seed', seed, 'graphs', graphs, 'steps', steps, 'of them with (G2)', second, 'false steps', false_steps, 'everything holds')
