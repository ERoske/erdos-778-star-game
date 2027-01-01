"""Small checks for the note "The star game on 5-regular graphs without triangles".

    python small_checks.py numbers            the numerical inequalities of Sections 4, 8 and 9
    python small_checks.py clusters [N]       Lemmas 3 and 4 for every cluster with at most N vertices (default 9)
    python small_checks.py orders             Section 6, answer of type (i): every order of the contacts
    python small_checks.py narrow [N]         Proposition 8, Case 1, for every minimal narrow set with at most N vertices (default 11)
    python small_checks.py eight SEED COUNT   Section 9, the route for the eight vertices, on random 5-regular graphs

A second word "mistake" at the end of the line plants a deliberate mistake; then the check has to fail.
Exit code: 0 everything holds, 1 something failed.  Only the standard library is used.
"""
import itertools
import random
import sys
from decimal import Decimal as D, getcontext


# ------------------------------------------------------------------------------------------------ numbers
def numbers(mistake):
    getcontext().prec = 60
    eps, lam, eta = D(10) ** -5, 1 + D(10) ** -8, D(1) / 2400
    if mistake:
        lam = 1 + D(10) ** -7
    ok = True

    def check(text, value):
        nonlocal ok
        ok = ok and bool(value)
        print("  %-78s %s" % (text, "yes" if value else "NO"))

    check("(P1): (1 + 1/k)(1 - 2 eps) > lambda^(2k+1) for k = 1, ..., 2500",
          all((1 + D(1) / k) * (1 - 2 * eps) > lam ** (2 * k + 1) for k in range(1, 2501)))
    check("(P2): 4 (lambda^8 - 1) < 10^-6 < eps", 4 * (lam ** 8 - 1) < D(10) ** -6 < eps)
    check("(P4): (1 - 2 eps)(1/lambda + 1/lambda^2) - 1 - 4 eps lambda > 0",
          (1 - 2 * eps) * (1 / lam + 1 / lam ** 2) - 1 - 4 * eps * lam > 0)
    check("(P3): lambda (2L+4)(1 - 2 eps) > L + 2", lam * 2 * (1 - 2 * eps) > 1)
    # size of N_0: ln n = 10^10 ln 10, 2L + 4 <= 9603 ln n, R <= 301 + (10^8+1) ln(9603 ln n)
    ln_n = D(10) ** 10 * D(10).ln()
    check("2L + 4 <= 9603 ln n  (L <= 2 ln n / ln(1+eta) + 2)", 4 * ln_n / (1 + eta).ln() + 8 <= 9603 * ln_n)
    check("1 / ln(lambda) <= 10^8 + 1", 1 / lam.ln() <= D(10) ** 8 + 1)
    right = D(7300).ln() + D(4).ln() * (301 + (D(10) ** 8 + 1) * (9603 * ln_n).ln())
    check("ln(7300 * 4^R) < 4.6 * 10^9 and ln n > 2.3 * 10^10", right < D("4.6e9") and ln_n > D("2.3e10"))
    check("the difference grows: ln 4 * (10^8+1) < ln n", D(4).ln() * (D(10) ** 8 + 1) < ln_n)
    check("L >= 2 log_(1+eta) 30 > 16000", 2 * D(30).ln() / (1 + eta).ln() > 16000)
    check("900 beta + 3000 <= 16000 for beta <= 10", 900 * 10 + 3000 <= 16000)
    # the count: |W|/120 - 0.085 b < b + 11 |W|/2400 + 11 b/5 + 11, and |W|/120 - 0.085 b < |W|/2400 + b/5 + 1
    f = D(1) / 120 - D(11) / 2400
    check("first count gives |W| < 876 beta + 2934", (1 + D("0.085") + D(11) / 5) / f <= 876 and 11 / f <= 2934)
    f = D(1) / 120 - D(1) / 2400
    check("second count gives |W| < 36 beta + 127", (D("0.085") + D(1) / 5) / f <= 36 and 1 / f <= 127)
    check("3N - floor(N^2/4) >= 5 for 2 <= N <= 10", all(3 * n - n * n // 4 >= 5 for n in range(2, 11)))
    check("5N - 2 floor(N^2/4) = 11, 12, 13, 12, 11 for N = 3, ..., 7",
          [5 * n - 2 * (n * n // 4) for n in range(3, 8)] == [11, 12, 13, 12, 11])
    check("Lemma 5: 4905 - 4885 = 20, 5 * 981 = 4905, 240/8 - 4 - 16 = 10, 56/4 - 4 = 10",
          2 * 2442 + 1 == 4885 and 1220 - 240 + 1 == 981 and 5 * 981 == 4905 and 240 // 8 - 4 - 16 == 10 and 56 // 4 - 4 == 10)
    return ok


# ------------------------------------------------------------------------------------------------ all graphs without triangles
def canonical(adj):
    """Canonical form of a small graph (list of neighbor bit masks): smallest code over an individualization search."""
    n = len(adj)

    def refine(col):
        while True:
            key = [(col[v], tuple(sorted(col[u] for u in range(n) if adj[v] >> u & 1))) for v in range(n)]
            order = {k: i for i, k in enumerate(sorted(set(key)))}
            new = [order[k] for k in key]
            if len(order) == len(set(col)):
                return new
            col = new

    best = None

    def search(col):
        nonlocal best
        cells = {}
        for v in range(n):
            cells.setdefault(col[v], []).append(v)
        cell = next((c for _, c in sorted(cells.items()) if len(c) > 1), None)
        if cell is None:
            pos = col
            code = tuple(sorted((min(pos[u], pos[v]), max(pos[u], pos[v])) for u in range(n) for v in range(u) if adj[u] >> v & 1))
            if best is None or code < best:
                best = code
            return
        seen = set()
        for v in cell:                                      # vertices with the same neighbors are interchangeable
            if adj[v] in seen:
                continue
            seen.add(adj[v])
            new = [2 * c for c in col]
            new[v] -= 1
            search(refine(new))

    search(refine([0] * n))
    return n, best


def extend(graphs, max_degree=5, connected=True, min_edges=0):
    """All graphs without triangles that arise by adding one vertex."""
    out = {}
    for adj in graphs:
        n = len(adj)
        free = [v for v in range(n) if bin(adj[v]).count("1") < max_degree]
        e = sum(bin(a).count("1") for a in adj) // 2

        def grow(start, chosen, mask):
            if (chosen or not connected) and e + len(chosen) >= min_edges:
                new = [a | (1 << n if i in chosen else 0) for i, a in enumerate(adj)] + [mask]
                out.setdefault(canonical(new), new)
            if len(chosen) == max_degree:
                return
            for i in range(start, len(free)):
                v = free[i]
                if not adj[v] & mask:
                    grow(i + 1, chosen | {v}, mask | 1 << v)

        grow(0, frozenset(), 0)
    return list(out.values())


def distances(adj):
    n = len(adj)
    dist = [[99] * n for _ in range(n)]
    for s in range(n):
        dist[s][s], queue = 0, [s]
        for x in queue:
            for y in range(n):
                if adj[x] >> y & 1 and dist[s][y] == 99:
                    dist[s][y] = dist[s][x] + 1
                    queue.append(y)
    return dist


# ------------------------------------------------------------------------------------------------ Lemmas 3 and 4
def clusters(limit, mistake):
    """A cluster Y and its contacts.  Every contact may be joined to exactly one vertex of Y (deleting other edges only
    helps Alice).  (P1) says: contacts at positions i < j of vertices y, y' satisfy j - i - 1 <= dist(y, y') + 1."""
    graphs, total, patterns, tight, ok = [[0]], 0, 0, {}, True
    slack = 2 if mistake else 1
    for n in range(1, limit + 1):
        if n > 1:
            graphs = extend(graphs)
        total += len(graphs)
        for adj in graphs:
            deg = [bin(a).count("1") for a in adj]
            e, dist = sum(deg) // 2, distances(adj)
            last = max(map(max, dist)) + 1 + slack                # last possible position, the first contact is at 0
            need = 3 * n - e - 3                                  # only patterns with f <= 3 are of interest
            if need > last + 1:
                continue
            chosen = []

            def found():
                nonlocal patterns, ok
                J, f = len(chosen), 3 * n - e - len(chosen)
                patterns += 1
                load = [deg[v] + sum(y == v for _, y in chosen) for v in range(n)]
                if max(load) > 5:
                    return
                t_star = 5 * n - 2 * e - J
                # largest number of neighbors of one vertex h in Y
                free, t = [v for v in range(n) if load[v] < 5], 0
                for size in range(4, 0, -1):
                    if any(all(not adj[a] >> b & 1 for a, b in itertools.combinations(s, 2)) for s in itertools.combinations(free, size)):
                        t = size
                        break
                # Lemma 3
                lo = chosen[0][1] if chosen else 0
                hi = chosen[-1][1] if chosen else 0
                k = dist[lo][hi] + 1
                path_or_cycle = n == 4 and ((e == 3 and max(deg) == 2 and J == 6) or (e == 4 and J == 5))
                case_a = n <= 3 or path_or_cycle
                bip = n == 8 and e == 15 and sorted(deg) == [3, 3, 4, 4, 4, 4, 4, 4]
                case_b = bip and J == 6 and f == 3 and t_star <= 4 and not adj[lo] >> hi & 1 and deg[lo] == deg[hi] == 3
                case_c = t_star <= 2 * f - 3 and n - k >= 5
                if f <= 3 and not (case_a or case_b or case_c):
                    ok = False
                    print("  Lemma 3 fails:", n, e, J, chosen)
                # Lemma 4
                if f < max(1, t):
                    ok = False
                    print("  Lemma 4 fails:", n, e, J, t, chosen)
                if f == 1 or f == t == 2:
                    tight[(n, J, f, t)] = tight.get((n, J, f, t), 0) + 1

            def place(i, count):
                if count + last + 1 - i < need:
                    return
                if i > last:
                    if count >= max(need, 0):
                        found()
                    return
                for y in range(n):
                    if all(i - p - 1 <= dist[y][z] + slack and not (z == y and i - p == 1) for p, z in chosen):
                        chosen.append((i, y))
                        place(i + 1, count + 1)
                        chosen.pop()
                if i:                                             # position i is no contact; position 0 is one if there is any
                    place(i + 1, count)
                elif need <= 0:
                    found()

            place(0, 0)
        print("  %d vertices: %d clusters" % (n, len(graphs)))
    print("  together %d clusters, %d patterns of contacts with f <= 3" % (total, patterns))
    print("  cases with f = 1 or f = t = 2, as (|Y|, J, f, largest t):", sorted(tight))
    types = {(1, 2, 1, 1), (2, 4, 1, 1), (3, 5, 2, 2)}
    return ok and set(tight) <= types


# ------------------------------------------------------------------------------------------------ Section 6, type (i)
def orders(mistake):
    """All orders of the contacts of h (3 or 4) and of h' (at most 4, one of them may be x) on the path."""
    count, bad = 0, 0
    for k in (3, 4):
        for c in range(0, 5):
            for word in set(itertools.permutations("a" * k + "b" * c)):
                for x in [None] + [i for i, s in enumerate(word) if s == "b"]:      # x = None: x is not on P
                    if x is None and c == 4:
                        continue                                                  # h' has only four free edges
                    al = [i for i, s in enumerate(word) if s == "a"]
                    be = [i for i, s in enumerate(word) if s == "b"]
                    if len(be) >= 3 and word[-1] == "b" and not mistake:
                        continue                                                  # both bad: h has the last contact
                    for t in range(1, k - 1):
                        p, count = al[t], count + 1
                        rest = [i for i in be if i != x]
                        # positions of the vertices of the four paths
                        on = {1: lambda i: i <= p, 2: lambda i: i >= p, 0: lambda i: i <= al[0] or i >= al[-1],
                              3: lambda i: al[t - 1] <= i <= p or i >= al[-1]}
                        good = []
                        for r in on:
                            if x is not None and on[r](x):
                                continue
                            if r == 3 and al[t - 1] == 0:
                                continue                                          # alpha_(t-1) could be p_0
                            if sum(map(on[r], rest)) <= 1:
                                good.append(r)
                        if not good:
                            bad += 1
                        elif not (1 in good or 2 in good):                        # the remark (14)
                            left = [i for i in be if i < al[0]]
                            if len(be) < 3 or (0 not in good and not left):
                                bad += 1
    print("  %d orders and middle contacts, %d without a good route" % (count, bad))
    return bad == 0


# ------------------------------------------------------------------------------------------------ Proposition 8, Case 1
def narrow(limit, mistake):
    """Every graph G[W] without triangles, degrees at most 5, delta(W) = 5N - 2e <= 10, such that every proper subset with
    at least 3 vertices has delta >= 11.  The program looks for an edge uv with (G1) and (G2), using only paths inside W."""
    # edges that a graph with N vertices needs, if it is to grow to a narrow set with `limit` vertices: delete vertices of smallest degree
    need = {}
    for top in range(8, limit + 1):
        m = -(-(5 * top - 10) // 2)
        for n in range(top, 2, -1):
            need[n] = min(need.get(n, 10 ** 9), m)
            m -= 2 * m // n if 2 * m // n <= 5 else 5
    graphs, ok, exceptions = [[0]], True, []
    for n in range(2, limit + 1):
        graphs = extend(graphs, connected=False, min_edges=max(0, need.get(n, 0)))
        if n < 8:
            continue
        sets = minimal = 0
        for adj in graphs:
            deg = [bin(a).count("1") for a in adj]
            if 5 * n - sum(deg) > 10:
                continue
            sets += 1
            inside = [0] * (1 << n)                                  # number of edges inside S
            for S in range(1, 1 << n):
                v = S.bit_length() - 1
                inside[S] = inside[S ^ 1 << v] + bin(adj[v] & S).count("1")
            full = (1 << n) - 1
            if any(5 * bin(S).count("1") - 2 * inside[S] <= 10 for S in range(1, full) if bin(S).count("1") >= 3):
                continue
            minimal += 1

            def reach(s, without, edge=None):
                seen, queue = 1 << s, [s]
                for a in queue:
                    nb = adj[a] & ~without & ~seen
                    if edge and a in edge:
                        nb &= ~(1 << (edge[0] + edge[1] - a))
                    for b in range(n):
                        if nb >> b & 1:
                            queue.append(b)
                    seen |= nb
                return seen

            def g1(u, v):
                pairs = [(1 << c | 1 << d) for c in range(n) for d in range(c) if adj[c] >> d & 1]
                pairs += [1 << c for c in range(n) if deg[c] < 5]    # d is outside
                return all(reach(u, q, (u, v)) >> v & 1 for q in pairs + [0] if not q & (1 << u | 1 << v))

            def g2(u, v):                                            # w at u, the y's at v
                ys = [y for y in range(n) if adj[v] >> y & 1 and y != u]
                ws = [1 << w for w in range(n) if adj[u] >> w & 1 and w != v] + ([0] if deg[u] < 5 else [])
                outer = 4 - len(ys)
                for w in ws:
                    def good(j):
                        # k outside W (or any k that is not j): y_j has to reach some y_l, l not in {j, k}
                        ks = [y for y in ys if y != j] + ([None] if outer else [])
                        return all(any(reach(j, 1 << v | w | (1 << k if k is not None else 0)) >> l & 1
                                       for l in ys if l != j and l != k) for k in ks)
                    if not any(good(j) for j in ys):
                        return False
                return True

            edge = next(((u, v) for u in range(n) for v in range(n) if adj[u] >> v & 1 and u < v and g1(u, v) and g2(u, v) and g2(v, u)), None)
            if edge is None:
                exceptions.append((n, sorted(deg)))
        print("  %d vertices: %d narrow graphs, %d of them minimal" % (n, sets, minimal))
    print("  without a good edge inside W:", exceptions)
    k35 = [(8, [3] * 5 + [5] * 3)]
    return ok and exceptions == ([] if mistake else k35)


# ------------------------------------------------------------------------------------------------ the eight vertices
def eight(seed, count, mistake):
    """Random 5-regular graphs without triangles that contain the eight vertices; sigma_i = 0, 1, 2 and tau_m = 2 + m.
    Blue: sigma1 tau1, tau1 sigma2, sigma2 tau3.  Red: a random edge ab, sigma1 tau2, tau1 sigma3, sigma2 tau_m (m = 2 or 5).
    The route tau3 sigma1 tau4 sigma2 is safe if for every choice of at most one free edge at each of its vertices that is
    taken away, two edges can be assigned to every bare vertex off the route (Hall's theorem)."""
    rng, boards, choices, ok = random.Random(seed), 0, 0, True
    s, t = [None, 0, 1, 2], [None, 3, 4, 5, 6, 7]
    while boards < count:
        n = rng.choice([14, 16, 18, 20, 24, 30])
        base = [set() for _ in range(n)]
        for i in range(3):
            for m in range(3, 8):
                base[i].add(m)
                base[m].add(i)
        points = [v for v in range(3, n) for _ in range(5 - len(base[v]))]
        if len(points) % 2:
            continue
        adj = None
        for _ in range(400):                                          # random completion, preferring few triangles
            G, left, fail = [set(a) for a in base], points[:], False
            rng.shuffle(left)
            while left:
                a = left.pop()
                cand = [i for i, b in enumerate(left) if b != a and b not in G[a] and not G[a] & G[b]]
                if not cand:
                    fail = True
                    break
                b = left.pop(rng.choice(cand))
                G[a].add(b)
                G[b].add(a)
            if not fail:
                adj = G
                break
        if adj is None:
            continue
        boards += 1
        edges = {(a, b) for a in range(n) for b in adj[a] if a < b}
        outer = [e for e in edges if e[0] >= 8]
        for m in (2, 5):
            red = {(s[1], t[2]), (s[3], t[1]), (s[2], t[m])}
            if mistake:
                red.add((s[3], t[5]))
            blue = {(s[1], t[1]), (s[2], t[1]), (s[2], t[3])}
            ab = rng.choice(outer) if outer else None
            free = edges - red - blue - {ab}
            route = [t[3], s[1], t[4], s[2]]
            covered = {s[1], s[2], t[1], t[3]}
            bare = [v for v in range(n) if v not in covered and v not in route]
            options = [[None] + [e for e in free if r in e and not (set(e) <= set(route))] for r in route]
            for removed in itertools.product(*options):
                choices += 1
                use = [e for e in free if e not in removed and (e[0] in bare or e[1] in bare)]
                owner = {}                                           # matching: every bare vertex gets two edges
                at = {v: [e for e in use if v in e] for v in bare}

                def augment(v, seen):
                    for e in at[v]:
                        if e not in seen:
                            seen.add(e)
                            if e not in owner or augment(owner[e], seen):
                                owner[e] = v
                                return True
                    return False

                if not all(augment(v, set()) and augment(v, set()) for v in bare):
                    ok = False
                    print("  not safe: n =", n, "m =", m, "ab =", ab, "removed", removed)
                    return False
    print("  %d graphs, %d choices of removed edges, the route was always safe" % (boards, choices))
    return ok


def main():
    sys.setrecursionlimit(10000)
    args = sys.argv[1:]
    mistake = bool(args) and args[-1] == "mistake"
    if mistake:
        args.pop()
    what, rest = args[0], [int(x) for x in args[1:]]
    if what == "numbers":
        ok = numbers(mistake)
    elif what == "clusters":
        ok = clusters(rest[0] if rest else 9, mistake)
    elif what == "orders":
        ok = orders(mistake)
    elif what == "narrow":
        ok = narrow(rest[0] if rest else 11, mistake)
    elif what == "eight":
        ok = eight(rest[0], rest[1], mistake)
    else:
        raise SystemExit(__doc__)
    print("%s: %s" % (what, "everything holds" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
