// Tests for Sections 4 to 7 of the note "The star game on 5-regular graphs without triangles".
//
// The program makes random boards without triangles around Bob's first edge uv.  On each board it finds the path P of
// the note, plays Bob's written strategy against EVERY answer of Alice, and computes for every last route the exact
// minimum of s(X) - J(X) over all sets X of bare vertices off the route.  The route is safe if this is at least 0.
// Then it changes the board step by step (simulated annealing) so that the routes become as unsafe as possible, and
// plays again.  Whenever the text leaves a choice open, all possibilities are tried.  The proof does not use this
// program; it only looks for mistakes.
//
//   g++ -O2 -std=c++17 route_tests.cpp -o route_tests
//   ./route_tests CASE SECONDS SEED EXTRA [MISTAKE]
//
//   CASE 0    Section 6: Alice's answer h1h2 does not touch uv
//   CASE 1    Section 7: Alice takes uw, Bob takes v y_j with the choice of j from Section 9, Alice takes v y_k (all k)
//   EXTRA     number of vertices of the board besides u, v, h1, h2 (case 0) or u, v, w, y_1, ..., y_4 (case 1)
//   MISTAKE   0 none (default), otherwise one deliberate mistake:
//             1  P is any shortest path; the edges to the damaged vertices are ignored
//             2  Bob's index j is any index, not the one with the smallest maximum
//             3  three contacts count as harmless
//             4  the boards may have triangles
//             5  if both damaged vertices are bad, the trick is played at the one that does not have the last contact
//             6  Bob may take a half on which Alice's answer has an end
//             7  after the first trick Bob may take any free half, also the one with more contacts of h'
//             8  after the second trick Bob may take any free half, also the one with the treated vertex
//
// The edge ab is far away from all this (P3), so it is not on the board, and all weights omega_0 are equal: the lightest
// path is a shortest one with as many edges to the damaged vertices as possible.  Every vertex has degree 5; edges to
// vertices that are not on the board are only counted ("outside").
// Exit code: 0 no failure, 1 failure.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
static inline int popcount(uint64_t x) { return (int)__popcnt64(x); }
static inline int lowest(uint64_t x) { unsigned long i; _BitScanForward64(&i, x); return (int)i; }
#else
static inline int popcount(uint64_t x) { return __builtin_popcountll(x); }
static inline int lowest(uint64_t x) { return __builtin_ctzll(x); }
#endif
typedef uint64_t Set;              // a set of vertices
typedef std::vector<int> Path;
const int MAXV = 48;
static inline Set bit(int v) { return 1ull << v; }

static int mistake = 0, kase = 0;
static int harmless() { return mistake == 3 ? 3 : 2; }        // largest number of contacts of a vertex that is not bad

// ---------------------------------------------------------------------------------------------- positions
struct Position {
    int n;
    Set free[MAXV];                // free edges on the board
    int8_t outside[MAXV];          // number of free edges to vertices that are not on the board
    int8_t blue[MAXV], red[MAXV];

    void claim(int x, int y) {     // y = -1: an edge to the outside
        if (y < 0) outside[x]--;
        else { free[x] &= ~bit(y); free[y] &= ~bit(x); }
    }
    void bob(int x, int y)   { claim(x, y); blue[x]++; if (y >= 0) blue[y]++; }
    void alice(int x, int y) { claim(x, y); red[x]++;  if (y >= 0) red[y]++; }
    int freeEdges(int v) const { return popcount(free[v]) + outside[v]; }
    bool anchor(int v) const {     // hot or half
        return (blue[v] == 1 && red[v] == 0 && freeEdges(v) == 4) || (blue[v] == 2 && red[v] == 1 && freeEdges(v) == 2);
    }
    bool inner(int v) const {      // fresh or warm
        return (blue[v] == 0 && red[v] == 0) || (blue[v] == 1 && red[v] == 1 && freeEdges(v) == 3);
    }
};
static Set setOf(const Path& Q) { Set m = 0; for (int v : Q) m |= bit(v); return m; }

static bool isRoute(const Position& p, const Path& Q) {
    int L = (int)Q.size();
    if (L < 2 || !p.anchor(Q[0]) || !p.anchor(Q[L - 1])) return false;
    Set M = setOf(Q);
    if (popcount(M) != L) return false;
    for (int i = 0; i < L; i++) {
        Set want = 0;
        if (i) want |= bit(Q[i - 1]);
        if (i < L - 1) want |= bit(Q[i + 1]);
        if ((p.free[Q[i]] & M) != want) return false;         // the edges of the path and no chord
        if (i && i < L - 1 && !p.inner(Q[i])) return false;
    }
    return true;
}

// ------------------------------------------------------------- the exact minimum of s(X) - J(X)
// For x in X let waste(x) be the number of free edges from x to vertices that are neither in X nor on the route.  If
// waste(x) >= 2, then s - J does not grow when x is removed from X.  So it is enough to look at single vertices and at
// connected sets in which every vertex has waste 0 or 1.  These sets are enumerated completely.
struct Minimum {
    const Position* p;
    Set pool, inside[MAXV], contact[MAXV];                    // free neighbors off the route (bare), on the route
    int away[MAXV], value;                                    // free edges to the outside or to covered vertices off the route
    Set where;

    void note(Set X) {
        int s = 0, twice = 0;
        Set J = 0;
        for (Set t = X; t; t &= t - 1) { int x = lowest(t); s += 3 - p->red[x]; twice += popcount(inside[x] & X); J |= contact[x]; }
        int v = s - twice / 2 - popcount(J);
        if (v < value) { value = v; where = X; }
    }
    void grow(Set X, Set no) {                                // X is in the set, no is not; decide the next neighbor of X
        for (Set t = X; t; t &= t - 1) {
            int x = lowest(t);
            Set open = inside[x] & pool & ~X & ~no;
            if (!open) continue;
            int y = lowest(open);
            Set no2 = no | bit(y);
            bool ok = true;
            for (Set q = X & inside[y]; q; q &= q - 1) { int z = lowest(q); if (away[z] + popcount(inside[z] & (no2 | ~pool)) > 1) { ok = false; break; } }
            if (ok) grow(X, no2);
            if (away[y] + popcount(inside[y] & (no | ~pool)) <= 1) grow(X | bit(y), no);
            return;
        }
        note(X);
    }
    int compute(const Position& q, Set route) {
        p = &q; value = 99; where = 0;
        Set bare = 0;
        for (int i = 0; i < q.n; i++) if (!q.blue[i] && !(route >> i & 1)) bare |= bit(i);
        for (Set t = bare; t; t &= t - 1) {
            int x = lowest(t);
            inside[x] = q.free[x] & bare; contact[x] = q.free[x] & route;
            away[x] = q.outside[x] + popcount(q.free[x] & ~bare & ~route);
            note(bit(x));
        }
        pool = bare;
        for (bool again = true; again;) {                     // vertices that have waste 2 in every set
            again = false;
            for (Set t = pool; t; t &= t - 1) { int x = lowest(t); if (away[x] + popcount(inside[x] & ~pool) > 1) { pool &= ~bit(x); again = true; } }
        }
        Set done = 0;
        for (Set t = pool; t; t &= t - 1) { int x = lowest(t); if (away[x] + popcount(inside[x] & (done | ~pool)) <= 1) grow(bit(x), done); done |= bit(x); }
        return value;
    }
};
static Minimum minimum;

// ------------------------------------------------------------------------------------------------ results
static std::mt19937_64 rng;
static int rnd(int k) { return (int)(rng() % (uint64_t)k); }
static double rnd01() { return (double)(rng() >> 11) / 9007199254740992.0; }
static long long nBoards = 0, nAnswers = 0, nRoutes = 0, nFirst = 0, nSecond = 0, valueCount[8];
static bool broken;                // a failure on the present board
static int smallest;               // smallest value on the present board
static double pressure;            // the larger, the closer the routes are to being unsafe
static char reason[300];
static Position failPosition;
static Path failRoute;

static void fail(const char* text, const Position& p, const Path& Q) {
    if (broken) return;
    broken = true; snprintf(reason, sizeof reason, "%s", text); failPosition = p; failRoute = Q;
}
static void lastRoute(const Position& p, const Path& Q) {     // no vertex is bad: the route has to be safe
    nRoutes++;
    if (!isRoute(p, Q)) { fail("this is not a route", p, Q); return; }
    int v = minimum.compute(p, setOf(Q));
    valueCount[std::max(0, std::min(7, v))]++;
    pressure += std::pow(4.0, -std::min(v, 4));
    smallest = std::min(smallest, v);
    if (v < 0) fail("a last route is not safe", p, Q);
}

// ------------------------------------------------------------------------------------------ Bob's strategy
static Path contacts(const Position& p, const Path& Q, int h) {          // places on Q that are joined to h
    Path c;
    for (int i = 0; i < (int)Q.size(); i++) if (p.free[h] >> Q[i] & 1) c.push_back(i);
    return c;
}
static Path part(const Path& Q, int a, int b) {                          // Q from place a to place b, also backwards
    Path r;
    if (a <= b) for (int i = a; i <= b; i++) r.push_back(Q[i]);
    else for (int i = a; i >= b; i--) r.push_back(Q[i]);
    return r;
}
static Path join(Path a, int h, const Path& b) { a.push_back(h); a.insert(a.end(), b.begin(), b.end()); return a; }

template <class F> static void allAnswers(const Position& p, F f) {      // every free edge; y = -1: to the outside
    for (int x = 0; x < p.n; x++) {
        for (Set t = p.free[x] & ~(bit(x) * 2 - 1); t; t &= t - 1) f(x, lowest(t));
        if (p.outside[x]) f(x, -1);
    }
}

// Bob's turn on the route Q.  other = a damaged vertex that is not treated yet, or -1
static void trick(const Position& before, const Path& Q, int h, int other, bool second);
static void goOn(const Position& p, const Path& Q, int other) {
    if (other >= 0 && (int)contacts(p, Q, other).size() > harmless()) trick(p, Q, other, -1, true);
    else lastRoute(p, Q);
}
static void trick(const Position& before, const Path& Q, int h, int other, bool second) {
    Path al = contacts(before, Q, h);
    int k = (int)al.size(), m = (int)Q.size() - 1;
    const Set damaged = bit(2) | bit(3);                                 // only used for the second trick of case 0
    for (int t = 1; t + 1 < k && !broken; t++) {                         // every middle contact p
        int p = Q[al[t]];
        if (before.blue[p] || before.red[p]) { fail("the middle contact is not fresh", before, Q); return; }
        (second ? nSecond : nFirst)++;
        Position now = before;
        now.bob(h, p);
        Path Q1 = part(Q, 0, al[t]), Q2 = part(Q, al[t], m);             // the halves
        Path Q0 = join(part(Q, 0, al[0]), h, part(Q, al[k - 1], m));     // the bypass
        Path Q3 = join(part(Q, al[t], al[t - 1]), h, part(Q, al[k - 1], m));             // the loop
        allAnswers(now, [&](int x, int y) {
            if (broken) return;
            nAnswers++;
            Position q = now;
            q.alice(x, y);
            Set g = bit(x) | (y >= 0 ? bit(y) : 0);
            auto free = [&](const Path& R) { return !(setOf(R) & g); };
            if (kase == 0 && other >= 0 && (g >> other & 1)) {           // type (i): an edge at h'
                auto good = [&](const Path& R) { return free(R) && isRoute(q, R) && contacts(q, R, other).size() <= 1; };
                bool any = false;
                for (const Path* R : {&Q1, &Q2}) if (good(*R)) { any = true; lastRoute(q, *R); }
                if (!any) for (const Path* R : {&Q0, &Q3}) if (good(*R)) { any = true; lastRoute(q, *R); }
                if (!any) fail("type (i): none of the four routes", q, Q);
            } else if (g >> p & 1) {                                     // type (ii): an edge at p
                goOn(q, Q0, kase == 0 ? other : -1);
            } else {                                                     // type (iii)
                bool a1 = free(Q1) || mistake == 6, a2 = free(Q2) || mistake == 6;
                if (!a1 && !a2) { fail("type (iii): no half", q, Q); return; }
                int c1 = 0, c2 = 0;                                      // Bob prefers the half with the smaller number
                if (kase == 0 && !second && mistake != 7) { c1 = (int)contacts(q, Q1, other).size(); c2 = (int)contacts(q, Q2, other).size(); }
                if (kase == 0 && second && mistake != 8) { c1 = popcount(setOf(Q1) & damaged); c2 = popcount(setOf(Q2) & damaged); }
                if (a1 && !(a2 && c2 < c1)) goOn(q, Q1, kase == 0 ? other : -1);
                if (a2 && !(a1 && c1 < c2)) goOn(q, Q2, kase == 0 ? other : -1);
            }
        });
    }
}
static void playSection6(const Position& p, const Path& P, int h1, int h2) {
    Path c1 = contacts(p, P, h1), c2 = contacts(p, P, h2);
    bool bad1 = (int)c1.size() > harmless(), bad2 = (int)c2.size() > harmless();
    if (!bad1 && !bad2) { lastRoute(p, P); return; }
    if (bad1 != bad2) { trick(p, P, bad1 ? h1 : h2, bad1 ? h2 : h1, false); return; }
    for (int reversed = 0; reversed < 2 && !broken; reversed++) {        // both directions of P
        Path R = P;
        if (reversed) std::reverse(R.begin(), R.end());
        bool first = contacts(p, R, h1).back() > contacts(p, R, h2).back();
        if (mistake == 5) first = !first;
        trick(p, R, first ? h1 : h2, first ? h2 : h1, false);
    }
}
static void playSection7(const Position& p, const Path& P, int w) {
    if ((int)contacts(p, P, w).size() <= harmless()) lastRoute(p, P);
    else trick(p, P, w, -1, false);
}

// ------------------------------------------------------------------------------------------ the lightest path
struct Weight { int length, minusBonus; bool operator<(const Weight& o) const { return length != o.length ? length < o.length : minusBonus < o.minusBonus; } };
static const Weight NONE = {999, 0};

// shortest path of free edges from a to b over fresh or warm vertices that avoids the damaged vertices H; among the
// shortest paths one with the most free edges to H.  A random one of the best paths is returned in out.
static Weight lightest(const Position& p, int a, int b, Set H, Path* out) {
    int dist[MAXV], bonus[MAXV];
    Path order(1, a);
    auto gain = [&](int x) { return mistake == 1 ? 0 : popcount(p.free[x] & H); };
    for (int i = 0; i < p.n; i++) { dist[i] = 999; bonus[i] = -1; }
    dist[a] = 0; bonus[a] = gain(a);
    for (size_t i = 0; i < order.size(); i++) {
        int x = order[i];
        if (x == b) continue;
        for (Set t = p.free[x] & ~H; t; t &= t - 1) {
            int y = lowest(t);
            if (y != b && !p.inner(y)) continue;
            if (dist[y] == 999) { dist[y] = dist[x] + 1; order.push_back(y); }
            if (dist[y] == dist[x] + 1) bonus[y] = std::max(bonus[y], bonus[x] + gain(y));
        }
    }
    if (dist[b] == 999) return NONE;
    if (out) {
        Path r(1, b);
        int x = b, rest = bonus[b];
        while (x != a) {
            Path candidates;
            rest -= gain(x);
            for (Set t = p.free[x] & ~H; t; t &= t - 1) { int y = lowest(t); if (dist[y] == dist[x] - 1 && bonus[y] == rest && (y == a || p.inner(y))) candidates.push_back(y); }
            x = candidates[rnd((int)candidates.size())];
            r.push_back(x);
        }
        std::reverse(r.begin(), r.end());
        *out = r;
    }
    return {dist[b], -bonus[b]};
}

// ------------------------------------------------------------------------------------------------- boards
// case 0: 0 = u, 1 = v, 2 = h1, 3 = h2.   case 1: 0 = u, 1 = v, 2 = w, 3, ..., 6 = y_1, ..., y_4.
struct Board { int n; Set g[MAXV]; };

static bool play(const Board& B) {                            // false: there is no path on this board
    broken = false; pressure = 0; smallest = 99;
    Position p;
    p.n = B.n;
    for (int i = 0; i < B.n; i++) { p.free[i] = B.g[i]; p.outside[i] = (int8_t)(5 - popcount(B.g[i])); p.blue[i] = p.red[i] = 0; }
    p.bob(0, 1);
    if (kase == 0) {
        p.alice(2, 3);
        Path P;
        if (lightest(p, 0, 1, bit(2) | bit(3), &P).length == 999) return false;
        nBoards++;
        pressure += 0.02 * (double)(contacts(p, P, 2).size() + contacts(p, P, 3).size());
        playSection6(p, P, 2, 3);
        return true;
    }
    p.alice(0, 2);
    Path best;                                                // all indices j with the smallest maximum
    Weight smallestMax = NONE;
    for (int j = 3; j < 7; j++) {
        Weight largest = {-1, 0};
        for (int k = 3; k < 7; k++) if (k != j) {
            Position q = p;
            q.bob(1, j); q.alice(1, k);
            Weight l = lightest(q, j, 1, bit(2) | bit(k), nullptr);
            if (largest < l) largest = l;
        }
        if (largest.length == 999) continue;
        if (mistake == 2) { best.push_back(j); continue; }
        if (largest < smallestMax) { smallestMax = largest; best.clear(); }
        if (!(smallestMax < largest)) best.push_back(j);
    }
    if (best.empty()) return false;
    nBoards++;
    for (int j : best) for (int k = 3; k < 7 && !broken; k++) if (k != j) {
        Position q = p;
        q.bob(1, j); q.alice(1, k);
        Path P;
        lightest(q, j, 1, bit(2) | bit(k), &P);
        if (contacts(q, P, k).size() >= 2 && mistake == 0) { fail("(P4): y_k has two contacts", q, P); break; }
        pressure += 0.02 * (double)contacts(q, P, 2).size() + 0.01 * (double)contacts(q, P, k).size();
        playSection7(q, P, 2);
    }
    return true;
}
static bool canAdd(const Board& B, int x, int y) {
    if (x == y || (B.g[x] >> y & 1) || popcount(B.g[x]) >= 5 || popcount(B.g[y]) >= 5) return false;
    return mistake == 4 || !(B.g[x] & B.g[y]);
}
static void add(Board& B, int x, int y) { B.g[x] |= bit(y); B.g[y] |= bit(x); }
static void remove(Board& B, int x, int y) { B.g[x] &= ~bit(y); B.g[y] &= ~bit(x); }
static bool fixedEdge(int x, int y) {
    if (x > y) std::swap(x, y);
    if (x == 0 && y == 1) return true;
    if (kase == 0) return x == 2 && y == 3;
    return (x == 0 && y == 2) || (x == 1 && y >= 3 && y <= 6);
}
static Board randomBoard(int extra) {
    Board B;
    memset(&B, 0, sizeof B);
    int first = kase == 0 ? 4 : 7;
    B.n = first + extra;
    add(B, 0, 1);
    if (kase == 0) add(B, 2, 3);
    else { add(B, 0, 2); for (int y = 3; y < 7; y++) add(B, 1, y); }
    int length = std::min(extra, 2 + rnd(std::max(1, extra - 3))), last = kase == 0 ? 0 : 3;    // a path to begin with
    for (int i = 0; i < length; i++) { add(B, last, first + i); last = first + i; }
    if (canAdd(B, last, kase == 0 ? 1 : 4)) add(B, last, kase == 0 ? 1 : 4);
    for (int h = 2; h < (kase == 0 ? 4 : 3); h++)
        for (int i = rnd(2); i < length; i += 2 + rnd(3)) if (canAdd(B, h, first + i)) add(B, h, first + i);
    for (int i = rnd(3 * extra + 1); i > 0; i--) { int x = rnd(B.n), y = rnd(B.n); if (canAdd(B, x, y)) add(B, x, y); }
    return B;
}
static int randomNeighbor(const Board& B, int x) { Set m = B.g[x]; for (int s = rnd(popcount(m)); s > 0; s--) m &= m - 1; return lowest(m); }
static void change(Board& B) {                                // one to three steps: add, delete or move an edge
    for (int k = 1 + rnd(3); k > 0; k--) {
        int r = rnd(10);
        for (int tries = 0; tries < 30; tries++) {
            int x = rnd(B.n);
            if (r < 4) { int y = rnd(B.n); if (canAdd(B, x, y)) { add(B, x, y); break; } continue; }
            if (!B.g[x]) continue;
            int y = randomNeighbor(B, x);
            if (fixedEdge(x, y)) continue;
            remove(B, x, y);
            if (r < 7) break;
            int z = rnd(B.n);
            if (canAdd(B, x, z)) { add(B, x, z); break; }
            add(B, x, y);
        }
    }
}
static void show(const Board& B) {
    printf("FAILURE: %s, n = %d, edges:", reason, B.n);
    for (int i = 0; i < B.n; i++) for (Set t = B.g[i] & ~(bit(i) * 2 - 1); t; t &= t - 1) printf(" %d-%d", i, lowest(t));
    printf("\n  route:");
    for (int v : failRoute) printf(" %d", v);
    printf("; red edges at:");
    for (int i = 0; i < B.n; i++) if (failPosition.red[i]) printf(" %d (%d)", i, failPosition.red[i]);
    printf("; set X: %llx\n", (unsigned long long)minimum.where);
}

int main(int argc, char** argv) {
    if (argc < 5) { printf("usage: route_tests CASE SECONDS SEED EXTRA [MISTAKE]\n"); return 2; }
    kase = atoi(argv[1]);
    double seconds = atof(argv[2]);
    rng.seed((uint64_t)atoll(argv[3]) * 7919 + 13);
    int extra = std::min(atoi(argv[4]), MAXV - 7);
    mistake = argc > 5 ? atoi(argv[5]) : 0;
    auto t0 = std::chrono::steady_clock::now();
    int failures = 0, lowestValue = 99;
    auto go = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds && failures < 3; };
    while (go()) {
        Board B = randomBoard(extra);
        if (!play(B)) continue;
        double e = pressure, T0 = 0.1 * (1 + rnd(20));
        int steps = 200 + rnd(1500);
        for (int s = 0; s <= steps && go(); s++) {
            lowestValue = std::min(lowestValue, smallest);
            if (broken) { failures++; if (failures == 1) show(B); break; }
            Board C = B;
            change(C);
            if (!play(C)) { broken = false; continue; }
            double T = T0 * (1 - (double)s / steps) + 1e-3;
            if (broken || pressure >= e || rnd01() < std::exp((pressure - e) / T)) { B = C; e = pressure; }
        }
    }
    printf("case %d, extra %d, mistake %d: %lld boards, %lld first tricks, %lld second tricks, %lld answers, %lld last routes, %d failures\n",
           kase, extra, mistake, nBoards, nFirst, nSecond, nAnswers, nRoutes, failures);
    printf("smallest value %d; last routes with the value 0, 1, ..., 7 or more:", lowestValue);
    for (int i = 0; i < 8; i++) printf(" %lld", valueCount[i]);
    printf("\n");
    return failures ? 1 : 0;
}
