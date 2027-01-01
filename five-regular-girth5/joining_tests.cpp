// Tests for Sections 4 and 5 of the note "The star game on 5-regular graphs without triangles and 4-cycles".
//
// The program makes random positions with two damaged vertices h1 and h2 next to a path (the route P), plays
// Bob's written strategy against EVERY answer of Alice, and checks each last route with an exact matching
// algorithm.  Then it changes the board step by step (simulated annealing) so that the routes become as unsafe
// as possible, and plays again.  The proof does not use this program; it only looks for mistakes.
//
//   g++ -O2 -std=c++17 joining_tests.cpp -o joining_tests
//   ./joining_tests CASE SECONDS SEED EXTRA [MISTAKE] [BOARDS]
//
//   CASE 0    Alice's answer to uv does not touch uv: the red edge h1h2 is somewhere near the path
//   CASE 1    Alice takes uw, later v y_k: h1 = w, h2 = y_k, u is warm, v is half
//   EXTRA     at most this many vertices besides the path, h1, h2 (and u)
//   MISTAKE   0 none (default), otherwise one deliberate mistake:
//             1  three contacts count as harmless for a vertex with one red edge
//             2  the trick is played at the vertex whose contacts lie inside those of the other one
//             3  the routes Q_3 and Q_4 are forgotten
//             4  the boards may have 4-cycles
//             5  the special rules for a common contact are switched off
//             6  Bob may take any of the five routes after any answer
//   BOARDS    stop after this many boards (0 = only the clock counts)
//
// Every vertex has degree 5.  Edges to vertices that are not on the board are only counted ("outside").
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
const int MAXV = 52;

static int mistake = 0;

// ---------------------------------------------------------------------------------------------- positions
struct Position {
    int n;
    Set free[MAXV];                // free edges on the board
    int8_t outside[MAXV];          // number of free edges to vertices that are not on the board
    int8_t blue[MAXV], red[MAXV];

    void clear(int k) {
        n = k;
        memset(free, 0, sizeof free); memset(outside, 0, sizeof outside);
        memset(blue, 0, sizeof blue); memset(red, 0, sizeof red);
    }
    void claim(int x, int y) {     // y = -1: an edge to the outside
        if (y < 0) outside[x]--;
        else { free[x] &= ~(1ull << y); free[y] &= ~(1ull << x); }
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

// Safety of a route with vertex set Q.  By Hall's theorem every bare vertex off Q can get two private free edges
// that do not touch Q if and only if s(X) >= c(X) for all sets X; this is a little more than s(X) >= J(X).
struct Matching {
    const Position* p;
    Set allowed, seen;
    int owner[MAXV][MAXV];         // owner of the edge vw, -1 if nobody uses it
    int out[MAXV];                 // outside edges that are not used yet

    bool takeOutside(int v) { if (out[v] > 0) { out[v]--; return true; } return false; }
    bool augment(int v) {
        for (Set m = p->free[v] & allowed; m; m &= m - 1) {
            int w = lowest(m);
            if (owner[v][w] == -1) { owner[v][w] = owner[w][v] = v; return true; }
        }
        for (Set m = p->free[v] & allowed; m; m &= m - 1) {
            int w = lowest(m);
            if (owner[v][w] == w && !(seen >> w & 1)) {
                seen |= 1ull << w;
                owner[v][w] = owner[w][v] = v;
                if (takeOutside(w) || augment(w)) return true;
                owner[v][w] = owner[w][v] = w;
            }
        }
        return false;
    }
    bool oneMore(int v) { if (takeOutside(v)) return true; seen = 1ull << v; return augment(v); }
    bool safe(const Position& q, Set Q) {
        p = &q;
        allowed = ~Q & ((1ull << q.n) - 1);
        for (int i = 0; i < q.n; i++) {
            out[i] = q.outside[i];
            for (Set m = q.free[i]; m; m &= m - 1) owner[i][lowest(m)] = -1;
        }
        for (int v = 0; v < q.n; v++)
            if (q.blue[v] == 0 && !(Q >> v & 1))
                for (int k = 0; k < 2; k++) if (!oneMore(v)) return false;
        return true;
    }
    int surplus(int v) { int k = 0; while (k < 4 && oneMore(v)) k++; return k; }   // only after safe()
};

static Matching matching;
static uint64_t nChecks = 0, nFirst = 0, nSecond = 0, nAnswers = 0;
static long long surplusCount[8];
static int failures = 0, smallestSurplus;
static const char* reason = "";

static Set setOf(const Path& Q) { Set m = 0; for (int v : Q) m |= 1ull << v; return m; }

static bool isRoute(const Position& p, const Path& Q) {
    int L = (int)Q.size();
    if (L < 2 || !p.anchor(Q[0]) || !p.anchor(Q[L - 1])) return false;
    Set M = setOf(Q);
    if (popcount(M) != L) return false;
    for (int i = 0; i < L; i++) {
        Set want = 0;
        if (i) want |= 1ull << Q[i - 1];
        if (i < L - 1) want |= 1ull << Q[i + 1];
        if ((p.free[Q[i]] & M) != want) return false;                 // the edges of the path and no chord
        if (i && i < L - 1 && !p.inner(Q[i])) return false;
    }
    return true;
}
static int contacts(const Position& p, const Path& Q, int h, Path& list) {   // places on Q that are joined to h
    list.clear();
    for (int i = 0; i < (int)Q.size(); i++) if (p.free[h] >> Q[i] & 1) list.push_back(i);
    return (int)list.size();
}
static int harmless() { return mistake == 1 ? 4 : 3; }                // red edges + contacts of a vertex that is not bad

static void show(const Position& p, const Path& Q, const char* text) {
    printf("%s, n = %d, route:", text, p.n);
    for (int v : Q) printf(" %d", v);
    printf("\n");
    for (int v = 0; v < p.n; v++) {
        printf("  %d: blue %d, red %d, outside %d, free", v, p.blue[v], p.red[v], p.outside[v]);
        for (Set m = p.free[v]; m; m &= m - 1) printf(" %d", lowest(m));
        printf("\n");
    }
}

// ------------------------------------------------------------------------------------------ Bob's strategy
static bool lastRoute(const Position& p, const Path& Q) {             // no vertex is bad: the route has to be safe
    nChecks++;
    Set M = setOf(Q);
    if (!matching.safe(p, M)) return false;
    int sum = 0;
    for (int v = 0; v < p.n; v++) if (p.blue[v] == 0 && p.red[v] > 0 && !(M >> v & 1)) sum += matching.surplus(v);
    surplusCount[std::min(sum, 7)]++;
    smallestSurplus = std::min(smallestSurplus, sum);
    return true;
}

static bool play(const Position& p, const Path& Q, int tricks, int h1, int h2);

// the five paths Q_1, Q_2, Q_0, Q_3, Q_4 after the trick at h with the middle contact al[t]
static void fivePaths(const Path& Q, const Path& al, int t, int h, std::vector<Path>& R) {
    int p = al[t], first = al[0], last = al.back();
    R.clear();
    R.push_back(Path(Q.begin(), Q.begin() + p + 1));
    R.push_back(Path(Q.begin() + p, Q.end()));
    Path a(Q.begin(), Q.begin() + first + 1);
    a.push_back(h); a.insert(a.end(), Q.begin() + last, Q.end()); R.push_back(a);
    if (mistake == 3) return;
    a.assign(Q.begin(), Q.begin() + first + 1); a.push_back(h);
    for (int i = al[t + 1]; i >= p; i--) a.push_back(Q[i]);
    R.push_back(a);
    a.clear();
    for (int i = p; i >= al[t - 1]; i--) a.push_back(Q[i]);
    a.push_back(h); a.insert(a.end(), Q.begin() + last, Q.end()); R.push_back(a);
}

static bool failed(const char* text, const Position& p, const Path& Q) {
    failures++; reason = text;
    if (failures <= 2) show(p, Q, text);
    return false;
}

// Bob takes the edge from h to its contact al[t]; other = the other damaged vertex (or -1).  All answers of Alice.
static bool trick(const Position& before, const Path& Q, const Path& al, int t, int h, int other, int tricks) {
    std::vector<Path> R;
    fivePaths(Q, al, t, h, R);
    Position after = before;
    after.bob(Q[al[t]], h);
    if (tricks == 0) nFirst++; else nSecond++;
    int p = Q[al[t]];
    for (int v = -1; v < after.n; v++) {                              // v = -1: an edge far away
        Set m = v < 0 ? 1 : after.free[v];
        bool outside = v >= 0 && after.outside[v] > 0;
        while (m || outside) {
            int w;
            if (m) { w = lowest(m); m &= m - 1; if (v >= 0 && w < v) continue; }
            else { w = -1; outside = false; }
            Position y = after;
            if (v >= 0) y.alice(v, w);
            nAnswers++;
            bool hitsP = v >= 0 && (v == p || w == p), hitsOther = v >= 0 && other >= 0 && (v == other || w == other);
            bool good = false;
            for (int i = 0; i < (int)R.size(); i++) {
                if (mistake != 6) {                                   // (ii) bypass, (iii) one of the halves, (i) any of the five
                    if (hitsP) { if (i != 2) continue; }
                    else if (!hitsOther) { if (i > 1) continue; }
                }
                if (!isRoute(y, R[i])) continue;
                Set M = setOf(R[i]);
                if (v >= 0 && ((M >> v & 1) || (w >= 0 && (M >> w & 1)))) continue;    // her edge has an end on it
                bool usable = true, bad = false;
                for (int x = 0; x < y.n; x++) {
                    if (y.blue[x] || !y.red[x] || (M >> x & 1)) continue;
                    if (y.red[x] + popcount(y.free[x] & M) <= harmless()) continue;
                    if (x == other && y.red[x] == 1) bad = true;      // bad with one red edge: a second trick
                    else {
                        usable = false;
                        if (!hitsOther) return failed("a vertex that should be harmless is bad", y, R[i]);
                    }
                }
                if (!usable) continue;
                if (!bad) {
                    if (!lastRoute(y, R[i])) return failed("a last route is not safe", y, R[i]);
                } else if (!play(y, R[i], tricks + 1, other, -1)) return false;
                good = true;
            }
            if (!good) return failed("no route after an answer", y, Q);
        }
    }
    return true;
}

// Bob's turn.  h1, h2: the damaged vertices that are not treated (h2 = -1: only one is left).
// Every trick that Lemma 5 allows is tried, not only one of them.
static bool play(const Position& p, const Path& Q, int tricks, int h1, int h2) {
    Path a, b;
    int ca = contacts(p, Q, h1, a), cb = h2 >= 0 ? contacts(p, Q, h2, b) : 0;
    bool bad1 = ca + p.red[h1] > harmless(), bad2 = h2 >= 0 && cb + p.red[h2] > harmless();
    if (!bad1 && !bad2) return lastRoute(p, Q) || failed("the first route is not safe", p, Q);
    if (tricks >= 2) return failed("a third trick would be necessary", p, Q);
    auto at1 = [&](int t) { return trick(p, Q, a, t, h1, h2, tricks); };
    auto at2 = [&](int t) { return trick(p, Q, b, t, h2, h1, tricks); };
    auto all1 = [&] { for (int t = 1; t + 1 < ca; t++) if (!at1(t)) return false; return true; };
    auto all2 = [&] { for (int t = 1; t + 1 < cb; t++) if (!at2(t)) return false; return true; };
    if (!bad2) return all1();                                         // Case 1 of Lemma 5
    if (!bad1) return all2();
    int common = -1;
    for (int i : a) for (int j : b) if (i == j) common = i;
    if (common < 0 || mistake == 5) {                                 // Case 2
        bool in1 = b[0] <= a[0] && b.back() >= a.back();              // the contacts of h1 lie between those of h2
        bool in2 = a[0] <= b[0] && a.back() >= b.back();
        bool use1 = mistake == 2 ? (in1 || !in2) : (in2 || !in1);
        if (use1 && !all1()) return false;
        if (!use1 || (!in1 && !in2)) return all2();
        return true;
    }
    int ia = (int)(std::find(a.begin(), a.end(), common) - a.begin()), ib = (int)(std::find(b.begin(), b.end(), common) - b.begin());
    bool firstA = ia == 0, firstB = ib == 0, lastA = ia == ca - 1, lastB = ib == cb - 1;
    if (firstA && firstB) return a[ca - 2] > b[cb - 2] ? at1(ca - 2) : at2(cb - 2);         // Case 3a
    if (lastA && lastB) return a[1] < b[1] ? at1(1) : at2(1);
    if (firstA) return b.back() < a[ca - 2] ? at1(ca - 2) : at2(ib);                        // Case 3b
    if (firstB) return a.back() < b[cb - 2] ? at2(cb - 2) : at1(ia);
    if (lastA) return b[0] > a[1] ? at1(1) : at2(ib);
    if (lastB) return a[0] > b[1] ? at2(1) : at1(ia);
    bool swap = b[0] < a[0];                                                               // Case 3c: x has the first contact
    const Path &x = swap ? b : a, &y = swap ? a : b;
    auto atX = [&](int t) { return swap ? at2(t) : at1(t); };
    auto atY = [&](int t) { return swap ? at1(t) : at2(t); };
    int ix = swap ? ib : ia, iy = swap ? ia : ib, ny = (int)y.size();
    if (y.back() < x.back()) return atX(ix);
    if (ny - 1 - iy == 1) return atX(ix);
    if (ix == 1) return atY(iy);
    if (x[1] < y[0]) return atX(1);
    if (y[ny - 2] > x.back()) return atY(ny - 2);
    return atX(1);
}

// ------------------------------------------------------------------------------------------------- boards
static std::mt19937_64 rng;
static int rnd(int k) { return (int)(rng() % k); }
static int girth = 5;

struct Board {
    int n, last;                   // the path is 0, 1, ..., last
    Set g[MAXV], fixed[MAXV], damaged;
    int place[MAXV];               // off the path: next to which place of the path (edges only join neighboring places)
    int h1, h2, u;
    int degree(int v) const { return popcount(g[v]); }
};
static bool canAdd(const Board& B, int x, int y) {
    if (x == y || (B.g[x] >> y & 1) || (B.g[x] & B.g[y])) return false;
    if (girth >= 5) for (Set m = B.g[x]; m; m &= m - 1) if (B.g[lowest(m)] & B.g[y]) return false;
    return true;
}
static bool makeBoard(Board& B, int kase, int m, int extra, const Path& c1, const Path& c2) {   // c1, c2: contacts of h1, h2
    memset(&B, 0, sizeof B);
    B.last = m + 1;
    for (int i = 0; i <= m + 1; i++) B.place[i] = i;
    int n = m + 2;
    B.h1 = n++; B.h2 = n++; B.damaged = (1ull << B.h1) | (1ull << B.h2); B.u = -1;
    auto add = [&](int x, int y) { if (!canAdd(B, x, y)) return false; B.g[x] |= 1ull << y; B.g[y] |= 1ull << x; return true; };
    if (kase == 0) {
        if (!add(0, B.last) || !add(B.h1, B.h2)) return false;
    } else {                       // 0 = y_j, last = v
        B.u = n++; B.place[B.u] = rnd(m + 2);
        if (!add(B.u, B.last) || !add(B.last, 0) || !add(B.last, B.h2) || !add(B.u, B.h1)) return false;
    }
    for (int i = 0; i <= m; i++) if (!add(i, i + 1)) return false;
    for (int i : c1) if (!add(B.h1, i)) return false;
    for (int i : c2) if (!add(B.h2, i)) return false;
    for (int i = 0; i < n; i++) B.fixed[i] = B.g[i];
    for (int k = 0; k < extra; k++) B.place[n++] = rnd(m + 3);
    B.n = n;
    return true;
}
static bool allowedPair(const Board& B, int x, int y) {
    bool px = x <= B.last, py = y <= B.last, dx = B.damaged >> x & 1, dy = B.damaged >> y & 1;
    if ((px && py) || (dx && (py || dy)) || (dy && px)) return false;
    return dx || dy || abs(B.place[x] - B.place[y]) <= 1;
}
static void fill(Board& B) {       // adds random edges as long as possible
    std::vector<std::pair<int, int>> c;
    for (int x = 0; x < B.n; x++) for (int y = x + 1; y < B.n; y++) if (allowedPair(B, x, y)) c.push_back({x, y});
    std::shuffle(c.begin(), c.end(), rng);
    for (auto& e : c) {
        int x = e.first, y = e.second;
        if (B.degree(x) < 5 && B.degree(y) < 5 && canAdd(B, x, y)) { B.g[x] |= 1ull << y; B.g[y] |= 1ull << x; }
    }
}
static void change(Board& B, int k) {
    while (k--) {
        int x = rnd(B.n);
        Set m = B.g[x] & ~B.fixed[x];
        if (!m) continue;
        for (int c = rnd(popcount(m)); c--;) m &= m - 1;
        int y = lowest(m);
        B.g[x] &= ~(1ull << y); B.g[y] &= ~(1ull << x);
    }
    if (rnd(4) == 0) {
        int x = rnd(B.n);
        if (x > B.h2 && x != B.u) {
            for (Set m = B.g[x]; m; m &= m - 1) B.g[lowest(m)] &= ~(1ull << x);
            B.g[x] = 0; B.place[x] = rnd(B.last + 2);
        }
    }
    fill(B);
}
static long long score(const Board& B, int kase) {                    // -2: not a position of this kind, -1: failure
    Position p;
    p.clear(B.n);
    for (int i = 0; i < B.n; i++) { p.free[i] = B.g[i]; p.outside[i] = (int8_t)(5 - B.degree(i)); }
    Path Q;
    for (int i = 0; i <= B.last; i++) Q.push_back(i);
    if (kase == 0) { p.bob(0, B.last); p.alice(B.h1, B.h2); }
    else { p.bob(B.u, B.last); p.alice(B.u, B.h1); p.bob(B.last, 0); p.alice(B.last, B.h2); }
    if (!isRoute(p, Q)) return -2;
    smallestSurplus = 99;
    if (!play(p, Q, 0, B.h1, B.h2)) return -1;
    int outside = 0;
    for (int i = 0; i < B.n; i++) outside += p.outside[i];
    return smallestSurplus * 1000 + outside;                          // small = dense and close to unsafe
}

int main(int argc, char** argv) {
    if (argc < 5) { printf("usage: joining_tests CASE SECONDS SEED EXTRA [MISTAKE] [BOARDS]\n"); return 2; }
    int kase = atoi(argv[1]), extra = atoi(argv[4]);
    double seconds = atof(argv[2]);
    rng.seed(atoi(argv[3]) * 7919 + 13);
    mistake = argc > 5 ? atoi(argv[5]) : 0;
    long long maxBoards = argc > 6 ? atoll(argv[6]) : 0;
    if (mistake == 4) girth = 4;
    auto t0 = std::chrono::steady_clock::now();
    long long boards = 0;
    auto go = [&] {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds && failures < 3 &&
               (!maxBoards || boards < maxBoards);
    };
    while (go()) {
        int m = 3 + rnd(kase ? 16 : 17);
        if (kase == 1) m = 2 + rnd(17);
        auto pick = [&](int k) {                                      // k places on the path, pairwise far enough apart
            Path c;
            for (int tries = 0; tries < 200 && (int)c.size() < k; tries++) {
                int i = rnd(m + 2);
                bool ok = true;
                for (int j : c) if (abs(i - j) < (girth >= 5 ? 3 : 2)) ok = false;
                if (ok) c.push_back(i);
            }
            std::sort(c.begin(), c.end());
            return c;
        };
        int k1 = rnd(8) ? 3 + rnd(2) : rnd(3), k2 = rnd(5) ? 3 + rnd(2) : rnd(3);
        Path c1 = pick(k1), c2 = pick(k2);
        if (kase == 1 && rnd(3) == 0 && c1.size() && c2.size()) {     // a common contact
            int i = c1[rnd((int)c1.size())];
            Path d;
            for (int j : c2) if (abs(j - i) >= 3) d.push_back(j);
            d.push_back(i);
            std::sort(d.begin(), d.end());
            if (d.size() <= 4) c2 = d;
        }
        Board B;
        if (!makeBoard(B, kase, m, rnd(extra + 1), c1, c2)) continue;
        if (B.n > 50) continue;
        fill(B);
        long long s = score(B, kase);
        if (s == -2) continue;
        boards++;
        if (s == -1) { printf("FAILURE: %s\n", reason); continue; }
        double T = 300;
        for (int it = 0; it < 40 && go(); it++) {
            Board C = B;
            change(C, 1 + rnd(4));
            long long q = score(C, kase);
            if (q == -2) continue;
            boards++;
            if (q == -1) { printf("FAILURE: %s\n", reason); break; }
            if (q <= s || rng() % 1000 < (uint64_t)(1000 * std::exp(-(double)(q - s) / T))) { B = C; s = q; }
            T *= 0.95;
        }
    }
    printf("case %d, mistake %d: %lld boards, %llu first tricks, %llu second tricks, %llu answers, %llu last routes checked, %d failures\n",
           kase, mistake, boards, (unsigned long long)nFirst, (unsigned long long)nSecond, (unsigned long long)nAnswers,
           (unsigned long long)nChecks, failures);
    printf("free edges left over at the damaged vertices (0, 1, ..., 7 or more):");
    for (int i = 0; i < 8; i++) printf(" %lld", surplusCount[i]);
    printf("\n");
    return failures ? 1 : 0;
}
