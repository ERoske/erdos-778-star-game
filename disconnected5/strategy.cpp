// Test of the note "Bob wins the star game on every disconnected 5-regular graph".
//
// The program plays Bob's strategy of Sections 7 to 9 of the note against EVERY answer of Alice, until Bob has a safe route
// (Lemma 4) or a threat that Alice has not answered (Lemma 3). There it checks the condition of the lemma exactly, for all sets X
// of vertices without a blue edge. The proof does not use this program; it only looks for mistakes.
//
//   g++ -O2 -std=c++17 strategy.cpp -o strategy
//   ./strategy file LIST PART PARTS OPEN SEED      the graphs of a list, one graph per line (0-1 0-2 ...)
//   ./strategy rand N SEED SECONDS OPEN            random connected graphs with N vertices, made from complete graphs K6 and other dense pieces
//   ./strategy w K LAMBDA SIZE SEED SECONDS        Proposition 12: random states (x; D) with the numbers K and LAMBDA
//   ./strategy s1 SIZE SEED SECONDS                random graphs for 8.3, u and v not joined
//   ./strategy s2 SIZE SEED SECONDS                random graphs for 8.4 and 8.5
//   ./strategy e1|e2 SIZE SEED SECONDS             random graphs for 9.2 and 9.1
//
//   OPEN = number of first edges uv that are tried on each graph, 0 = all that the rules (I), (II), (III) allow.
//   Instead of (III) the program only asks for an edge uv that satisfies (27); this is what the proof uses.
//   Environment variable PLANT = 1..5: deliberate mistakes, the program should report failures:
//     1 Bob takes any exit, not the one of (16)           2 the bounds 5 and 6 of Proposition 12 are raised by 1
//     3 the weights ignore the hurt vertex                 4 Bob always takes a w in 9.1, also in the case (34)
//     5 Bob never takes the edge y y' in the proof of Proposition 12
//   Environment variable CHECK = 1: the exact test by pairings is compared with a full enumeration.
//
// Words: anchor, fresh, hurt, warm, half, hot as in the note; "head" = the vertex x of a state (x; D).
// Exit code: 0 no failure, 1 failure.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <chrono>
#include <random>
#include <vector>
#include <string>
#include <algorithm>
#include <map>
typedef uint64_t U;
typedef std::vector<int> Path;
#ifdef _MSC_VER
#include <intrin.h>
static inline int pc(U x) { return (int)__popcnt64(x); }
static inline int lo(U x) {
  unsigned long i;
  _BitScanForward64(&i, x);
  return (int)i;
}
#else
static inline int pc(U x) { return __builtin_popcountll(x); }
static inline int lo(U x) { return __builtin_ctzll(x); }
#endif
#define FOR(v, M) for (U m_##v = (M), v = 0; m_##v && ((v = (U)lo(m_##v)), true); m_##v &= m_##v - 1)
struct Pos {
  int n;
  U a[64];
  int8_t b[64], r[64];
  void kill(int x, int y) {
    a[x] &= ~(1ull << y);
    a[y] &= ~(1ull << x);
  }
  void blue(int x, int y) {
    if (!((a[x] >> y) & 1)) {
      printf("BUG blue %d %d\n", x, y);
      exit(1);
    }
    kill(x, y);
    b[x]++;
    b[y]++;
  }
  void red(int x, int y) {
    if (!((a[x] >> y) & 1)) {
      printf("BUG red %d %d\n", x, y);
      exit(1);
    }
    kill(x, y);
    r[x]++;
    r[y]++;
  }
  bool ad(int x, int y) const { return (a[x] >> y) & 1; }
};
static std::mt19937_64 rng(1);
static std::map<std::string, long long> cnt;
static long long leaves = 0, answers = 0;
static bool hot(const Pos& p, int v) { return p.b[v] == 1 && p.r[v] == 0; }
static bool anchor(const Pos& p, int v) { return hot(p, v) || (p.b[v] == 2 && p.r[v] == 1); }
static bool fresh(const Pos& p, int v) { return p.b[v] == 0 && p.r[v] == 0; }
static bool warm(const Pos& p, int v) { return p.b[v] == 1 && p.r[v] == 1; }
static bool passable(const Pos& p, int v) { return fresh(p, v) || warm(p, v); }
static U bare(const Pos& p) {
  U m = 0;
  for (int v = 0; v < p.n; v++)
    if (!p.b[v]) m |= 1ull << v;
  return m;
}
static U freshSet(const Pos& p) {
  U m = 0;
  for (int v = 0; v < p.n; v++)
    if (fresh(p, v)) m |= 1ull << v;
  return m;
}
static U comp(const Pos& p, U S, int v) {
  U c = 1ull << v, f = c;
  while (f) {
    U nx = 0;
    FOR (q, f)
      nx |= p.a[q];
    f = nx & S & ~c;
    c |= f;
  }
  return c;
}
static std::vector<U> comps(const Pos& p, U S) {
  std::vector<U> r;
  while (S) {
    U c = comp(p, S, lo(S));
    r.push_back(c);
    S &= ~c;
  }
  return r;
}
static bool route(const Pos& p, const Path& Q) {
  int m = (int)Q.size();
  if (m < 2) return false;
  if (!anchor(p, Q[0]) || !anchor(p, Q[m - 1])) return false;
  for (int i = 1; i + 1 < m; i++)
    if (!passable(p, Q[i])) return false;
  for (int i = 0; i < m; i++)
    for (int j = i + 1; j < m; j++)
      if (p.ad(Q[i], Q[j]) != (j == i + 1)) return false;
  return true;
}
static std::vector<int8_t> Lv(1 << 22);
static std::vector<U> Sv(1 << 22);
// Full enumeration, only used to check the pairing test below (environment variable CHECK):
// minimum of s(X) - J(X) over all nonempty sets X of vertices without a blue edge, off the route Q and off ex.
static int marginEnum(const Pos& p, const Path& Q, U ex) {
  leaves++;
  U q = 0;
  for (int v : Q) q |= 1ull << v;
  int best = 99;
  for (U K : comps(p, bare(p) & ~q & ~ex)) {
    int id[32], m = 0;
    FOR (v, K)
      id[m++] = v;
    if (m > 21) {
      printf("component too big\n");
      exit(1);
    }
    Lv[0] = 0;
    Sv[0] = 0;
    for (U M = 1; M < (1ull << m); M++) {
      int i = lo(M);
      U R = M & (M - 1);
      int v = id[i];
      U s = Sv[R];
      Lv[M] = (int8_t)(Lv[R] + pc(p.a[v] & ~s));
      Sv[M] = s | (1ull << v);
      U c = 0;
      FOR (z, q)
        if (p.a[z] & Sv[M]) c++;
      int f = Lv[M] - 2 * pc(M) - (int)c;
      if (f < best) best = f;
    }
  }
  return best;
}

// The exact test. By Hall's theorem s(X) >= J(X) holds for all sets X if and only if for EVERY choice of one lost edge at each
// vertex of the route every vertex without a blue edge can still get two private free edges. The program goes through the choices.
struct Flow {
  int nl, le[192][2];
  int8_t own[192];
  bool lost[192];
  int vis[192], stamp;
  int8_t qe[192];
  std::vector<int> inc[64], atq[64];
  U D;
  void build(const Pos& p, U D_, U q, U avoid = 0) {
    D = D_;
    nl = 0;
    stamp = 1;
    for (int v = 0; v < p.n; v++) {
      inc[v].clear();
      atq[v].clear();
    }
    for (int pass = 0; pass < 2; pass++)
      for (int v = 0; v < p.n; v++) FOR (k, p.a[v])
          if ((int)k > v && (((D >> v) | (D >> k)) & 1) && !(((avoid >> v) | (avoid >> k)) & 1)) {
            int e = (q >> v) & 1 ? v : (q >> k) & 1 ? (int)k : -1;
            if ((e >= 0) != (pass == 1)) continue;
            le[nl][0] = v;
            le[nl][1] = (int)k;
            own[nl] = -1;
            lost[nl] = false;
            vis[nl] = 0;
            qe[nl] = (int8_t)e;
            if ((D >> v) & 1) inc[v].push_back(nl);
            if ((D >> k) & 1) inc[k].push_back(nl);
            if (e >= 0) atq[e].push_back(nl);
            nl++;
          }
  }
  bool aug(int x) {
    for (int l : inc[x])
      if (!lost[l] && own[l] < 0) {
        own[l] = (int8_t)x;
        return true;
      }
    for (int l : inc[x]) {
      if (lost[l] || vis[l] == stamp || own[l] == x) continue;
      vis[l] = stamp;
      int y = own[l];
      if (aug(y)) {
        own[l] = (int8_t)x;
        return true;
      }
    }
    return false;
  }
  bool give(int x) {
    stamp++;
    return aug(x);
  }
  bool base() {
    FOR (x, D)
      for (int i = 0; i < 2; i++)
        if (!give(x)) return false;
    return true;
  }
  bool rec(U todo) {
    int q = -1;
    FOR (z, todo) {
      for (int l : atq[z])
        if (own[l] >= 0) {
          q = (int)z;
          break;
        }
      if (q >= 0) break;
    }
    if (q < 0) return true;
    int8_t sv[192];
    memcpy(sv, own, nl);
    for (int l : atq[q]) {
      lost[l] = true;
      int z = own[l];
      own[l] = -1;
      bool ok = z < 0 || give(z);
      ok = ok && rec(todo & ~(1ull << q));
      lost[l] = false;
      memcpy(own, sv, nl);
      if (!ok) return false;
    }
    return true;
  }
};
static Flow fl;
static bool CHECK = false;
// Is s(X) - J(X) >= need for all X? (need > 0 only with an empty route, and then only for the sets that meet "only")
static bool atLeast(const Pos& p, const Path& Q, U ex, int need, U only = ~0ull) {
  leaves++;
  U q = 0;
  for (int v : Q) q |= 1ull << v;
  fl.build(p, bare(p) & ~q & ~ex, q);
  bool ok = fl.base();
  if (ok && q) ok = fl.rec(q);
  if (ok && need > 0) {
    int8_t sv[192];
    memcpy(sv, fl.own, fl.nl);
    FOR (x, fl.D & only) {
      for (int i = 0; i < need && ok; i++) ok = fl.give(x);
      memcpy(fl.own, sv, fl.nl);
      if (!ok) break;
    }
  }
  if (CHECK && only == ~0ull) {
    bool e = marginEnum(p, Q, ex) >= need;
    if (e != ok) {
      printf("BUG: pairing test %d, enumeration %d\n", (int)ok, (int)e);
      exit(1);
    }
  }
  return ok;
}
// UNP = the vertices that are not parked. All other vertices without a blue edge have pairs that avoid the edges at UNP and at the
// head x (Lemma 2; parkOK checks that such pairs exist).
static int PLANT = 0;  // deliberate mistakes, see the top of the file
static U UNP = ~0ull;
struct Ctx {
  U save;
  Ctx(U u) {
    save = UNP;
    UNP = u;
  }
  ~Ctx() { UNP = save; }
};
static bool parkOK(const Pos& p, U in, int x) {
  U Z = bare(p) & ~in & ~(1ull << x);
  if (!Z) return true;
  fl.build(p, Z, 0, in | (1ull << x));
  return fl.base();
}
static bool relevant(int v, int k, U extra) {
  U m = UNP | extra;
  return ((m >> v) | (m >> k)) & 1;
}  // the other edges start an exchange or change nothing
static U setOf(const Path& Q) {
  U q = 0;
  for (int v : Q) q |= 1ull << v;
  return q;
}
static bool safe2(const Pos& p, const Path& Q) {
  if (!route(p, Q)) return false;
  if (atLeast(p, Q, ~UNP, 0)) return true;
  U on = 0;
  for (int v : Q) on |= 1ull << v;
  FOR (z, bare(p) & ~on & UNP) {
    bool two = false;
    for (size_t i = 0; i + 1 < Q.size(); i++)
      if (p.ad(z, Q[i]) && p.ad(z, Q[i + 1])) two = true;
    if (two && atLeast(p, Q, ~UNP | (1ull << z), 0)) {
      cnt["last line"]++;
      return true;
    }
  }
  return false;
}
// Lemma 3: Bob has just taken an edge at x, and Alice has to answer there. Bare vertices outside unp are parked.
static bool threat(const Pos& p, int x, U unp = ~0ull) {
  int need = p.b[x] == 2 && p.r[x] == 0 ? 2 : p.b[x] == 3 && p.r[x] <= 1 ? 1 : 99;
  if (need > 9) return false;
  U B = bare(p), Z = B & ~unp;
  if (Z) {
    fl.build(p, Z, 0, (B & unp) | (1ull << x));
    if (!fl.base()) return false;
  }
  leaves++;
  fl.build(p, B & unp, 0);
  if (!fl.base()) return false;
  int8_t sv[192];
  memcpy(sv, fl.own, fl.nl);
  FOR (y, B & unp & p.a[x]) {
    for (int i = 0; i < need; i++)
      if (!fl.give(y)) return false;
    memcpy(fl.own, sv, fl.nl);
  }
  return true;
}
// ---------- reports
static Pos G0;
static int gu, gv, gx, gy;
static int shown = 0;
static long long fails = 0;
static std::string gname;
static void show(const char* t, const Pos& p) {
  fails++;
  cnt[std::string("FAIL ") + t]++;
  if (shown++ > 2) return;
  printf("FAIL %s  board %s  open %d-%d answer %d-%d |", t, gname.c_str(), gu, gv, gx, gy);
  for (int v = 0; v < p.n; v++) {
    printf(" %d[%d,%d]:", v, p.b[v], p.r[v]);
    FOR (k, p.a[v])
      printf("%d,", (int)k);
  }
  printf(" | board:");
  for (int v = 0; v < p.n; v++) FOR (k, G0.a[v])
      if ((int)k > v) printf(" %d-%d", v, (int)k);
  puts("");
  fflush(stdout);
}
// ---------- lightest paths
const int BIG = 64, INF = 1 << 28;
// lightest path from y to the set T through fresh and warm vertices of D, both ends counted, ties at random
static int light(const Pos& p, int y, U T, U D, U hurtNb, U hurtNb2, Path* out) {
  int d[64], pr[64];
  U done = 0;
  for (int i = 0; i < p.n; i++) d[i] = INF;
  if (PLANT == 3) hurtNb = hurtNb2 = 0;
  auto om = [&](int v) { return BIG - ((hurtNb >> v) & 1) - ((hurtNb2 >> v) & 1); };
  if (!((D >> y) & 1)) return INF;
  d[y] = om(y);
  pr[y] = -1;
  for (;;) {
    int u = -1;
    for (int i = 0; i < p.n; i++)
      if (!((done >> i) & 1) && d[i] < INF && (u < 0 || d[i] < d[u] || (d[i] == d[u] && (rng() & 1)))) u = i;
    if (u < 0) return INF;
    done |= 1ull << u;
    if (u != y && ((T >> u) & 1)) {
      if (out) {
        out->clear();
        for (int v = u; v >= 0; v = pr[v]) out->push_back(v);
        std::reverse(out->begin(), out->end());
      }
      return d[u];
    }
    FOR (v, p.a[u] & D & ~done) {
      if (!passable(p, v)) continue;
      int w = d[u] + om(v);
      if (w < d[v] || (w == d[v] && (rng() & 1))) {
        d[v] = w;
        pr[v] = u;
      }
    }
  }
}
// lightest path between two anchors x and y with inner vertices in D
static bool lightAA(const Pos& p, int x, int y, U D, U h1, U h2, Path* out) {
  if (p.ad(x, y)) {
    *out = {x, y};
    return true;
  }
  int best = INF;
  U T = p.a[y] & D;
  FOR (s, p.a[x] & D) {
    if (!passable(p, s)) continue;
    Path q;
    int w;
    if ((T >> s) & 1) {
      w = BIG - ((h1 >> s) & 1) - ((h2 >> s) & 1);
      q = {(int)s};
    } else
      w = light(p, s, T, D & ~(1ull << x) & ~(1ull << y), h1, h2, &q);
    if (w < best || (w == best && w < INF && (rng() & 1))) {
      best = w;
      *out = q;
    }
  }
  if (best >= INF) return false;
  out->insert(out->begin(), x);
  out->push_back(y);
  return true;
}
// ---------- Lemmas 6 to 9: a tight route Q and one hurt vertex h (-1: none), all answers of Alice
static bool walkOrTrick(const Pos& p, const Path& Q, int h, const char* tag) {
  if (safe2(p, Q)) {
    cnt["Lemmas 6, 8: the route is safe or has a handle"]++;
    return true;
  }
  if (h < 0) {
    show(tag, p);
    return false;
  }
  std::vector<int> C;
  for (int i = 0; i < (int)Q.size(); i++)
    if (p.ad(h, Q[i])) C.push_back(i);
  bool ok = C.size() >= 3 && p.r[h] == 1 && p.b[h] == 0;
  for (size_t i = 0; i + 1 < C.size(); i++)
    if (C[i + 1] == C[i] + 1) ok = false;
  if (!ok) {
    show(tag, p);
    return false;
  }
  cnt["Lemma 8: Bob takes w p_t"]++;
  int t = C[1];
  Pos p1 = p;
  p1.blue(h, Q[t]);
  Path H1(Q.begin(), Q.begin() + t + 1), H2(Q.begin() + t, Q.end());
  Path B(Q.begin(), Q.begin() + C[0] + 1);
  B.push_back(h);
  B.insert(B.end(), Q.begin() + C.back(), Q.end());
  if (!safe2(p1, H1) && !safe2(p1, H2)) {
    show("Lemma 7: edge elsewhere", p1);
    return false;
  }
  for (int v = 0; v < p.n; v++) FOR (k, p1.a[v])
      if ((int)k > v && relevant(v, k, setOf(Q) | (1ull << h))) {
        Pos g = p1;
        g.red(v, k);
        answers++;
        int pt = Q[t];
        if (v == pt || (int)k == pt) {
          int e = v == pt ? (int)k : v;
          bool on = std::find(Q.begin(), Q.end(), e) != Q.end();
          if (!on) {
            if (safe2(g, Q)) continue;
            show("Lemma 7 (iv)", g);
            return false;
          }
          if (safe2(g, B)) {
            cnt["Lemma 8: bypass"]++;
            continue;
          }
          show("Lemma 8: bypass", g);
          return false;
        }
        if (safe2(g, H1) || safe2(g, H2)) continue;
        show("Lemma 7: halves", g);
        return false;
      }
  return true;
}
// ---------- [TF, Proposition 6]: two hurt vertices, for graphs without triangles
static bool twoHurt(const Pos& p, const Path& Q, int depth) {
  if (safe2(p, Q)) return true;
  if (!route(p, Q) || depth == 0) return false;
  U on = 0;
  for (int v : Q) on |= 1ull << v;
  int m = (int)Q.size();
  FOR (h, bare(p) & ~on) {
    if (p.r[h] == 0) continue;
    std::vector<int> C;
    for (int i = 0; i < m; i++)
      if (p.ad(h, Q[i])) C.push_back(i);
    if (C.size() < 3) continue;
    for (size_t t = 1; t + 1 < C.size(); t++) {
      if (!fresh(p, Q[C[t]])) continue;
      Pos q = p;
      q.blue(h, Q[C[t]]);
      std::vector<Path> L;
      Path H1(Q.begin(), Q.begin() + C[t] + 1), H2(Q.begin() + C[t], Q.end());
      L.push_back(H1);
      L.push_back(H2);
      Path B(Q.begin(), Q.begin() + C[0] + 1);
      B.push_back(h);
      B.insert(B.end(), Q.begin() + C.back(), Q.end());
      L.push_back(B);
      Path l1;
      for (int i = C[t]; i >= C[t - 1]; i--) l1.push_back(Q[i]);
      l1.push_back(h);
      l1.insert(l1.end(), Q.begin() + C.back(), Q.end());
      L.push_back(l1);
      Path l2;
      for (int i = C[t]; i <= C[t + 1]; i++) l2.push_back(Q[i]);
      l2.push_back(h);
      for (int i = C[0]; i >= 0; i--) l2.push_back(Q[i]);
      L.push_back(l2);
      bool all = true;
      for (int v = 0; v < p.n && all; v++) FOR (k, q.a[v])
          if ((int)k > v && all) {
            Pos g = q;
            g.red(v, k);
            answers++;
            bool ok = false;
            for (auto& z : L)
              if (twoHurt(g, z, depth - 1)) {
                ok = true;
                break;
              }
            if (!ok) all = false;
          }
      if (all) {
        cnt["8.3: trick of [TF, Proposition 6]"]++;
        return true;
      }
    }
  }
  return false;
}
// ---------- Lemmas 10 and 11: hot vertex x with at least three exits into D, w = the exceptional vertex (-1: none)
static bool tryJ(const Pos& p, int x, U D, int w, U EX, int j, bool quiet) {
  U hw = w >= 0 ? p.a[w] : 0;
  Pos q = p;
  q.blue(x, j);
  if (!threat(q, x, D | (w >= 0 ? 1ull << w : 0ull))) {
    if (!quiet) show("Lemma 10: threat", q);
    return false;
  }
  FOR (k, q.a[x]) {
    Pos g = q;
    g.red(x, k);
    answers++;
    U T = EX & ~(1ull << j) & ~(1ull << k), off = ((EX >> k) & 1) ? 1ull << k : 0ull;
    if ((int)k == w) {
      bool ok = false;
      FOR (l, T) {
        Path Q;
        if (light(g, j, 1ull << l, D & ~(T & ~(1ull << l)), hw, 0, &Q) >= INF) continue;
        Q.push_back(x);
        if (safe2(g, Q)) {
          ok = true;
          break;
        }
      }
      if (!ok) {
        if (!quiet) show("Lemma 11: answer x w", g);
        return false;
      }
      continue;
    }
    Path P;
    if (light(g, j, T, D & ~off, hw, 0, &P) >= INF) {
      if (!quiet) show("Lemma 10: no path", g);
      return false;
    }
    P.push_back(x);
    if (quiet && !safe2(g, P) && w < 0) return false;
    if (!walkOrTrick(g, P, w, "Lemma 10: route")) return false;
  }
  return true;
}
static bool pairAB(const Pos& p, U EX, U D, U hw, int& A, int& B) {
  int best = INF, n = 0;
  FOR (j, EX)
    FOR (k, EX)
      if (k > j) {
        int w = light(p, j, 1ull << k, D, hw, 0, nullptr);
        if (w < best) {
          best = w;
          n = 0;
        }
        if (w == best && w < INF && (rng() % ++n) == 0) {
          A = j;
          B = k;
        }
      }
  if (best >= INF) return false;
  int ab = light(p, A, EX & ~(1ull << A) & ~(1ull << B), D & ~(1ull << B), hw, 0, nullptr),
      ba = light(p, B, EX & ~(1ull << A) & ~(1ull << B), D & ~(1ull << A), hw, 0, nullptr);
  if (ab > ba || (ab == ba && (rng() & 1))) std::swap(A, B);
  if (PLANT == 1) {
    U t = EX;
    for (int k = (int)(rng() % pc(EX)); k > 0; k--) t &= t - 1;
    A = lo(t);
    t = EX & ~(1ull << A);
    B = lo(t);
  }
  return true;
}
static bool threeExits(const Pos& p, int x, U D, int w) {
  U in = D | (w >= 0 ? 1ull << w : 0ull);
  if (!parkOK(p, in, x)) {
    show("Lemma 10: parking", p);
    return false;
  }
  Ctx ctx(in);
  U EX = p.a[x] & D;
  cnt[w < 0        ? "Lemma 10 without an exceptional vertex"
      : p.ad(x, w) ? "Lemma 11 or Section 9: x w is free"
                   : "Lemma 10 with an exceptional vertex"]++;
  int A = -1, B = -1;
  if (!pairAB(p, EX, D, w >= 0 ? p.a[w] : 0, A, B)) {
    show("Lemma 10: no lightest pair", p);
    return false;
  }
  if (w >= 0 && p.ad(x, w)) {
    if (tryJ(p, x, D, w, EX, A, true)) return true;
    cnt["Lemma 11: Bob takes x b"]++;
    return tryJ(p, x, D, w, EX, B, false);
  }
  return tryJ(p, x, D, w, EX, A, false);
}
// ---------- Proposition 12: the state (x; D)
static int lamOf(const Pos& p, U D, int x) {
  int s = 0;
  FOR (v, D)
    s += pc(p.a[v] & ~D & ~(1ull << x));
  return s;
}
static bool good(int k, int size, int lam) {
  int q = PLANT == 2;
  return k >= 3 || (k == 2 && lam <= 5 + q) || (k == 1 && size >= 2 && lam <= 6 + q);
}
static bool closedOff(const Pos& p, int x, U D, int depth);
// y is the new head; Bob must succeed in every good part of S that is joined to y
static bool parts(const Pos& g, int y, U S, int depth, const char* tag) {
  bool any = false;
  for (U K : comps(g, S)) {
    int k = pc(g.a[y] & K);
    if (!k) continue;
    if (!good(k, pc(K), lamOf(g, K, y))) continue;
    any = true;
    if (!closedOff(g, y, K, depth + 1)) return false;
  }
  if (!any) {
    show(tag, g);
    return false;
  }
  return true;
}
static bool closedOff(const Pos& p, int x, U D, int depth) {
  if (!parkOK(p, D, x)) {
    show("Prop. 12: parking", p);
    return false;
  }
  Ctx ctx(D);
  U EX = p.a[x] & D;
  int k = pc(EX), lam = lamOf(p, D, x);
  cnt["Proposition 12, k = " + std::to_string(std::min(k, 3)) + ", depth " + std::to_string(std::min(depth, 6))]++;
  if (!anchor(p, x) || !good(k, pc(D), lam)) {
    show("Prop. 12: state is not good", p);
    return false;
  }
  if (k >= 3) return threeExits(p, x, D, -1);
  if (k == 1) {
    int y = lo(EX);
    Pos q = p;
    q.blue(x, y);
    if (!threat(q, x, D)) {
      show("Prop. 12, k = 1: threat", q);
      return false;
    }
    FOR (o, q.a[x]) {
      Pos g = q;
      g.red(x, o);
      answers++;
      if (!parts(g, y, D & ~(1ull << y), depth, "Prop. 12, k = 1: no good part")) return false;
    }
    return true;
  }
  int y[2] = {lo(EX), lo(EX & (EX - 1))};
  U R = D & ~EX;
  std::vector<U> K = comps(p, R);
  auto step = [&](int i, bool mayN2)
      -> int {  // Bob takes x y[i], Alice answers with x y[1-i]; 1 = Bob succeeds, 0 = he fails in a good part, -1 = there is no good part
    int h = y[i], o = y[1 - i];
    Pos q = p;
    q.blue(x, h);
    bool any = false;
    for (U S : K) {
      int a = pc(q.a[h] & S), bb = pc(q.a[o] & S);
      if (!a) continue;
      int lo2 = lamOf(q, S, h);
      int pairs = pc(q.a[o] & ~S & ~(1ull << h) & ~(1ull << x));
      bool parked = pairs >= 2;
      bool ok = (parked && good(a, pc(S), lo2)) || (a >= 3 && (!q.ad(h, o) || (mayN2 && bb == 2)));
      if (!ok) continue;
      any = true;
      if (!threat(q, x, D)) {
        show("Prop. 12, k = 2: threat", q);
        return 0;
      }
      FOR (z, q.a[x]) {
        Pos g = q;
        g.red(x, z);
        if ((int)z != o && g.ad(x, o)) g.red(x, o);
        answers++;
        if (parked ? !closedOff(g, h, S, depth + 1) : !threeExits(g, h, S, o)) return 0;
      }
    }
    return any ? 1 : -1;
  };
  if (!p.ad(y[0], y[1])) {
    int s0 = step(0, false), s1 = step(1, false);
    if (s0 == 0 || s1 == 0) return false;
    if (s0 < 0 && s1 < 0) {
      show("Prop. 12, k = 2, case 1: no good part", p);
      return false;
    }
    return true;
  }
  // y y' is an edge: if both vertices have a good part, Bob takes it
  bool gp[2] = {false, false};
  for (int i = 0; i < 2; i++)
    for (U S : K) {
      int a = pc(p.a[y[i]] & S);
      if (a && good(a, pc(S), lamOf(p, S, y[i]))) gp[i] = true;
    }
  if (PLANT == 5) {
    int s0 = step(0, true), s1 = s0 == 1 ? 1 : step(1, true);
    if (s0 != 1 && s1 != 1) {
      show("Prop. 12: no edge y y'", p);
      return false;
    }
    return true;
  }
  if (gp[0] && gp[1]) {
    cnt["Proposition 12: the edge y y'"]++;
    Pos q = p;
    q.blue(y[0], y[1]);
    if (!safe2(q, {x, y[0]})) {
      show("Prop. 12: edge elsewhere", q);
      return false;
    }
    for (int v = 0; v < p.n; v++) FOR (z, q.a[v])
        if ((int)z > v && relevant(v, z, 1ull << x)) {
          Pos g = q;
          g.red(v, z);
          answers++;
          bool atx = v == x || (int)z == x;
          int oth = v == x ? (int)z : v;
          if (atx && (oth == y[0] || oth == y[1])) {
            int h = oth == y[0] ? y[1] : y[0];
            if (!parts(g, h, R, depth, "Prop. 12: no good part after y y'")) return false;
            continue;
          }
          bool ok;
          if (atx) ok = safe2(g, {y[0], x, y[1]});
          else if (v == y[0] || (int)z == y[0])
            ok = safe2(g, {x, y[1]});
          else
            ok = safe2(g, {x, y[0]});
          if (!ok) {
            show("Prop. 12: double threat", g);
            return false;
          }
        }
    return true;
  }
  cnt["Proposition 12: y y' is an edge, but one vertex has no good part"]++;
  int r = gp[0] ? 0 : 1;
  if (!gp[0] && !gp[1]) {
    show("Prop. 12: no vertex has a good part", p);
    return false;
  }
  int s = step(r, true);
  if (s < 0) {
    show("Prop. 12, k = 2, case 2: no good part", p);
    return false;
  }
  return s == 1;
}
// ---------- parts beside hurt vertices: every part that the note calls good is played (8.3, 8.4, 8.5, 9.1, 9.2)
static bool sides(const Pos& p, std::vector<int> heads, U S, std::vector<int> hurt, const char* tag, bool quietFail) {
  bool any = false;
  for (int x : heads)
    for (U K : comps(p, S)) {
      int k = pc(p.a[x] & K);
      if (!k) continue;
      int lam = lamOf(p, K, x), free1 = -1, nu = 0;
      for (int h : hurt) {
        int pr = pc(p.a[h] & ~K & ~(1ull << x));
        if (pr < 2) {
          nu++;
          free1 = h;
        }
      }
      bool ok;
      if (nu == 0) ok = good(k, pc(K), lam);
      else
        ok = nu == 1 && k >= 3 && p.r[free1] == 1 && (!p.ad(x, free1) || (k == 3 && pc(p.a[free1] & K) == 2));
      if (!ok) continue;
      any = true;
      if (nu == 0 ? !closedOff(p, x, K, 0) : !threeExits(p, x, K, free1)) return false;
    }
  if (!any && !quietFail) show(tag, p);
  return any;
}
// ---------- Section 9: after v a (blue) and v w (red)
static bool case91(const Pos& h, int v, int a, int y1, int w, int u, U D) {
  Path Q;
  U pass = D & ~(1ull << y1) & ~(1ull << a);
  if (lightAA(h, a, v, pass, h.a[y1], 0, &Q)) {
    cnt["9.1: Lemma 9"]++;
    return walkOrTrick(h, Q, y1, "9.1: route");
  }
  cnt["9.1: parts"]++;
  U S = freshSet(h) & ~(1ull << y1);
  return sides(h, {a, v}, S, {y1}, "9.1: parts", true);
}
static bool lastCase(const Pos& g, int v, int a, U D, int w, int u, bool quiet) {
  U BC = g.a[v] & D;
  Path PP[2];
  int np = 0;
  FOR (l, BC) {
    Path Q;
    if (light(g, a, 1ull << l, D & ~(BC & ~(1ull << l)), g.a[w], 0, &Q) >= INF) continue;
    Q.push_back(v);
    if (safe2(g, Q)) {
      cnt["9: P_ab or P_ac is good (Lemma 6)"]++;
      return true;
    }
    PP[np++] = Q;
  }
  if (g.ad(w, a)) {
    cnt["9.1"]++;
    Pos q = g;
    q.blue(a, w);
    if (!threat(q, a)) {
      show("9.1: threat a w", q);
      return false;
    }
    int badY = -1;
    FOR (y1, q.a[a]) {
      Pos h = q;
      h.red(a, y1);
      answers++;
      long long f0 = fails;
      if (!case91(h, v, a, y1, w, u, D)) {
        if (fails > f0) return false;
        badY = y1;
        break;
      }
    }
    if (badY < 0) return true;
    cnt["9.1: case (34), Bob does not take a w"]++;
    if (PLANT == 4) {
      show("9.1: only a w", g);
      return false;
    }  // Proposition 12 with k = 3 for the vertex a
    U S = freshSet(g) & ~(1ull << badY) & ~(1ull << a);
    U Ka = 1ull << badY;
    for (U K : comps(g, S))
      if (g.a[a] & K) Ka |= K;
    if (pc(g.a[a] & Ka) != 3 || (g.a[v] & Ka) || pc(g.a[w] & ~Ka & ~(1ull << a)) < 2) {
      show("9.1: case (34)", g);
      return false;
    }
    return threeExits(g, a, Ka, -1);
  }
  if (pc(g.a[w] & BC) == 2) {
    cnt["9.2: w is joined to b and c"]++;
    if (!quiet) show("9.2: w is joined to b and c", g);
    return false;
  }
  cnt["9.2"]++;
  for (int i = 0; i < np; i++) {
    Path& P = PP[i];
    int l = (int)P.size() - 1, t = -1;
    for (int j = 0; j <= l; j++)
      if (g.ad(w, P[j])) t = j;
    if (t < 3 || t > l - 2) continue;
    int e = P[t];
    if (!fresh(g, e)) { cnt["9.2: e = u"]++; }
    Pos q = g;
    q.blue(w, e);
    Path H1(P.begin(), P.begin() + t + 1), H2(P.begin() + t, P.end());
    bool all = true;
    for (int s = 0; s < g.n && all; s++) FOR (z, q.a[s])
        if ((int)z > s && all) {
          Pos r = q;
          r.red(s, z);
          answers++;
          if (s != e && (int)z != e) {
            if (!safe2(r, H1) && !safe2(r, H2)) {
              show("9.2: halves", r);
              return false;
            }
            continue;
          }
          int o = s == e ? (int)z : s;
          bool on = std::find(P.begin(), P.end(), o) != P.end();
          if (!on) {
            if (!safe2(r, P)) {
              show("9.2: edge at e, not on P", r);
              return false;
            }
            continue;
          }
          Path Q;
          if (lightAA(r, a, v, D & ~(1ull << o) & ~(1ull << a), r.a[o], 0, &Q)) {
            cnt["9.2: Lemma 9"]++;
            if (!walkOrTrick(r, Q, o, "9.2: route")) return false;
            continue;
          }
          cnt["9.2: parts"]++;
          U S = freshSet(r) & ~(1ull << o);
          if (!sides(r, {a, v}, S, {o}, "9.2: parts", false)) return false;
        }
    if (all) return true;
  }
  if (!quiet) show("9.2: no edge w e works", g);
  return false;
}
// ---------- Section 8: the opening
static bool answerElsewhere(const Pos& p0, int u, int v, int c, int d, int tstar) {
  Pos p = p0;
  p.red(c, d);
  U Z = G0.a[u] & G0.a[v] & ~(1ull << c) & ~(1ull << d);
  if (Z) {
    cnt["8.1"]++;
    bool first = true;
    FOR (z, Z) {
      Pos q = p;
      q.blue(u, z);
      if (!threat(q, u)) {
        show("8.1: threat", q);
        return false;
      }
      FOR (k, q.a[u]) {
        Pos g = q;
        g.red(u, k);
        answers++;
        if (!safe2(g, {(int)z, v})) {
          show("8.1: route z v", g);
          return false;
        }
      }
      first = false;
    }
    return true;
  }
  U all = (1ull << p.n) - 1;
  if (tstar >= 1) {
    U T = (1ull << u) | (1ull << v) | (G0.a[u] & G0.a[v]);
    Path Q;
    if (lightAA(p, u, v, all & ~T, 0, 0, &Q)) {
      cnt["8.2, the path exists"]++;
      if (!safe2(p, Q)) {
        show("8.2: route around T", p);
        return false;
      }
      return true;
    }
    cnt["8.2, no path"]++;
    bool any = false;
    for (int x : {u, v})
      for (U K : comps(p, all & ~T))
        if (p.a[x] & K) {
          any = true;
          if (lamOf(p, K, x) != 0) {
            show("8.2: lambda > 0", p);
            return false;
          }
          if (!closedOff(p, x, K, 0)) return false;
        }
    if (!any) show("8.2: no part", p);
    return any;
  }
  U D = all & ~(1ull << c) & ~(1ull << d) & ~(1ull << u) & ~(1ull << v);
  Path Q;
  if (lightAA(p, u, v, D, p.a[c], p.a[d], &Q)) {
    cnt["8.3, joined"]++;
    if (!twoHurt(p, Q, 2)) {
      show("8.3: joined", p);
      return false;
    }
    return true;
  }
  cnt["8.3, not joined"]++;
  return sides(p, {u, v}, D, {c, d}, "8.3: parts", false);
}
static bool answerAtU(const Pos& p0, int u, int v, int w) {
  Pos p = p0;
  p.red(u, w);
  U all = (1ull << p.n) - 1, S = all & ~(1ull << u) & ~(1ull << v) & ~(1ull << w);
  if (!p.ad(v, w)) {
    cnt["8.4"]++;
    return sides(p, {v}, S, {w}, "8.4", false);
  }
  U EX = p.a[v] & ~(1ull << w);
  U K = comp(p, S, lo(EX));
  if (EX & ~K) {
    cnt["8.5, a, b, c not in one component"]++;
    return sides(p, {v}, S, {w}, "8.5: parts", false);
  }
  cnt["8.5, a, b, c in one component"]++;
  U D = K;
  if (p.a[u] & K) D |= 1ull << u;
  if (pc(p.a[w] & D) <= 1) {
    cnt["8.5, omega <= 1"]++;
    return threeExits(p, v, D, -1);
  }
  // The exit a of (16). If it did not work, the program would try others; the output line "exit number 1" shows that it always works.
  U hw = p.a[w];
  int A, B;
  if (!pairAB(p, EX, D, hw, A, B)) {
    show("8.5: no lightest pair", p);
    return false;
  }
  std::vector<int> J = {A};
  FOR (j, EX)
    if ((int)j != A) {
      bool ok = true;
      FOR (k, EX)
        if (k != j) {
          U T = EX & ~(1ull << j) & ~(1ull << k);
          if (light(p, j, T, D & ~(1ull << k), hw, 0, nullptr) > light(p, k, T, D & ~(1ull << j), hw, 0, nullptr)) ok = false;
        }
      if (ok) J.push_back(j);
    }
  for (size_t i = 0; i < J.size(); i++) {
    int a = J[i];
    bool last = i + 1 == J.size();
    Pos q = p;
    q.blue(v, a);
    if (!threat(q, v)) {
      show("8.5: threat", q);
      return false;
    }
    bool ok = true;
    FOR (k, q.a[v]) {
      Pos g = q;
      g.red(v, k);
      answers++;
      if ((int)k == w) {
        if (!lastCase(g, v, a, D, w, u, !last)) {
          ok = false;
          break;
        }
        continue;
      }
      U T = EX & ~(1ull << a) & ~(1ull << k);
      Path P;
      if (light(g, a, T, D & ~(1ull << k), hw, 0, &P) >= INF) {
        show("8.5: no path", g);
        return false;
      }
      P.push_back(v);
      if (!walkOrTrick(g, P, w, "8.5: Lemma 10, route")) return false;
    }
    if (ok) {
      cnt["8.5 and 9: exit number " + std::to_string(i + 1)]++;
      return true;
    }
  }
  cnt["8.5 and 9: no exit works"]++;
  return false;
}
static bool bridgePair(int u, int v) {  // is uv one of at most two edges that separate the graph?
  Pos p = G0;
  p.kill(u, v);
  U all = (1ull << p.n) - 1;
  if (comp(p, all, 0) != all) return true;
  for (int x = 0; x < p.n; x++) FOR (y, p.a[x])
      if ((int)y > x) {
        Pos q = p;
        q.kill(x, y);
        if (comp(q, all, 0) != all) return true;
      }
  return false;
}
static std::vector<std::pair<int, int>> openings(int& tstar) {
  std::vector<std::pair<int, int>> L;
  int n = G0.n;
  tstar = 0;
  for (int x = 0; x < n; x++) FOR (y, G0.a[x])
      tstar = std::max(tstar, pc(G0.a[x] & G0.a[y]));
  auto eachLine = [&](auto f) {
    for (int x = 0; x < n; x++) FOR (y, G0.a[x])
        if ((int)y > x) f(x, (int)y);
  };
  if (tstar >= 3) {
    eachLine([&](int x, int y) {
      if (pc(G0.a[x] & G0.a[y]) == tstar) L.push_back({x, y});
    });
    return L;
  }
  if (tstar == 2) {
    eachLine([&](int x, int y) {
      U z = G0.a[x] & G0.a[y];
      if (pc(z) == 2 && !((G0.a[lo(z)] >> lo(z & (z - 1))) & 1)) L.push_back({x, y});
    });
    if (!L.empty()) return L;
  }
  if (tstar == 0) {
    eachLine([&](int x, int y) {
      if (!bridgePair(x, y)) L.push_back({x, y});
    });
    return L;
  }
  // K4 or triangle, with the pair of sets A_x, A_y that are closest to each other
  eachLine([&](int x, int y) {
    U z = G0.a[x] & G0.a[y];
    if (pc(z) != tstar) return;
    U T = z | (1ull << x) | (1ull << y);
    auto dist = [&](int s, int t) {
      U f = G0.a[s] & ~T, c = f;
      int d = 0;
      while (f) {
        if (f & G0.a[t]) return d;
        U nx = 0;
        FOR (q, f)
          nx |= G0.a[q];
        f = nx & ~c & ~T;
        c |= f;
        d++;
      }
      return 99;
    };
    int me = dist(x, y), best = 99;
    FOR (s, T)
      FOR (t, T)
        if (t > s) best = std::min(best, dist(s, t));
    if (me == best) L.push_back({x, y});
  });
  return L;
}
static bool board(int OPEN) {
  int ts;
  auto L = openings(ts);
  cnt["boards t* = " + std::to_string(ts)]++;
  if (L.empty()) {
    printf("no opening: board %s\n", gname.c_str());
    fails++;
    return false;
  }
  std::shuffle(L.begin(), L.end(), rng);
  if (OPEN && (int)L.size() > OPEN) L.resize(OPEN);
  bool all = true;
  for (auto& e : L) {
    int u = e.first, v = e.second;
    if (rng() & 1) std::swap(u, v);
    gu = u;
    gv = v;
    Pos p = G0;
    p.blue(u, v);
    cnt["openings"]++;
    for (int x = 0; x < p.n; x++) FOR (y, p.a[x])
        if ((int)y > x) {
          gx = x;
          gy = y;
          answers++;
          bool ok;
          if (x == u || (int)y == u) ok = answerAtU(p, u, v, x == u ? (int)y : x);
          else if (x == v || (int)y == v)
            ok = answerAtU(p, v, u, x == v ? (int)y : x);
          else
            ok = answerElsewhere(p, u, v, x, y, ts);
          if (!ok) {
            all = false;
            cnt["NOT WON"]++;
          }
        }
  }
  return all;
}
// ---------- random graphs and closed-off parts with many narrow places
struct Reg {
  int n = 0;
  std::vector<std::pair<int, int>> e;
  std::vector<int> stub;
  int y0 = -1, y1 = -1;
};
static int R(int k) { return k <= 1 ? 0 : (int)(rng() % (unsigned)k); }
static bool baseBlob(int de, int B, Reg& r) {
  std::vector<int> sz;
  for (int q = 1; q <= std::min(B, 11); q++)
    if ((q - de) % 2 == 0 && de >= q * (6 - q)) sz.push_back(q);
  if (sz.empty()) return false;
  int n = sz[std::min((int)sz.size() - 1, R(3) ? R(2) : R((int)sz.size()))];
  for (int tr = 0; tr < 40; tr++) {
    std::vector<int> deg(n, 5);
    r.stub.clear();
    bool ok = true;
    for (int i = 0; i < de; i++) {
      int v = R(n), t = 0;
      while (deg[v] <= (n > 1 ? 1 : 0) && t++ < 50) v = R(n);
      if (deg[v] <= 0) {
        ok = false;
        break;
      }
      deg[v]--;
      r.stub.push_back(v);
    }
    if (!ok) continue;  // Havel-Hakimi, then random switches
    std::vector<std::vector<char>> A(n, std::vector<char>(n, 0));
    std::vector<int> d = deg;
    for (;;) {
      int v = -1;
      for (int i = 0; i < n; i++)
        if (d[i] > 0 && (v < 0 || d[i] > d[v])) v = i;
      if (v < 0) break;
      std::vector<int> o;
      for (int i = 0; i < n; i++)
        if (i != v && d[i] > 0 && !A[v][i]) o.push_back(i);
      std::shuffle(o.begin(), o.end(), rng);
      std::stable_sort(o.begin(), o.end(), [&](int a, int b) { return d[a] > d[b]; });
      if ((int)o.size() < d[v]) {
        ok = false;
        break;
      }
      int c = d[v];
      for (int i = 0; i < c; i++) {
        A[v][o[i]] = A[o[i]][v] = 1;
        d[o[i]]--;
      }
      d[v] = 0;
    }
    if (!ok) continue;
    std::vector<std::pair<int, int>> E;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        if (A[i][j]) E.push_back({i, j});
    if (E.size() > 1)
      for (int t = 0; t < 30; t++) {
        auto& a = E[R((int)E.size())];
        auto& b = E[R((int)E.size())];
        int p = a.first, q = a.second, x = b.first, y = b.second;
        if (R(2)) std::swap(x, y);
        if (p == x || p == y || q == x || q == y || A[p][x] || A[q][y]) continue;
        A[p][q] = A[q][p] = A[x][y] = A[y][x] = 0;
        A[p][x] = A[x][p] = A[q][y] = A[y][q] = 1;
        a = {std::min(p, x), std::max(p, x)};
        b = {std::min(q, y), std::max(q, y)};
      }  // connected?
    std::vector<int> st = {0};
    std::vector<char> seen(n, 0);
    seen[0] = 1;
    int c = 1;
    while (!st.empty()) {
      int v = st.back();
      st.pop_back();
      for (int i = 0; i < n; i++)
        if (A[v][i] && !seen[i]) {
          seen[i] = 1;
          c++;
          st.push_back(i);
        }
    }
    if (c != n) continue;
    r.n = n;
    r.e = E;
    return true;
  }
  return false;
}
// take k stubs on different dots of part q (ids shifted by off) and join them to y; false if impossible
static bool attach(Reg& r, std::vector<int>& st, int k, int y) {
  for (int i = 0; i < k; i++) {
    std::vector<int> c;
    for (int j = 0; j < (int)st.size(); j++) {
      bool used = false;
      for (auto& e : r.e)
        if ((e.first == st[j] && e.second == y) || (e.first == y && e.second == st[j])) used = true;
      if (!used) c.push_back(j);
    }
    if (c.empty()) return false;
    int j = c[R((int)c.size())];
    r.e.push_back({st[j], y});
    st.erase(st.begin() + j);
  }
  return true;
}
static bool gen(int de, int B, Reg& r, int force = -1) {
  if (B < 1 || de < 1) return false;
  int ty = force >= 0 ? force : B < 8 ? 0 : R(10) < 3 ? 0 : R(2) + 1;
  if (ty == 0) return baseBlob(de, B, r);
  for (int tr = 0; tr < 12; tr++) {
    r = Reg();
    int ny = ty, j[2] = {0, 0}, adj = 0, need[2] = {0, 0}, left = de;
    if (ty == 1) {
      j[0] = 1 + R(std::min(3, de));
      if (R(2)) j[0] = 1;
      left -= j[0];
      need[0] = 5 - j[0];
    } else {
      if (de < 2) {
        ty = 1;
        tr--;
        continue;
      }
      adj = R(2);
      j[0] = 1;
      j[1] = 1;
      left -= 2;
      for (int q = 0; q < 2; q++)
        if (left > 0 && R(3) == 0) {
          j[q]++;
          left--;
        }
      need[0] = 5 - j[0] - adj;
      need[1] = 5 - j[1] - adj;
      r.y0 = 0;
      r.y1 = 1;
    }
    r.n = ny;
    if (adj) r.e.push_back({0, 1});
    for (int q = 0; q < ny; q++)
      for (int i = 0; i < j[q]; i++) r.stub.push_back(q);
    int m = 1 + R(std::min(4, need[0] + need[1]));
    if (R(2)) m = std::min(m, 2);
    std::vector<int> a(m, 0), b(m, 0), o(m, 0);
    for (int i = 0; i < need[0]; i++) a[R(m)]++;
    for (int i = 0; i < need[1]; i++) b[R(m)]++;
    for (int i = 0; i < left; i++) o[R(m)]++;
    int budget = B - ny;
    bool ok = true;
    for (int i = 0; i < m && ok; i++) {
      if (a[i] + b[i] == 0) {
        if (o[i]) ok = false;
        continue;
      }
      Reg q;
      int bi = m - i == 1 ? budget : std::max(1, std::min(budget, 1 + R(budget)));
      if (!gen(a[i] + b[i] + o[i], bi, q)) {
        ok = false;
        break;
      }
      budget -= q.n;
      if (budget < 0) {
        ok = false;
        break;
      }
      int off = r.n;
      r.n += q.n;
      for (auto& e : q.e) r.e.push_back({e.first + off, e.second + off});
      std::vector<int> st;
      for (int v : q.stub) st.push_back(v + off);
      if (!attach(r, st, a[i], 0) || (ny == 2 && !attach(r, st, b[i], 1))) {
        ok = false;
        break;
      }
      for (int v : st) r.stub.push_back(v);
    }
    if (ok && (int)r.stub.size() == de) return true;
  }
  return false;
}
static void line(int x, int y) {
  G0.a[x] |= 1ull << y;
  G0.a[y] |= 1ull << x;
}
// Proposition 12: x has k edges into D, lam edges lead from D to covered vertices
static bool modeW(int k, int lam, int BUD) {
  Reg r;
  int de = k + lam;
  if (!gen(de, 2 + R(BUD - 1), r, k == 2 && R(3) ? 2 : -1)) return false;
  int n = r.n, x = n, pads = 5;
  memset(&G0, 0, sizeof G0);
  G0.n = n + 1 + pads;
  for (auto& e : r.e) {
    if (G0.ad(e.first, e.second)) return false;
    line(e.first, e.second);
  }
  std::vector<int> st = r.stub;
  auto take = [&](int dot) {
    for (size_t i = 0; i < st.size(); i++)
      if (st[i] == dot) {
        st.erase(st.begin() + i);
        return true;
      }
    return false;
  };
  U ex = 0;
  if (k == 2 && r.y0 >= 0 && R(5)) {
    take(0);
    take(1);
    ex = 3;
  } else
    for (int i = 0; i < k; i++) {
      std::vector<int> c;
      for (int v : st)
        if (!((ex >> v) & 1)) c.push_back(v);
      if (c.empty()) return false;
      int v = c[R((int)c.size())];
      take(v);
      ex |= 1ull << v;
    }
  FOR (v, ex)
    line(x, v);
  for (int v : st) {
    std::vector<int> c;
    for (int q = 0; q < pads; q++)
      if (!G0.ad(v, x + 1 + q)) c.push_back(x + 1 + q);
    if (c.empty()) return false;
    line(v, c[R((int)c.size())]);
  }
  bool half = k <= 2 && R(3) == 0;
  int more = (half ? 2 : 4) - k;
  for (int i = 0; i < more; i++) line(x, x + 1 + i);
  Pos p = G0;
  p.b[x] = half ? 2 : 1;
  p.r[x] = half ? 1 : 0;
  for (int q = 0; q < pads; q++) {
    p.b[x + 1 + q] = 1;
    p.r[x + 1 + q] = 3;
  }
  U D = (1ull << n) - 1;
  if (comp(p, D, 0) != D) return false;
  if (!good(k, n, lam)) return false;
  gu = x;
  gv = k;
  gx = lam;
  gy = n;
  cnt["regions"]++;
  cnt["region dots " + std::string(n < 10 ? " " : "") + std::to_string(n)]++;
  closedOff(p, x, D, 0);
  return true;
}
// whole boards: some dots with fixed lines (HL = list of lines between them), each of them gets need[i] lines into m parts
static bool boardFrom(int nh, const std::vector<std::pair<int, int>>& HL, std::vector<int> need, int m, int BUD,
                      std::vector<std::vector<int>>* cntPart, const std::vector<std::vector<char>>* allow) {
  memset(&G0, 0, sizeof G0);
  for (auto& e : HL) line(e.first, e.second);
  std::vector<std::vector<int>> c(nh, std::vector<int>(m, 0));
  for (int h = 0; h < nh; h++)
    for (int i = 0; i < need[h]; i++) {
      int q = R(m), t = 0;
      while (allow && !(*allow)[h][q] && t++ < 50) q = R(m);
      if (allow && !(*allow)[h][q]) return false;
      c[h][q]++;
    }
  int n = nh, budget = BUD;
  for (int q = 0; q < m; q++) {
    int de = 0;
    for (int h = 0; h < nh; h++) de += c[h][q];
    if (!de) continue;
    Reg r;
    int bi = q + 1 == m ? budget : std::max(1, std::min(budget, 3 + R(budget)));
    if (!gen(de, bi, r)) return false;
    budget -= r.n;
    if (budget < 0) return false;
    int off = n;
    n += r.n;
    if (n > 60) return false;
    Reg z;
    for (auto& e : r.e) line(e.first + off, e.second + off);
    std::vector<int> st;
    for (int v : r.stub) st.push_back(v + off);
    for (int h = 0; h < nh; h++) {
      Reg t;
      if (!attach(t, st, c[h][q], h)) return false;
      for (auto& e : t.e) {
        if (G0.ad(e.first, e.second)) return false;
        line(e.first, e.second);
      }
    }
    if (!st.empty()) return false;
  }
  G0.n = n;
  for (int v = 0; v < n; v++)
    if (pc(G0.a[v]) != 5) return false;
  U all = (1ull << n) - 1;
  if (comp(G0, all, 0) != all) return false;
  if (cntPart) *cntPart = c;
  return true;
}
static bool modeS2(int BUD) {
  int u = 0, v = 1, w = 2;
  bool dbl = R(3) > 0;
  std::vector<std::pair<int, int>> H = {{u, v}, {u, w}};
  if (dbl) H.push_back({v, w});
  if (!boardFrom(3, H, {3, dbl ? 3 : 4, dbl ? 3 : 4}, 1 + R(3), BUD, nullptr, nullptr)) return false;
  if (dbl && pc(G0.a[v] & G0.a[w]) >= 3 && pc(G0.a[u] & G0.a[v]) < pc(G0.a[v] & G0.a[w])) return false;
  Pos p = G0;
  p.blue(u, v);
  gu = u;
  gv = v;
  gx = u;
  gy = w;
  cnt["graphs for 8.4 and 8.5"]++;
  cnt["board dots " + std::to_string(G0.n)]++;
  if (!answerAtU(p, u, v, w)) cnt["NOT WON"]++;
  return true;
}
static bool modeS1(int BUD) {
  int u = 0, v = 1, c = 2, d = 3;
  std::vector<std::pair<int, int>> H = {{u, v}, {c, d}};
  std::vector<int> need = {4, 4, 4, 4};
  int a = R(5), b = R(5);
  if (a == 1) {
    H.push_back({u, c});
    need[0]--;
    need[2]--;
  }
  if (a == 2) {
    H.push_back({u, d});
    need[0]--;
    need[3]--;
  }
  if (b == 1) {
    H.push_back({v, c});
    need[1]--;
    need[2]--;
  }
  if (b == 2) {
    H.push_back({v, d});
    need[1]--;
    need[3]--;
  }
  int m1 = 1 + R(2), m2 = 1 + R(2), m3 = R(4) == 0;
  int m = m1 + m2 + m3;
  std::vector<std::vector<char>> al(4, std::vector<char>(m, 1));
  for (int q = 0; q < m; q++) {
    al[0][q] = q < m1;
    al[1][q] = q >= m1 && q < m1 + m2;
  }
  if (!boardFrom(4, H, need, m, BUD, nullptr, &al)) return false;
  if (bridgePair(u, v)) {
    cnt["uv in a 2-line cut (skipped)"]++;
    return false;
  }
  Pos p = G0;
  p.blue(u, v);
  p.red(c, d);
  U D = ((1ull << p.n) - 1) & ~15u;
  gu = u;
  gv = v;
  gx = c;
  gy = d;
  cnt["graphs for 8.3, not joined"]++;
  cnt["board dots " + std::to_string(G0.n)]++;
  if (!sides(p, {u, v}, D, {c, d}, "8.3: parts", false)) cnt["NOT WON"]++;
  return true;
}
// double hit with a long way from the exits to each other: tripod a = p_0 .. p_A = m, arms to b and c; w is joined to p_s and p_t (E2: s = 0, E1: s >= 1)
static bool modeE(int BUD, bool e2) {
  int t, s0;
  if (e2) {
    s0 = 0;
    t = 2 + R(2);
  } else {
    s0 = 1 + R(2);
    t = s0 + 2;
  }
  int A = t + (R(3) == 0), B = A + (R(3) == 0), C = B + (R(3) == 0);
  if (R(6) == 0) B = std::max(1, B - 1);
  int nh = 3;
  std::vector<int> pa;
  for (int i = 0; i <= A; i++) pa.push_back(nh++);
  std::vector<std::pair<int, int>> H = {{0, 1}, {0, 2}, {1, 2}};
  std::vector<std::vector<int>> nb(64);
  auto L = [&](int x, int y) {
    H.push_back({x, y});
    nb[x].push_back(y);
    nb[y].push_back(x);
  };
  for (int i = 0; i < A; i++) L(pa[i], pa[i + 1]);
  int last = pa[A], b, c;
  for (int i = 0; i < B; i++) {
    L(last, nh);
    last = nh++;
  }
  b = last;
  last = pa[A];
  for (int i = 0; i < C; i++) {
    L(last, nh);
    last = nh++;
  }
  c = last;
  H.push_back({1, pa[0]});
  H.push_back({1, b});
  H.push_back({1, c});
  H.push_back({2, pa[s0]});
  H.push_back({2, pa[t]});
  std::vector<int> need(nh, 5);
  for (auto& e : H) {
    need[e.first]--;
    need[e.second]--;
  }
  for (int x : need)
    if (x < 0)
      return false;  // groups of 1 to 4 dots that follow each other on the tripod get a blob of their own; some blobs reach one dot further
  std::vector<int> ord;
  {
    std::vector<int> st = {pa[0]};
    std::vector<char> seen(64, 0);
    seen[pa[0]] = 1;
    while (!st.empty()) {
      int x = st.back();
      st.pop_back();
      ord.push_back(x);
      for (int y : nb[x])
        if (!seen[y]) {
          seen[y] = 1;
          st.push_back(y);
        }
    }
  }
  std::vector<std::vector<int>> gr;
  for (size_t i = 0; i < ord.size();) {
    int k = 2 + R(3);
    if (R(6) == 0) k = 1;
    std::vector<int> g;
    for (int q = 0; q < k && i < ord.size(); q++) {
      if (q > 0) {
        bool adj = false;
        for (int y : g)
          for (int z : nb[y])
            if (z == ord[i]) adj = true;
        if (!adj) break;
      }
      g.push_back(ord[i++]);
    }
    gr.push_back(g);
  }
  int m = (int)gr.size();
  std::vector<std::vector<char>> al(nh, std::vector<char>(m, 0));
  int uq = R(4) ? R(m) : -1, wq = R(m);
  for (int q = 0; q < m; q++) {
    for (int x : gr[q]) al[x][q] = 1;
    if (R(2))
      for (int z : nb[gr[q][R((int)gr[q].size())]])
        if (R(2)) al[z][q] = 1;
    al[0][q] = uq < 0 || q == uq;
    al[2][q] = q == wq;
  }
  if (!boardFrom(nh, H, need, m, std::min(BUD, 60 - nh), nullptr, &al)) return false;
  int u = 0, v = 1, w = 2;
  if (pc(G0.a[v] & G0.a[w]) >= 3 && pc(G0.a[u] & G0.a[v]) < pc(G0.a[v] & G0.a[w])) return false;
  Pos p = G0;
  p.blue(u, v);
  gu = u;
  gv = v;
  gx = u;
  gy = w;
  cnt["graphs for Section 9"]++;
  cnt["board dots " + std::to_string(G0.n)]++;
  if (!answerAtU(p, u, v, w)) cnt["NOT WON"]++;
  return true;
}
int main(int c, char** v) {
  CHECK = getenv("CHECK") != nullptr;
  if (getenv("PLANT")) PLANT = atoi(getenv("PLANT"));
  auto t0 = std::chrono::steady_clock::now();
  long long nb = 0, bad = 0;
  std::string mode = v[1];
  if (mode == "file") {
    FILE* f = fopen(v[2], "r");
    int part = atoi(v[3]), np = atoi(v[4]), OPEN = atoi(v[5]);
    rng.seed(atoll(v[6]) * 1000 + part);
    static char line[4096];
    long long k = 0;
    while (fgets(line, sizeof line, f)) {
      long long id = k++;
      if (id % np != part) continue;
      memset(&G0, 0, sizeof G0);
      int m = 0;
      for (char* s = strtok(line, " \r\n"); s; s = strtok(nullptr, " \r\n")) {
        int x, y;
        if (sscanf(s, "%d-%d", &x, &y) != 2) continue;
        G0.a[x] |= 1ull << y;
        G0.a[y] |= 1ull << x;
        m = std::max(m, std::max(x, y));
      }
      G0.n = m + 1;
      U all = (1ull << G0.n) - 1;
      if (comp(G0, all, 0) != all) {
        cnt["not connected (skipped)"]++;
        continue;
      }
      gname = std::to_string(id);
      nb++;
      if (!board(OPEN)) bad++;
    }
  } else if (mode == "w" || mode == "s2" || mode == "s1" || mode == "e1" ||
             mode == "e2") {  // w K LAM BUD SEED SECONDS | s2 BUD SEED SECONDS | s1 BUD SEED SECONDS
    int K = 0, LM = 0, o = 2;
    if (mode == "w") {
      K = atoi(v[o++]);
      LM = atoi(v[o++]);
    }
    int BUD = atoi(v[o++]);
    rng.seed(atoll(v[o++]) * 104729 + K * 100 + LM);
    double sec = atof(v[o++]);
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < sec) {
      gname = mode + std::to_string(nb);
      if (mode == "w" ? modeW(K, LM, BUD) : mode == "s2" ? modeS2(BUD) : mode == "s1" ? modeS1(BUD) : modeE(BUD, mode == "e2"))
        nb++;
    }
  } else {
    int N = atoi(v[2]);
    rng.seed(atoll(v[3]) * 7919 + N);
    double sec = atof(v[4]);
    int OPEN = atoi(v[5]);
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() <
           sec) {  // start: cliques K6 and dense pieces, then some switches
      std::vector<std::pair<int, int>> E;
      memset(&G0, 0, sizeof G0);
      G0.n = N;
      auto add = [&](int x, int y) {
        G0.a[x] |= 1ull << y;
        G0.a[y] |= 1ull << x;
      };
      std::vector<int> sz;
      int left = N;
      while (left) {
        int s = left < 12 ? left : 6 + 2 * (int)(rng() % 2);
        if (left - s < 6 && left - s > 0) s = left;
        sz.push_back(s);
        left -= s;
      }
      int o = 0;
      for (int s : sz) {  // circulant on s dots: differences 1, 2 and s/2
        for (int i = 0; i < s; i++) {
          add(o + i, o + (i + 1) % s);
          add(o + i, o + (i + 2) % s);
          add(o + i, o + (i + s / 2) % s);
        }
        o += s;
      }
      bool okk = true;
      for (int i = 0; i < N; i++)
        if (pc(G0.a[i]) != 5) okk = false;
      if (!okk) { continue; }
      int sw = (rng() & 1) ? 1 + (int)(rng() % 8) : 1 + (int)(rng() % (3 * N));
      for (int i = 0, tr = 0; i < sw && tr < 2000; tr++) {
        int a = rng() % N, x = rng() % N;
        if (a == x) continue;
        U A = G0.a[a], X = G0.a[x];
        int b = -1, y = -1;
        {
          int k = rng() % 5;
          U t = A;
          while (k--) t &= t - 1;
          b = lo(t);
        }
        {
          int k = rng() % 5;
          U t = X;
          while (k--) t &= t - 1;
          y = lo(t);
        }
        if (b == x || y == a || b == y || ((A >> x) & 1) || ((G0.a[b] >> y) & 1)) continue;
        G0.kill(a, b);
        G0.kill(x, y);
        add(a, x);
        add(b, y);
        i++;
      }
      U all = (1ull << N) - 1;
      if (comp(G0, all, 0) != all) continue;
      gname = "r" + std::to_string(nb);
      nb++;
      if (!board(OPEN)) bad++;
    }
  }
  printf("boards %lld, boards with a failure %lld, answers %lld, leaves %lld, FAIL lines %lld, %.1f s\n", nb, bad, answers,
         leaves, fails, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
  for (auto& e : cnt) printf("  %-66s %lld\n", e.first.c_str(), e.second);
  return fails > 0 || cnt.count("NOT WON") ? 1 : 0;
}
