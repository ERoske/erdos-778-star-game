// step_tests.cpp - looks for mistakes in the proof "The star game on 5-regular graphs: Bob wins on almost all of them"
// (Star-game-5-regular-graphs.pdf). It tests the lemmas, formulas and inequalities of the note on random positions of
// random 5-regular graphs. It was written from the text of the note alone; every definition is evaluated literally.
// It proves nothing: the proof is an ordinary hand proof, and no step of it uses this program.
//
//   step_tests MODE SEED SECONDS [ERROR]
//   MODE: S  small graphs, brute force over all sets X (Lemmas 1, 2, 3, no lump after Bob's first edge)
//         L  larger graphs, with flows (Lemma 1, whole games; Sections 4 and 5: P, (1), (2), Lemmas 4 and 5, (4), Cases 1 and 2)
//         N  like L, but the play is steered so that big lumps touch x, p, c, h
//         M  like N on graphs with 14 to 28 vertices;  Q  like N on graphs of girth 5
//         O  the opening (Section 6): counts of P, planted trees, first steps of the walk (k = 1, 2)
//         K  the opening in full size: a tree of radius 9 (k = 5), about 700,000 vertices, Z declared empty
//   ERROR: 1 to 15 puts one deliberate mistake into a constant or a rule, to see that the program notices it.
//          16 uses the definition of "disturbs" from an earlier draft, in which a red edge between the lump and h counted
//          as contact. That draft was wrong at this place, and this program (among others) found it.
//   Exit code 0 if every check passed, 2 if one failed.
//   Compile:  g++ -O2 -std=c++17 -o step_tests step_tests.cpp      or      cl /O2 /EHsc /std:c++17 step_tests.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <random>
#include <map>
#include <set>
#include <unordered_set>
#include <chrono>
#include <functional>
#ifdef _MSC_VER
#include <intrin.h>
#else
static inline int __popcnt(unsigned x) { return __builtin_popcount(x); }
#endif
using namespace std;
typedef unsigned long long u64;
typedef vector<char> VC;
typedef vector<int> VI;

static mt19937_64 rng;
static inline int rnd(int k) { return (int)(rng() % (u64)k); }
static inline double rd() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }
static inline bool ch(double p) { return rd() < p; }
static int SAB = 0;
static inline int sab(int k) { return SAB == k ? 1 : 0; }
static chrono::steady_clock::time_point T0;
static double TL = 60;
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }

// ---------------------------------------------------------------- graph
struct Graph {
  int n = 0, m = 0; vector<array<int, 5>> nb, ne; VI eu, ev; int girth = 0; VI scyc;
  int oth(int e, int v) const { return eu[e] == v ? ev[e] : eu[e]; }
  bool adj(int a, int b) const { for (int k = 0; k < 5; k++) if (nb[a][k] == b) return true; return false; }
};
static bool finalizeG(Graph& G, int n, const vector<pair<int, int>>& ed) {
  G.n = n; G.m = (int)ed.size(); G.nb.assign(n, {}); G.ne.assign(n, {}); G.eu.assign(G.m, 0); G.ev.assign(G.m, 0);
  VI d(n, 0);
  for (int i = 0; i < G.m; i++) {
    int a = ed[i].first, b = ed[i].second; if (a == b || d[a] >= 5 || d[b] >= 5) return false;
    for (int k = 0; k < d[a]; k++) if (G.nb[a][k] == b) return false;
    G.eu[i] = a; G.ev[i] = b; G.nb[a][d[a]] = b; G.ne[a][d[a]++] = i; G.nb[b][d[b]] = a; G.ne[b][d[b]++] = i;
  }
  for (int v = 0; v < n; v++) if (d[v] != 5) return false;
  return true;
}
static void cycles(Graph& G) { // shortest cycle through every vertex
  int n = G.n; G.scyc.assign(n, 1 << 20); G.girth = 1 << 20; VI d(n), br(n), q;
  for (int r = 0; r < n; r++) {
    fill(d.begin(), d.end(), -1); q.clear(); d[r] = 0; br[r] = -1; q.push_back(r);
    for (size_t i = 0; i < q.size(); i++) { int u = q[i]; for (int k = 0; k < 5; k++) { int w = G.nb[u][k]; if (d[w] < 0) { d[w] = d[u] + 1; br[w] = u == r ? w : br[u]; q.push_back(w); } } }
    int best = 1 << 20;
    for (int e = 0; e < G.m; e++) { int a = G.eu[e], b = G.ev[e]; if (a == r || b == r || d[a] < 0) continue; if (br[a] != br[b]) best = min(best, d[a] + d[b] + 1); }
    G.scyc[r] = best; G.girth = min(G.girth, best);
  }
}
static bool genGraph(int n, int g, Graph& G) {
  for (int attempt = 0; attempt < 20; attempt++) {
    VI st; for (int v = 0; v < n; v++) for (int k = 0; k < 5; k++) st.push_back(v);
    shuffle(st.begin(), st.end(), rng); int m = 5 * n / 2; vector<pair<int, int>> ed(m);
    vector<unsigned char> cnt((size_t)n * n, 0);
    auto add = [&](int a, int b, int s) { cnt[(size_t)a * n + b] += s; if (a != b) cnt[(size_t)b * n + a] += s; };
    for (int i = 0; i < m; i++) { ed[i] = { st[2 * i], st[2 * i + 1] }; add(ed[i].first, ed[i].second, 1); }
    bool good = false;
    for (int it = 0; it < 3000; it++) {
      VI bad; for (int i = 0; i < m; i++) if (ed[i].first == ed[i].second || cnt[(size_t)ed[i].first * n + ed[i].second] > 1) bad.push_back(i);
      if (bad.empty()) { good = true; break; }
      int i = bad[rnd((int)bad.size())], j = rnd(m); if (i == j) continue; int a = ed[i].first, b = ed[i].second, c = ed[j].first, d = ed[j].second; if (ch(.5)) swap(c, d);
      if (a == d || c == b || cnt[(size_t)a * n + d] || cnt[(size_t)c * n + b] || (a == c && b == d) || (a == b && c == d)) continue;
      if ((a == c && d == b) || (a == b && d == c)) continue;
      add(a, b, -1); add(c, d, -1); add(a, d, 1); add(c, b, 1); ed[i] = { a, d }; ed[j] = { c, b };
    }
    if (!good) continue;
    if (g > 3) {
      vector<VI> adj(n); for (auto& e : ed) { adj[e.first].push_back(e.second); adj[e.second].push_back(e.first); }
      VI vis(n, 0), dist(n, 0), q; int stamp = 0;
      auto distLE = [&](int s, int t, int L, int fa, int fb) { // path of length <= L from s to t that does not use edge fa-fb
        stamp++; q.clear(); q.push_back(s); vis[s] = stamp; dist[s] = 0;
        for (size_t i = 0; i < q.size(); i++) { int u = q[i]; if (dist[u] >= L) break; for (int w : adj[u]) { if ((u == fa && w == fb) || (u == fb && w == fa)) continue; if (w == t) return true; if (vis[w] != stamp) { vis[w] = stamp; dist[w] = dist[u] + 1; q.push_back(w); } } }
        return s == t; };
      auto del = [&](int a, int b) { auto& A = adj[a]; A.erase(find(A.begin(), A.end(), b)); auto& B = adj[b]; B.erase(find(B.begin(), B.end(), a)); };
      auto ins = [&](int a, int b) { adj[a].push_back(b); adj[b].push_back(a); };
      VI bad; for (int i = 0; i < m; i++) if (distLE(ed[i].first, ed[i].second, g - 2, ed[i].first, ed[i].second)) bad.push_back(i);
      int lim = 400 * m;
      while (!bad.empty() && lim-- > 0) {
        int bi = rnd((int)bad.size()), i = bad[bi];
        if (!distLE(ed[i].first, ed[i].second, g - 2, ed[i].first, ed[i].second)) { bad[bi] = bad.back(); bad.pop_back(); continue; }
        int j = rnd(m); if (i == j) continue; int a = ed[i].first, b = ed[i].second, c = ed[j].first, d = ed[j].second; if (ch(.5)) swap(c, d);
        if (a == c || a == d || b == c || b == d) continue;
        del(a, b); del(c, d);
        if (!distLE(a, d, g - 2, -1, -1)) { ins(a, d); if (!distLE(c, b, g - 2, -1, -1)) { ins(c, b); ed[i] = { a, d }; ed[j] = { c, b }; continue; } del(a, d); }
        ins(a, b); ins(c, d);
      }
      if (!bad.empty()) continue;
    }
    if (!finalizeG(G, n, ed)) continue;
    cycles(G); if (G.girth < g) continue; return true;
  }
  return false;
}

// ---------------------------------------------------------------- position
struct Pos {
  const Graph* g = nullptr; vector<signed char> col, parked, nblue; VI owner; vector<array<int, 2>> pr; int nfree = 0;
  void init(const Graph& G) { g = &G; col.assign(G.m, 0); parked.assign(G.n, 0); nblue.assign(G.n, 0); owner.assign(G.m, -1); pr.assign(G.n, { { -1, -1 } }); nfree = G.m; }
  bool live(int e) const { return col[e] == 0 && !parked[g->eu[e]] && !parked[g->ev[e]]; }
  bool bare(int v) const { return !parked[v] && nblue[v] == 0; }
  int nlive(int v) const { int k = 0; for (int i = 0; i < 5; i++) k += live(g->ne[v][i]); return k; }
  int nfr(int v) const { int k = 0; for (int i = 0; i < 5; i++) k += col[g->ne[v][i]] == 0; return k; }
  bool exch(int e) const { return col[e] == 0 && owner[e] >= 0 && nblue[owner[e]] == 0; }
};

// ---------------------------------------------------------------- statistics
struct Chk { string name; u64 n = 0, fail = 0, tight = 0; long mins = 1 << 30; bool boolean = false; };
static vector<Chk> R; static map<string, int> Ri; static map<string, u64> CN;
static int reg(const string& s, bool b = false) { auto it = Ri.find(s); if (it != Ri.end()) return it->second; Chk c; c.name = s; c.boolean = b; R.push_back(c); Ri[s] = (int)R.size() - 1; return (int)R.size() - 1; }
struct Ctx { const Pos* pos = nullptr; const VC* A = nullptr; const VC* O = nullptr; string note; };
static Ctx cx; static FILE* ff = nullptr; static int ndump = 0; static string ffname;
static void dumpPos(FILE* f, const Pos& P, const VC* A, const VC* O) {
  const Graph& G = *P.g; fprintf(f, "  n=%d m=%d girth=%d\n  edges (r red, b blue, . free): ", G.n, G.m, G.girth);
  for (int e = 0; e < G.m; e++) fprintf(f, "%d-%d%c ", G.eu[e], G.ev[e], ".rb"[(int)P.col[e]]);
  fprintf(f, "\n  parked (pair): "); for (int v = 0; v < G.n; v++) if (P.parked[v]) fprintf(f, "%d(%d,%d)%s ", v, G.oth(P.pr[v][0], v), G.oth(P.pr[v][1], v), P.nblue[v] ? "covered" : "");
  if (A) { fprintf(f, "\n  A: "); for (int v = 0; v < G.n; v++) if ((*A)[v]) fprintf(f, "%d ", v); }
  if (O) { fprintf(f, "\n  O: "); for (int v = 0; v < G.n; v++) if ((*O)[v]) fprintf(f, "%d ", v); }
  fprintf(f, "\n");
}
static void failrec(int k, long s) {
  R[k].fail++;
  if (R[k].fail <= 3 && ndump < 60) { ndump++; if (!ff) ff = fopen(ffname.c_str(), "w"); if (ff) { fprintf(ff, "FAIL [%s] slack %ld  note: %s\n", R[k].name.c_str(), s, cx.note.c_str()); if (cx.pos) dumpPos(ff, *cx.pos, cx.A, cx.O); fflush(ff); } }
}
static int bestN = 1 << 30; static string bestTxt;
static string posStr(const Pos& P, const VC* A, const VC* O) {
  const Graph& G = *P.g; string t = "n=" + to_string(G.n) + " girth=" + to_string(G.girth) + "\n  edges (r red, b blue, . free): "; for (int e = 0; e < G.m; e++) t += to_string(G.eu[e]) + "-" + to_string(G.ev[e]) + string(1, ".rb"[(int)P.col[e]]) + " "; t += "\n  parked (pair): "; for (int v = 0; v < G.n; v++) if (P.parked[v]) t += to_string(v) + "(" + to_string(G.oth(P.pr[v][0], v)) + "," + to_string(G.oth(P.pr[v][1], v)) + ")" + (P.nblue[v] ? "covered " : " ");
  t += "\n  A: "; for (int v = 0; v < G.n; v++) if ((*A)[v]) t += to_string(v) + " "; t += "\n  O: "; for (int v = 0; v < G.n; v++) if ((*O)[v]) t += to_string(v) + " "; return t; }
static void ge(int k, long s) { Chk& c = R[k]; c.n++; if (s < c.mins) c.mins = s; if (s == 0) c.tight++; if (s < 0) failrec(k, s); }
#define GE(name, l, r) do { static int _k = reg(name); ge(_k, (long)(l) - (long)(r)); } while (0)
#define OKT(name, c) do { static int _k = reg(name, true); R[_k].n++; if (!(c)) failrec(_k, -1); } while (0)
#define CNT(s) do { static u64& _r = CN[s]; _r++; } while (0)
static void GEd(const string& name, long l, long r) { ge(reg(name), l - r); }

// ---------------------------------------------------------------- flow: two live edges for every bare vertex
struct Flow {
  const Pos* P = nullptr; const Graph* g = nullptr; VI asg, vs, es, via, pv, rot, q; int st = 0; VC inR; bool feasible = false;
  void prep(const Pos& p, int rem) {
    P = &p; g = p.g; int n = g->n, m = g->m; if ((int)vs.size() < n) { vs.assign(n, 0); via.assign(n, 0); rot.assign(n, 0); st = 0; fill(es.begin(), es.end(), 0); } if ((int)es.size() < m) { es.assign(m, 0); pv.assign(m, 0); }
    asg.assign(m, -2); for (int e = 0; e < m; e++) if (e != rem && p.live(e)) asg[e] = -1;
  }
  bool aug(int v) {
    st++; q.clear(); q.push_back(v); vs[v] = st;
    for (size_t i = 0; i < q.size(); i++) { int u = q[i], r = rot[u]; for (int k = 0; k < 5; k++) { int e = g->ne[u][(k + r) % 5]; if (asg[e] == -2 || asg[e] == u || es[e] == st) continue; es[e] = st; pv[e] = u;
      if (asg[e] == -1) { int ce = e; for (;;) { int w = pv[ce]; asg[ce] = w; if (w == v) break; ce = via[w]; } return true; }
      int w = asg[e]; if (vs[w] != st) { vs[w] = st; via[w] = e; q.push_back(w); } } }
    return false;
  }
  bool reach(int v) { // can v reach an unassigned live edge by an alternating path?
    st++; q.clear(); q.push_back(v); vs[v] = st;
    for (size_t i = 0; i < q.size(); i++) { int u = q[i]; for (int k = 0; k < 5; k++) { int e = g->ne[u][k]; if (asg[e] == -2 || asg[e] == u) continue; if (asg[e] == -1) return true; int w = asg[e]; if (vs[w] != st) { vs[w] = st; q.push_back(w); } } }
    return false;
  }
  bool build(const Pos& p, int rem = -1) {
    prep(p, rem); for (int v = 0; v < g->n; v++) rot[v] = rnd(5);
    for (int k = 0; k < 2; k++) for (int v = 0; v < g->n; v++) if (p.bare(v)) if (!aug(v)) { feasible = false; return false; }
    feasible = true; return true;
  }
  void computeC(VI& C) { // union of all sets with s=0: the vertices that cannot reach an unassigned edge
    int n = g->n; inR.assign(n, 0); q.clear(); for (int e = 0; e < g->m; e++) if (asg[e] == -1) for (int t = 0; t < 2; t++) { int u = t ? g->ev[e] : g->eu[e]; if (P->bare(u) && !inR[u]) { inR[u] = 1; q.push_back(u); } }
    for (size_t i = 0; i < q.size(); i++) { int v = q[i]; for (int k = 0; k < 5; k++) { int e = g->ne[v][k]; if (asg[e] == v) { int u = g->oth(e, v); if (P->bare(u) && !inR[u]) { inR[u] = 1; q.push_back(u); } } } }
    C.clear(); for (int v = 0; v < n; v++) if (P->bare(v) && !inR[v]) C.push_back(v);
  }
};
static Flow F, F2;

static bool goodFlow(const Pos& P) { VI C; if (!F2.build(P)) return false; F2.computeC(C); return C.empty(); }

// maximal lumps by flow (position just before Alice takes an edge that starts no exchange)
static bool lumpsFlow(const Pos& P, VI& id, vector<VI>& Ls) {
  int n = P.g->n; id.assign(n, -1); Ls.clear(); if (!F.build(P)) return false; VI save, C;
  for (int v = 0; v < n; v++) if (P.bare(v) && id[v] < 0) {
    save = F.asg; if (!F.aug(v)) return false; // s(X)>=1 for X containing v
    if (!F.reach(v)) { F.computeC(C); for (int u : C) id[u] = (int)Ls.size(); Ls.push_back(C); }
    F.asg = save;
  }
  return true;
}

static void bobTake(Pos& P, int f) { P.col[f] = 2; P.nfree--; P.nblue[P.g->eu[f]]++; P.nblue[P.g->ev[f]]++; }
static int aliceExch(Pos& P, int e) { int v = P.owner[e]; int f = P.pr[v][0] == e ? P.pr[v][1] : P.pr[v][0]; cx.pos = &P; OKT("1: second edge of the pair is free when the owner is not covered", P.col[f] == 0 && f != e); P.col[e] = 1; P.col[f] = 2; P.nfree -= 2; P.nblue[P.g->eu[f]]++; P.nblue[P.g->ev[f]]++; return f; }
// Alice takes an edge that does not start an exchange; the set L is parked as in Lemma 1
static bool aliceTake(Pos& P, int e, VI& L) {
  P.col[e] = 1; P.nfree--; L.clear(); cx.pos = &P;
  bool ok = F.build(P); OKT("1b: after Alice's edge s(X)>=0 (matching for all bare vertices exists)", ok); if (!ok) return false;
  F.computeC(L); if (SAB == 14) { L.clear(); return true; }
  bool pairsOk = true; vector<array<int, 2>> prs; set<int> used;
  for (int v : L) { array<int, 2> a{ { -1, -1 } }; int c = 0; for (int k = 0; k < 5; k++) { int f = P.g->ne[v][k]; if (F.asg[f] == v) { if (c < 2) a[c] = f; c++; if (!P.live(f) || P.owner[f] >= 0 || used.count(f)) pairsOk = false; used.insert(f); } } if (c != 2) pairsOk = false; prs.push_back(a); }
  OKT("1b: every vertex of L gets two live edges, all different", pairsOk); if (!pairsOk) return false;
  for (size_t i = 0; i < L.size(); i++) { int v = L[i]; P.parked[v] = 1; P.pr[v] = prs[i]; P.owner[prs[i][0]] = v; P.owner[prs[i][1]] = v; }
  return true;
}

// ---------------------------------------------------------------- brute force over all sets of bare vertices
struct Brute {
  int b = 0; VI bv, id; vector<unsigned> adj; VI nl; vector<short> s;
  void build(const Pos& P, int rem = -1) {
    const Graph& G = *P.g; bv.clear(); id.assign(G.n, -1); for (int v = 0; v < G.n; v++) if (P.bare(v)) { id[v] = (int)bv.size(); bv.push_back(v); } b = (int)bv.size(); adj.assign(b, 0); nl.assign(b, 0);
    for (int e = 0; e < G.m; e++) if (e != rem && P.live(e)) { int x = id[G.eu[e]], y = id[G.ev[e]]; if (x >= 0) nl[x]++; if (y >= 0) nl[y]++; if (x >= 0 && y >= 0) { adj[x] |= 1u << y; adj[y] |= 1u << x; } }
    s.assign((size_t)1 << b, 0); // s[X] = number of live edges meeting X, minus 2|X|
    for (unsigned M = 1; M < (1u << b); M++) { int v = 0; while (!(M >> v & 1)) v++; unsigned rest = M & (M - 1); s[M] = (short)(s[rest] + nl[v] - __popcnt(adj[v] & rest) - 2); }
  }
  int minS() const { int z = 1000; for (unsigned M = 1; M < (1u << b); M++) z = min(z, (int)s[M]); return z; }
  unsigned unionZero() const { unsigned u = 0; for (unsigned M = 1; M < (1u << b); M++) if (s[M] == 0) u |= M; return u; }
  unsigned mask(const VI& L) const { unsigned u = 0; for (int v : L) { if (id[v] < 0) return ~0u; u |= 1u << id[v]; } return u; }
};
static Brute B1, B2;

// ---------------------------------------------------------------- Bob's count
struct Cnt { VC A, O, thr; vector<signed char> hh, nbl, nlv; VC lv; }; // thr: 1 = threatens as in (i), 2 = as in (ii); hh = h(v) for bare v, else -1
static void mk(const Pos& P, const VC& A, const VC& O, const VC& thr, Cnt& c) {
  const Graph& G = *P.g; c.A = A; c.O = O; c.thr = thr; c.hh.assign(G.n, -1); c.nbl.assign(G.n, 0); c.nlv.assign(G.n, 0); c.lv.assign(G.m, 0);
  for (int e = 0; e < G.m; e++) c.lv[e] = P.live(e); for (int v = 0; v < G.n; v++) { c.nbl[v] = P.nblue[v]; c.nlv[v] = P.nlive(v); if (P.bare(v)) c.hh[v] = 5 - c.nlv[v]; }
}
static int outA(const Graph& G, const VC& A, int v) { int o = 0; for (int k = 0; k < 5; k++) o += !A[G.nb[v][k]]; return o; }
static int mOf(const Graph& G, const VC& A, int v) { return outA(G, A, v) - 1; }
static int objOf(const Graph& G, const VC& O, int v) { for (int k = 0; k < 5; k++) if (O[G.nb[v][k]]) return G.nb[v][k]; return -1; }
static int nObj(const Graph& G, const VC& O, int v) { int c = 0; for (int k = 0; k < 5; k++) c += O[G.nb[v][k]] != 0; return c; }
static bool stuckA(const Graph& G, const VC& A, int y) { for (int k = 0; k < 5; k++) { int v = G.nb[y][k]; if (A[v] && mOf(G, A, v) < 3) return false; } return true; }
static int calcP(const Graph& G, const Cnt& c, int* bound1 = nullptr) {
  int chi = 0, so = 0, ripe = 0, I = 0, b1 = 0;
  for (int v = 0; v < G.n; v++) { if (c.A[v]) { int o = outA(G, c.A, v); so += o; if (objOf(G, c.O, v) >= 0) { chi++; b1 += 3 - (o - 1); } } if (c.hh[v] == 2) ripe++; }
  for (int e = 0; e < G.m; e++) if (c.lv[e] && c.hh[G.eu[e]] >= 1 && c.hh[G.ev[e]] >= 1) I++;
  if (bound1) *bound1 = b1; return 4 * chi - so - 5 * ripe - I;
}
static bool isHot(const Pos& P, int v) { return !P.parked[v] && P.nblue[v] == 1 && P.nlive(v) == 4; }
static bool isHalf(const Pos& P, int v) { return !P.parked[v] && P.nblue[v] == 2 && P.nlive(v) == 2; }
static bool freshV(const Pos& P, int v) { return P.bare(v) && P.nlive(v) == 5; }
static bool legalSets(const Pos& P, const VC& A, const VC& O) {
  const Graph& G = *P.g; for (int v = 0; v < G.n; v++) { if (A[v]) { if (!freshV(P, v) || nObj(G, O, v) > 1) return false; } if (O[v] && !isHot(P, v) && !isHalf(P, v)) return false; } return true;
}
static int hotNotStuck(const Pos& P, const VC& A, const VC& O, int* who = nullptr) { int c = 0; for (int v = 0; v < P.g->n; v++) if (O[v] && isHot(P, v) && !stuckA(*P.g, A, v)) { c++; if (who) *who = v; } return c; }

// A live edge e = yw turns red or dead; count only at the end y. Returns the bound of the text for the drop of P.
static int loseEnd(const Graph& G, Cnt& c, int e, int y, int w, string* cat = nullptr) {
  int bound; string s;
  if (c.hh[y] >= 0) {
    if (c.A[y] && c.O[w]) { int m = mOf(G, c.A, y); bound = 7 - m - sab(2); s = "4a: child of w, m=" + to_string(m); }
    else { bound = 5 - sab(1); if (cat) s = c.hh[y] > 0 ? "4a: hurt vertex" : !c.A[y] ? "4a: fresh vertex not in A" : objOf(G, c.O, y) >= 0 ? "4a: child of another vertex than w" : "4a: vertex of A, not a child"; }
    c.hh[y]++; c.A[y] = 0;
  } else if (c.O[y]) {
    if (c.thr[y] == 1) { bound = 0; s = "(4): threatening (i), last live edge"; c.O[y] = 0; c.thr[y] = 0; }
    else if (c.thr[y] == 2) { bound = 0; s = "(4): threatening (ii), first live edge"; c.thr[y] = 0; }
    else if (c.nbl[y] == 2) { bound = 4 - sab(3); s = "4b: half"; c.O[y] = 0; }
    else if (stuckA(G, c.A, y)) { bound = 4 - 2 * sab(4); s = "4b: stuck hot object"; c.O[y] = 0; for (int k = 0; k < 5; k++) c.A[G.nb[y][k]] = 0; }
    else { bound = 12 - sab(5); s = "4c: hot object, not stuck"; c.O[y] = 0; }
  } else { bound = 0; s = "4d: covered, no object"; }
  c.lv[e] = 0; c.nlv[y]--; if (cat) *cat = s; return bound;
}

struct AtY { int y, cnt, act, txt; }; // edges of E at y: number, sum of real gains, sum of guaranteed gains
struct RR { Pos np; Cnt nc; VI L; int P0 = 0, P1 = 0, nE = 0; vector<AtY> at; int txt = 0; AtY get(int y) const { for (auto& a : at) if (a.y == y) return a; return { y, 0, 0, 0 }; } };
static VC inL;
// Alice takes the live edge e (no exchange). x = vertex at which the reply is direct (or -1). Sets A, O are changed exactly as in the text.
static bool doReply(const Pos& P, const Cnt& c0, int e, int x, RR& r) {
  const Graph& G = *P.g; r.np = P; r.nc = c0; r.at.clear(); r.txt = 0; r.nE = 0; r.P0 = calcP(G, c0); if (!aliceTake(r.np, e, r.L)) return false; Cnt& c = r.nc; cx.pos = &P; cx.A = &c0.A; cx.O = &c0.O; string cat;
  if (r.L.empty()) {
    int a = G.eu[e], b = G.ev[e]; if (c.A[a] && c.A[b]) return false; int y = a, w = b; if (c.A[b] || a == x) { y = b; w = a; }
    for (int t = 0; t < 2; t++) { int p0 = calcP(G, c); int bd = loseEnd(G, c, e, t ? w : y, t ? y : w, &cat); int p1 = calcP(G, c); GEd("L4 in a reply without lump: " + cat, p1, p0 - bd); }
  } else {
    inL.assign(G.n, 0); for (int v : r.L) inL[v] = 1; VI E; int iL = 0, cc = 0, a0 = 0, a1 = 0, a2 = 0; for (int f = 0; f < G.m; f++) if (c0.lv[f]) { int k = inL[G.eu[f]] + inL[G.ev[f]]; if (k == 1) E.push_back(f); if (k == 2) iL++; }
    for (int v : r.L) { if (c0.A[v] && objOf(G, c0.O, v) >= 0) cc++; int h = c0.hh[v]; if (h == 0) a0++; else if (h == 1) a1++; else a2++; }
    // first step: take L out of A, park it
    for (int v : r.L) { c.A[v] = 0; c.hh[v] = -1; } for (int f = 0; f < G.m; f++) if (inL[G.eu[f]] && inL[G.ev[f]]) c.lv[f] = 0;
    int p1 = calcP(G, c), sz = (int)r.L.size(), nE = (int)E.size(); r.nE = nE;
    OKT("3c in Lemma 5: |E| = a2-a0+2 and i(L) = 3a0+2a1+a2-1", nE == a2 - a0 + 2 && iL == 3 * a0 + 2 * a1 + a2 - 1);
    GE("L5, taking L out and parking it: >= i(L)-2c+5|E|-10", p1 - r.P0, iL - 2 * cc + 5 * nE - 10); GE("L5, taking L out and parking it: >= |L|-11+5|E|", p1 - r.P0, sz - 11 + sab(6) + 5 * nE);
    shuffle(E.begin(), E.end(), rng);
    for (int f : E) { int y = inL[G.eu[f]] ? G.ev[f] : G.eu[f], w = G.oth(f, y); int q0 = calcP(G, c); int bd = loseEnd(G, c, f, y, w, &cat); int q1 = calcP(G, c); GEd("L4 inside Lemma 5: " + cat, q1, q0 - bd);
      if (c.hh[y] > 2) OKT("h(y)<=2 after a lump is parked", false);
      size_t i = 0; for (; i < r.at.size(); i++) if (r.at[i].y == y) break; if (i == r.at.size()) r.at.push_back({ y, 0, 0, 0 }); r.at[i].cnt++; r.at[i].act += 5 - (q0 - q1); r.at[i].txt += 5 - bd; r.txt += 5 - bd;
      if (cat == "4b: half") CNT("lump edge of E ends at a half"); else if (cat == "4b: stuck hot object") CNT("lump edge of E ends at a stuck hot vertex"); else if (cat == "4c: hot object, not stuck") CNT("lump edge of E ends at a hot vertex that is not stuck"); else if (cat[0] == '(') CNT("lump edge of E ends at a threatening object"); }
    r.P1 = calcP(G, c); GE("L5 total: change of P >= |L|-11+sum of guaranteed gains", r.P1 - r.P0, sz - 11 + sab(6) + r.txt);
    CN[sz == 1 ? "lump parked, size 1" : sz <= 3 ? "lump parked, size 2-3" : sz <= 7 ? "lump parked, size 4-7" : "lump parked, size 8+"]++; if (a0) CNT("lump parked with a fresh vertex"); if (a1) CNT("lump parked with an h=1 vertex"); if (cc) CNT("lump parked that contains a child");
    for (auto& a : r.at) if (c0.O[a.y] && c0.thr[a.y]) { GE("(4): gains at a threatening object sum to at least 5", a.act, 5 + sab(7)); }
  }
  // the bookkeeping must agree with the real position
  Cnt d; mk(r.np, c.A, c.O, c.thr, d); r.P1 = calcP(G, c); OKT("bookkeeping agrees with the real position (h, live, P)", d.hh == c.hh && d.lv == c.lv && calcP(G, d) == r.P1);
  return true;
}

// ---------------------------------------------------------------- choice of O and A
static void baseA(const Pos& P, const VC& O, VC& A) { const Graph& G = *P.g; A.assign(G.n, 0); for (int v = 0; v < G.n; v++) if (freshV(P, v) && nObj(G, O, v) <= 1) A[v] = 1; }
static void makeStuck(const Graph& G, VC& A, const VC& O, int y, const VC* keep) {
  for (int k = 0; k < 5; k++) { int v = G.nb[y][k]; if (!A[v]) continue; bool kv = keep && (*keep)[v]; int guard = 0;
    while (A[v] && mOf(G, A, v) < 3 && guard++ < 60) { if (!kv && ch(.25)) { A[v] = 0; break; } VI c; for (int t = 0; t < 5; t++) { int u = G.nb[v][t]; if (A[u] && !(keep && (*keep)[u])) c.push_back(u); } if (c.empty()) { A[v] = 0; break; } A[c[rnd((int)c.size())]] = 0; } }
}
static void chooseSets(const Pos& P, VC& A, VC& O) {
  const Graph& G = *P.g; static const double po[5] = { .15, .4, .7, 1, 1 }, pa[6] = { 0, 0, .05, .2, .5, .8 }; double a = po[rnd(5)], b = pa[rnd(6)]; O.assign(G.n, 0);
  for (int v = 0; v < G.n; v++) if ((isHot(P, v) || isHalf(P, v)) && ch(a)) O[v] = 1;
  if (ch(.4)) for (int v = 0; v < G.n; v++) if (freshV(P, v) && nObj(G, O, v) > 1 && ch(.7)) { VI o; for (int k = 0; k < 5; k++) if (O[G.nb[v][k]]) o.push_back(G.nb[v][k]); int keep = o[rnd((int)o.size())]; for (int u : o) if (u != keep) O[u] = 0; }
  baseA(P, O, A); for (int v = 0; v < G.n; v++) if (A[v] && ch(b)) A[v] = 0;
  double ps = ch(.5) ? .7 : 0; for (int v = 0; v < G.n; v++) if (O[v] && isHot(P, v) && ch(ps)) makeStuck(G, A, O, v, nullptr);
}

// ---------------------------------------------------------------- Section 4: (1), (2), Lemma 4
static void testSec4(const Pos& P, const VC& A, const VC& O) {
  const Graph& G = *P.g; VC thr(G.n, 0); Cnt c0; mk(P, A, O, thr, c0); int b1; int p0 = calcP(G, c0, &b1); cx.pos = &P; cx.A = &A; cx.O = &O; cx.note = "Section 4";
  OKT("chosen sets are legal", legalSets(P, A, O)); GE("(1): P <= sum over children of 3-m(v)", b1, p0);
  for (int v = 0; v < G.n; v++) if (A[v]) { Cnt c = c0; bool child = objOf(G, O, v) >= 0; int o = outA(G, A, v); c.A[v] = 0; int d = calcP(G, c) - p0; if (child) { OKT("(2): taking a child out of A changes P by 2m-7", d == 2 * (o - 1) - 7); CN["(2) child with m=" + to_string(o - 1)]++; } else OKT("(2): taking a vertex that is no child out of A changes P by 2out-5", d == 2 * o - 5); }
  for (int e = 0; e < G.m; e++) if (c0.lv[e]) for (int t = 0; t < 2; t++) { int y = t ? G.ev[e] : G.eu[e], w = G.oth(e, y); if (A[w]) continue; if (c0.hh[y] >= 2) continue; Cnt c = c0; string cat; int bd = loseEnd(G, c, e, y, w, &cat); int p1 = calcP(G, c); cx.note = "Lemma 4, y=" + to_string(y) + " w=" + to_string(w) + " P before " + to_string(p0) + " after " + to_string(p1); GEd("L4 " + cat, p1, p0 - bd); }
}

// ---------------------------------------------------------------- Lemma 5 for all maximal lumps
static void testL5(const Pos& P, const VC& A, const VC& O, const VC& thr) {
  const Graph& G = *P.g; Cnt c0; mk(P, A, O, thr, c0); VI id; vector<VI> Ls; if (!lumpsFlow(P, id, Ls)) return; RR r;
  for (size_t i = 0; i < Ls.size(); i++) { VI es; for (int e = 0; e < G.m; e++) if (c0.lv[e] && (id[G.eu[e]] == (int)i || id[G.ev[e]] == (int)i)) es.push_back(e); int e = es[rnd((int)es.size())]; cx.note = "Lemma 5, Alice takes edge " + to_string(G.eu[e]) + "-" + to_string(G.ev[e]);
    if (!doReply(P, c0, e, -1, r)) continue; VI a = r.L, b = Ls[i]; sort(a.begin(), a.end()); sort(b.begin(), b.end()); OKT("3a (flow): exactly the vertices of the maximal lump are parked", a == b); OKT("sets are legal after the reply", legalSets(r.np, r.nc.A, r.nc.O)); if (ch(.05)) OKT("1b (flow): the position is good again after parking", goodFlow(r.np)); }
}

// exchanges between Bob's free move and Alice's reply. Returns false if an exchange gives an object a third or fourth blue edge (Bob wins then).
static bool someExch(Pos& P, const VC& A, const VC& O, const VC& thr, int maxk) {
  const Graph& G = *P.g;
  for (int i = 0; i < maxk; i++) { VI ex; for (int e = 0; e < G.m; e++) if (P.exch(e)) ex.push_back(e); if (ex.empty()) break; int e = ex[rnd((int)ex.size())]; if (ch(.5)) for (int t = 0; t < 8; t++) { int f = ex[rnd((int)ex.size())], v = P.owner[f], g = P.pr[v][0] == f ? P.pr[v][1] : P.pr[v][0]; if (O[G.eu[g]] || O[G.ev[g]]) { e = f; break; } }
    Cnt c; mk(P, A, O, thr, c); int p0 = calcP(G, c); int f = aliceExch(P, e); mk(P, A, O, thr, c); int p1 = calcP(G, c); cx.pos = &P; cx.A = &A; cx.O = &O; GE("exchange does not decrease P", p1, p0); CNT("exchange during a test of Section 5"); bool okA = true; for (int v = 0; v < G.n; v++) if (A[v] && !freshV(P, v)) okA = false; OKT("exchange leaves A fresh", okA);
    for (int t = 0; t < 2; t++) { int y = t ? G.ev[f] : G.eu[f]; if (O[y]) { int b = P.nblue[y], l = P.nlive(y); OKT("exchange at an object: 4 blue, or 3 blue and >=2 live", b >= 4 || (b == 3 && l >= 2)); CNT("exchange gives an object another blue edge"); return false; } } }
  return true;
}

// ---------------------------------------------------------------- Section 5
// What Bob can do at y after the reply e that parks the lump L (id lk, or -1). Lemma 2 (a) or (b).
static bool winsAt(const Pos& P, const VI& id, int lk, int e, int y) {
  const Graph& G = *P.g; int fr = 0, dead = 0; for (int k = 0; k < 5; k++) { int f = G.ne[y][k]; if (f == e || P.col[f] != 0) continue; fr++; int u = G.nb[y][k]; if (P.parked[y] || P.parked[u] || (lk >= 0 && id[u] == lk)) dead++; }
  int b = P.nblue[y]; return (b >= 3 && fr >= 1) || (b == 2 && fr == 3 && dead <= 1);
}
static bool lemma2At(const Pos& P, int y) { int b = P.nblue[y], fr = P.nfr(y), l = P.nlive(y); return (b >= 3 && fr >= 1) || (b == 2 && fr == 3 && fr - l <= 1); }
struct Rep { int e, lk; bool live, direct, indirect; int cn; };
static void classify(const Pos& P, const VI& id, int e, int y, int type, Rep& r) { // reply e to the threat of y
  const Graph& G = *P.g; r.e = e; r.live = P.live(e); int a = G.eu[e], b = G.ev[e]; r.lk = -1; if (r.live) { if (id[a] >= 0) r.lk = id[a]; else if (id[b] >= 0) r.lk = id[b]; } r.direct = r.live && (a == y || b == y); r.cn = 0; if (r.lk >= 0) for (int k = 0; k < 5; k++) if (id[G.nb[y][k]] == r.lk) r.cn++; r.indirect = type == 2 && r.live && !r.direct && r.lk >= 0 && r.cn >= 2;
}
static bool touches(const Graph& G, const VI& id, int lk, int y) { for (int k = 0; k < 5; k++) if (id[G.nb[y][k]] == lk) return true; return false; }
// inequality (3), with the shortest cycle through the path vertices instead of 23
static void check3(const Graph& G, const VI& id, const VI& L, const VI& path) {
  int lk = id[L[0]], t = (int)path.size(); VI n1, n2; for (int k = 0; k < 5; k++) { if (id[G.nb[path[0]][k]] == lk) n1.push_back(G.nb[path[0]][k]); if (id[G.nb[path[t - 1]][k]] == lk) n2.push_back(G.nb[path[t - 1]][k]); }
  if (n1.empty() || n2.empty()) return; if (t == 1 && n1.size() < 2) return; int g = 0; for (int y : path) g = max(g, G.scyc[y]); bool distinct = true; if (t == 2 && n1.size() == 1 && n2.size() == 1 && n1[0] == n2[0]) distinct = true;
  if (distinct) GEd("(3) with the real shortest cycle g instead of 23: |L| >= g-t, t=" + to_string(t), (long)L.size(), g - t);
}
static void endFine(const RR& r, int allowed, const char* where) { // the sets after the reply are legal, at most one hot object is not stuck
  int who = -1; bool l = legalSets(r.np, r.nc.A, r.nc.O); int c = hotNotStuck(r.np, r.nc.A, r.nc.O, &who); if (where[0] == '1') { OKT("Case 1 ends with legal sets", l); OKT("Case 1 ends with at most one hot object not stuck, and it is p", c == 0 || (c == 1 && who == allowed)); } else { OKT("Case 2 ends with legal sets", l); OKT("Case 2 ends with all hot objects stuck", c == 0); }
  if (ch(.02)) OKT("1b (flow): the position is good again after parking", goodFlow(r.np));
}
static string S(int v) { return to_string(v); }
static long wslack = 999; static inline void ws(long a) { if (a < wslack) wslack = a; }

static void testWalk(const Pos& P0, const VC& A0, const VC& O0, int fx, int fp) {
  const Graph& G = *P0.g; int who = -1; if (!legalSets(P0, A0, O0)) return; int hc = hotNotStuck(P0, A0, O0, &who); if (hc > 1) return; int x = -1;
  if (hc == 1) x = who; else { VI c; for (int v = 0; v < G.n; v++) if (O0[v] && isHalf(P0, v)) { bool ok = false; for (int k = 0; k < 5; k++) if (A0[G.nb[v][k]] && mOf(G, A0, G.nb[v][k]) <= 2) ok = true; if (ok) c.push_back(v); } if (c.empty()) return; x = c[rnd((int)c.size())]; if (fx >= 0 && find(c.begin(), c.end(), fx) != c.end()) x = fx; }
  bool xhot = isHot(P0, x); int m = 99; VI ps; for (int k = 0; k < 5; k++) { int v = G.nb[x][k]; if (!A0[v]) continue; int mm = mOf(G, A0, v); if (mm < m) { m = mm; ps.clear(); } if (mm == m) ps.push_back(v); }
  if (m > 2) return; int p = ps[rnd((int)ps.size())]; if (fp >= 0 && find(ps.begin(), ps.end(), fp) != ps.end()) p = fp;
  VC thr(G.n, 0); Cnt c0; mk(P0, A0, O0, thr, c0); int p0 = calcP(G, c0); CN["walk step from a " + string(xhot ? "hot x" : "half x") + ", m=" + S(m)]++;
  int xp = -1; for (int k = 0; k < 5; k++) if (G.nb[x][k] == p) xp = G.ne[x][k];
  Pos P1 = P0; bobTake(P1, xp); cx.pos = &P1; cx.A = &A0; cx.O = &O0; cx.note = "walk x=" + S(x) + " p=" + S(p); int type = xhot ? 2 : 1; OKT("x threatens after xp: (i) for a half, (ii) for a hot x", xhot ? (P1.nblue[x] == 2 && P1.nlive(x) == 3) : (P1.nblue[x] == 3 && P1.nlive(x) == 1));
  VC A1 = A0; A1[p] = 0; thr[x] = (char)type; Cnt c1; mk(P1, A1, O0, thr, c1); int p1 = calcP(G, c1); OKT("Bob's move xp changes P by 2m-7", p1 - p0 == 2 * m - 7);
  VI cs; for (int k = 0; k < 5; k++) { int c = G.nb[p][k]; if (A1[c] && objOf(G, O0, c) >= 0) cs.push_back(c); }
  VI id; vector<VI> Ls; RR r;
  if (cs.empty()) { // ---------------------------------------------------------------- Case 1
    CN["Case 1, m=" + S(m)]++; VC O1 = O0; O1[p] = 1; OKT("Case 1: p is hot after xp", isHot(P1, p)); mk(P1, A1, O1, thr, c1); p1 = calcP(G, c1); GE("Case 1: Bob's move changes P by 9-2m (>=)", p1 - p0, 9 + sab(8) - 2 * m); GE("Case 1: Bob's move changes P by 9-2m (<=)", 9 - 2 * m, p1 - p0);
    bool ii = true, st = true; for (int v = 0; v < G.n; v++) { if (A1[v] && nObj(G, O1, v) > 1) ii = false; if (O1[v] && v != p && isHot(P1, v) && !stuckA(G, A1, v)) st = false; } OKT("Case 1: condition (ii) still holds", ii); OKT("Case 1: p is the only hot object that may be not stuck", st);
    Pos Q = P1; if (ch(.4) && !someExch(Q, A1, O1, thr, 1 + rnd(3))) return; mk(Q, A1, O1, thr, c1); p1 = calcP(G, c1); { bool okl = lumpsFlow(Q, id, Ls); cx.pos = &Q; OKT("1b (flow): s(X)>=1 before Alice's edge", okl); if (!okl) return; }
    for (int e = 0; e < G.m; e++) { if (Q.col[e] || Q.exch(e)) continue; Rep q; classify(Q, id, e, x, type, q); cx.pos = &Q; cx.A = &A1; cx.O = &O1; cx.note = "Case 1 x=" + S(x) + " p=" + S(p) + " m=" + S(m) + " reply " + S(G.eu[e]) + "-" + S(G.ev[e]);
      if (!q.direct && !q.indirect) { OKT("a reply that is neither direct nor indirect: Lemma 2 applies at once", winsAt(Q, id, q.lk, e, x)); if (ch(.01)) { Pos N = Q; VI L; if (aliceTake(N, e, L)) { OKT("the same on the real position, which is good", lemma2At(N, x) && goodFlow(N)); OKT("3a (flow): parked set is the maximal lump, or empty", q.lk < 0 ? L.empty() : L.size() == Ls[q.lk].size()); } } continue; }
      string note = cx.note; if (!doReply(Q, c1, e, q.direct ? x : -1, r)) { CNT("skipped reply"); continue; } cx.note = note; int d = r.P1 - r.P0; if (r.L.empty()) { OKT("a reply that parks nothing is direct", q.direct); int w = G.oth(e, x); OKT("Case 1: q is not p", w != p); if (!xhot && Q.nblue[w]) CNT("direct reply at x in case (i) whose other end is covered (neither hurt nor parked)"); if (A1[w]) { int mq = mOf(G, A1, w); OKT("Case 1: q in A is a child of x with m(q)>=m", objOf(G, O1, w) == x && mq >= m); GE("Case 1, no lump, q in A: drop <= 7-m", d, -(7 - m) + sab(9)); GE("Case 1, no lump, q in A: total change >= 2-m", r.P1 - p0, 2 - m); CN["Case 1 reply without lump, q in A, m(q)=" + S(mq)]++; } else { GE("Case 1, no lump, q not in A: drop <= 5", d, -5); GE("Case 1, no lump, q not in A: total change >= 4-2m", r.P1 - p0, 4 - 2 * m); CNT("Case 1 reply without lump, q not in A"); if (O1[w]) CNT("Case 1 reply without lump, q is an object"); } }
      else { int sz = (int)r.L.size(); AtY ax = r.get(x), ap = r.get(p); OKT("a reply that parks a lump: some edge of E is at x", ax.cnt >= 1 && (q.direct || ax.cnt >= 2)); if (ap.cnt == 0) { GE("Case 1, lump without edge to p: change >= |L|-11+5", d, sz - 11 + 5); CNT("Case 1 reply with lump, no edge to p"); } else { GE("Case 1: gains at p sum to at least -7", ap.act, -7); GE("Case 1, lump with an edge to the walker p: change >= |L|-11+5-7", d, sz - 11 + 5 - 7); ws(d - (sz - 13)); CNT("Case 1 reply with lump that touches the walker p"); check3(G, id, r.L, { x, p }); } if (q.indirect) { CNT("indirect reply in Case 1"); check3(G, id, r.L, { x }); } }
      endFine(r, p, "1"); }
    return;
  }
  // ---------------------------------------------------------------- Case 2
  for (int c : cs) { int h = objOf(G, O0, c); if (h == x) { CNT("SKIPPED Case 2 with h=x (x on a triangle)"); continue; }
    bool hhot = isHot(P0, h); CN[string("Case 2, h ") + (hhot ? "hot" : "half") + ", x " + (xhot ? "hot" : "half")]++; CN["Case 2 in a graph of girth " + S(G.girth)]++; cx.pos = &P1; cx.A = &A1; cx.O = &O0; cx.note = "Case 2 x=" + S(x) + " p=" + S(p) + " c=" + S(c) + " h=" + S(h); string base = cx.note; int mc = mOf(G, A1, c); GE("Case 2: m(c)>=1 if h is a half, >=4 if h is hot", mc, hhot ? 4 : 1);
    bool st = true; for (int v = 0; v < G.n; v++) if (O0[v] && v != x && isHot(P1, v) && !stuckA(G, A1, v)) st = false; OKT("Case 2: all hot objects are stuck after xp", st);
    Pos Q = P1; if (ch(.3) && !someExch(Q, A1, O0, thr, 1 + rnd(3))) continue; mk(Q, A1, O0, thr, c1); { bool okl = lumpsFlow(Q, id, Ls); cx.pos = &Q; OKT("1b (flow): s(X)>=1 before Alice's edge", okl); if (!okl) continue; }
    int hx = -1, pc = -1, ch2 = -1; for (int k = 0; k < 5; k++) { if (G.nb[c][k] == p) pc = G.ne[c][k]; if (G.nb[c][k] == h) ch2 = G.ne[c][k]; } (void)hx;
    for (int e = 0; e < G.m; e++) { if (Q.col[e] || Q.exch(e)) continue; Rep q; classify(Q, id, e, x, type, q); cx.pos = &Q; cx.A = &A1; cx.O = &O0; cx.note = base + " first reply " + S(G.eu[e]) + "-" + S(G.ev[e]);
      if (!q.direct && !q.indirect) { OKT("a reply that is neither direct nor indirect: Lemma 2 applies at once", winsAt(Q, id, q.lk, e, x)); continue; }
      string n1 = cx.note; if (!doReply(Q, c1, e, q.direct ? x : -1, r)) { CNT("skipped reply"); continue; } cx.note = n1; int d = r.P1 - r.P0, sz = (int)r.L.size(); bool tp = false, tc = false, th = false; if (sz) { if (SAB == 16) { tp = touches(G, id, q.lk, p); tc = touches(G, id, q.lk, c); th = touches(G, id, q.lk, h); } else { tp = r.get(p).cnt > 0; tc = r.get(c).cnt > 0; th = r.get(h).cnt > 0; if (!tp && !tc && !th && !q.indirect && (touches(G, id, q.lk, p) || touches(G, id, q.lk, c) || touches(G, id, q.lk, h))) CNT("first reply: a lump meets h only through an edge that is not live (does not disturb)"); } }
      bool dist = q.indirect || tp || tc || th;
      if (dist) { CN[string("first reply disturbs: ") + (q.indirect ? "indirect" : "direct") + (tp ? ", touches p" : "") + (tc ? ", touches c" : "") + (th ? ", touches h" : "")]++; GE("Case 2, first reply disturbs: change >= |L|-6", d, sz - 6); ws(d - (sz - 6)); bool redOnly = !q.indirect && !r.get(p).cnt && !r.get(c).cnt && !r.get(h).cnt; if (redOnly) { CNT("first reply: lump meets the half h only through a red edge (plan continued)");  } if (q.indirect) check3(G, id, r.L, { x }); if (tp) check3(G, id, r.L, { x, p }); if (tc) check3(G, id, r.L, { x, p, c }); if (th) check3(G, id, r.L, { x, p, c, h }); endFine(r, -1, "2"); if (!redOnly) continue; }
      OKT("Case 2: a first reply that does not disturb is direct", q.direct); int w = G.oth(e, x); if (w == c) { CNT("SKIPPED first reply q=c (x on a triangle)"); continue; } if (w == h) { CNT("SKIPPED first reply q=h (x on a 4-cycle)"); continue; }
      CNT("first reply does not disturb"); if (sz) CNT("first reply does not disturb, but parks a lump"); const Pos& N = r.np; OKT("after it: p has one blue and four live edges", isHot(N, p)); OKT("after it: c is still fresh and in A", freshV(N, c) && r.nc.A[c]); OKT("after it: h is still an object of the same kind", r.nc.O[h] && (hhot ? isHot(N, h) : isHalf(N, h))); OKT("after it: pc and hc are live", N.live(pc) && N.live(ch2)); GE("Case 2, first reply does not disturb: loss <= 7", d, -7 + sab(9)); if (sz) GE("Case 2, first reply parks a lump, does not disturb: change >= |L|-11+5", d, sz - 6);
      // second move pc
      Pos P2 = N; bobTake(P2, pc); VC A2 = r.nc.A, O2 = r.nc.O, thr0(G.n, 0); int m2 = mOf(G, A2, c); A2[c] = 0; Cnt c2; mk(P2, A2, O2, thr0, c2); int p2 = calcP(G, c2); cx.pos = &P2; cx.A = &A2; cx.O = &O2; cx.note = n1 + ", Bob pc"; OKT("Bob's move pc changes P by 2m(c)-7", p2 - r.P1 == 2 * m2 - 7); GE("Bob's move pc: change >= -5 (half h) or >= 1 (hot h)", p2 - r.P1, hhot ? 1 : -5); GE("up to pc: change >= -19 (half h) or >= -13 (hot h)", p2 - p0, hhot ? -13 : -19);
      OKT("after pc: p has two blue and three live edges, c one and four", P2.nblue[p] == 2 && P2.nlive(p) == 3 && P2.nblue[c] == 1 && P2.nlive(c) == 4);
      Pos Q2 = P2; if (ch(.3) && !someExch(Q2, A2, O2, thr0, 1 + rnd(3))) continue; mk(Q2, A2, O2, thr0, c2); int p2x = calcP(G, c2); VI id2; vector<VI> L2; { bool okl = lumpsFlow(Q2, id2, L2); cx.pos = &Q2; OKT("1b (flow): s(X)>=1 before Alice's edge", okl); if (!okl) continue; } RR r2;
      for (int e2 = 0; e2 < G.m; e2++) { if (Q2.col[e2] || Q2.exch(e2)) continue; Rep q2; classify(Q2, id2, e2, p, 2, q2); cx.pos = &Q2; cx.A = &A2; cx.O = &O2; cx.note = n1 + ", Bob pc, second reply " + S(G.eu[e2]) + "-" + S(G.ev[e2]);
        if (!q2.direct && !q2.indirect) { OKT("a reply that is neither direct nor indirect: Lemma 2 applies at once", winsAt(Q2, id2, q2.lk, e2, p)); continue; }
        string n2 = cx.note; if (!doReply(Q2, c2, e2, q2.direct ? p : -1, r2)) { CNT("skipped reply"); continue; } cx.note = n2; int d2 = r2.P1 - r2.P0, s2 = (int)r2.L.size(); tc = th = false; if (s2) { if (SAB == 16) { tc = touches(G, id2, q2.lk, c); th = touches(G, id2, q2.lk, h); } else { tc = r2.get(c).cnt > 0; th = r2.get(h).cnt > 0; if (!tc && !th && !q2.indirect && (touches(G, id2, q2.lk, c) || touches(G, id2, q2.lk, h))) CNT("second reply: a lump meets h only through an edge that is not live (does not disturb)"); } }
        bool redOnly2 = !q2.indirect && (tc || th) && !r2.get(c).cnt && !r2.get(h).cnt;
        if (redOnly2) { // only with ERROR 16: the earlier draft called this reply disturbing, but no edge of E leads to c or h
          CNT("second reply: lump meets the half h only through a red edge (plan continued)"); 
          OKT("EARLIER DRAFT, second reply direct and disturbs: another edge of E leads to c or h", false); GE("EARLIER DRAFT, second reply direct and disturbs, h half: change >= |L|-11+10", d2, s2 - 11 + 10); GE("EARLIER DRAFT, second reply direct and disturbs, h half: change >= |L|-11+5", d2, s2 - 11 + 5); check3(G, id2, r2.L, { p, c, h });
          ws(d2 - (s2 - 1)); { long t = r2.P1 - p0 - s2; CN["gap: total change of P since before xp, minus |L|, is " + string(t <= -25 ? "-25 or less" : t <= -23 ? "-23 or -24" : t <= -21 ? "-21 or -22" : t <= -19 ? "-19 or -20" : "-18 or more")]++; } if (d2 < s2 - 1) { CNT("EARLIER DRAFT, second reply: change of P below |L|-11+10"); int col = 0; for (int e = 0; e < G.m; e++) col += Q2.col[e] != 0; int key = G.n * 1000 + col; if (key < bestN) { bestN = key; bestTxt = n2 + ": P before the reply " + S(r2.P0) + ", after " + S(r2.P1) + ", |L|=" + S(s2) + ", L:"; for (int v : r2.L) bestTxt += " " + S(v); bestTxt += "\n  position before the second reply: " + posStr(Q2, &A2, &O2); } } }
        if ((q2.indirect || tc || th) && !redOnly2) { CN[string("second reply disturbs: ") + (q2.indirect ? "indirect" : "direct") + (tc ? ", touches c" : "") + (th ? (hhot ? ", touches hot h" : ", touches half h") : "")]++;
          if (q2.indirect) { GE("Case 2, second reply indirect: change >= |L|-11+10", d2, s2 - 11 + 10); ws(d2 - (s2 - 1)); check3(G, id2, r2.L, { p }); }
          else if (hhot) { GE("Case 2, second reply direct and disturbs, h hot: change >= |L|-11+6", d2, s2 - 11 + 6); ws(d2 - (s2 - 5)); } else { GE("Case 2, second reply direct and disturbs, h half: change >= |L|-11+10", d2, s2 - 11 + 10); ws(d2 - (s2 - 1)); }
          if (tc) check3(G, id2, r2.L, { p, c }); if (th) check3(G, id2, r2.L, { p, c, h }); endFine(r2, -1, "2"); continue; }
        int w2 = G.oth(e2, p); if (w2 == h) { CNT("SKIPPED second reply q'=h (p on a triangle)"); continue; } CNT("second reply does not disturb"); if (s2) CNT("second reply does not disturb, but parks a lump"); const Pos& N2 = r2.np;
        OKT("after it: c has one blue and four live edges", isHot(N2, c)); OKT("after it: h is still an object of the same kind (2)", r2.nc.O[h] && (hhot ? isHot(N2, h) : isHalf(N2, h))); OKT("after it: hc is live", N2.live(ch2)); GE("Case 2, second reply does not disturb: loss <= 5", d2, -5 + sab(10));
        // third move hc
        Pos P3 = N2; bobTake(P3, ch2); VC A3 = r2.nc.A, O3 = r2.nc.O, thr3(G.n, 0); thr3[h] = hhot ? 2 : 1; Cnt c3; mk(P3, A3, O3, thr3, c3); int p3 = calcP(G, c3); cx.pos = &P3; cx.A = &A3; cx.O = &O3; cx.note = n2 + ", Bob hc"; OKT("Bob's move hc does not change P", p3 == r2.P1); GE("up to hc: change >= -24 (half h) or >= -18 (hot h)", p3 - p0, hhot ? -18 : -24);
        OKT("after hc: c has two blue and three live edges", P3.nblue[c] == 2 && P3.nlive(c) == 3); OKT("after hc: h has 3 blue and 1 live, or 2 blue and 3 live", hhot ? (P3.nblue[h] == 2 && P3.nlive(h) == 3) : (P3.nblue[h] == 3 && P3.nlive(h) == 1));
        Pos Q3 = P3; if (ch(.3) && !someExch(Q3, A3, O3, thr3, 1 + rnd(3))) continue; mk(Q3, A3, O3, thr3, c3); VI id3; vector<VI> L3; { bool okl = lumpsFlow(Q3, id3, L3); cx.pos = &Q3; OKT("1b (flow): s(X)>=1 before Alice's edge", okl); if (!okl) continue; } RR r3; (void)p2x;
        for (int e3 = 0; e3 < G.m; e3++) { if (Q3.col[e3] || Q3.exch(e3)) continue; Rep a, b; classify(Q3, id3, e3, c, 2, a); classify(Q3, id3, e3, h, hhot ? 2 : 1, b); cx.pos = &Q3; cx.A = &A3; cx.O = &O3; cx.note = n2 + ", Bob hc, third reply " + S(G.eu[e3]) + "-" + S(G.ev[e3]); bool wc = winsAt(Q3, id3, a.lk, e3, c), wh = winsAt(Q3, id3, b.lk, e3, h);
          CNT("third replies tried"); if (wc || wh) { if (ch(.01)) { Pos N = Q3; VI L; if (aliceTake(N, e3, L)) OKT("the same on the real position, which is good", (lemma2At(N, c) || lemma2At(N, h)) && goodFlow(N)); } continue; }
          OKT("third reply that does not lose at once is indirect for c or for h", a.indirect || b.indirect); string n3 = cx.note; if (!doReply(Q3, c3, e3, -1, r3)) { CNT("skipped reply"); continue; } cx.note = n3; int d3 = r3.P1 - r3.P0, s3 = (int)r3.L.size(); AtY ac = r3.get(c), ah = r3.get(h);
          CN[string("third reply survives: ") + (hhot ? "h hot, " : "h half, ") + (a.indirect ? "indirect for c, " : "direct for c, ") + (b.indirect ? "indirect for h" : "direct for h")]++;
          if (!hhot) { OKT("third reply, h half: it is the last live edge of h, indirect for c", b.direct && a.indirect && ac.cnt >= 2 && ac.act == 5 * ac.cnt && ah.act == 5); GE("third reply, h half: change >= |L|-11+15", d3, s3 - 11 + 15 + 3 * sab(11)); ws(d3 - (s3 + 4)); }
          else { OKT("third reply, h hot: E has edges at c (gain 5) and at h (sum >= 5)", ac.cnt >= 1 && ac.act == 5 * ac.cnt && ah.cnt >= 1 && ah.act >= 5); GE("third reply, h hot: change >= |L|-11+10", d3, s3 - 11 + 10 + 3 * sab(11)); ws(d3 - (s3 - 1)); }
          if (a.indirect) check3(G, id3, r3.L, { c }); if (b.indirect) check3(G, id3, r3.L, { h }); endFine(r3, -1, "2"); }
      } }
  }
}
static void chooseWalk(const Pos& P, VC& A, VC& O) { // at most one hot object that is not stuck
  const Graph& G = *P.g; chooseSets(P, A, O); VI hs; for (int v = 0; v < G.n; v++) if (O[v] && isHot(P, v) && !stuckA(G, A, v)) hs.push_back(v); if (hs.empty()) return; int keep = ch(.6) ? hs[rnd((int)hs.size())] : -1;
  for (int v : hs) if (v != keep) { if (ch(.5)) O[v] = 0; else makeStuck(G, A, O, v, nullptr); }
}
// (4) for an arbitrary object x and an arbitrary live edge at it
static void test4(const Pos& P, const VC& A0, const VC& O) {
  const Graph& G = *P.g; VI ob; for (int v = 0; v < G.n; v++) if (O[v]) ob.push_back(v); if (ob.empty()) return; int x = ob[rnd((int)ob.size())]; VI le; for (int k = 0; k < 5; k++) if (P.live(G.ne[x][k])) le.push_back(G.ne[x][k]); int f = le[rnd((int)le.size())], p = G.oth(f, x); if (O[p]) return; bool hot = isHot(P, x);
  Pos Q = P; bobTake(Q, f); VC A = A0, thr(G.n, 0); A[p] = 0; thr[x] = hot ? 2 : 1; VI id; vector<VI> Ls; if (!lumpsFlow(Q, id, Ls)) return; Cnt c; mk(Q, A, O, thr, c); RR r; set<int> done;
  for (int e = 0; e < G.m; e++) { if (!c.lv[e]) continue; Rep q; classify(Q, id, e, x, thr[x], q); if (!q.direct && !q.indirect) continue; if (q.lk < 0) { if (!q.direct) continue; } else { if (done.count(q.lk)) continue; done.insert(q.lk); } cx.note = "(4), x=" + S(x) + " p=" + S(p) + " reply " + S(G.eu[e]) + "-" + S(G.ev[e]); if (!doReply(Q, c, e, q.direct ? x : -1, r)) continue; if (r.L.size()) { AtY a = r.get(x); CN[string("(4) tested: ") + (hot ? "x hot before, " : "x half before, ") + S(a.cnt) + " edge(s) of E at x"]++; } }
}

// ---------------------------------------------------------------- hill climb on A and O
static bool toggle(const Pos& P, VC& A, VC& O, int v, const VC* fix) { // one legal change of the sets at v
  const Graph& G = *P.g; if (fix && (*fix)[v]) return false; if (A[v]) { A[v] = 0; return true; } if (freshV(P, v)) { if (nObj(G, O, v) > 1) return false; A[v] = 1; return true; } if (O[v]) { O[v] = 0; return true; }
  if (isHot(P, v) || isHalf(P, v)) { O[v] = 1; for (int k = 0; k < 5; k++) { int u = G.nb[v][k]; if (A[u] && nObj(G, O, u) > 1) { if (fix && (*fix)[u]) { O[v] = 0; return false; } A[u] = 0; } } return true; } return false;
}
static int nearV(const Graph& G, const VI& L) { int v = L[rnd((int)L.size())]; for (int k = 1 + rnd(3); k > 0; k--) v = G.nb[v][rnd(5)]; return v; }
static void squeezeL5(const Pos& P) {
  const Graph& G = *P.g; VC A, O, thr(G.n, 0); chooseSets(P, A, O); VI id; vector<VI> Ls; if (!lumpsFlow(P, id, Ls) || Ls.empty()) return; int i = rnd((int)Ls.size()); if (ch(.6)) for (int j = 0; j < (int)Ls.size(); j++) if (Ls[j].size() > Ls[i].size()) i = j; VI es; for (int e = 0; e < G.m; e++) if (P.live(e) && (id[G.eu[e]] == i || id[G.ev[e]] == i)) es.push_back(e); int e = es[rnd((int)es.size())]; RR r;
  auto sl = [&](const VC& a, const VC& o) { Cnt c; mk(P, a, o, thr, c); cx.note = "Lemma 5 (hill climb), edge " + S(G.eu[e]) + "-" + S(G.ev[e]); if (!doReply(P, c, e, -1, r)) return 999; return r.P1 - r.P0 - ((int)r.L.size() - 11 + r.txt); };
  int cur = sl(A, O); for (int it = 0; it < 60 && cur > 0; it++) { VC a = A, o = O; if (!toggle(P, a, o, nearV(G, Ls[i]), nullptr)) continue; int s = sl(a, o); if (s <= cur) { cur = s; A = a; O = o; } } CN["hill climb Lemma 5, |L|" + string(Ls[i].size() == 1 ? "=1" : Ls[i].size() <= 3 ? "=2-3" : ">=4") + ", least slack " + (cur > 3 ? string(">3") : S(cur))]++;
}

// ---------------------------------------------------------------- play
struct Pol { double bExt, bNew, bWaste, bDead, aDir, aRip, aLiv, aHit, aStarve, pEx; };
static Pol rpol() { Pol p; auto r = [&]() { double a = rd(); return a * a; }; p.bExt = r(); p.bNew = r(); p.bWaste = r() * .8; p.bDead = r() * .3; p.aDir = r(); p.aRip = r() * 2; p.aLiv = r() * .5; p.aHit = r() * .3; p.aStarve = r() * .3; p.pEx = rd() * .7; return p; }
static int bobChoose(const Pos& P, const Pol& q) {
  const Graph& G = *P.g; double t = rd() * (q.bExt + q.bNew + q.bWaste + q.bDead + .15); VI c;
  if ((t -= q.bExt) < 0) { for (int e = 0; e < G.m; e++) if (P.live(e)) { int a = G.eu[e], b = G.ev[e]; if ((isHot(P, a) && freshV(P, b)) || (isHot(P, b) && freshV(P, a))) c.push_back(e); } }
  else if ((t -= q.bNew) < 0) { for (int e = 0; e < G.m; e++) if (P.live(e) && freshV(P, G.eu[e]) && freshV(P, G.ev[e])) c.push_back(e); }
  else if ((t -= q.bWaste) < 0) { int best = -1; for (int e = 0; e < G.m; e++) if (!P.col[e]) { int s = (P.nblue[G.eu[e]] > 0) + (P.nblue[G.ev[e]] > 0); if (s > best) { best = s; c.clear(); } if (s == best) c.push_back(e); } }
  else if ((t -= q.bDead) < 0) { for (int e = 0; e < G.m; e++) if (!P.col[e] && !P.live(e)) c.push_back(e); }
  if (c.empty()) for (int e = 0; e < G.m; e++) if (!P.col[e]) c.push_back(e); return c[rnd((int)c.size())];
}
static int aliceChoose(const Pos& P, const Pol& q, const VI& id) { // any free edge
  const Graph& G = *P.g; VI c; if (ch(q.pEx)) { for (int e = 0; e < G.m; e++) if (P.exch(e)) c.push_back(e); if (!c.empty()) return c[rnd((int)c.size())]; }
  double t = rd() * (q.aDir + q.aRip + q.aLiv + q.aHit + q.aStarve + .1);
  if ((t -= q.aDir) < 0) { for (int e = 0; e < G.m; e++) if (!P.col[e]) for (int s = 0; s < 2; s++) { int v = s ? G.ev[e] : G.eu[e]; if ((P.nblue[v] == 2 && P.nlive(v) == 3) || P.nblue[v] == 3) c.push_back(e); } }
  else if ((t -= q.aRip) < 0) { double best = -1; for (int e = 0; e < G.m; e++) if (P.live(e) && id[G.eu[e]] < 0 && id[G.ev[e]] < 0) { double s = rd() * .9; for (int k = 0; k < 2; k++) { int v = k ? G.ev[e] : G.eu[e]; if (P.bare(v)) s += 1 + (5 - P.nlive(v)); } if (s > best) { best = s; c.assign(1, e); } } }
  else if ((t -= q.aLiv) < 0) { for (int e = 0; e < G.m; e++) if (P.live(e)) c.push_back(e); }
  else if ((t -= q.aHit) < 0) { for (int e = 0; e < G.m; e++) if (P.live(e) && (id[G.eu[e]] >= 0 || id[G.ev[e]] >= 0)) c.push_back(e); }
  else if ((t -= q.aStarve) < 0) { int best = 99; for (int e = 0; e < G.m; e++) if (!P.col[e]) for (int s = 0; s < 2; s++) { int v = s ? G.ev[e] : G.eu[e]; if (P.nblue[v]) continue; int f = P.nfr(v); if (f < best) { best = f; c.clear(); } if (f == best) c.push_back(e); } }
  if (c.empty()) for (int e = 0; e < G.m; e++) if (!P.col[e]) c.push_back(e); return c[rnd((int)c.size())];
}
static void endCheck(const Pos& P) { bool ok = true; for (int v = 0; v < P.g->n; v++) if (!P.nblue[v]) ok = false; cx.pos = &P; cx.A = cx.O = nullptr; OKT("1c: at the end every vertex is covered", ok && P.nfree == 0); CNT("games played to the end"); }
// plays on to the end; returns the final position in P
static void playout(Pos& P, bool bob, const Pol& pol) { VI id(P.g->n, -1), L; vector<VI> Ls; while (P.nfree > 0) { if (bob) { bobTake(P, bobChoose(P, pol)); bob = false; } else { if (ch(.3)) lumpsFlow(P, id, Ls); int e = aliceChoose(P, pol, id); if (P.exch(e)) aliceExch(P, e); else { if (!aliceTake(P, e, L)) return; bob = true; } } } endCheck(P); }

// ---------------------------------------------------------------- Lemma 2
static void testL2(const Pos& P, bool exhaustive) {
  const Graph& G = *P.g; Pol pol = rpol(); pol.aStarve += 1;
  int cand = 0; for (int x = 0; x < G.n; x++) cand += (P.nblue[x] >= 3 && P.nfr(x) >= 1) || (P.nblue[x] == 2 && P.nfr(x) == 3 && 3 - P.nlive(x) <= 1);
  for (int x = 0; x < G.n; x++) { if (!exhaustive && (el() > TL || !ch(2.0 / max(cand, 1)))) continue; bool a = P.nblue[x] >= 3 && P.nfr(x) >= 1, b = P.nblue[x] == 2 && P.nfr(x) == 3 && 3 - P.nlive(x) <= 1; if (!a && !b) continue;
    if (a) { for (int k = 0; k < 5; k++) { int f = G.ne[x][k]; if (P.col[f]) continue; Pos Q = P; bobTake(Q, f); cx.pos = &Q; OKT("2a: Bob gets four blue edges", Q.nblue[x] >= 4); CNT("Lemma 2 (a) tested"); if (ch(.3)) { playout(Q, false, pol); cx.pos = &Q; OKT("2: at the end x has four blue edges", Q.nblue[x] >= 4); } } }
    else { VI opt; for (int k = 0; k < 5; k++) { int f = G.ne[x][k]; if (!P.col[f] && !P.live(f)) opt.push_back(f); } bool dead = !opt.empty(); if (opt.empty()) for (int k = 0; k < 5; k++) { int f = G.ne[x][k]; if (!P.col[f]) opt.push_back(f); } CN[dead ? "Lemma 2 (b) tested, one dead edge" : "Lemma 2 (b) tested, no dead edge"]++;
      for (int f : opt) { Pos Q = P; bobTake(Q, f); unordered_set<string> seen; vector<Pos> stack(1, Q); int budget = exhaustive ? 1500 : 60; seen.insert(string(Q.col.begin(), Q.col.end()));
        while (!stack.empty()) { if (budget-- <= 0) { CNT("Lemma 2 (b): search over exchanges cut off"); break; } int pick = exhaustive ? (int)stack.size() - 1 : rnd((int)stack.size()); Pos C = stack[pick]; stack[pick] = stack.back(); stack.pop_back(); cx.pos = &C; cx.note = "Lemma 2 (b), x=" + S(x); OKT("2b: exchanges do not touch x", C.nblue[x] == 3 && C.nlive(x) == 2);
          for (int e = 0; e < G.m; e++) { if (C.col[e]) continue; if (C.exch(e)) { Pos D = C; aliceExch(D, e); string key(D.col.begin(), D.col.end()); if (seen.insert(key).second) stack.push_back(D); continue; }
            if (!exhaustive && !ch(.15) && G.eu[e] != x && G.ev[e] != x) continue; Pos D = C; VI L; if (!aliceTake(D, e, L)) continue; cx.pos = &D; OKT("2b: at Bob's next free move x has three blue edges and a free edge", D.nblue[x] == 3 && D.nfr(x) >= 1); CNT("Lemma 2 (b): answers of Alice tried"); if (ch(.02)) { for (int k = 0; k < 5; k++) if (!D.col[G.ne[x][k]]) { bobTake(D, G.ne[x][k]); break; } playout(D, false, pol); cx.pos = &D; OKT("2: at the end x has four blue edges", D.nblue[x] >= 4); } } } } }
  }
}
// complete search of all continuations (all free moves of Bob, all moves of Alice)
static unordered_set<string> memo; static long tailBudget;
static void tail(const Pos& P, bool bob) {
  if (tailBudget-- <= 0) return; if (P.nfree == 0) { endCheck(P); CNT("complete search: end positions"); return; } string key(P.col.begin(), P.col.end()); for (int v = 0; v < P.g->n; v++) if (P.parked[v] && !P.nblue[v]) { key.push_back((char)(v + 1)); key.push_back((char)(P.pr[v][0] + 1)); key.push_back((char)(P.pr[v][1] + 1)); } key.push_back(bob ? 'B' : 'A'); if (!memo.insert(key).second) return;
  for (int e = 0; e < P.g->m; e++) if (!P.col[e]) { Pos Q = P; if (bob) { bobTake(Q, e); tail(Q, false); } else if (P.exch(e)) { aliceExch(Q, e); tail(Q, false); } else { VI L; if (aliceTake(Q, e, L)) tail(Q, true); } }
}

// ---------------------------------------------------------------- mode S
static void lemma3(const Pos& P) {
  const Graph& G = *P.g; B1.build(P); cx.pos = &P; cx.A = cx.O = nullptr; cx.note = "Lemma 3"; GE("1b: s(X)>=1 for all X before Alice's edge", B1.b ? B1.minS() : 1, 1); vector<unsigned> lum; for (unsigned M = 1; M < (1u << B1.b); M++) if (B1.s[M] == 1) lum.push_back(M);
  for (unsigned M : lum) { int sz = __popcnt(M); unsigned seen = M & (0u - M), fr = seen; while (fr) { unsigned nx = 0; for (int v = 0; v < B1.b; v++) if (fr >> v & 1) nx |= B1.adj[v] & M; fr = nx & ~seen; seen |= nx; } OKT("3b: a lump is connected by live edges", seen == M); int a[3] = { 0, 0, 0 }, in = 0, out = 0; bool dg = true; for (int v = 0; v < B1.b; v++) if (M >> v & 1) { int h = 5 - B1.nl[v]; if (h > 2) { OKT("h(v)<=2", false); h = 2; } a[h]++; int k = __popcnt(B1.adj[v] & M); in += k; out += B1.nl[v] - k; if (sz >= 2 && k < 3 - h) dg = false; } in /= 2;
    OKT("3c: inside = 3a0+2a1+a2-1", in == 3 * a[0] + 2 * a[1] + a[2] - 1 + sab(15)); OKT("3c: leaving = a2-a0+2", out == a[2] - a[0] + 2); OKT("3d: at least 3-h(v) live edges to the rest of the lump", dg); CN[sz == 1 ? "lumps (all) of size 1" : sz <= 3 ? "lumps (all) of size 2-3" : "lumps (all) of size 4+"]++; if (a[0]) CNT("lumps (all) with a fresh vertex"); if (a[1]) CNT("lumps (all) with a vertex with l=1"); }
  sort(lum.begin(), lum.end(), [](unsigned a, unsigned b) { return __popcnt(a) > __popcnt(b); }); vector<unsigned> mx; for (unsigned M : lum) { bool sub = false; for (unsigned N : mx) if ((M & ~N) == 0) { sub = true; break; } if (!sub) mx.push_back(M); }
  for (unsigned M : mx) CN[__popcnt(M) == 1 ? "maximal lumps of size 1" : __popcnt(M) <= 3 ? "maximal lumps of size 2-3" : "maximal lumps of size 4+"]++;
  VI id; vector<VI> Ls; bool okf = lumpsFlow(P, id, Ls); cx.pos = &P; OKT("flow lumps = brute force maximal lumps", okf && Ls.size() == mx.size()); for (auto& L : Ls) { unsigned M = B1.mask(L); OKT("flow lumps = brute force maximal lumps", find(mx.begin(), mx.end(), M) != mx.end()); }
  if (B1.b >= 2) for (int t = 0; t < 40; t++) { unsigned all = (1u << B1.b) - 1, X = (unsigned)rng() & all, Y = (unsigned)rng() & all; if (ch(.5) && lum.size()) X = lum[rnd((int)lum.size())]; if (ch(.5) && lum.size()) Y = lum[rnd((int)lum.size())]; int d = 0; for (int v = 0; v < B1.b; v++) if ((X & ~Y) >> v & 1) d += __popcnt(B1.adj[v] & Y & ~X); OKT("3: s(X)+s(Y) = s(X u Y)+s(X n Y)+d", B1.s[X] + B1.s[Y] == B1.s[X | Y] + B1.s[X & Y] + d); }
  bool full = B1.b <= 11 || ch(.15);
  for (int e = 0; e < G.m; e++) { if (P.col[e] || P.exch(e)) continue; int a = B1.id[G.eu[e]], b = B1.id[G.ev[e]]; unsigned ends = (a >= 0 ? 1u << a : 0) | (b >= 0 ? 1u << b : 0); if (P.live(e)) { int k = 0; unsigned Lm = 0; for (unsigned M : mx) if (M & ends) { k++; Lm = M; } OKT("3a: a live edge meets at most one maximal lump", k <= 1); if (full) { B2.build(P, e); unsigned z = B2.unionZero(); OKT("3a: exactly the maximal lump met by Alice's live edge is parked (else nothing)", z == Lm); CN[Lm ? "3a: live edge that meets a lump" : "3a: live edge that meets no lump"]++; } } else { if (full) { Pos Q = P; VI L; if (aliceTake(Q, e, L)) { cx.pos = &P; bool m = false; for (unsigned M : mx) if (M & ends) m = true; OKT("3a: a dead edge parks nothing", L.empty()); CN[m ? "3a: dead edge that meets a lump" : "3a: dead edge that meets no lump"]++; } } } }
}
static void gameS(const Graph& G) {
  Pos P; P.init(G); Pol pol = rpol(); if (ch(.3)) { pol.bWaste = 2; pol.aStarve = 1.5; } else if (ch(.6)) { pol.bWaste = 3; pol.bDead = 1; pol.aRip = 4; pol.aHit = pol.aLiv = pol.aDir = 0; pol.aStarve = 0; } VI L, id(G.n, -1); vector<VI> Ls; aliceTake(P, rnd(G.m), L); OKT("1a: nothing is parked by the first edge", L.empty()); bool didTail = false; double q3 = .5;
  for (;;) { // Bob is about to make a free move
    if (P.nfree == 0) break; B1.build(P); cx.pos = &P; cx.A = cx.O = nullptr; cx.note = "Bob to make a free move"; if (B1.b) GE("1b: the position is good (all sets X)", B1.minS(), 1); if (ch(.35)) testL2(P, true);
    if (!didTail && P.nfree <= 8 + rnd(3) && ch(.3)) { memo.clear(); tailBudget = 15000; tail(P, true); CN[tailBudget > 0 ? "complete search of all continuations finished" : "complete search cut off"]++; didTail = true; }
    bobTake(P, bobChoose(P, pol)); if (P.nfree && ch(q3)) lemma3(P); lumpsFlow(P, id, Ls);
    bool done = false; while (P.nfree > 0) { int e = aliceChoose(P, pol, id); if (P.exch(e)) { aliceExch(P, e); CNT("exchanges in play"); if (P.nfree && ch(.3)) lemma3(P); lumpsFlow(P, id, Ls); continue; }
      Pos Q = P; if (!aliceTake(P, e, L)) return; Q.col[e] = 1; B1.build(Q); cx.pos = &Q; if (B1.b) { GE("1b: s(X)>=0 for all X after Alice's edge", B1.minS(), 0); OKT("1b: union of the sets with s=0 = set parked by the flow", B1.unionZero() == B1.mask(L)); } if (!L.empty()) CNT("lump parked in play (small graphs)"); done = true; break; }
    if (!done) break; }
  endCheck(P);
}
static void noLump(const Graph& G, bool brute) { // Section 6: no lump after Bob's first edge
  VI id; vector<VI> Ls; for (int e = 0; e < G.m; e++) { if (!brute && !ch(60.0 / G.m)) continue; Pos P; P.init(G); P.col[e] = 1; P.nfree--; if (brute) { B1.build(P); cx.pos = &P; int bad = 0; for (unsigned M = 1; M < (1u << B1.b); M++) { int k = __popcnt(M); if (2 * B1.s[M] < k - 2 || (k == 1 && B1.s[M] < 2) || (k == 2 && B1.s[M] < 4)) bad = 1; } OKT("1a: s(X)>=|X|/2-1, s>=2 for one vertex, s>=4 for two", !bad); GE("1a: s(X)>=1 after Alice's first edge", B1.minS(), 1); } else OKT("1a (flow): good after Alice's first edge", goodFlow(P));
    for (int f = 0; f < G.m; f++) { if (f == e || (!brute && !ch(20.0 / G.m))) continue; Pos Q = P; bobTake(Q, f); cx.pos = &Q; OKT("6: no lump after Bob's first edge (flow)", lumpsFlow(Q, id, Ls) && Ls.empty()); if (brute && G.n <= 10) { B1.build(Q); if (B1.b) GE("6: s(X)>=2 for all X after Bob's first edge (brute force)", B1.minS(), 2); } } }
}

// ---------------------------------------------------------------- mode L: random games with tests
static void gameL(const Graph& G) {
  Pos P; P.init(G); Pol pol = rpol(); VI L, id(G.n, -1); vector<VI> Ls; aliceTake(P, rnd(G.m), L); VC A, O, thr(G.n, 0); double q = min(1.0, 14.0 / (G.m / 3.0)); bool goodAll = ch(.3);
  for (;;) { if (P.nfree == 0) break; if (goodAll || ch(.05)) { bool g = goodFlow(P); cx.pos = &P; cx.A = cx.O = nullptr; OKT("1b (flow): the position is good again after parking", g); }
    if (ch(q)) { chooseSets(P, A, O); testSec4(P, A, O); } for (int k = 0; k < 4; k++) if (ch(q)) { chooseWalk(P, A, O); testWalk(P, A, O, -1, -1); } if (ch(q)) { chooseSets(P, A, O); test4(P, A, O); } if (ch(q * .06)) testL2(P, false);
    bobTake(P, bobChoose(P, pol)); lumpsFlow(P, id, Ls); bool done = false; while (P.nfree > 0) { if (ch(q)) { chooseSets(P, A, O); testL5(P, A, O, thr); if (ch(.3)) squeezeL5(P); } int e = aliceChoose(P, pol, id); if (P.exch(e)) { aliceExch(P, e); CNT("exchanges in play"); lumpsFlow(P, id, Ls); continue; } if (!aliceTake(P, e, L)) return; if (!L.empty()) CN[L.size() == 1 ? "play: lump of size 1 parked" : L.size() <= 3 ? "play: lump of size 2-3 parked" : "play: lump of size 4+ parked"]++; done = true; break; }
    if (!done) break; }
  endCheck(P);
}

// ---------------------------------------------------------------- mode N: scenes around a path x-p-c-h
static bool scene(const Graph& G, bool gap = false) { // gap: the lump W meets the half h through a red edge
  int n = G.n, x, p, c, h, tr = 0; for (;;) { if (++tr > 50) return false; x = rnd(n); p = G.nb[x][rnd(5)]; c = G.nb[p][rnd(5)]; if (c == x || G.adj(c, x)) continue; h = G.nb[c][rnd(5)]; if (h == p || h == x) continue; if ((G.adj(h, x) || G.adj(h, p)) && ch(.9)) continue; break; }
  bool c1 = !gap && ch(.25), xhalf = ch(.5), hhalf = gap || ch(.5); int ystar = -1, yedge = -1; VC on(n, 0), inW(n, 0); on[x] = on[p] = on[c] = on[h] = 1; VI term;
  auto addNb = [&](int y, int k) { VI o; for (int t = 0; t < 5; t++) if (!on[G.nb[y][t]]) o.push_back(G.nb[y][t]); shuffle(o.begin(), o.end(), rng); for (int i = 0; i < k && i < (int)o.size(); i++) if (find(term.begin(), term.end(), o[i]) == term.end()) term.push_back(o[i]); };
  int kind = gap ? 9 : rnd(8); if (gap) { VI o; for (int k = 0; k < 5; k++) if (!on[G.nb[h][k]]) o.push_back(k); if (o.empty()) return false; int k = o[rnd((int)o.size())]; for (int t : o) if (ch(.7) && G.adj(G.nb[h][t], p)) k = t; ystar = G.nb[h][k]; yedge = G.ne[h][k]; term.push_back(ystar); if (!G.adj(ystar, p)) addNb(p, 1); } switch (kind) { case 9: break; case 0: addNb(x, 1); if (ch(.5)) addNb(p, 1); break; case 1: addNb(x, 1 + rnd(2)); addNb(p, 1 + rnd(2)); break; case 2: addNb(x, 1 + rnd(2)); addNb(ch(.5) ? c : h, 1 + rnd(2)); break; case 3: addNb(p, 1 + rnd(2)); addNb(ch(.5) ? c : h, 1 + rnd(2)); break; case 4: case 5: addNb(c, 1 + rnd(3)); addNb(h, 1 + rnd(3)); break; case 6: addNb(ch(.5) ? x : p, 2); break; default: addNb(c, 2 + rnd(2)); addNb(h, 1); }
  if (term.empty()) return false; set<int> ess; VI W(1, term[0]); inW[term[0]] = 1; VI par(n), pe(n), qv, seen(n, 0);
  for (size_t i = 1; i < term.size(); i++) { int t = term[i]; if (inW[t]) continue; fill(seen.begin(), seen.end(), 0); qv = W; shuffle(qv.begin(), qv.end(), rng); for (int w : qv) { seen[w] = 1; par[w] = -1; } bool f = false; for (size_t j = 0; j < qv.size() && !f; j++) { int u = qv[j], r = rnd(5); for (int k = 0; k < 5; k++) { int w = G.nb[u][(k + r) % 5]; if (seen[w] || on[w]) continue; seen[w] = 1; par[w] = u; pe[w] = G.ne[u][(k + r) % 5]; qv.push_back(w); if (w == t) { f = true; break; } } } if (!f) return false; for (int u = t; u >= 0 && !inW[u]; u = par[u]) { inW[u] = 1; W.push_back(u); ess.insert(pe[u]); } }
  if (W.size() > 12) return false; if (ch(.2)) for (int k = rnd(3); k > 0; k--) { int u = W[rnd((int)W.size())], w = G.nb[u][rnd(5)]; if (!on[w] && !inW[w]) { inW[w] = 1; W.push_back(w); for (int t = 0; t < 5; t++) if (G.nb[u][t] == w) ess.insert(G.ne[u][t]); } }
  for (int w : W) for (int k = 0; k < 5; k++) if (on[G.nb[w][k]] && G.ne[w][k] != yedge) ess.insert(G.ne[w][k]);
  VI blue, red; vector<pair<int, int>> dl; bool tight = ch(.6); auto plan = [&](int y, int avoid, bool half) { VI o; for (int k = 0; k < 5; k++) { int u = G.nb[y][k]; if (u != avoid && !on[u] && !inW[u]) o.push_back(G.ne[y][k]); } shuffle(o.begin(), o.end(), rng); if ((int)o.size() < (half ? 3 : 1)) return false; blue.push_back(o[0]); if (half) { blue.push_back(o[1]); if (ch(.35)) dl.push_back({ G.oth(o[2], y), o[2] }); else red.push_back(o[2]); } return true; };
  if (!plan(x, p, xhalf)) return false; if (gap) { VI o; for (int k = 0; k < 5; k++) { int u = G.nb[h][k]; if (!on[u] && !inW[u]) o.push_back(G.ne[h][k]); } if (o.size() < 2) return false; shuffle(o.begin(), o.end(), rng); blue.push_back(o[0]); blue.push_back(o[1]); red.push_back(yedge); } else if (!c1 && !plan(h, c, hhalf)) return false; shuffle(blue.begin(), blue.end(), rng);
  VC near(n, 0); for (int y : { x, p, c, h }) for (int k = 0; k < 5; k++) near[G.nb[y][k]] = 1;
  Pos P; P.init(G); VI id(n, -1), L; vector<VI> Ls; size_t ib = 0; bool ready = false;
  for (int round = 0; round < 70; round++) { // Alice moves
    if (P.nfree == 0) return false; if (!lumpsFlow(P, id, Ls)) return false; VI cand; bool need = false; for (int e : red) if (!P.col[e]) { need = true; if (P.live(e) && id[G.eu[e]] < 0 && id[G.ev[e]] < 0) cand.push_back(e); }
    for (auto& q : dl) { if (P.col[q.second]) return false; if (!P.live(q.second)) continue; need = true; int y = q.first; if (!P.bare(y)) return false; bool lone = P.nlive(y) == 3; for (int k = 0; k < 5; k++) { int e = G.ne[y][k], u = G.nb[y][k]; if (e == q.second || !P.live(e) || on[u] || inW[u] || id[u] >= 0) continue; if (lone || id[y] < 0) cand.push_back(e); } }
    if (cand.empty() || ch(.6)) { VI c2, c3; for (int w : W) { if (!P.bare(w)) return false; if (id[w] >= 0) continue; need = true; for (int k = 0; k < 5; k++) { int e = G.ne[w][k], u = G.nb[w][k]; if (!P.live(e) || ess.count(e) || on[u] || id[u] >= 0) continue; c2.push_back(e); if (inW[u] || (!near[u])) c3.push_back(e); } } if (!c3.empty()) cand = c3; else if (!c2.empty()) cand = c2; }
    if (!need && tight && round < 55) { VI c4, c5; for (int f = 0; f < G.m; f++) if (P.live(f)) { int w = G.eu[f], y = G.ev[f]; if (id[y] >= 0) swap(w, y); if (id[w] < 0 || id[y] >= 0 || !inW[w] || !P.bare(y) || on[y] || near[y] || P.nlive(y) != 5) continue; for (int k = 0; k < 5; k++) { int g2 = G.ne[y][k], u = G.nb[y][k]; if (!P.live(g2) || id[u] >= 0 || on[u] || ess.count(g2)) continue; if (P.bare(u) && P.nlive(u) != 5) continue; c4.push_back(g2); if (!near[u]) c5.push_back(g2); } } if (!c5.empty()) cand = c5; else if (!c4.empty()) cand = c4; if (!cand.empty()) need = true; }
    int e = -1; if (!cand.empty()) e = cand[rnd((int)cand.size())]; else { if (need && round > 40) return false; double best = -1e9; for (int t = 0; t < 40; t++) { int f = rnd(G.m); if (P.col[f] || P.exch(f)) continue; int a = G.eu[f], b = G.ev[f]; double s = rd(); if (id[a] >= 0 || id[b] >= 0) s -= 50; if (on[a] || on[b] || inW[a] || inW[b]) s -= 100; if (near[a]) s -= 3; if (near[b]) s -= 3; if (s > best) { best = s; e = f; } } if (e < 0 || best < -40) return false; }
    if (!aliceTake(P, e, L)) return false;
    if (!need && ib >= blue.size()) { ready = true; break; } // Bob moves
    int f = -1; while (ib < blue.size() && f < 0) { int g = blue[ib++]; if (!P.col[g]) f = g; else return false; }
    if (f < 0) { double best = -1e9; for (int t = 0; t < 40; t++) { int g = rnd(G.m); if (P.col[g]) continue; int a = G.eu[g], b = G.ev[g]; double s = rd(); if (on[a] || on[b] || inW[a] || inW[b]) s -= 100; if (near[a]) s -= 5; if (near[b]) s -= 5; if (tight) for (int k = 0; k < 5; k++) { if (inW[G.nb[a][k]] && !P.nblue[a]) s -= 3; if (inW[G.nb[b][k]] && !P.nblue[b]) s -= 3; } if (P.nblue[a]) s += 2; if (P.nblue[b]) s += 2; if (s > best) { best = s; f = g; } } if (f < 0 || best < -40) return false; }
    bobTake(P, f); }
  if (!ready || P.nfree == 0) return false; CNT("scenes built");
  for (int rep = 0; rep < 3; rep++) { VC O(n, 0), A, keep(n, 0); if (isHot(P, x) || isHalf(P, x)) O[x] = 1; if (!c1 && (isHot(P, h) || isHalf(P, h))) O[h] = 1; double po = rep ? .3 : .08; for (int v = 0; v < n; v++) if (!on[v] && (isHot(P, v) || isHalf(P, v)) && ch(po)) { O[v] = 1; bool bad = false; for (int k = 0; k < 5; k++) { int u = G.nb[v][k]; if ((u == p || u == c) && nObj(G, O, u) > 1) bad = true; } if (bad) O[v] = 0; }
    baseA(P, O, A); double pr = rep == 0 ? 0 : rep == 1 ? .1 : .3; keep[p] = keep[c] = 1; if (ch(.5)) for (int k = 0; k < 5; k++) keep[G.nb[p][k]] = 1; for (int v = 0; v < n; v++) if (A[v] && !keep[v] && ch(pr)) A[v] = 0;
    for (int v = 0; v < n; v++) if (O[v] && v != x && isHot(P, v)) makeStuck(G, A, O, v, &keep); if (A[p] && ch(.8)) for (int k = 0; k < 5; k++) { int v = G.nb[x][k]; if (v != p && A[v] && mOf(G, A, v) < mOf(G, A, p)) A[v] = 0; }
    int hc = hotNotStuck(P, A, O); if (hc > 1) { for (int v = 0; v < n; v++) if (O[v] && v != x && v != h && isHot(P, v) && !stuckA(G, A, v)) O[v] = 0; } wslack = 999; testWalk(P, A, O, x, p);
    if (rep == 0 && wslack < 999 && ch(.35)) { long cur = wslack; VC fix(n, 0); for (int y : { x, p, c, h }) fix[y] = 1; VI zone = W; for (int y : { x, p, c, h }) zone.push_back(y); for (int it = 0; it < 25 && cur > 0; it++) { VC a = A, o = O; bool any = false; for (int t = 1 + rnd(3); t > 0; t--) any |= toggle(P, a, o, nearV(G, zone), &fix); if (!any || hotNotStuck(P, a, o) > 1) continue; wslack = 999; testWalk(P, a, o, x, p); if (wslack <= cur) { cur = wslack; A = a; O = o; } } CN[string("hill climb walk, least slack ") + (cur > 3 ? string(">3") : S((int)cur))]++; } }
  VC A, O, thr(n, 0); chooseSets(P, A, O); testSec4(P, A, O); chooseSets(P, A, O); test4(P, A, O); Pol pol = rpol(); bobTake(P, bobChoose(P, pol)); if (P.nfree) { chooseSets(P, A, O); testL5(P, A, O, thr); if (ch(.3)) squeezeL5(P); }
  return true;
}

// ---------------------------------------------------------------- mode O: the opening
// planted graph: the vertices at distance <= Rad from vertex 0 induce a tree
static bool planted(int Rad, int N, int clusters, Graph& G, int& tn) {
  vector<pair<int, int>> ed; VI lev(1, 0), cur(1, 0); int cnt = 1; for (int r = 0; r < Rad; r++) { VI nx; for (int v : cur) for (int k = 0; k < (r == 0 ? 5 : 4); k++) { ed.push_back({ v, cnt }); nx.push_back(cnt++); } cur = nx; } tn = cnt; int n = cnt + N; size_t fixedE = ed.size(); VI left(n, 0); for (int v = cnt; v < n; v++) left[v] = 5; int u = cnt;
  for (int i = 0; i < clusters; i++) { int k = 3 + rnd(4); if (u + k > n) break; int miss = k == 6 ? 1 : rnd(2); bool first = true; for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) { if (miss && first) { first = false; continue; } ed.push_back({ u + a, u + b }); left[u + a]--; left[u + b]--; } u += k; }
  size_t clE = ed.size(); (void)fixedE; VI so, si; for (int v : cur) for (int k = 0; k < 4; k++) si.push_back(v); for (int v = cnt; v < n; v++) for (int k = 0; k < left[v]; k++) so.push_back(v); if (so.size() < si.size() || (so.size() - si.size()) % 2) return false; shuffle(so.begin(), so.end(), rng); for (size_t i = 0; i < si.size(); i++) ed.push_back({ si[i], so[i] }); for (size_t i = si.size(); i + 1 < so.size(); i += 2) ed.push_back({ so[i], so[i + 1] });
  unordered_multiset<long long> es; auto key = [&](int a, int b) { if (a > b) swap(a, b); return (long long)a * n + b; }; for (auto& e : ed) es.insert(key(e.first, e.second)); size_t var = ed.size() - clE; if (!var) return false;
  for (int it = 0; it < 200; it++) { int bad = 0; for (size_t i = clE; i < ed.size(); i++) { int a = ed[i].first, b = ed[i].second; if (a != b && es.count(key(a, b)) == 1) continue; bad++; for (int t = 0; t < 50; t++) { size_t j = clE + rng() % var; int c = ed[j].first, d = ed[j].second; if (j == i || a == d || c == b || es.count(key(a, d)) || es.count(key(c, b)) || key(a, d) == key(c, b)) continue; es.erase(es.find(key(a, b))); es.erase(es.find(key(c, d))); ed[i] = { a, d }; ed[j] = { c, b }; es.insert(key(a, d)); es.insert(key(c, b)); break; } } if (!bad) return finalizeG(G, n, ed); }
  return false;
}
static void openingCounts(const Graph& G, int tn, bool useZ) { // tree: vertices 0..tn-1, u = 0
  int u = 0; VC Z(G.n, 0); int z = 0; if (useZ) { double q = rd(); q *= q; if (ch(.1)) q = 1; for (int v = tn; v < G.n; v++) Z[v] = ch(q); if (ch(.3)) { VC Y = Z; for (int v = tn; v < G.n; v++) if (Y[v]) for (int k = 0; k < 5; k++) if (G.nb[v][k] >= tn) Z[G.nb[v][k]] = 1; } } for (int e = 0; e < G.m; e++) z += Z[G.eu[e]] != Z[G.ev[e]];
  VI out; for (int e = 0; e < G.m; e++) if (G.eu[e] >= tn && G.ev[e] >= tn) out.push_back(e); shuffle(out.begin(), out.end(), rng); if (out.size() > 12) out.resize(12); VC thr(G.n, 0), A, O; Cnt cc;
  for (int ab : out) { int a = G.eu[ab], b = G.ev[ab]; for (int kv = 0; kv < 5; kv++) { int v = G.nb[u][kv], uv = G.ne[u][kv]; for (int cd = 0; cd < G.m; cd++) { if (cd == ab || cd == uv) continue; int c = G.eu[cd], d = G.ev[cd]; bool common = c == a || c == b || d == a || d == b, nearT = c < 26 || d < 26; if (!common && !nearT && !ch(.15)) continue;
        Pos P; P.init(G); P.col[ab] = 1; P.nfree--; bobTake(P, uv); P.col[cd] = 1; P.nfree--; cx.pos = &P; cx.note = "opening u=0 v=" + S(v) + " ab=" + S(a) + "-" + S(b) + " cd=" + S(c) + "-" + S(d) + " z=" + S(z); if (ch(.002)) OKT("6: nothing is parked after cd, the position is good", goodFlow(P));
        A.assign(G.n, 0); for (int w = 0; w < G.n; w++) A[w] = !Z[w]; for (int w : { a, b, c, d, u, v }) A[w] = 0; O.assign(G.n, 0); cx.A = &A; cx.O = &O; bool fr = true; for (int w = 0; w < G.n; w++) if (A[w] && !freshV(P, w)) fr = false; OKT("6: the vertices of A are fresh", fr); int az = 0; for (int e = 0; e < G.m; e++) az += (A[G.eu[e]] && Z[G.ev[e]]) || (A[G.ev[e]] && Z[G.eu[e]]); GE("6: at most z edges between A and Z", z, az);
        bool meet = c == u || c == v || d == u || d == v; if (meet) { int w1 = (c == u || c == v) ? c : d, dd = G.oth(cd, w1), w = w1 == u ? v : u; O[w] = 1; mk(P, A, O, thr, cc); int pp = calcP(G, cc); bool four = isHot(P, w); for (int k = 0; k < 5; k++) if (G.nb[w][k] != w1 && !A[G.nb[w][k]]) four = false; OKT("6A: w is hot, its four neighbors other than w' are in A", four); int nn = 0; for (int e = 0; e < G.m; e++) for (int t = 0; t < 2; t++) { int y = t ? G.ev[e] : G.eu[e], o = G.oth(e, y); if (A[y] && (o == a || o == b || o == dd || o == w || o == w1)) nn++; } GE("6A: at most 19 edges between A and {a,b,d,w,w'}", 19, nn); OKT("6A: no ripe vertex, I=0", [&]() { int s = 0; for (int y = 0; y < G.n; y++) s += cc.hh[y] == 2; for (int e = 0; e < G.m; e++) s += cc.lv[e] && cc.hh[G.eu[e]] >= 1 && cc.hh[G.ev[e]] >= 1; return s == 0; }()); GE("6A: P >= -3-z", pp, -3 + sab(12) - z); OKT("6A: sets are legal", legalSets(P, A, O)); CNT("opening Case A"); }
        else { O[u] = O[v] = 1; mk(P, A, O, thr, cc); int pp = calcP(G, cc); int j = (G.adj(c, u) || G.adj(c, v)) + (G.adj(d, u) || G.adj(d, v)); GE("6B: j<=1", 1, j); int chn = 0; for (int y = 0; y < G.n; y++) if (A[y] && nObj(G, O, y)) chn++; OKT("6B: there are 8-j children", chn == 8 - j); OKT("6B: sets are legal, u and v are hot", legalSets(P, A, O) && isHot(P, u) && isHot(P, v)); if (common) { OKT("6B common vertex: j=0", j == 0); GE("6B common vertex: P >= 8-z", pp, 8 + sab(13) - z); CNT("opening Case B, ab and a'b' share a vertex"); } else CN[j ? "opening Case B, four vertices, theta=1" : "opening Case B, four vertices, theta=0"]++; GE("6B: P >= 8-2theta-z", pp, 8 + sab(13) - 2 * j - z);
          int I = 0; for (int e = 0; e < G.m; e++) I += cc.lv[e] && cc.hh[G.eu[e]] >= 1 && cc.hh[G.ev[e]] >= 1; if (I) CN["opening Case B with I=" + S(I)]++; } } } }
}
// the first k steps, tree radius k+4; a, b outside the tree; all direct replies of Alice; Z empty
static void openingWalk(const Graph& G, int tn, int k, bool single = false) {
  int u = 0; VI out; for (int e = 0; e < G.m; e++) if (G.eu[e] >= tn && G.ev[e] >= tn) out.push_back(e); int ab = out[rnd((int)out.size())], a = G.eu[ab], b = G.ev[ab], kv = rnd(5), v = G.nb[u][kv], uv = G.ne[u][kv], cd = -1;
  int mode = rnd(4); for (int t = 0; t < 200 && cd < 0; t++) { int e; if (mode == 0) { int y = rnd(26); e = G.ne[y][rnd(5)]; } else if (mode == 1) { int y = ch(.5) ? a : b; e = G.ne[y][rnd(5)]; } else if (mode == 2) { int y = rnd(tn < 426 ? tn : 426); e = G.ne[y][rnd(5)]; } else e = rnd(G.m); if (e != ab && e != uv) cd = e; } if (cd < 0) return; int c = G.eu[cd], d = G.ev[cd];
  Pos P; P.init(G); VI L; aliceTake(P, ab, L); bobTake(P, uv); aliceTake(P, cd, L); cx.pos = nullptr; cx.note = "opening walk"; OKT("6: nothing is parked after Alice's second edge", L.empty()); VC A(G.n, 1), O(G.n, 0), thr(G.n, 0); for (int w : { a, b, c, d, u, v }) A[w] = 0; int w, w1; bool caseA = c == u || c == v || d == u || d == v; int j = 0;
  if (caseA) { w1 = (c == u || c == v) ? c : d; w = w1 == u ? v : u; O[w] = 1; } else { O[u] = O[v] = 1; auto nadj = [&](int y) { return !G.adj(y, c) && !G.adj(y, d); }; j = !(nadj(u) && nadj(v)); w = j ? (nadj(u) ? u : v) : u; w1 = w == u ? v : u; }
  Cnt cc; mk(P, A, O, thr, cc); int start = calcP(G, cc); GE("6 (walk): P at the start", start, caseA ? -3 : 8 - 2 * j);
  // tree below w without the edge w w'
  VI par(G.n, -1); par[w] = w1; { VI q(1, w); for (size_t i = 0; i < q.size(); i++) { int y = q[i]; for (int t = 0; t < 5; t++) { int o = G.nb[y][t]; if (o != par[y] && o < tn && y < tn) { if (o == w1 && y == w) continue; par[o] = y; q.push_back(o); } } } }
  auto branch = [&](int y) { if (y >= tn || y == w || par[y] < 0) return -1; int s = y, g = 0; while (par[s] != w && g++ < 50) { if (s == w1 || par[s] < 0) return -1; s = par[s]; } return par[s] == w ? s : -1; }; int bc = branch(c), bd = branch(d); VI fst; for (int t = 0; t < 5; t++) { int o = G.nb[w][t]; if (o != w1 && o != bc && o != bd) fst.push_back(o); } GE("6: at most one branch at w contains a' or b'", (long)fst.size(), 3);
  function<void(Pos, VC, VC, int, int, int)> go = [&](Pos P, VC A, VC O, int pi, int i, int from) { // before the step p_{i-1} p_i, p_{i-1} = pi, P = from
    if (i > k) { OKT("6: after the steps the sets are legal", legalSets(P, A, O)); GE("6: k steps increase P by at least 2k", from, start + 2 * k); if (k == 5 && caseA) GE("6, full size k=5, z=0, Case A: P >= 7", from, 7); if (!caseA) { VC O2 = O; O2[w1] = 0; Cnt c2; mk(P, A, O2, thr, c2); int p2 = calcP(G, c2); OKT("6: taking w' out of O costs 16-4theta", from - p2 == 16 - 4 * j); OKT("6: then at most one hot object is not stuck", hotNotStuck(P, A, O2) <= 1); if (k == 5) GE("6, full size k=5, z=0, Case B: P >= 2", p2, 2); } CNT("opening walks finished"); return; }
    VI nx; for (int t = 0; t < 5; t++) { int o = G.nb[pi][t]; if (i == 1 ? find(fst.begin(), fst.end(), o) != fst.end() : (o != par[pi] && P.live(G.ne[pi][t]))) nx.push_back(o); } int pn = nx[rnd((int)nx.size())]; int e = -1; for (int t = 0; t < 5; t++) if (G.nb[pi][t] == pn) e = G.ne[pi][t];
    bool cl = O[pi] && isHot(P, pi) && A[pn]; for (int t = 0; t < 5; t++) { int o = G.nb[pn][t]; if (o == pi) continue; if (!A[o] || nObj(G, O, o)) cl = false; } cx.pos = nullptr; cx.note = "opening walk step " + S(i); OKT("6: p_{i-1} hot, p_i its child, its neighbors in A and not next to an object", cl); if (!cl) return; Pos Q = P; bobTake(Q, e); VC A1 = A, O1 = O, th(G.n, 0); A1[pn] = 0; O1[pn] = 1; th[pi] = 2; Cnt c1; mk(Q, A1, O1, th, c1); int p1 = calcP(G, c1); OKT("6: the step increases P by 9", p1 == from + 9);
    // no lump contains a neighbor of p_{i-1}
    F.build(Q); VI save = F.asg; bool any = false; for (int t = 0; t < 5; t++) { int o = G.nb[pi][t]; if (!Q.bare(o)) continue; if (!F.aug(o) || !F.reach(o)) any = true; F.asg = save; } OKT("6: Alice's reply cannot park anything (no lump next to p_{i-1})", !any); CNT("opening walk steps");
    int only = -1; if (single) { VI o; for (int t = 0; t < 5; t++) if (Q.live(G.ne[pi][t])) o.push_back(t); only = o[rnd((int)o.size())]; }
    for (int t = 0; t < 5; t++) { int f = G.ne[pi][t]; if (!Q.live(f) || (single && t != only)) continue; RR r; if (!doReply(Q, c1, f, pi, r)) continue; OKT("6: the direct reply parks nothing", r.L.empty()); GE("6: the direct reply costs at most 7", r.P1, p1 - 7); OKT("6: p_{i-1} stays an object, as a half", r.nc.O[pi] && isHalf(r.np, pi)); go(r.np, r.nc.A, r.nc.O, pn, i + 1, r.P1); } };
  go(P, A, O, w, 1, start);
}

int main(int argc, char** argv) {
  if (argc > 1 && argv[1][0] == 'G') { rng.seed(5); for (int g = 3; g <= 6; g++) for (int n : { 16, 24, 44, 60, 100, 130, 160, 200, 250 }) { if ((g == 5 && n < 44) || (g == 6 && n < 100) || (g == 4 && n > 100) || (g == 3 && n > 60)) continue; int ok = 0; T0 = chrono::steady_clock::now(); for (int i = 0; i < 5 && el() < 12; i++) { Graph G; ok += genGraph(n, g, G); } printf("girth>=%d n=%d ok %d/5 time %.2f s\n", g, n, ok, el()); fflush(stdout); } return 0; }
  if (argc < 4) { printf("usage: step_tests MODE(S|L|N|M|Q|O|K) SEED SECONDS [ERROR]\n"); return 1; } char mode = argv[1][0]; u64 seed = strtoull(argv[2], 0, 10); TL = atof(argv[3]); if (argc > 4) SAB = atoi(argv[4]); rng.seed(seed * 1000003ull + mode); T0 = chrono::steady_clock::now(); ffname = string("fail_") + mode + "_" + argv[2] + (SAB ? "_sab" + to_string(SAB) : "") + ".txt"; map<string, u64> gr;
  while (el() < TL) { Graph G;
    if (mode == 'S') { static const int ns[8] = { 6, 8, 10, 12, 12, 14, 14, 16 }; int n = ns[rnd(8)], g = (n >= 12 && ch(.3)) ? 4 : 3; if (!genGraph(n, g, G)) continue; gr["n=" + S(n) + " girth " + S(G.girth)]++; if (ch(.15)) noLump(G, n <= 12); for (int k = 0; k < 4 && el() < TL; k++) gameS(G); }
    else if (mode == 'L' || mode == 'N') { int g = 3 + rnd(4), n; if (g == 3) n = 12 + 2 * rnd(20); else if (g == 4) n = 16 + 2 * rnd(30); else if (g == 5) n = 44 + 2 * rnd(50); else n = 130 + 2 * rnd(60); if (mode == 'N' && g == 3 && n < 20) n += 12; if (!genGraph(n, g, G)) { CNT("graph generation failed"); continue; } gr["girth " + S(G.girth)]++; if (mode == 'L') { if (ch(.1)) noLump(G, false); for (int k = 0; k < 3 && el() < TL; k++) gameL(G); } else for (int k = 0; k < 60 && el() < TL; k++) scene(G, ch(.12)); }
    else if (mode == 'M' || mode == 'Q') { int g = mode == 'M' ? 3 + rnd(2) : 5, n = mode == 'M' ? 14 + 2 * rnd(8) : 44 + 2 * rnd(20); if (!genGraph(n, g, G)) continue; gr["girth " + S(G.girth)]++; for (int k = 0; k < 60 && el() < TL; k++) scene(G, true); }
    else if (mode == 'K') { int tn; int N = 327680 * 4 / 5 + 40 + 2 * rnd(200); if (!planted(9, N, rnd(30), G, tn)) { CNT("graph generation failed"); continue; } gr["planted radius 9, n=" + S(G.n)]++; for (int t = 0; t < 8 && el() < TL; t++) openingWalk(G, tn, 5, true); }
    else { int tn; if (ch(.75)) { int N = 66 + 2 * rnd(50); if (!planted(3, N, rnd(6), G, tn)) continue; gr["planted radius 3"]++; openingCounts(G, tn, false); for (int k = 0; k < 3; k++) openingCounts(G, tn, true); } else { int k = ch(.75) ? 1 : 2; int leaf = k == 1 ? 1280 : 5120; int N = leaf * 4 / 5 + 20 + 2 * rnd(200); if (!planted(k + 4, N, rnd(30), G, tn)) continue; gr["planted radius " + S(k + 4)]++; for (int t = 0; t < 25 && el() < TL; t++) openingWalk(G, tn, k); } }
  }
  u64 tot = 0, tf = 0; printf("mode %c seed %s time %.0f s deliberate error %d\n", mode, argv[2], el(), SAB); for (auto& g : gr) printf("  graphs %-28s %llu\n", g.first.c_str(), g.second); vector<int> o; for (auto& p : Ri) o.push_back(p.second);
  printf("CHECKS                                                                                    number   failures  min slack  equality\n"); for (int i : o) { Chk& c = R[i]; tot += c.n; tf += c.fail; if (c.boolean) printf("%-86s %9llu %9llu\n", c.name.c_str(), c.n, c.fail); else printf("%-86s %9llu %9llu %9ld %9llu\n", c.name.c_str(), c.n, c.fail, c.mins, c.tight); }
  if (!bestTxt.empty()) printf("SMALLEST EXAMPLE against the earlier draft:\n  %s\n", bestTxt.c_str());
  printf("COUNTS\n"); for (auto& c : CN) printf("  %-84s %llu\n", c.first.c_str(), c.second); printf("TOTAL checks %llu failures %llu\n", tot, tf); return tf ? 2 : 0;
}
