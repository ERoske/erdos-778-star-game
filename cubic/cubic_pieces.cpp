// cubic_pieces.cpp - the star game on cubic graphs that are not 3-connected: lists and boards of Section 10 of the text
// (the text = Star-game-cubic-graphs.pdf). It uses the solvers of cubic_star.cpp (same folder).
//
//   cubic_pieces parts OUTFILE THREADS     all parts without attack and without two diamonds in a row, and the lists F and F'
//   cubic_pieces cases PAIRS THREADS       Cases A2 and B1; PAIRS = the pairs (M, ab) made by "cubic_star lists"
//   cubic_pieces small PARTS THREADS       Lemma 8, Lemma 9 (e), Cases A3, B1 (three parallel edges), B2 and C; PARTS = OUTFILE
//
// Compile:  cl /O2 /std:c++17 /EHsc cubic_pieces.cpp      or      g++ -O2 -std=c++17 -pthread cubic_pieces.cpp -o cubic_pieces

#define main cubic_star_main
#include "cubic_star.cpp"
#undef main
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>

// ---------------------------------------------------------------------------------------------------------------------------
// A part: dots 0..n-1, inner lines e, and two outer lines L0 at dot u and L1 at dot v. It is hanging if u = v.
struct Part { int n = 0, u = 0, v = 0; std::vector<std::pair<int, int>> e; };

// A board: red sets and blue sets of free lines, at most three lines each; no line lies in more than two sets of one colour.
// So the red sets are the dots of a graph r, the blue sets the dots of a graph b, with common numbers for the lines.
static const int NONE = 39;                     // end of a line that lies in one set of a colour only; never alive
struct Board {
  int m = 0;
  std::vector<u64> red, blue;
  Graph r, b;
  int line() { return m++; }
  void both(u64 s) { red.push_back(s); blue.push_back(s); }
  void part(const Part& s, int l0, int l1) {
    std::vector<u64> at(s.n, 0);
    at[s.u] |= bit(l0); at[s.v] |= bit(l1);
    for (auto& e : s.e) { u64 l = bit(line()); at[e.first] |= l; at[e.second] |= l; }
    for (u64 x : at) both(x);
  }
  void standIn(int l0, int l1) { int i = line(), j = line(); red.push_back(bit(l0) | bit(i)); blue.push_back(bit(l1) | bit(i) | bit(j)); }   // Z
  static void make(Graph& g, const std::vector<u64>& sets, int m) {
    if (m > 60 || sets.size() > 38) { printf("board too large\n"); exit(1); }
    g.clear(40);
    g.m = m;
    for (int e = 0; e < m; e++) g.a[e] = g.b[e] = NONE;
    for (int i = 0; i < (int)sets.size(); i++) {
      g.at[i] = sets[i];
      for (u64 s = sets[i]; s; s &= s - 1) {
        int e = low(s);
        if (g.a[e] == NONE) g.a[e] = i; else if (g.b[e] == NONE) g.b[e] = i; else { printf("a line in three sets\n"); exit(1); }
      }
    }
  }
  void close() { make(r, red, m); make(b, blue, m); }
  Pos start() const { return {bit(m) - 1, bit((int)red.size()) - 1, bit((int)blue.size()) - 1}; }
};
static bool attack(Attack& t, const Board& q) { t.start(q.b); return t.win(bit(q.m) - 1, bit((int)q.blue.size()) - 1); }   // Bob moves first

// The star game on a board: the search of cubic_star.cpp with two graphs. R, B = red, blue sets that can still be completed.
struct Game {
  enum { OPEN = 0, BOB = 1, ALICE = 2 };
  static constexpr u32 INF = 1u << 30;
  struct Slot { u64 k1 = 0, k2 = 0; u32 pn = 0, dn = 0; };
  struct Child { Pos p; u64 k1, k2; u32 pn, dn; };
  const Board* q = nullptr;
  Attack red, blue;
  std::vector<Slot> tab;
  u64 mask, steps = 0;
  Game(int bits, int abits) : red(abits), blue(abits), tab(1ull << bits), mask((1ull << bits) - 1) {}
  void start(const Board& x) {
    if (x.red.size() > 32 || x.blue.size() > 32) { printf("too many sets\n"); exit(1); }
    q = &x; red.start(x.r); blue.start(x.b);
    std::fill(tab.begin(), tab.end(), Slot());
    steps = 0;
  }
  static void key(const Pos& p, bool bob, u64& k1, u64& k2) { k1 = p.fr | bit(62) | (bob ? bit(63) : 0); k2 = p.R | p.B << 32; }
  Slot* find(u64 k1, u64 k2) { u64 i = Star::hash(k1, k2); for (int j = 0; j < 4; j++) { Slot& s = tab[(i + j) & mask]; if (s.k1 == k1 && s.k2 == k2) return &s; } return nullptr; }
  void put(u64 k1, u64 k2, u32 pn, u32 dn) {
    u64 i = Star::hash(k1, k2);
    Slot* best = nullptr;
    for (int j = 0; j < 4; j++) {
      Slot& s = tab[(i + j) & mask];
      if (!s.k1 || (s.k1 == k1 && s.k2 == k2)) { best = &s; break; }
      if (s.pn && s.dn && (!best || s.pn + s.dn < best->pn + best->dn)) best = &s;
    }
    if (!best) best = &tab[(i + (steps & 3)) & mask];
    *best = {k1, k2, pn, dn};
  }
  bool play(Pos& p, int e, bool bob) const {    // true if the mover completes a set of his or her colour
    const Graph &own = bob ? q->b : q->r, &other = bob ? q->r : q->b;
    p.fr &= ~bit(e);
    (bob ? p.R : p.B) &= ~other.ends(e);
    for (u64 s = (bob ? p.B : p.R) & own.ends(e); s; s &= s - 1) if (!(p.fr & own.at[low(s)])) return true;
    return false;
  }
  u64 where(const Pos& p, int e) const { return (q->r.ends(e) & p.R) | (q->b.ends(e) & p.B) << 32; }
  // If two free lines lie in exactly the same sets, each player can answer one with the other. So these sets are deleted.
  void tidy(Pos& p) const {
    for (;;) {
      u64 keep = 0, gone = 0;
      for (int k = 0; k < 2 && !gone; k++)
        for (u64 s = k ? p.B : p.R; s && !gone; s &= s - 1) {
          u64 f = p.fr & (k ? q->b : q->r).at[low(s)], w[3];
          int c = 0;
          keep |= f;
          for (; f; f &= f - 1) w[c++] = where(p, low(f));
          for (int i = 0; i < c; i++) for (int j = 0; j < i; j++) if (w[i] == w[j]) gone = w[i];
        }
      if (!gone) { p.fr &= keep; return; }
      p.R &= ~(gone & 0xffffffffull);
      p.B &= ~(gone >> 32);
    }
  }
  int look(const Pos& p, u32& k) {              // Alice to move, no complete set yet
    k = 0;
    if (!red.win(p.fr, p.R)) return BOB;        // she can't complete a red set even if he only defends
    for (u64 t = p.fr; t; t &= t - 1) {
      Pos x = p;
      bool full = play(x, low(t), false);
      if (blue.win(x.fr, x.B)) continue;
      if (full) return ALICE;
      k++;
    }
    return k ? OPEN : BOB;
  }
  void mid(const Pos& p, bool bob, u64 k1, u64 k2, u32 tp, u32 td) {
    steps++;
    std::vector<Child> c;
    for (u64 t = p.fr; t; t &= t - 1) {
      Child x;
      x.p = p;
      bool full = play(x.p, low(t), bob);
      if (bob && full) { put(k1, k2, 0, INF); return; }
      if (!bob) {
        if (blue.win(x.p.fr, x.p.B)) continue;
        if (full) { put(k1, k2, INF, 0); return; }
      }
      tidy(x.p);
      key(x.p, !bob, x.k1, x.k2);
      bool dup = false;
      for (auto& y : c) if (y.k1 == x.k1 && y.k2 == x.k2) dup = true;
      if (dup) continue;
      if (Slot* s = find(x.k1, x.k2)) { x.pn = s->pn; x.dn = s->dn; }
      else {
        x.pn = x.dn = 1;
        if (bob) { u32 k; int r = look(x.p, k); x.pn = r == BOB ? 0 : r == ALICE ? INF : k; x.dn = r == BOB ? INF : r == ALICE ? 0 : 1; }
        put(x.k1, x.k2, x.pn, x.dn);
      }
      if (bob && !x.pn) { put(k1, k2, 0, INF); return; }
      c.push_back(x);
    }
    if (c.empty()) { put(k1, k2, 0, INF); return; }   // Alice: every answer loses. Bob: nothing left, no red set complete.
    for (;;) {
      u32 b1 = INF + 1, b2 = INF, big = 0, cnt = 0;
      size_t best = 0;
      for (size_t i = 0; i < c.size(); i++) {
        if (Slot* s = find(c[i].k1, c[i].k2)) { c[i].pn = s->pn; c[i].dn = s->dn; }
        u32 mn = bob ? c[i].pn : c[i].dn, sm = bob ? c[i].dn : c[i].pn;
        if (mn < b1) { b2 = std::min(b1, INF); b1 = mn; best = i; } else b2 = std::min(b2, mn);
        if (sm) { cnt++; big = std::max(big, sm); }
      }
      u32 mn = b1, sm = cnt ? std::min(INF, big + cnt - 1) : 0;
      if (!mn) sm = INF;
      if (!sm) mn = INF;
      u32 pn = bob ? mn : sm, dn = bob ? sm : mn;
      if (!pn || !dn || pn >= tp || dn >= td) { put(k1, k2, pn, dn); return; }
      u32 tmin = bob ? tp : td, tsum = bob ? td : tp;
      u32 nmin = std::min(tmin, b2 >= INF ? INF : b2 + 1 + b2 / 4), nsum = tsum >= INF ? INF : tsum - (cnt - 1);
      Child& x = c[best];
      mid(x.p, !bob, x.k1, x.k2, bob ? nmin : nsum, bob ? nsum : nmin);
    }
  }
  bool bobWins(Pos p, bool bobMoves) {
    tidy(p);
    if (bobMoves) { if (blue.win(p.fr, p.B)) return true; }
    else { u32 k; int r = look(p, k); if (r != OPEN) return r == BOB; }
    u64 k1, k2;
    key(p, bobMoves, k1, k2);
    if (Slot* s = find(k1, k2)) if (!s->pn || !s->dn) return !s->pn;
    mid(p, bobMoves, k1, k2, INF, INF);
    return !find(k1, k2)->pn;
  }
};
static void parallel(int threads, size_t n, const std::function<void(size_t, int)>& f) {
  std::atomic<size_t> next{0};
  std::vector<std::thread> T;
  for (int t = 0; t < threads; t++) T.emplace_back([&, t] { for (size_t i; (i = next++) < n;) f(i, t); });
  for (auto& t : T) t.join();
}

// ---------------------------------------------------------------------------------------------------------------------------
// The list of all parts without attack and without two diamonds in a row (9.3).
static std::string code(const Part& s) {        // canonical form; L0 and L1 are joined to one line, or to a loop if u = v
  Canon c;
  int d[40] = {0};
  c.n = s.n;
  c.have = false;
  for (auto& e : s.e) { c.nb[e.first][d[e.first]++] = e.second; c.nb[e.second][d[e.second]++] = e.first; }
  bool hang = s.u == s.v;
  int w = hang ? c.nb[s.u][0] : s.v;
  c.nb[s.u][d[s.u]++] = s.v; c.nb[s.v][d[s.v]++] = s.u;
  for (int t = 0; t < (hang ? 1 : 2); t++) {
    for (int v = 0; v < s.n; v++) c.lab[v] = -1;
    c.ord[0] = t ? w : s.u; c.ord[1] = t ? s.u : w;
    c.lab[c.ord[0]] = 0; c.lab[c.ord[1]] = 1;
    c.go(0, 2, false);
  }
  return std::string((char*)c.best, 3 * s.n) + (hang ? 'h' : 'p');
}
static Part uncode(const std::string& s) {
  Part r;
  r.n = (int)s.size() / 3;
  bool hang = s.back() == 'h', closing = hang;
  r.v = hang ? 0 : 1;
  for (int v = 0; v < r.n; v++) for (int i = 0; i < 3; i++) { int w = s[3 * v + i]; if (w == 1 && !v && !closing) { closing = true; continue; } if (w > v) r.e.push_back({v, w}); }
  return r;
}
struct Diamond { int s, t, os, ot; };           // its ends s, t and their outer neighbours (-1, -2: beyond L0, L1)
static std::vector<Diamond> diamonds(const Part& p, std::vector<std::vector<int>>& nb) {
  nb.assign(p.n, {});
  for (auto& e : p.e) { nb[e.first].push_back(e.second); nb[e.second].push_back(e.first); }
  nb[p.u].push_back(-1); nb[p.v].push_back(-2);
  auto adj = [&](int x, int y) { return std::count(nb[x].begin(), nb[x].end(), y) > 0; };
  std::vector<Diamond> r;
  for (auto& e : p.e) {
    std::vector<int> c;
    for (int x : nb[e.first]) if (x >= 0 && x != e.second && adj(x, e.second)) c.push_back(x);
    if (c.size() < 2 || adj(c[0], c[1])) continue;
    Diamond d = {c[0], c[1], 0, 0};
    for (int x : nb[d.s]) if (x != e.first && x != e.second) d.os = x;
    for (int x : nb[d.t]) if (x != e.first && x != e.second) d.ot = x;
    r.push_back(d);
  }
  return r;
}
static bool twoInARow(const Part& p) {
  std::vector<std::vector<int>> nb;
  auto D = diamonds(p, nb);
  for (auto& a : D) for (auto& b : D) if (a.s != b.s && (a.os == b.s || a.os == b.t || a.ot == b.s || a.ot == b.t)) return true;
  return false;
}
static bool hasRemovable(const Part& p, bool same) {   // same: both outer lines end at one dot; otherwise at two dots that are not adjacent
  std::vector<std::vector<int>> nb;
  for (auto& d : diamonds(p, nb)) {
    int x = d.os, y = d.ot;
    if (x < 0 && y < 0) { if (!same) return true; continue; }
    if (x < 0) std::swap(x, y);
    if (y < 0) { bool next = false; for (int z : nb[x]) next |= z < 0; if (!(same && next)) return true; continue; }
    if (x != y && !std::count(nb[x].begin(), nb[x].end(), y)) return true;
  }
  return false;
}
static Part diamondInFront(const Part& s, bool atV) {
  Part r = s;
  int a = s.n;
  r.n += 4;
  for (auto e : {std::make_pair(a, a + 1), {a, a + 2}, {a + 1, a + 2}, {a + 1, a + 3}, {a + 2, a + 3}}) r.e.push_back(e);
  r.e.push_back({a + 3, atV ? s.v : s.u});
  (atV ? r.v : r.u) = a;
  return r;
}
static Part blowUp(const Part& s, bool atV) {   // the end dot x becomes a triangle x, y, z; the outer line goes to z
  Part r = s;
  int x = atV ? s.v : s.u, y = s.n, z = s.n + 1;
  r.n += 2;
  for (auto& e : r.e) { if (e.first == x) { e.first = y; break; } if (e.second == x) { e.second = y; break; } }
  r.e.push_back({x, y}); r.e.push_back({x, z}); r.e.push_back({y, z});
  (atV ? r.v : r.u) = z;
  return r;
}
static void smallGraphs(int n, int cnt, std::vector<std::vector<int>>& nb, std::set<std::string>& out) {   // every connected cubic graph on n dots, minus a line that is no bridge
  int v = 0;
  while (v < cnt && nb[v].size() == 3) v++;
  if (v == cnt) {
    if (cnt < n) return;
    for (int x = 0; x < n; x++) for (int y : nb[x]) if (x < y) {
      Part p;
      p.n = n; p.u = x; p.v = y;
      for (int a = 0; a < n; a++) for (int b : nb[a]) if (a < b && !(a == x && b == y)) p.e.push_back({a, b});
      std::vector<int> comp(n);
      for (int a = 0; a < n; a++) comp[a] = a;
      for (int k = 0; k < n; k++) for (auto& e : p.e) comp[e.first] = comp[e.second] = std::min(comp[e.first], comp[e.second]);
      if (std::count(comp.begin(), comp.end(), 0) == n) out.insert(code(p));
    }
    return;
  }
  for (int w = std::max(v + 1, nb[v].empty() ? 0 : std::max(v, nb[v].back()) + 1); w <= cnt && w < n; w++) {
    if (w < cnt && nb[w].size() == 3) continue;
    if (w == cnt) nb[w].clear();
    nb[v].push_back(w); nb[w].push_back(v);
    smallGraphs(n, std::max(cnt, w + 1), nb, out);
    nb[v].pop_back(); nb[w].pop_back();
  }
}
static int parts(const char* out, int threads) {
  std::map<int, std::vector<Part>> F;
  std::ofstream o(out);
  int total = 0, zero = 0;
  std::map<int, int> cF, cS;
  for (int n = 4; zero < 4; n += 2) {
    std::set<std::string> cand;
    auto add = [&](const Part& p) { cand.insert(code(p)); };
    if (n <= 10) { std::vector<std::vector<int>> nb(n); smallGraphs(n, 1, nb, cand); }
    for (auto& s : F[n - 2]) {
      int a = s.n, b = a + 1;
      Part r = s;
      r.n += 2; r.e.push_back({s.u, a}); r.e.push_back({s.v, b}); r.e.push_back({a, b}); r.u = a; r.v = b;
      add(r);                                                                                       // u and v adjacent
      if (s.u == s.v) continue;
      r = s;
      r.n += 2; r.e.push_back({s.u, a}); r.e.push_back({s.v, a}); r.e.push_back({a, b}); r.u = r.v = b;
      add(r);                                                                                       // u = v
      if (n > 10) { add(blowUp(s, false)); add(blowUp(s, true)); }
    }
    if (n > 10) {
      for (auto& s : F[n - 4]) {
        int x = s.n, y = x + 1, u = x + 2, v = x + 3;
        Part r = s;
        r.n += 4; r.u = u; r.v = v;
        for (auto e : {std::make_pair(s.u, x), {s.v, y}, {u, x}, {u, y}, {v, x}, {v, y}}) r.e.push_back(e);
        add(r);                                                                                     // u and v have the same inner neighbours
        add(diamondInFront(s, false)); add(diamondInFront(s, true));
      }
      for (auto& s : F[n - 6]) for (int k = 0; k < 2; k++) add(blowUp(diamondInFront(s, k), k));    // diamond with a blown-up end
      if (n == 14 || n == 18) {                                                                     // u and v on two lines of a ring of 3 or 4 diamonds
        std::vector<std::pair<int, int>> E;
        for (int a = 0; a < n - 2; a += 4) for (auto e : {std::make_pair(a, a + 1), {a, a + 2}, {a + 1, a + 2}, {a + 1, a + 3}, {a + 2, a + 3}, {a + 3, (a + 4) % (n - 2)}}) E.push_back(e);
        for (size_t i = 0; i < E.size(); i++) for (size_t j = 0; j < i; j++) {
          Part r;
          r.n = n; r.u = n - 2; r.v = n - 1;
          for (size_t k = 0; k < E.size(); k++) if (k != i && k != j) r.e.push_back(E[k]);
          for (int x : {E[i].first, E[i].second}) r.e.push_back({x, r.u});
          for (int x : {E[j].first, E[j].second}) r.e.push_back({x, r.v});
          add(r);
        }
      }
    }
    std::vector<std::string> L(cand.begin(), cand.end());
    std::vector<char> keep(L.size(), 0);
    std::vector<Attack> A(threads, Attack(20));
    parallel(threads, L.size(), [&](size_t i, int t) {
      Part p = uncode(L[i]);
      if (twoInARow(p)) return;
      Board q;
      int l0 = q.line(), l1 = q.line();
      q.part(p, l0, l1);
      q.close();
      keep[i] = !attack(A[t], q);
    });
    for (size_t i = 0; i < L.size(); i++) if (keep[i]) {
      Part p = uncode(L[i]);
      F[n].push_back(p);
      bool inF = !hasRemovable(p, false), inS = p.u != p.v && !hasRemovable(p, true);
      cF[n] += inF; cS[n] += inS;
      o << p.n << " ; " << p.u << " " << p.v << " ;";
      for (auto& e : p.e) o << " " << e.first << "-" << e.second;
      o << " ; " << (inF ? "F " : "") << (inS ? "F'" : "") << "\n";
    }
    total += (int)F[n].size();
    zero = F[n].empty() ? zero + 1 : 0;
    printf("n = %2d: %6zu candidates, %4zu parts, %3d in F, %3d in F'\n", n, L.size(), F[n].size(), cF[n], cS[n]);
    fflush(stdout);
  }
  int a = 0, b = 0;
  for (auto& k : cF) a += k.second;
  for (auto& k : cS) b += k.second;
  printf("total: %d parts, F %d, F' %d\n", total, a, b);
  return 0;
}

// ---------------------------------------------------------------------------------------------------------------------------
// Cases A2 and B1. Kind 0: the line 0-1 of M is Alice's red line ab. Kinds 1 and 2: the line 0-1 is by, which is not a line of
// G; b has a red line, y has one more line l1, which is free (kind 1, for the attack) or blue (kind 2, the board B(C)).
// sub[k]: line k of M is plain (0) or replaced by the hanging part U (1) or by Z, with L0 at its first (2) or second (3) end.
static Part partU() { Part p; p.n = 6; p.u = p.v = 0; p.e = {{0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}}; return p; }
static Board core(const std::vector<std::pair<int, int>>& M, int n, int kind, int b, const std::vector<int>& sub) {
  Board q;
  std::vector<u64> at(n, 0);
  for (size_t k = 0; k < M.size(); k++) {
    int l0 = q.line(), l1 = sub[k] ? q.line() : l0;
    at[M[k].first] |= bit(l0); at[M[k].second] |= bit(l1);
    if (sub[k] == 1) q.part(partU(), l0, l1);
    if (sub[k] == 2) q.standIn(l0, l1);
    if (sub[k] == 3) q.standIn(l1, l0);
  }
  for (int v = 0; v < n; v++) {
    if (v > 1) q.both(at[v]);
    else if (!kind || v == b) q.red.push_back(at[v]);
    else if (kind == 1) q.both(at[v] | bit(q.line()));
    else { q.blue.push_back(at[v]); q.red.push_back(at[v] | bit(q.line())); }
  }
  q.close();
  return q;
}
static int cases(const char* file, int threads) {
  std::ifstream in(file);
  std::string l;
  struct Row { long pairs = 0, a1 = 0, a2 = 0, aWon = 0, b0 = 0, b1 = 0, b2 = 0, bWon = 0; };
  struct Job { int n; std::vector<std::pair<int, int>> M; };
  std::vector<Job> J;
  while (std::getline(in, l)) {
    std::istringstream is(l);
    Job j;
    int w;
    if (!(is >> j.n)) continue;
    for (int v = 0; v < j.n; v++) for (int i = 0; i < 3; i++) { is >> w; if (w > v && !(v == 0 && w == 1)) j.M.push_back({v, w}); }
    J.push_back(j);
  }
  std::reverse(J.begin(), J.end());
  std::map<int, Row> R;
  std::mutex mu;
  std::vector<Attack> A(threads, Attack(20));
  std::vector<Game> G(threads, Game(20, 18));
  double t0 = now();
  parallel(threads, J.size(), [&](size_t i, int t) {
    const Job& j = J[i];
    Row r;
    r.pairs = 1;
    for (int way = 0; way < 3; way++) {         // way 0: Case A2; ways 1, 2: Case B1 with b = 0 or 1
      int kind = way ? 1 : 0, b = way - 1;
      std::vector<int> sub(j.M.size(), 0);
      bool none = !attack(A[t], core(j.M, j.n, kind, b, sub));
      if (!way && !none) { printf("a pair with an attack in the lists\n"); exit(1); }
      if (!none) continue;
      auto game = [&]() { Board q = core(j.M, j.n, way ? 2 : 0, b, sub); G[t].start(q); return G[t].bobWins(q.start(), !way); };
      if (way) { r.b0++; r.bWon += game(); }
      std::vector<int> open;
      for (size_t k = 0; k < sub.size(); k++) { sub[k] = 1; if (!attack(A[t], core(j.M, j.n, kind, b, sub))) open.push_back((int)k); sub[k] = 0; }
      for (int k : open) {
        for (int h : open) if (h < k) { sub[k] = sub[h] = 1; if (!attack(A[t], core(j.M, j.n, kind, b, sub))) (way ? r.b2 : r.a2)++; sub[h] = sub[k] = 0; }
        bool won = false;
        for (int o = 2; o < 4 && !won; o++) { sub[k] = o; won = game(); }
        sub[k] = 0;
        (way ? r.b1 : r.a1)++; (way ? r.bWon : r.aWon) += won;
      }
    }
    std::lock_guard<std::mutex> g(mu);
    for (Row* x : {&R[j.n], &R[99]}) { x->pairs += r.pairs; x->a1 += r.a1; x->a2 += r.a2; x->aWon += r.aWon; x->b0 += r.b0; x->b1 += r.b1; x->b2 += r.b2; x->bWon += r.bWon; }
  });
  printf("   n   pairs | Case A2 without attack: U on one line, on two, games won | Case B1 without attack: plain, U on one line, on two, games won\n");
  for (auto& k : R) printf("%4s  %6ld | %6ld %4ld %6ld | %6ld %5ld %4ld %6ld\n", k.first == 99 ? "all" : std::to_string(k.first).c_str(), k.second.pairs, k.second.a1, k.second.a2, k.second.aWon, k.second.b0, k.second.b1, k.second.b2, k.second.bWon);
  printf("%.0f s\n", now() - t0);
  return 0;
}

// ---------------------------------------------------------------------------------------------------------------------------
// Small boards.
static Part partE8() { Part p; p.n = 8; p.u = 6; p.v = 7; p.e = {{0, 1}, {0, 3}, {0, 6}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {4, 5}, {5, 7}, {6, 7}}; return p; }
static void addK(Board& q, const Part& s) { int l0 = q.line(), l1 = q.line(); q.part(s, l0, l1); q.red.push_back(bit(l0) | bit(l1)); }
static const char* who(bool bob) { return bob ? "Bob" : "Alice"; }

// Case C: is E8, with the dot w and the bridge z in front of it, safe? Line 0 = z. The line i is not on the board.
struct Safe {
  Board q;
  Game G{16, 14};
  std::map<std::vector<u64>, bool> memo;
  int count = 0;
  Safe() {
    int z = q.line(), l0 = q.line(), l1 = q.line();
    q.both(bit(z) | bit(l0) | bit(l1));
    q.part(partE8(), l0, l1);
    q.close();
    G.start(q);
  }
  bool second(const Pos& p) { return G.bobWins(p, false); }
  // (1): z is red, Bob to move. He takes i at once and wins the rest as second player, or he first makes a move here after which
  // he could force a blue set if she did not answer here; then the same must hold after each of her answers.
  bool one(const Pos& p) {
    std::vector<u64> k = {p.fr, p.R, p.B, 1};
    auto it = memo.find(k);
    if (it != memo.end()) return it->second;
    bool ok = second(p);
    for (u64 t = p.fr; t && !ok; t &= t - 1) {
      Pos x = p;
      if (G.play(x, low(t), true)) { ok = true; break; }
      if (!G.blue.win(x.fr, x.B)) continue;
      bool all = true;
      for (u64 u = x.fr; u && all; u &= u - 1) {
        Pos y = x;
        bool full = G.play(y, low(u), false);
        all = G.blue.win(y.fr, y.B) || (!full && one(y));
      }
      ok = all;
    }
    return memo[k] = ok;
  }
  bool safe(const Pos& p) {                     // z and i free, Alice to move
    std::vector<u64> k = {p.fr, p.R, p.B};
    auto it = memo.find(k);
    if (it != memo.end()) return it->second;
    count++;
    Pos x = p, y = p;
    G.play(x, 0, false);
    bool ok = one(x);
    if (ok) ok = G.play(y, 0, true) || second(y);           // (2)
    for (u64 t = p.fr & ~1ull; t && ok; t &= t - 1) {       // (3)
      Pos a = p;
      if (G.play(a, low(t), false)) { ok = G.blue.win(a.fr, a.B); continue; }
      bool found = second(a);                               // he takes i
      for (u64 u = a.fr; u && !found; u &= u - 1) { Pos c = a; found = G.play(c, low(u), true) || (low(u) ? safe(c) : second(c)); }
      ok = found;
    }
    return memo[k] = ok;
  }
};
static int small(const char* file, int threads) {
  Attack A(18);
  Game G(18, 16);
  printf("Lemma 8, Bob has an attack:");
  for (int k = 0; k < 3; k++) {
    Board q;
    Part U = partU(), K = U;                     // K = U without its end dot
    int k1 = q.line(), k2 = q.line();
    K.n = 5; K.u = 0; K.e.clear();
    for (auto& e : U.e) if (e.first) K.e.push_back({e.first - 1, e.second - 1});
    for (int l : {k1, k2}) {
      std::vector<u64> at(5, 0);
      at[0] = bit(l);
      for (auto& e : K.e) { u64 x = bit(q.line()); at[e.first] |= x; at[e.second] |= x; }
      for (u64 x : at) q.both(x);
    }
    if (k == 0) q.both(bit(k1) | bit(k2) | bit(q.line()));
    if (k == 1) { int c = q.line(); q.both(bit(k1) | bit(c) | bit(q.line())); q.both(bit(k2) | bit(c) | bit(q.line())); }
    if (k == 2) { int c = q.line(), d = q.line(); q.both(bit(k1) | bit(c) | bit(q.line())); q.both(bit(k2) | bit(d) | bit(q.line())); q.both(bit(c) | bit(d) | bit(q.line())); }
    q.close();
    printf(" %s", attack(A, q) ? "yes" : "NO");
  }
  printf("\nCase A3, Z and Z, Bob moves first, four ways:");
  for (int k = 0; k < 4; k++) {
    Board q;
    int a = q.line(), b = q.line(), c = q.line(), d = q.line();     // a, c at the dot a; b, d at the dot b
    k & 1 ? q.standIn(b, a) : q.standIn(a, b);
    k & 2 ? q.standIn(d, c) : q.standIn(c, d);
    q.red.push_back(bit(a) | bit(c)); q.red.push_back(bit(b) | bit(d));
    q.close(); G.start(q);
    printf(" %s", who(G.bobWins(q.start(), true)));
  }
  printf("\nCase B1, three parallel edges, Alice moves first (L0 of Z at b or y):");
  for (int k = 0; k < 6; k++) {                 // k < 2: an edge and Z; otherwise Z and Z
    Board q;
    int a = q.line(), b = k < 2 ? a : q.line(), c = q.line(), d = q.line();   // a, c at b; b, d at y
    if (k >= 2) (k & 2) ? q.standIn(a, b) : q.standIn(b, a);
    (k & 1) ? q.standIn(d, c) : q.standIn(c, d);
    q.red.push_back(bit(a) | bit(c)); q.blue.push_back(bit(b) | bit(d)); q.red.push_back(bit(b) | bit(d) | bit(q.line()));
    q.close(); G.start(q);
    printf(" %s%s:%s", k < 2 ? "edge+Z" : (k & 2) ? "Zb+Z" : "Zy+Z", (k & 1) ? "y" : "b", who(G.bobWins(q.start(), false)));
  }
  {
    Board q;
    int z = q.line(), i = q.line(), l0 = q.line(), l1 = q.line();
    q.red.push_back(bit(z) | bit(i)); q.both(bit(z) | bit(l0) | bit(l1)); q.part(partE8(), l0, l1);
    q.close(); G.start(q);
    printf("\nCase B2, w with E8, Alice moves first: %s\n", who(G.bobWins(q.start(), false)));
  }
  std::ifstream in(file);
  std::string l;
  std::vector<Part> P;
  while (std::getline(in, l)) if (l.find("F'") != std::string::npos) {
    Part p;
    std::istringstream is(l);
    char c;
    int x, y;
    is >> p.n >> c >> p.u >> p.v >> c;
    std::string w;
    while (is >> w && w != ";") { sscanf(w.c_str(), "%d-%d", &x, &y); p.e.push_back({x, y}); }
    P.push_back(p);
  }
  std::vector<char> won(P.size(), 0);
  std::vector<Game> GG(threads, Game(20, 16));
  parallel(threads, P.size(), [&](size_t i, int t) { Board q; addK(q, P[i]); q.close(); GG[t].start(q); won[i] = GG[t].bobWins(q.start(), false); });
  printf("Lemma 9 (e), K(S), Alice moves first: %zu parts, Bob wins %d;", P.size(), (int)std::count(won.begin(), won.end(), 1));
  for (size_t i = 0; i < P.size(); i++) if (!won[i]) printf(" Alice wins with %s", code(P[i]) == code(partE8()) ? "E8" : "ANOTHER PART");
  for (int k = 1; k < 3; k++) {
    Board q;
    for (int i = 0; i < k; i++) addK(q, partE8());
    q.close(); G.start(q);
    printf("\nK(E8), %d time(s), Bob moves first: %s", k, who(G.bobWins(q.start(), true)));
  }
  Safe s;
  bool ok = s.safe(s.q.start());
  printf("\nCase C, E8 is safe: %s (%d positions)\n", ok ? "yes" : "NO", s.count);
  return 0;
}

#ifndef NO_PIECES_MAIN                          // cubic_swap.cpp includes this file
int main(int argc, char** argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  if (mode == "parts" && argc > 3) return parts(argv[2], atoi(argv[3]));
  if (mode == "cases" && argc > 3) return cases(argv[2], atoi(argv[3]));
  if (mode == "small" && argc > 3) return small(argv[2], atoi(argv[3]));
  printf("usage: cubic_pieces parts OUTFILE THREADS | cases PAIRS THREADS | small PARTS THREADS\n");
  return 1;
}
#endif
