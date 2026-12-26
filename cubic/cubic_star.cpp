// cubic_star.cpp - the star game on 3-connected cubic graphs
// (Erdos Problem #778; Conjecture 7 of Cambie and Provoost, arXiv 2505.03497, for graphs with 3 lines at every dot)
//
// Alice (red, first) and Bob (blue) take the lines of a cubic graph in turn until none is left. On a cubic graph Alice wins
// the star game exactly when at the end there is a red claw (a dot with three red lines) and no blue claw.
// The proofs behind this program are in Star-game-cubic-graphs.pdf ("the text"; it says vertex and edge for dot and line).
//
// Fail(n) = all pairs (M, ab), up to isomorphism, with M a 3-connected cubic graph on n dots and ab a line of M, such that Bob
// can NOT force a blue claw after Alice's first line ab. For every other first line Bob wins. The pairs in the lists are then
// solved one by one as star games.
//
//   cubic_star test  SEED SECONDS             both solvers against plain full searches on small random cubic graphs
//   cubic_star lists NMAX THREADS OUTFILE     Fail(4), Fail(6), ..., Fail(NMAX), from scratch
//   cubic_star direct NMAX THREADS FILE       all 3-connected cubic graphs up to NMAX dots, without any reduction: can the first
//                                             player force a claw, and do the failing pairs agree with the lists in FILE?
//   cubic_star same   FILE1 FILE2             do two files hold the same pairs, up to isomorphism?
//   cubic_star star  FILE N THREADS [BITS]    the star game for every pair with N dots in FILE, then Bob's strategy is replayed
//
// With "plain" before the mode two shortcuts of the attack solver, (P5) and (P6) below, are switched off (slow, for checks).
//
// A pair is one line of text: n, then the three neighbours of dot 0, of dot 1, ...; the line ab is always 0-1.
// Compile:  cl /O2 /std:c++17 /EHsc cubic_star.cpp      or      g++ -O2 -std=c++17 -pthread cubic_star.cpp -o cubic_star

#ifdef _MSC_VER
#define _CRT_SECURE_NO_WARNINGS
#endif
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
static inline int popc(uint64_t x) { return (int)__popcnt64(x); }
static inline int low(uint64_t x) { unsigned long i; _BitScanForward64(&i, x); return (int)i; }
#else
static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int low(uint64_t x) { return __builtin_ctzll(x); }
#endif
typedef uint64_t u64;
typedef uint32_t u32;
static inline u64 bit(int i) { return 1ull << i; }
static double now() { using namespace std::chrono; return duration<double>(steady_clock::now().time_since_epoch()).count(); }

struct Graph {                                  // up to 40 dots and 60 lines, no double lines
  int n = 0, m = 0, a[60], b[60];
  u64 at[40];                                   // at[v] = the lines at dot v
  void clear(int dots) { n = dots; m = 0; memset(at, 0, sizeof at); }
  void line(int x, int y) { a[m] = x; b[m] = y; at[x] |= bit(m); at[y] |= bit(m); m++; }
  int other(int e, int v) const { return a[e] ^ b[e] ^ v; }
  u64 ends(int e) const { return bit(a[e]) | bit(b[e]); }
  int find(int x, int y) const { u64 c = at[x] & at[y]; return c ? low(c) : -1; }
  u64 lines() const { return bit(m) - 1; }
  u64 dots() const { return bit(n) - 1; }
};

// ---------------------------------------------------------------------------------------------------------------------------
// The pure attack: the Maker wants all three lines at some dot, the Breaker wants to stop that, nothing else counts.
// fr = free lines, al = dots without a Breaker line ("alive"). An alive dot with k free lines has 3-k Maker lines.
// Exact search. The only shortcuts:
//  (P1) an alive dot with two free lines that lead to dots that are not alive is harmless: the Breaker keeps the two as a pair;
//  (P2) parts that are not joined by a free line between alive dots are separate games: the Breaker answers in the same part;
//  (P3) a part with k dots, c independent cycles, h dots with a Maker line has 2k+1-h-c lines; if h+c <= 1, the same holds
//       for all its subparts, so by Hall's theorem every dot can own two free lines of its own: the Breaker pairs them;
//  (P4) two dots with one Maker line each in one part, Maker to move: he wins. He walks along a shortest path from one to the
//       other; every step is a threat at the dot he leaves, and the last step makes two threats.
// Two more shortcuts are used unless the program is started with "plain" as its first word:
//  (P5) a line from an alive dot v to a dot that is not alive is not needed while v has a free line to an alive dot (Lemma 2);
//  (P6) if c + 2h <= 3 in every part, the Breaker holds (Lemma 6; it contains (P3)).
static bool plainMode = false;
struct Attack {
  struct Slot { u64 fr = 0, al = 0; u32 stamp = 0; bool win = false; };
  const Graph* g = nullptr;
  std::vector<Slot> tab;
  int shift;
  u32 stamp = 0;
  explicit Attack(int bits) : tab(1ull << bits), shift(64 - bits) {}
  void start(const Graph& h) { g = &h; stamp++; }

  bool win(u64 fr, u64 al) {                    // Maker to move: can he force a claw?
    for (;;) {
      u64 drop = 0;
      for (u64 s = al; s; s &= s - 1) {
        int v = low(s), out = 0;
        u64 f = fr & g->at[v];
        if (!(f & (f - 1))) return true;        // at most one line missing
        for (; f; f &= f - 1) if (!(al >> g->other(low(f), v) & 1)) out++;
        if (out >= 2) drop |= bit(v);           // (P1)
      }
      if (!drop) break;
      al &= ~drop;
    }
    for (u64 left = al; left;) {                // (P2)
      u64 part = left & (~left + 1), todo = part, lines = 0;
      int hot = 0, inner = 0;
      while (todo) {
        int v = low(todo);
        todo &= todo - 1;
        u64 f = fr & g->at[v];
        lines |= f;
        if (popc(f) == 2) hot++;
        for (; f; f &= f - 1) {
          int w = g->other(low(f), v);
          if (!(al >> w & 1)) continue;
          inner++;
          if (!(part >> w & 1)) { part |= bit(w); todo |= bit(w); }
        }
      }
      left &= ~part;
      if (hot >= 2) return true;                // (P4)
      int c = inner / 2 - popc(part) + 1;
      if (c + hot <= 1) continue;               // (P3)
      if (!plainMode && c + 2 * hot <= 3) continue;   // (P6)
      if (search(lines, part)) return true;
    }
    return false;
  }

  bool idle(u64 fr, u64 al, int e) const {      // (P5): only the end v is alive, and v has a free line to another alive dot
    u64 one = al & g->ends(e);
    if (plainMode || !one || (one & (one - 1))) return false;
    int v = low(one);
    for (u64 f = fr & g->at[v] & ~bit(e); f; f &= f - 1) if (al >> g->other(low(f), v) & 1) return true;
    return false;
  }
  bool search(u64 fr, u64 al) {                 // the same for one part, all Maker moves
    u64 h = fr * 0x9E3779B97F4A7C15ull ^ (al + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full;
    h = (h ^ h >> 31) * 0xD6E8FEB86659FD93ull;
    Slot& s = tab[h >> shift];
    if (s.stamp == stamp && s.fr == fr && s.al == al) return s.win;
    u64 first = 0;
    for (u64 d = al; d; d &= d - 1) { u64 f = fr & g->at[low(d)]; if (popc(f) == 2) first |= f; }
    bool res = false;
    for (u64 t = first; t && !res; t &= t - 1) if (!idle(fr, al, low(t))) res = !hold(fr & ~bit(low(t)), al);
    if (!res) {                                 // the other lines, richest surroundings first (the order is only a matter of speed)
      int near1[40], near2[40], cnt = 0;
      std::pair<int, int> ord[60];
      for (u64 d = al; d; d &= d - 1) { int v = low(d), k = 0; for (u64 f = fr & g->at[v]; f; f &= f - 1) k += al >> g->other(low(f), v) & 1; near1[v] = k; }
      for (u64 d = al; d; d &= d - 1) { int v = low(d), k = 0; for (u64 f = fr & g->at[v]; f; f &= f - 1) { int w = g->other(low(f), v); if (al >> w & 1) k += near1[w]; } near2[v] = k; }
      for (u64 t = fr & ~first; t; t &= t - 1) {
        int e = low(t), k = 0;
        if (idle(fr, al, e)) continue;
        for (u64 v = al & g->ends(e); v; v &= v - 1) k += near2[low(v)];
        ord[cnt++] = {-k, e};
      }
      std::sort(ord, ord + cnt);
      for (int i = 0; i < cnt && !res; i++) res = !hold(fr & ~bit(ord[i].second), al);
    }
    s.fr = fr; s.al = al; s.stamp = stamp; s.win = res;
    return res;
  }

  bool hold(u64 fr, u64 al) {                   // Breaker to move: can he stop every claw?
    u64 threat = 0, hot = 0, all = 0;
    for (u64 s = al; s; s &= s - 1) {
      u64 f = fr & g->at[low(s)];
      if (!f) return false;
      if (!(f & (f - 1))) threat |= f; else if (popc(f) == 2) hot |= f;
      all |= f;
    }
    if (threat & (threat - 1)) return false;
    if (threat) return !win(fr & ~threat, al & ~g->ends(low(threat)));
    for (int pass = 0; pass < 2; pass++)
      for (u64 t = pass ? all & ~hot : hot; t; t &= t - 1) {
        int e = low(t);
        if (idle(fr, al, e)) continue;
        if (!win(fr & ~bit(e), al & ~g->ends(e))) return true;
      }
    return !all;
  }
};

// ---------------------------------------------------------------------------------------------------------------------------
// The star game. R = dots without a blue line (a red claw is still possible there), B = dots without a red line.
// Proof-number search (weak version: largest number plus count of the others, so nothing can overflow), exact keys.
struct Pos { u64 fr, R, B; };
struct Star {
  enum { OPEN = 0, BOB = 1, ALICE = 2 };
  static constexpr u32 INF = 1u << 30;
  struct Slot { u64 k1 = 0, k2 = 0; u32 pn = 0, dn = 0; };
  struct Child { Pos p; u64 k1, k2; u32 pn, dn; };
  struct KeyHash { size_t operator()(const std::pair<u64, u64>& k) const { return (size_t)hash(k.first, k.second); } };
  const Graph* g = nullptr;
  Attack att;
  std::vector<Slot> tab;
  u64 mask, steps = 0, limit = ~0ull;
  bool over = false;
  Star(int bits, int abits) : att(abits), tab(1ull << bits), mask((1ull << bits) - 1) {}
  void start(const Graph& h) { g = &h; att.start(h); std::fill(tab.begin(), tab.end(), Slot()); steps = 0; over = false; }

  static u64 hash(u64 x, u64 y) { u64 h = x * 0x9E3779B97F4A7C15ull ^ (y + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full; return (h ^ h >> 29) * 0xD6E8FEB86659FD93ull >> 20; }
  static void key(const Pos& p, bool bob, u64& k1, u64& k2) { k1 = p.fr | bit(62) | (bob ? bit(63) : 0); k2 = p.R | p.B << 32; }   // n <= 32
  Slot* find(u64 k1, u64 k2) { u64 i = hash(k1, k2); for (int j = 0; j < 4; j++) { Slot& s = tab[(i + j) & mask]; if (s.k1 == k1 && s.k2 == k2) return &s; } return nullptr; }
  void put(u64 k1, u64 k2, u32 pn, u32 dn) {
    u64 i = hash(k1, k2);
    Slot* best = nullptr;
    for (int j = 0; j < 4; j++) {
      Slot& s = tab[(i + j) & mask];
      if (!s.k1 || (s.k1 == k1 && s.k2 == k2)) { best = &s; break; }
      bool solved = !s.pn || !s.dn;
      if (!solved && (!best || s.pn + s.dn < best->pn + best->dn)) best = &s;
    }
    if (!best) best = &tab[(i + (steps & 3)) & mask];
    best->k1 = k1; best->k2 = k2; best->pn = pn; best->dn = dn;
  }

  bool play(Pos& p, int e, bool bob) const {    // true if the mover completes a claw
    p.fr &= ~bit(e);
    u64 v = g->ends(e);
    (bob ? p.R : p.B) &= ~v;
    for (u64 own = (bob ? p.B : p.R) & v; own; own &= own - 1) if (!(p.fr & g->at[low(own)])) return true;
    return false;
  }
  void tidy(Pos& p) const {                     // (P1) for both players, then lines without any live end are dropped
    for (bool again = true; again;) {
      again = false;
      u64 live = p.R | p.B;
      for (u64 s = live; s; s &= s - 1) {
        int v = low(s), out = 0;
        for (u64 f = p.fr & g->at[v]; f; f &= f - 1) if (!(live >> g->other(low(f), v) & 1)) out++;
        if (out >= 2) { p.R &= ~bit(v); p.B &= ~bit(v); live &= ~bit(v); again = true; }
      }
    }
    u64 keep = 0;
    for (u64 s = p.R | p.B; s; s &= s - 1) keep |= g->at[low(s)];
    p.fr &= keep;
  }
  // Alice to move, no claw yet. k = number of her lines after which Bob has no winning pure attack.
  int look(const Pos& p, u32& k) {
    k = 0;
    if (!att.win(p.fr, p.R)) return BOB;        // she can't force a red claw even if he only defends
    for (u64 t = p.fr; t; t &= t - 1) {
      Pos q = p;
      bool claw = play(q, low(t), false);
      if (att.win(q.fr, q.B)) continue;
      if (claw) return ALICE;                   // a red claw, and Bob can't get a blue one any more
      k++;
    }
    return k ? OPEN : BOB;
  }

  void mid(const Pos& p, bool bob, u64 k1, u64 k2, u32 tp, u32 td) {
    if (++steps > limit) { over = true; return; }
    std::vector<Child> c;
    for (u64 t = p.fr; t; t &= t - 1) {
      Child x;
      x.p = p;
      bool claw = play(x.p, low(t), bob);
      if (bob && claw) { put(k1, k2, 0, INF); return; }
      if (!bob) {
        if (att.win(x.p.fr, x.p.B)) continue;   // this answer does not stop his attack
        if (claw) { put(k1, k2, INF, 0); return; }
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
    if (c.empty()) { put(k1, k2, 0, INF); return; }   // Alice: every answer loses. Bob: nothing left, no red claw.
    for (;;) {
      // "min" is the number that the player to move minimizes, "sum" the other one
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
      if (over) return;
    }
  }
  int solve(Pos p, bool bob) {
    tidy(p);
    if (bob) { if (att.win(p.fr, p.B)) return BOB; }
    else { u32 k; int r = look(p, k); if (r != OPEN) return r; }
    u64 k1, k2;
    key(p, bob, k1, k2);
    mid(p, bob, k1, k2, INF, INF);
    if (over) return OPEN;
    Slot* s = find(k1, k2);
    return s && !s->pn ? BOB : s && !s->dn ? ALICE : OPEN;
  }

  // Replays Bob's winning strategy from a position with Bob to move: after his move every line of Alice is tried. The table of
  // the search is used only to choose his move; all other facts are computed again by a second Attack object.
  std::unordered_set<std::pair<u64, u64>, KeyHash> seen;
  bool replay(const Pos& p, Attack& fresh) {
    if (fresh.win(p.fr, p.B)) return true;
    u64 k1, k2;
    key(p, true, k1, k2);
    if (!seen.insert({k1, k2}).second) return true;
    if (!p.fr) return true;                     // the board is empty and there is no red claw
    Pos r = p;
    bool have = false;
    for (int round = 0; round < 2 && !have; round++) {
      if (round) { mid(p, true, k1, k2, INF, INF); if (over) return false; }
      for (u64 t = p.fr; t && !have; t &= t - 1) {
        Pos q = p;
        if (play(q, low(t), true)) return true;
        tidy(q);
        u64 q1, q2;
        key(q, false, q1, q2);
        Slot* s = find(q1, q2);
        if (s && !s->pn) { r = q; have = true; }
      }
    }
    if (!have) return false;
    if (!fresh.win(r.fr, r.R)) return true;
    for (u64 t = r.fr; t; t &= t - 1) {
      Pos q = r;
      bool claw = play(q, low(t), false);
      if (claw) { if (!fresh.win(q.fr, q.B)) return false; continue; }
      tidy(q);
      if (!replay(q, fresh)) return false;
    }
    return true;
  }
};

// ---------------------------------------------------------------------------------------------------------------------------
// Pairs (M, ab): canonical form = smallest code over all breadth-first numberings that start with a, b or with b, a.
struct Canon {
  int n, nb[40][3], lab[40], ord[40];
  unsigned char cur[120], best[120];
  bool have;
  void go(int pos, int cnt, bool less) {
    if (pos == n) { if (!have || less) { memcpy(best, cur, 3 * n); have = true; } return; }
    int x = ord[pos], fresh[3], k = 0, f = 0;
    unsigned char* q = cur + 3 * pos;
    for (int i = 0; i < 3; i++) { int y = nb[x][i]; if (lab[y] >= 0) q[k++] = (unsigned char)lab[y]; else fresh[f++] = y; }
    std::sort(q, q + k);
    for (int i = 0; i < f; i++) q[k + i] = (unsigned char)(cnt + i);
    if (have && !less) { int c = memcmp(q, best + 3 * pos, 3); if (c > 0) return; if (c < 0) less = true; }
    if (f == 0) { go(pos + 1, cnt, less); return; }
    for (int turn = 0; turn < f; turn++) {      // f is 1 or 2, because every dot after the first already has a numbered neighbour
      for (int i = 0; i < f; i++) { int y = fresh[(i + turn) % f]; lab[y] = cnt + i; ord[cnt + i] = y; }
      go(pos + 1, cnt + f, less && !turn);
      for (int i = 0; i < f; i++) lab[fresh[i]] = -1;
    }
  }
  std::string run(const Graph& g, int ab) {
    n = g.n;
    have = false;
    for (int v = 0; v < n; v++) { int i = 0; for (u64 f = g.at[v]; f; f &= f - 1) nb[v][i++] = g.other(low(f), v); }
    for (int s = 0; s < 2; s++) {
      for (int v = 0; v < n; v++) lab[v] = -1;
      ord[0] = s ? g.b[ab] : g.a[ab];
      ord[1] = s ? g.a[ab] : g.b[ab];
      lab[ord[0]] = 0; lab[ord[1]] = 1;
      go(0, 2, false);
    }
    return std::string((char*)best, 3 * n);
  }
};
static void decode(const std::string& s, Graph& g) {
  g.clear((int)s.size() / 3);
  g.line(0, 1);                                 // the marked line is line 0
  for (int v = 0; v < g.n; v++) for (int i = 0; i < 3; i++) { int w = (unsigned char)s[3 * v + i]; if (w > v && !(v == 0 && w == 1)) g.line(v, w); }
}
static bool attackWorks(Attack& t, const Graph& g, int ab) {   // Bob to move after Alice's line ab
  t.start(g);
  return t.win(g.lines() & ~bit(ab), g.dots() & ~g.ends(ab));
}

typedef std::vector<std::string> List;
// Fail(n) from Fail(n-2) and Fail(n-4). Every member of Fail(n) has a triangle and comes from Fail(n-2) by (T), or has none
// and comes from Fail(n-4) by (V) or (K); see Lemmas 4 and 5 of the text. All candidates are solved, failures are kept.
static List nextList(const List& f2, const List& f4, int threads, u64& tested) {
  std::set<std::string> all;
  std::mutex mu;
  std::atomic<size_t> next(0);
  std::atomic<u64> count(0);
  auto work = [&]() {
    Attack att(17);
    Canon can;
    std::set<std::string> mine;
    u64 c = 0;
    Graph g, h;
    auto test = [&](const Graph& x, int ab) { c++; if (!attackWorks(att, x, ab)) mine.insert(can.run(x, ab)); };
    for (;;) {
      size_t i = next++;
      if (i >= f2.size() + f4.size()) break;
      if (i < f2.size()) {                      // (T): a dot y becomes a triangle
        decode(f2[i], g);
        for (int y = 0; y < g.n; y++) {
          int q[3] = {y, g.n, g.n + 1}, k = 0, outer = -1;
          h.clear(g.n + 2);
          for (int e = 0; e < g.m; e++) {
            if (!(g.ends(e) >> y & 1)) { h.line(g.a[e], g.b[e]); continue; }
            if (e == 0) outer = k;
            h.line(q[k++], g.other(e, y));
          }
          for (int s = 0; s < 3; s++) h.line(q[s], q[(s + 1) % 3]);
          test(h, 0);                           // line 0 is still the marked line, because lines keep their order
          if (outer >= 0) test(h, h.find(q[(outer + 1) % 3], q[(outer + 2) % 3]));
        }
        continue;
      }
      decode(f4[i - f2.size()], g);
      for (int y = 0; y < 2; y++) {             // (K): an end y of the marked line becomes K_{2,3}
        int q[3] = {y, g.n, g.n + 1}, k = 1;
        h.clear(g.n + 4);
        for (int e = 0; e < g.m; e++) {
          if (!(g.ends(e) >> y & 1)) h.line(g.a[e], g.b[e]);
          else if (e == 0) h.line(y, 1 - y);
          else h.line(q[k++], g.other(e, y));
        }
        for (int s = 0; s < 3; s++) { h.line(q[s], g.n + 2); h.line(q[s], g.n + 3); }
        test(h, 0);
      }
      std::vector<u64> tri;                     // (V): three lines get a new dot each, the three are joined to a new dot v
      for (int e = 0; e < g.m; e++) for (int f = e + 1; f < g.m; f++) {
        u64 common = g.ends(e) & g.ends(f);
        if (!common) continue;
        int t = g.find(g.other(e, low(common)), g.other(f, low(common)));
        if (t > f) tri.push_back(bit(e) | bit(f) | bit(t));
      }
      for (int x = 1; x < g.m; x++) for (int y = x + 1; y < g.m; y++) for (int z = y + 1; z < g.m; z++) {
        u64 cut = bit(x) | bit(y) | bit(z);
        bool free = true;
        for (u64 t : tri) if (!(t & cut)) { free = false; break; }
        if (!free) continue;                    // a triangle is left: such graphs come from (T)
        h.clear(g.n + 4);
        for (int e = 0; e < g.m; e++) if (!(cut >> e & 1)) h.line(g.a[e], g.b[e]);
        int w = g.n;
        for (int e : {x, y, z}) { h.line(g.a[e], w); h.line(w, g.b[e]); h.line(w, g.n + 3); w++; }
        test(h, 0);
      }
    }
    count += c;
    std::lock_guard<std::mutex> lock(mu);
    all.insert(mine.begin(), mine.end());
  };
  std::vector<std::thread> pool;
  for (int t = 0; t < threads; t++) pool.emplace_back(work);
  for (auto& t : pool) t.join();
  tested = count;
  return List(all.begin(), all.end());
}
static int lists(int nmax, int threads, const char* file) {
  FILE* out = fopen(file, "wt");
  if (!out) { printf("can't write %s\n", file); return 1; }
  double t0 = now();
  std::vector<List> F(nmax + 1);
  Attack att(17);
  Canon can;
  Graph g;
  g.clear(4);
  for (int x = 0; x < 4; x++) for (int y = x + 1; y < 4; y++) g.line(x, y);
  if (!attackWorks(att, g, 0)) F[4].push_back(can.run(g, 0));   // K_4: all lines are alike
  for (int n = 4; n <= nmax; n += 2) {
    u64 tested = 1;
    if (n > 4) F[n] = nextList(F[n - 2], n >= 8 ? F[n - 4] : List(), threads, tested);
    if (n == 6) {                               // K_{3,3} is the only one with 6 dots and no triangle
      g.clear(6);
      for (int x = 0; x < 3; x++) for (int y = 3; y < 6; y++) g.line(x, y);
      if (!attackWorks(att, g, 0)) F[6].push_back(can.run(g, 0));
      std::sort(F[6].begin(), F[6].end());
      tested++;
    }
    printf("n = %2d: %9llu candidates, Fail(n) has %5d pairs, %.0f s\n", n, (unsigned long long)tested, (int)F[n].size(), now() - t0);
    fflush(stdout);
    for (auto& s : F[n]) { fprintf(out, "%d", n); for (unsigned char c : s) fprintf(out, " %d", c); fprintf(out, "\n"); }
    fflush(out);
  }
  fclose(out);
  return 0;
}

static List readPairs(const char* file, int want) {
  List r;
  static char buf[8192];
  FILE* f = fopen(file, "rt");
  if (!f) { printf("can't read %s\n", file); exit(1); }
  while (fgets(buf, sizeof buf, f)) {
    char* q = buf;
    int n = (int)strtol(q, &q, 10);
    if (!n || (want && n != want)) continue;
    std::string s;
    for (int i = 0; i < 3 * n; i++) s += (char)strtol(q, &q, 10);
    r.push_back(s);
  }
  fclose(f);
  return r;
}
static int same(const char* f1, const char* f2) {
  int wrong = 0;
  Canon can;
  Graph g;
  for (int n = 4; n <= 40; n += 2) {
    std::set<std::string> s[2];
    size_t k[2];
    for (int i = 0; i < 2; i++) { List l = readPairs(i ? f2 : f1, n); k[i] = l.size(); for (auto& x : l) { decode(x, g); s[i].insert(can.run(g, 0)); } }
    if (!k[0] || !k[1]) continue;
    bool ok = s[0] == s[1] && s[0].size() == k[0] && s[1].size() == k[1];
    wrong += !ok;
    printf("n = %2d: %5d and %5d pairs, %s\n", n, (int)k[0], (int)k[1], ok ? "the same up to isomorphism" : "DIFFERENT");
  }
  return wrong;
}
static int star(const char* file, int want, int threads, int bits) {
  List all = readPairs(file, want);
  std::atomic<size_t> next(0), bob(0), alice(0), bad(0);
  std::atomic<u64> steps(0), largest(0), checked(0);
  std::mutex mu;
  double t0 = now(), told = t0;
  auto work = [&]() {
    Star S(bits, 17);
    Attack fresh(17);
    Graph g;
    for (;;) {
      size_t i = next++;
      if (i >= all.size()) break;
      decode(all[i], g);
      S.start(g);
      Pos p{g.lines(), g.dots(), g.dots()};
      S.play(p, 0, false);
      int r = S.solve(p, true);
      u64 s = S.steps;
      steps += s;
      for (u64 o = largest; s > o && !largest.compare_exchange_weak(o, s);) {}
      if (r == Star::BOB) {
        bob++;
        fresh.start(g);
        S.seen.clear();
        S.tidy(p);
        if (!S.replay(p, fresh)) { bad++; printf("REPLAY FAILED for pair %d\n", (int)i); }
        checked += S.seen.size();
      } else { alice++; printf("ALICE WINS pair %d\n", (int)i); }
      std::lock_guard<std::mutex> lock(mu);
      if (now() - told > 30) { told = now(); printf("   ... %d of %d started, Bob %d, Alice %d, %.0f s\n", (int)std::min(next.load(), all.size()), (int)all.size(), (int)bob, (int)alice, now() - t0); fflush(stdout); }
    }
  };
  std::vector<std::thread> pool;
  for (int t = 0; t < threads; t++) pool.emplace_back(work);
  for (auto& t : pool) t.join();
  printf("n = %d: %d pairs, Bob wins %d, Alice wins %d, replays that failed %d, %llu steps (largest %llu), %llu positions replayed, %.0f s\n",
         want, (int)all.size(), (int)bob, (int)alice, (int)bad, (unsigned long long)steps, (unsigned long long)largest, (unsigned long long)checked, now() - t0);
  return alice || bad;
}

// Every 3-connected cubic graph except K_4 comes from a smaller one by putting a new dot on two different lines and joining the two
// new dots (a classical theorem). The numbers of graphs are known: 1, 2, 4, 14, 57, 341, 2828, 30468 (OEIS A204198).
static int direct(int nmax, int threads, const char* file) {
  double t0 = now();
  int wrong = 0;
  Graph k4;
  k4.clear(4);
  for (int x = 0; x < 4; x++) for (int y = x + 1; y < 4; y++) k4.line(x, y);
  Canon c0;
  auto whole = [](Canon& can, const Graph& g) { std::string best; for (int e = 0; e < g.m; e++) { std::string s = can.run(g, e); if (best.empty() || s < best) best = s; } return best; };
  std::set<std::string> cur;
  cur.insert(whole(c0, k4));
  for (int n = 4; n <= nmax; n += 2) {
    List graphs(cur.begin(), cur.end());
    std::set<std::string> bigger, fail;
    std::mutex mu;
    std::atomic<size_t> next(0), first(0);
    auto work = [&]() {
      Attack att(17);
      Canon can;
      Graph g, h;
      std::set<std::string> b, f;
      for (;;) {
        size_t i = next++;
        if (i >= graphs.size()) break;
        decode(graphs[i], g);
        att.start(g);
        if (att.win(g.lines(), g.dots())) first++;
        for (int e = 0; e < g.m; e++) if (!attackWorks(att, g, e)) f.insert(can.run(g, e));
        if (n < nmax) for (int x = 0; x < g.m; x++) for (int y = x + 1; y < g.m; y++) {
          h.clear(n + 2);
          for (int e = 0; e < g.m; e++) if (e != x && e != y) h.line(g.a[e], g.b[e]);
          h.line(g.a[x], n); h.line(n, g.b[x]); h.line(g.a[y], n + 1); h.line(n + 1, g.b[y]); h.line(n, n + 1);
          b.insert(whole(can, h));
        }
      }
      std::lock_guard<std::mutex> lock(mu);
      bigger.insert(b.begin(), b.end());
      fail.insert(f.begin(), f.end());
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    List l = readPairs(file, n);
    bool same = std::set<std::string>(l.begin(), l.end()) == fail && l.size() == fail.size();
    if (!same) wrong++;
    printf("n = %2d: %6d graphs, the first player can force a claw on %6d of them; %5d failing pairs, %s the list, %.0f s\n", n, (int)graphs.size(), (int)first, (int)fail.size(), same ? "exactly" : "NOT", now() - t0);
    fflush(stdout);
    cur.swap(bigger);
  }
  return wrong;
}

// ---------------------------------------------------------------------------------------------------------------------------
// Tests against plain full searches that know nothing about claws, parts or pairs.
struct Plain {
  const Graph* g;
  std::vector<int> fr;
  std::vector<signed char> memo;
  std::vector<int> pw;
  int col[60];                                  // 0 free, 1 red (or Maker), 2 blue (or Breaker)
  void init(const Graph& h, const int* c) { g = &h; fr.clear(); for (int e = 0; e < h.m; e++) { col[e] = c[e]; if (!c[e]) fr.push_back(e); } pw.assign(1, 1); for (size_t i = 0; i < fr.size(); i++) pw.push_back(pw.back() * 3); memo.assign(pw.back(), -1); }
  int deg(int v, int c) const { int k = 0; for (u64 f = g->at[v]; f; f &= f - 1) k += col[low(f)] == c; return k; }
  bool attack(int id, bool maker) {             // does the Maker get a full claw?
    signed char& m = memo[id];
    if (m >= 0) return m;
    bool any = false, res = !maker;
    for (size_t i = 0; i < fr.size(); i++) if (!col[fr[i]]) {
      any = true;
      col[fr[i]] = maker ? 1 : 2;
      bool r = attack(id + pw[i] * col[fr[i]], !maker);
      col[fr[i]] = 0;
      if (r == maker) { res = maker; break; }
    }
    if (!any) { res = false; for (int v = 0; v < g->n; v++) if (deg(v, 1) == 3) res = true; }
    return memo[id] = res;
  }
  bool alice(int id, bool turn) {               // the star game as it is defined: largest red degree > largest blue degree
    signed char& m = memo[id];
    if (m >= 0) return m;
    bool any = false, res = !turn;
    for (size_t i = 0; i < fr.size(); i++) if (!col[fr[i]]) {
      any = true;
      col[fr[i]] = turn ? 1 : 2;
      bool r = alice(id + pw[i] * col[fr[i]], !turn);
      col[fr[i]] = 0;
      if (r == turn) { res = turn; break; }
    }
    if (!any) { int r = 0, b = 0; for (int v = 0; v < g->n; v++) { r = std::max(r, deg(v, 1)); b = std::max(b, deg(v, 2)); } res = r > b; }
    return memo[id] = res;
  }
};
static bool randomCubic(Graph& g, int n, std::mt19937& rng) {
  std::vector<int> p;
  for (int v = 0; v < n; v++) for (int i = 0; i < 3; i++) p.push_back(v);
  std::shuffle(p.begin(), p.end(), rng);
  g.clear(n);
  for (int i = 0; i < 3 * n; i += 2) { if (p[i] == p[i + 1] || g.find(p[i], p[i + 1]) >= 0) return false; g.line(p[i], p[i + 1]); }
  return true;
}
static int test(int seed, double seconds) {
  std::mt19937 rng(seed);
  Star S(16, 14);
  Plain P;
  Graph g;
  double t0 = now();
  u64 n1 = 0, w1 = 0, d1 = 0, n2 = 0, w2 = 0, d2 = 0, n3 = 0;
  while (now() - t0 < seconds) {
    int n = 6 + 2 * (int)(rng() % 4), c[60] = {0};
    if (!randomCubic(g, n, rng)) continue;
    std::vector<int> ord;
    for (int e = 0; e < g.m; e++) ord.push_back(e);
    std::shuffle(ord.begin(), ord.end(), rng);
    // 1. the attack: some lines already belong to the Maker or the Breaker
    int fixed = std::max(0, g.m - 11) + (int)(rng() % 3);
    u64 fr = g.lines(), al = g.dots();
    for (int i = 0; i < fixed; i++) { int e = ord[i]; c[e] = rng() % 5 < 2 ? 1 : 2; if (rng() % 3 == 0) c[e] = 1; fr &= ~bit(e); if (c[e] == 2) al &= ~g.ends(e); }
    S.att.start(g);
    bool maker = rng() & 1;
    P.init(g, c);
    bool x = P.attack(0, maker), y = maker ? S.att.win(fr, al) : !S.att.hold(fr, al);
    n1++; w1 += x; d1 += x != y;
    // 2. the star game after random lines, red and blue in turn
    memset(c, 0, sizeof c);
    fixed = std::max(0, g.m - 12) + (int)(rng() % 3);
    S.start(g);
    Pos p{g.lines(), g.dots(), g.dots()};
    bool claw = false;
    for (int i = 0; i < fixed; i++) { c[ord[i]] = i % 2 ? 2 : 1; if (S.play(p, ord[i], i % 2)) claw = true; }
    if (claw) continue;
    bool bob = fixed % 2;
    P.init(g, c);
    bool a = P.alice(0, !bob);
    int r = S.solve(p, bob);
    n2++; w2 += a; d2 += (r == Star::ALICE) != a || r == Star::OPEN;
    if (r == Star::BOB && bob) { Attack fresh(14); fresh.start(g); S.seen.clear(); S.tidy(p); n3++; if (!S.replay(p, fresh)) d2++; }
  }
  printf("attack: %llu positions, Maker wins %llu, differences %llu\n", (unsigned long long)n1, (unsigned long long)w1, (unsigned long long)d1);
  printf("star game: %llu positions, Alice wins %llu, differences %llu (%llu strategies replayed)\n", (unsigned long long)n2, (unsigned long long)w2, (unsigned long long)d2, (unsigned long long)n3);
  return d1 || d2;
}

int main(int argc, char** argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  if (mode == "plain") { plainMode = true; argc--; argv++; mode = argc > 1 ? argv[1] : ""; }
  if (mode == "test" && argc > 3) return test(atoi(argv[2]), atof(argv[3]));
  if (mode == "lists" && argc > 4) return lists(atoi(argv[2]), atoi(argv[3]), argv[4]);
  if (mode == "direct" && argc > 4) return direct(atoi(argv[2]), atoi(argv[3]), argv[4]);
  if (mode == "same" && argc > 3) return same(argv[2], argv[3]);
  if (mode == "star" && argc > 4) return star(argv[2], atoi(argv[3]), atoi(argv[4]), argc > 5 ? atoi(argv[5]) : 20);
  printf("usage: cubic_star [plain] test SEED SECONDS | lists NMAX THREADS OUTFILE | direct NMAX THREADS FILE | same FILE1 FILE2 | star FILE N THREADS [BITS]\n");
  return 1;
}
