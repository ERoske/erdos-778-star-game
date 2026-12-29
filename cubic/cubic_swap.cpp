// cubic_swap.cpp - replacing a part of a cubic graph by a smaller piece in the star game: the comparisons in Lemma 8 and
// Lemma 9 (a) to (d) of the text (Star-game-cubic-graphs.pdf). It uses cubic_pieces.cpp and cubic_star.cpp (same folder).
//
//   cubic_swap PARTS THREADS [WHAT]        PARTS = the file made by "cubic_pieces parts"; WHAT = some of the letters habcd
//
//   h  every hanging part is at least as good for an attack as U (Lemma 8)        a  the same for the parts in F
//   b  S -> Z        c  y with S -> y with a blue line and the red set {c, d, i}        d  {z, L0} with S -> {z, i}
//
// This is the finite test of Section 10.2, solved by proof-number search; an answer "yes" proves the comparison.
// Bob plays on X (reality) and keeps a picture Y. Four kinds of positions, each with a pair of colourings of X and Y:
//   A  Alice to move in both               all her moves in X, and a move in E, which leads to B
//   B  Bob to move in both                 either C, or he first makes a move in X that completes a blue set but for one line;
//                                          Alice must take that line, and it is his turn again (rule (iv), used only in this case)
//   C  Bob asks his strategy               it names a line f of Y (all of them are tried), or a line of E; in the second case
//                                          Alice's next move is in X (tried here) or in E (back to B with the same pair)
//   G  Bob to move in X, Alice in Y        he claims a line of X or none and lets it be her turn, or he lets her claim a line of
//                                          Y in the picture; this is reached after f, or after a line of X that Y does not show
// A position is good at once if Bob can force a blue set of X.
// Simplifications, each valid for every rest E:
//   - a set that contains another living set of its colour is dropped, and so are private lines in no living set;
//   - two private lines in exactly the same living sets are a pair: each player answers one with the other; so these sets go;
//   - nobody claims a private line if another private line lies in all its living sets (claiming that one is at least as good).
//
// Compile:  cl /O2 /std:c++17 /EHsc cubic_swap.cpp      or      g++ -O2 -std=c++17 -pthread cubic_swap.cpp -o cubic_swap

#define NO_PIECES_MAIN
#include "cubic_pieces.cpp"

struct Piece {                                  // lines 0..k-1 are the outer ones
  int m = 0, k = 0;
  std::vector<u64> red, blue;
  u32 rs[40] = {0}, bs[40] = {0};               // the red and the blue sets that contain a line
  Graph g;                                      // the blue sets as dots of a graph, for the attack solver
  int line() { return m++; }
  void both(u64 s) { red.push_back(s); blue.push_back(s); }
  void close() {
    Board::make(g, blue, m);
    for (int e = 0; e < m; e++) {
      for (size_t i = 0; i < red.size(); i++) if (red[i] >> e & 1) rs[e] |= 1u << i;
      for (size_t i = 0; i < blue.size(); i++) if (blue[i] >> e & 1) bs[e] |= 1u << i;
    }
  }
};
// f = free lines, R, B = sets that can still be completed, o = colours of the outer lines (two bits each: 1 red, 2 blue),
// full = there is a completely red set
struct State { u32 f = 0, R = 0, B = 0; unsigned o = 0; bool full = false; };
enum Kind { A, B, C, G };
struct Node { int kind; State x, y; };

struct Swap {
  static constexpr u32 INF = 1u << 30;
  struct Key { u64 a, b, c; bool operator==(const Key& k) const { return a == k.a && b == k.b && c == k.c; } };
  struct Slot { Key k{0, 0, 0}; u32 pn = 0, dn = 0; };
  struct Child { Node n; Key k; u32 pn, dn; };
  const Piece *X = nullptr, *Y = nullptr;
  Attack ax, ay;
  std::vector<Slot> tab;
  u64 mask, steps = 0, limit = ~0ull;
  bool over = false;
  explicit Swap(int bits) : ax(18), ay(12), tab(1ull << bits), mask((1ull << bits) - 1) {}

  // --- positions of one piece
  static State first(const Piece& p) { State s; s.f = (u32)(bit(p.m) - 1); s.R = (u32)(bit((int)p.red.size()) - 1); s.B = (u32)(bit((int)p.blue.size()) - 1); tidy(p, s); return s; }
  static bool colour(const Piece& p, State& s, int e, bool blue) {   // true if this completes a set of the colour
    bool done = false;
    s.f &= ~(1u << e);
    if (e < p.k) s.o |= (blue ? 2u : 1u) << (2 * e);
    if (blue) s.R &= ~p.rs[e]; else s.B &= ~p.bs[e];
    for (u32 t = blue ? s.B & p.bs[e] : s.R & p.rs[e]; t; t &= t - 1) if (!(s.f & (blue ? p.blue : p.red)[low(t)])) done = true;
    if (done && !blue) { s.full = true; s.R = 0; }
    if (!done || !blue) tidy(p, s);
    return done;
  }
  static u64 where(const Piece& p, const State& s, int e) { return (s.R & p.rs[e]) | (u64)(s.B & p.bs[e]) << 32; }
  static void tidy(const Piece& p, State& s) {
    u32 outer = (1u << p.k) - 1;
    for (;;) {
      bool again = false;
      u32 keep = outer;
      for (int c = 0; c < 2; c++) {
        u32& L = c ? s.B : s.R;
        const std::vector<u64>& S = c ? p.blue : p.red;
        for (u32 t = L; t; t &= t - 1) {
          int i = low(t);
          u32 w = (u32)S[i] & s.f;
          if (!(L >> i & 1)) continue;
          keep |= w;
          if (popc(w) < 3)                      // sets that contain w
            for (u32 u = L & ~(1u << i); u; u &= u - 1) if (!(w & ~(u32)S[low(u)])) { L &= ~(1u << low(u)); again = true; }
          u32 q = w & ~outer;                   // pairs
          for (u32 u = q; u; u &= u - 1) for (u32 v = u & (u - 1); v; v &= v - 1) {
            int a = low(u), b = low(v);

            u64 z = where(p, s, a);
            if (z && z == where(p, s, b)) { s.R &= ~(u32)z; s.B &= ~(u32)(z >> 32); again = true; }
          }
        }
      }
      if (!again) { s.f &= keep; return; }
    }
  }
  static u32 moves(const Piece& p, const State& s) {   // the outer free lines, and the private ones that no other private line dominates
    u32 outer = (1u << p.k) - 1, r = s.f & outer;
    for (u32 t = s.f & ~outer; t; t &= t - 1) {
      int e = low(t);
      u64 z = where(p, s, e);
      u32 w = (u32)((u32)z ? p.red[low((u32)z)] : p.blue[low(z >> 32)]) & s.f & ~outer & ~(1u << e);
      bool dominated = false;
      for (; w; w &= w - 1) if (!(z & ~where(p, s, low(w)))) dominated = true;
      if (!dominated) r |= 1u << e;
    }
    return r;
  }
  bool consistent(const State& x, const State& y) const {   // red in x => red in y; blue in y => blue in x
    for (int e = 0; e < X->k; e++) { int a = x.o >> (2 * e) & 3, b = y.o >> (2 * e) & 3; if ((a == 1 && b != 1) || (b == 2 && a != 2)) return false; }
    return true;
  }
  bool first(const State& x) { return x.B && ax.win(x.f, x.B); }        // Bob moves first and can force a blue set of X
  bool second(const State& x) { return x.B && !ax.hold(x.f, x.B); }     // the same if Alice moves first

  // --- values that are clear at once: 1 yes, 0 no, 2 open
  int quick(const Node& n) {
    const State &x = n.x, &y = n.y;
    if (n.kind == A ? second(x) : first(x)) return 1;
    if (n.kind == A && !consistent(x, y)) return 0;
    if (x.full && !y.full && !y.R) return 0;    // Alice has a red set, and the picture will never show one
    if (y.B && (n.kind == A || n.kind == G ? !ay.hold(y.f, y.B) : ay.win(y.f, y.B))) return 0;   // an attack in the picture, none in reality
    return 2;
  }
  void kids(const Node& n, std::vector<Node>& c, int& value) {
    const State &x = n.x, &y = n.y;
    value = 2;
    auto add = [&](int kind, State a, const State& b) {
      if (b.full) { a.full = false; if (a.R) { a.R = 0; tidy(*X, a); } }     // then red sets of X do not matter any more
      c.push_back({kind, a, b});
    };
    u32 mx = moves(*X, x), my = moves(*Y, y);
    if (n.kind == A || n.kind == C) {
      for (u32 t = mx; t; t &= t - 1) {
        int g = low(t);
        State a = x, b = y;
        colour(*X, a, g, false);
        if (first(a)) continue;
        if (g < X->k && (y.f >> g & 1)) { colour(*Y, b, g, false); add(B, a, b); } else add(G, a, y);
      }
      if (n.kind == A) add(B, x, y);
      else for (u32 t = my; t; t &= t - 1) {
        State b = y;
        if (colour(*Y, b, low(t), true)) { value = 0; return; }
        add(G, x, b);
      }
    }
    if (n.kind == B) {
      if (consistent(x, y)) add(C, x, y);
      for (u32 t = mx; t; t &= t - 1) {
        State a = x;
        colour(*X, a, low(t), true);
        u32 last = 0;
        for (u32 u = a.B; u; u &= u - 1) { u32 w = (u32)X->blue[low(u)] & a.f; if (!(w & (w - 1))) last |= w; }
        if (!last || (last & (last - 1))) continue;    // (two such lines: then Bob had an attack before)
        if (!colour(*X, a, low(last), false)) add(B, a, y);
      }
    }
    if (n.kind == G) {
      add(A, x, y);
      for (u32 t = mx; t; t &= t - 1) { State a = x; colour(*X, a, low(t), true); add(A, a, y); }
      for (u32 t = my; t; t &= t - 1) { State b = y; colour(*Y, b, low(t), false); add(B, x, b); }
    }
  }

  // --- the search
  static Key key(const Node& n) {
    return {n.x.f | (u64)n.x.R << 32, n.x.B | (u64)n.y.f << 32,
            n.y.R | (u64)n.y.B << 16 | (u64)n.x.o << 32 | (u64)n.y.o << 40 | (u64)n.x.full << 48 | (u64)n.y.full << 49 | (u64)n.kind << 50 | bit(63)};
  }
  static u64 hash(const Key& k) { return Star::hash(Star::hash(k.a, k.b) ^ k.a, k.c); }
  Slot* find(const Key& k) { u64 i = hash(k); for (int j = 0; j < 4; j++) { Slot& s = tab[(i + j) & mask]; if (s.k == k) return &s; } return nullptr; }
  void put(const Key& k, u32 pn, u32 dn) {
    u64 i = hash(k);
    Slot* best = nullptr;
    for (int j = 0; j < 4; j++) {
      Slot& s = tab[(i + j) & mask];
      if (!s.k.c || s.k == k) { best = &s; break; }
      if (s.pn && s.dn && (!best || s.pn + s.dn < best->pn + best->dn)) best = &s;
    }
    if (!best) best = &tab[(i + (steps & 3)) & mask];
    best->k = k; best->pn = pn; best->dn = dn;
  }
  void guess(const Node& n, u32& pn, u32& dn) {   // first estimate of the work: only a matter of speed
    pn = dn = 1;
    if (n.kind == A || n.kind == C) for (u32 t = moves(*X, n.x); t; t &= t - 1) { State a = n.x; colour(*X, a, low(t), false); if (!first(a)) pn++; }
    if (n.kind == G) dn += (popc(n.x.f) + popc(n.y.f)) / 4;
  }
  void mid(const Node& n, const Key& k, u32 tp, u32 td) {
    if (++steps > limit) { over = true; return; }
    bool any = n.kind == G || n.kind == B;       // one good child is enough
    std::vector<Node> raw;
    int value;
    kids(n, raw, value);
    if (value != 2) { put(k, value ? 0 : INF, value ? INF : 0); return; }
    std::vector<Child> c;
    for (auto& r : raw) {
      Child x{r, key(r), 1, 1};
      bool dup = false;
      for (auto& y : c) if (y.k == x.k) dup = true;
      if (dup) continue;
      if (Slot* s = find(x.k)) { x.pn = s->pn; x.dn = s->dn; }
      else {
        int v = quick(r);
        if (v == 2) guess(r, x.pn, x.dn); else { x.pn = v ? 0 : INF; x.dn = v ? INF : 0; }
        put(x.k, x.pn, x.dn);
      }
      if (any && !x.pn) { put(k, 0, INF); return; }
      if (!any && !x.dn) { put(k, INF, 0); return; }
      c.push_back(x);
    }
    if (c.empty()) { put(k, any ? INF : 0, any ? 0 : INF); return; }
    for (;;) {
      u32 b1 = INF + 1, b2 = INF, big = 0, cnt = 0;
      size_t best = 0;
      for (size_t i = 0; i < c.size(); i++) {
        if (Slot* s = find(c[i].k)) { c[i].pn = s->pn; c[i].dn = s->dn; }
        u32 mn = any ? c[i].pn : c[i].dn, sm = any ? c[i].dn : c[i].pn;
        if (mn < b1) { b2 = std::min(b1, INF); b1 = mn; best = i; } else b2 = std::min(b2, mn);
        if (sm) { cnt++; big = std::max(big, sm); }
      }
      u32 mn = b1, sm = cnt ? std::min(INF, big + cnt - 1) : 0;
      if (!mn) sm = INF;
      if (!sm) mn = INF;
      u32 pn = any ? mn : sm, dn = any ? sm : mn;
      if (!pn || !dn || pn >= tp || dn >= td) { put(k, pn, dn); return; }
      u32 tmin = any ? tp : td, tsum = any ? td : tp;
      u32 nmin = std::min(tmin, b2 >= INF ? INF : b2 + 1 + b2 / 4), nsum = tsum >= INF ? INF : tsum - (cnt - 1);
      Child x = c[best];
      mid(x.n, x.k, any ? nmin : nsum, any ? nsum : nmin);
      if (over) return;
    }
  }
  int run(const Piece& x, const Piece& y, u64 lim) {   // Alice moves first (then the case that Bob moves first is included): 1 yes, 0 no, 2 limit
    X = &x; Y = &y; limit = lim; steps = 0; over = false;
    ax.start(x.g); ay.start(y.g);
    std::fill(tab.begin(), tab.end(), Slot());
    Node n{A, first(x), first(y)};
    int v = quick(n);
    if (v != 2) return v;
    Key k = key(n);
    mid(n, k, INF, INF);
    if (over) return 2;
    return !find(k)->pn;
  }
};

// ---------------------------------------------------------------------------------------------------------------------------
// The pieces. In c and d the outer line L1 of S is blue: red sets with L1 are omitted, and blue sets are written without it.
static void addPart(Piece& q, const Part& s, int l0, int l1, bool contract) {   // l1 = -1: L1 is blue. contract: Lemma 7 for the diamonds in S
  std::vector<std::vector<int>> nb;
  std::vector<char> gone(s.n, 0);
  std::vector<u64> at(s.n, 0);
  at[s.u] |= bit(l0);
  if (l1 >= 0) at[s.v] |= bit(l1);
  if (contract) for (auto& d : diamonds(s, nb)) {
    if (d.os < 0 || d.ot < 0 || gone[d.os] || gone[d.ot]) continue;
    for (int v = 0; v < s.n; v++) if (v == d.s || v == d.t || (std::count(nb[d.s].begin(), nb[d.s].end(), v) && v != d.os)) gone[v] = 1;
    u64 e = bit(q.line());
    at[d.os] |= e; at[d.ot] |= e;
  }
  for (auto& e : s.e) if (!gone[e.first] && !gone[e.second]) { u64 x = bit(q.line()); at[e.first] |= x; at[e.second] |= x; }
  for (int v = 0; v < s.n; v++) if (!gone[v]) { q.blue.push_back(at[v]); if (l1 >= 0 || v != s.v) q.red.push_back(at[v]); }
}
static void pieces(char what, const Part& s, bool contract, Piece& x, Piece& y) {
  x = Piece(); y = Piece();
  int a = x.line(), b = 0;
  y.line();
  if (what != 'd') { b = x.line(); y.line(); }
  x.k = y.k = x.m;
  if (what == 'a' || what == 'h') { addPart(x, s, a, b, contract); addPart(y, partU(), 0, 1, false); x.red.clear(); y.red.clear(); }
  if (what == 'b') { addPart(x, s, a, b, contract); int i = y.line(), j = y.line(); y.red = {bit(0) | bit(i)}; y.blue = {bit(1) | bit(i) | bit(j)}; }
  if (what == 'c') { int l = x.line(); x.both(bit(a) | bit(b) | bit(l)); addPart(x, s, l, -1, contract); y.blue = {bit(0) | bit(1)}; y.red = {bit(0) | bit(1) | bit(y.line())}; }
  if (what == 'd') { int l = x.line(); x.red.push_back(bit(a) | bit(l)); addPart(x, s, l, -1, contract); y.red = {bit(0) | bit(y.line())}; }
  x.close(); y.close();
}
int main(int argc, char** argv) {
  if (argc < 3) { printf("usage: cubic_swap PARTS THREADS [WHAT]\n"); return 1; }
  std::ifstream in(argv[1]);
  int threads = atoi(argv[2]);
  std::string l, what = argc > 3 ? argv[3] : "habcd";
  struct Job { Part s; bool inF; };
  std::vector<Job> P;
  while (std::getline(in, l)) {
    Part p;
    std::istringstream is(l);
    char c;
    int x, y;
    is >> p.n >> c >> p.u >> p.v >> c;
    std::string w;
    while (is >> w && w != ";") { sscanf(w.c_str(), "%d-%d", &x, &y); p.e.push_back({x, y}); }
    P.push_back({p, l.find("F ") != std::string::npos});
  }
  std::vector<Swap> S(threads, Swap(20));
  bool allYes = true;
  for (char ch : what) {
    struct Task { Part s; int turn; };
    std::vector<Task> T;
    for (auto& j : P) {
      bool use = ch == 'h' ? j.s.u == j.s.v : j.inF || (ch != 'a' && j.s.n == 4);
      if (use) for (int t = 0; t < 2; t++) { Part s = j.s; if (t) std::swap(s.u, s.v); T.push_back({s, t}); }
    }
    std::reverse(T.begin(), T.end());
    std::atomic<int> yes{0}, direct{0};
    std::atomic<u64> total{0}, worst{0};
    std::mutex mu;
    double t0 = now();
    parallel(threads, T.size(), [&](size_t i, int t) {     // with growing limits: first with the diamonds in S replaced (Lemma 7), then as it is
      int r = 2;
      u64 sum = 0;
      bool plain = false;
      for (u64 lim = 100000; r != 1 && lim < 2000000000ull; lim *= 10) for (int c = 1; c >= 0 && r != 1; c--) {
        Piece x, y;
        pieces(ch, T[i].s, c != 0, x, y);
        r = S[t].run(x, y, lim);
        sum += S[t].steps;
        plain = !c;
      }
      if (r == 1) yes++;
      if (r == 1 && plain) direct++;
      total += sum;
      std::lock_guard<std::mutex> g(mu);
      if (sum > worst) worst = sum;
      if (r != 1) { printf("  %c: part %s, outer lines %s: %s\n", ch, l.c_str(), T[i].turn ? "exchanged" : "as listed", r ? "open" : "NO"); fflush(stdout); }
    });
    printf("%c: %zu comparisons, yes %d (%d of them without Lemma 7), %llu steps, at most %llu for one, %.0f s\n", ch, T.size(), (int)yes, (int)direct, (unsigned long long)total, (unsigned long long)worst, now() - t0);
    fflush(stdout);
    allYes = allYes && yes == (int)T.size();
  }
  return !allYes;
}
