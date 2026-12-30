// The star game on 5-regular graphs with up to 14 dots: whatever line Alice takes first, Bob has an answer that wins.
//
//   five_regular graphs N THREADS OUT.bin               every 5-regular graph with N dots (N = 6, 8, 10, 12, 14), connected or not
//   five_regular full   IN.bin N                        a plain search of the whole game, no strategy (N = 6 or 8)
//   five_regular solve  IN.bin N THREADS [PART PARTS]   Bob's answer to every first line of Alice, on every graph in the file
//   five_regular play   IN.bin N GAMES SEED             whole games, to the last line: Bob follows his strategy, Alice plays at random
//   five_regular text   IN.bin N OUT.txt                the same graphs as text, one per line (0-1 0-2 ...), for older_program.cpp
//
// How Bob wins. It is enough that (A) some dot gets 4 blue lines and (B) no dot gets 5 red ones. After Alice's first line and one
// quiet answer by Bob, the solver only lets Bob make forcing moves: after each of them he threatens to make (A) certain at some dot.
// It follows every line Alice can take in reply (not only the ones that parry the threat), and it stops when (A) and (B) are both certain:
//   (A) a dot has 4 blue lines, or it has 3 blue lines, no red one and 2 free ones (when Alice takes one of them, Bob takes the other);
//   (B) every dot without a blue line can be given 2 free lines of its own (when Alice takes one of them, Bob takes the other).
// So "Bob wins" is a proof. "No answer found" only means that this kind of play is not enough. It happens with 6 and 8 dots, which is what the
// plain search is for, and it never happens with 10, 12 or 14.
//
// Compile: g++ -O2 -std=c++17 -pthread five_regular.cpp -o five_regular   (or Visual C++ with /std:c++17 /O2 /EHsc)
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
static inline int low(uint64_t x) { unsigned long i; _BitScanForward64(&i, x); return (int)i; }
static inline int count(uint64_t x) { return (int)__popcnt64(x); }
#else
static inline int low(uint64_t x) { return __builtin_ctzll(x); }
static inline int count(uint64_t x) { return __builtin_popcountll(x); }
#endif
typedef uint64_t U;

// ------------------------------------------------------------------------------------------------------------- the graphs
// A graph is stored in 16 bytes: one bit for each pair of dots, in the order (1,0), (2,0), (2,1), (3,0), ...
struct Code {
  U a, b;
  bool operator==(const Code& o) const { return a == o.a && b == o.b; }
  bool operator<(const Code& o) const { return a < o.a || (a == o.a && b < o.b); }
  bool has(int p) const { return (p < 64 ? a >> p : b >> (p - 64)) & 1; }
  void add(int p) { if (p < 64) a |= 1ull << p; else b |= 1ull << (p - 64); }
};
struct CodeHash {
  size_t operator()(const Code& k) const {
    U x = k.a * 0x9E3779B97F4A7C15ull ^ ((k.b << 23) | (k.b >> 41)) * 0xC2B2AE3D27D4EB4Full;
    return (size_t)(x ^ (x >> 32));
  }
};
typedef std::array<uint16_t, 14> Adjacency;  // for each dot, the set of its neighbours

static Adjacency decode(const Code& k, int n) {
  Adjacency x; x.fill(0);
  for (int i = 0, p = 0; i < n; i++) for (int j = 0; j < i; j++, p++) if (k.has(p)) { x[i] |= 1 << j; x[j] |= 1 << i; }
  return x;
}

// The smallest code over all renumberings that a colour refinement search has to look at. Two graphs get the same code exactly when they are the same.
struct Canonical {
  int n; const Adjacency* g; Code best; bool any;
  void refine(int* c) const {  // c[i] = number of dots with a smaller colour
    for (;;) {
      U key[14]; int order[14], next[14], id = 0; bool same = true;
      for (int i = 0; i < n; i++) { key[i] = 0; for (unsigned s = (*g)[i]; s; s &= s - 1) key[i] += 1ull << (4 * c[low(s)]); }
      for (int i = 0; i < n; i++) order[i] = i;
      std::sort(order, order + n, [&](int x, int y) { return c[x] < c[y] || (c[x] == c[y] && key[x] < key[y]); });
      for (int i = 0; i < n; i++) {
        if (i && (c[order[i]] != c[order[i - 1]] || key[order[i]] != key[order[i - 1]])) id = i;
        next[order[i]] = id;
      }
      for (int i = 0; i < n; i++) { same &= next[i] == c[i]; c[i] = next[i]; }
      if (same) return;
    }
  }
  void search(const int* start) {
    int c[14], size[15] = {0}, cell = -1;
    std::copy(start, start + n, c); refine(c);
    for (int i = 0; i < n; i++) size[c[i]]++;
    for (int i = 0; i < n; i++) if (size[i] > 1 && (cell < 0 || size[i] < size[cell])) cell = i;
    if (cell < 0) {
      int dot[14]; Code k{0, 0};
      for (int i = 0; i < n; i++) dot[c[i]] = i;
      for (int i = 0, p = 0; i < n; i++) for (int j = 0; j < i; j++, p++) if ((*g)[dot[i]] >> dot[j] & 1) k.add(p);
      if (!any || k < best) { best = k; any = true; }
      return;
    }
    for (int v = 0; v < n; v++) if (c[v] == cell) {  // give v a colour of its own
      int d[14]; std::copy(c, c + n, d);
      for (int i = 0; i < n; i++) if (i != v && d[i] == cell) d[i] = cell + 1;
      search(d);
    }
  }
  Code run(const Adjacency& x) {
    g = &x; any = false; int kind[14], c[14];
    for (int i = 0; i < n; i++) {  // first colours: triangles and common neighbours
      int triangles = 0, common = 0;
      for (int j = 0; j < n; j++) if (j != i) { int k = count(x[i] & x[j]); if (x[i] >> j & 1) triangles += k; common += k * k; }
      kind[i] = triangles * 1000 + common;
    }
    for (int i = 0; i < n; i++) { c[i] = 0; for (int j = 0; j < n; j++) c[i] += kind[j] < kind[i]; }
    search(c);
    return best;
  }
};

// Every 5-regular graph can be reached from any other by switches (lines p-q and r-s become p-r and q-s), so a search that follows all switches finds them all.
static int makeGraphs(int n, int threads, const char* file) {
  Adjacency first; first.fill(0);
  for (int i = 0; i < n; i++) for (int d : {1, 2, n / 2}) for (int s : {d, n - d}) first[i] |= 1 << ((i + s) % n);
  const int SHELVES = 256;
  std::vector<std::unordered_set<Code, CodeHash>> seen(SHELVES);
  std::vector<std::mutex> lock(SHELVES);
  Canonical c0; c0.n = n; Code k0 = c0.run(first);
  seen[CodeHash()(k0) % SHELVES].insert(k0);
  std::vector<Code> now{k0}, all{k0};
  while (!now.empty()) {
    std::vector<std::vector<Code>> found(threads); std::atomic<size_t> next(0); std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back([&, t] {
      Canonical c; c.n = n;
      for (size_t i; (i = next++) < now.size();) {
        Adjacency x = decode(now[i], n); std::vector<std::array<int, 2>> e;
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (x[u] >> v & 1) e.push_back({u, v});
        for (size_t y = 0; y < e.size(); y++) for (size_t z = y + 1; z < e.size(); z++) for (int w = 0; w < 2; w++) {
          int p = e[y][0], q = e[y][1], r = e[z][w], s = e[z][1 - w];
          if (p == r || p == s || q == r || q == s || (x[p] >> r & 1) || (x[q] >> s & 1)) continue;
          Adjacency b = x;
          b[p] ^= (1 << q) | (1 << r); b[q] ^= (1 << p) | (1 << s); b[r] ^= (1 << s) | (1 << p); b[s] ^= (1 << r) | (1 << q);
          Code k = c.run(b); size_t h = CodeHash()(k) % SHELVES;
          std::lock_guard<std::mutex> hold(lock[h]);
          if (seen[h].insert(k).second) found[t].push_back(k);
        }
      }
    });
    for (auto& t : pool) t.join();
    now.clear();
    for (auto& f : found) now.insert(now.end(), f.begin(), f.end());
    all.insert(all.end(), now.begin(), now.end());
  }
  std::sort(all.begin(), all.end());  // the same file every time, whatever the number of threads
  FILE* out = fopen(file, "wb"); if (!out) { printf("cannot write %s\n", file); return 1; }
  long long connected = 0;
  for (auto& k : all) {
    Adjacency x = decode(k, n); unsigned reach = 1, old = 0;
    while (reach != old) { old = reach; for (int v = 0; v < n; v++) if (old >> v & 1) reach |= x[v]; }
    if (count(reach) == n) connected++;
    if (fwrite(&k, 16, 1, out) != 1) { printf("write error\n"); return 1; }
  }
  if (fclose(out)) { printf("write error\n"); return 1; }
  printf("n = %d: %zu graphs, %lld of them connected\n", n, all.size(), connected);
  return 0;
}

// ------------------------------------------------------------------------------------------------------------- the game
// Sets of lines are bit masks. Numbers of lines at the dots are kept in one word with one hexadecimal digit per dot, and a set of dots
// has digit 1 for each of its dots (so "low(set) / 4" is its first dot).
static const U ONES = 0x1111111111111111ull;
static inline U is(U digits, int c) { U y = digits ^ (ONES * (U)c); return ~((y + 7 * ONES) >> 3) & ONES; }  // the dots with digit c (all digits are at most 5)

struct Position { U free, blue, red, nb, nr; };  // three sets of lines; numbers of blue and red lines at each dot

struct Board {
  int n = 0, m = 0, end[40][2]; U at[16], ends[40], dots;
  bool load(const Code& k, int dotsN) {
    n = dotsN; m = 0; dots = 0; std::fill(at, at + 16, 0);
    for (int i = 0, p = 0; i < n; i++) for (int j = 0; j < i; j++, p++) if (k.has(p)) {
      if (m == 40) return false;
      end[m][0] = j; end[m][1] = i; ends[m] = 1ull << 4 * i | 1ull << 4 * j; at[i] |= 1ull << m; at[j] |= 1ull << m; m++;
    }
    for (int v = 0; v < n; v++) { dots |= 1ull << 4 * v; if (count(at[v]) != 5) return false; }
    return true;
  }
  int other(int l, int v) const { return end[l][0] ^ end[l][1] ^ v; }
  void takeRed(Position& p, int l) const { p.free &= ~(1ull << l); p.red |= 1ull << l; p.nr += ends[l]; }
  void takeBlue(Position& p, int l) const { p.free &= ~(1ull << l); p.blue |= 1ull << l; p.nb += ends[l]; }
};

// Dots where Bob threatens to make 4 blue lines certain: 2 blue and 0 red, 3 and 0, 3 and 1.
static inline U threats(const Position& p) { U r0 = is(p.nr, 0), r1 = is(p.nr, 1); return (is(p.nb, 2) & r0) | (is(p.nb, 3) & (r0 | r1)); }
// Dots where one more blue line makes such a threat.
static inline U ready(const Position& p) { U r0 = is(p.nr, 0), r1 = is(p.nr, 1); return (is(p.nb, 1) & r0) | (is(p.nb, 2) & (r0 | r1)); }

struct Solver {
  const Board* g = nullptr;
  struct Entry { U blue, red; };                // what is known about a position (Bob to move): number of the search, depth, result
  std::vector<Entry> table = std::vector<Entry>(1 << 16);
  U search = 0, visited = 0; bool gaveUp = false; int killer[16], owner[40], lastRefutation = -1;
  Solver() { std::fill(killer, killer + 16, -1); }

  bool give(int v, U& tried, U lines) {         // one more line for dot v, moving other dots to different lines if necessary
    for (U t = g->at[v] & lines & ~tried; t; t &= t - 1) {
      int l = low(t);
      if (tried >> l & 1) continue;
      tried |= 1ull << l;
      if (owner[l] < 0 || give(owner[l], tried, lines)) { owner[l] = v; return true; }
    }
    return false;
  }
  // (B): can every dot without a blue line get 2 free lines of its own, none of them in "kept"? (With full = true the owners are filled in.)
  bool pairs(const Position& p, U kept, bool full = false) {
    U bare = is(p.nb, 0) & g->dots, covered = 0, done = 0; int need[16];
    if (full) {
      std::fill(owner, owner + 40, -1);
      for (U t = bare; t; t &= t - 1) for (int k = 0; k < 2; k++) { U tried = 0; if (!give(low(t) / 4, tried, p.free & ~kept)) return false; }
      return true;
    }
    for (U t = g->dots & ~bare; t; t &= t - 1) covered |= g->at[low(t) / 4];
    U outer = p.free & ~kept & covered, inner = p.free & ~kept & ~covered;  // lines with one bare end, lines with two
    for (U t = bare; t; t &= t - 1) { int v = low(t) / 4, o = count(g->at[v] & outer); need[v] = o >= 2 ? 0 : 2 - o; if (!need[v]) done |= t & (0 - t); }
    while (done) {                              // a dot that needs nothing more leaves its lines to the neighbours
      int v = low(done) / 4; done &= done - 1; bare &= ~(1ull << 4 * v);
      for (U t = g->at[v] & inner; t; t &= t - 1) {
        int l = low(t), w = g->other(l, v); inner &= ~(1ull << l);
        if ((bare >> 4 * w & 1) && need[w] && !--need[w]) done |= 1ull << 4 * w;
      }
    }
    bool easy = true;
    for (U t = bare; t; t &= t - 1) { int v = low(t) / 4, d = count(g->at[v] & inner); if (d < need[v]) return false; if (d / 2 < need[v]) easy = false; }
    if (easy) return true;                      // lines can be shared out so that a dot with d of them gets at least d/2 (rounded down)
    std::fill(owner, owner + 40, -1);
    for (U t = bare; t; t &= t - 1) for (int v = low(t) / 4, k = 0; k < need[v]; k++) { U tried = 0; if (!give(v, tried, inner)) return false; }
    return true;
  }
  // Free lines that Alice may take without harm to (B), by the simple count alone. Only a shortcut: every other line is followed.
  U harmless(const Position& p, U kept) const {
    U bare = is(p.nb, 0) & g->dots, covered = 0, bad = 0;
    for (U t = g->dots & ~bare; t; t &= t - 1) covered |= g->at[low(t) / 4];
    U outer = p.free & ~kept & covered, inner = p.free & ~kept & ~covered;
    for (U t = bare; t; t &= t - 1) {
      U a = g->at[low(t) / 4]; int d = count(a & inner), o = count(a & outer);
      if (o + d / 2 < 2) return 0;
      if (d && o + (d - 1) / 2 < 2) bad |= a & inner;
      if (o && o - 1 + d / 2 < 2) bad |= a & outer;
    }
    return p.free & ~kept & ~bad;
  }
  // Bob to move: does he get (A) at dot v and (B) at once? Returns the line he takes, -2 if he needs no line, -1 if it does not work.
  int finish(const Position& p, int v) {
    int b = p.nb >> 4 * v & 15, r = p.nr >> 4 * v & 15; U f = g->at[v] & p.free;
    if (b >= 4) return pairs(p, 0) ? -2 : -1;
    if (b == 3 && r == 0) return pairs(p, f) ? -2 : -1;
    if (b == 3 && r == 1) { Position q = p; g->takeBlue(q, low(f)); return pairs(q, 0) ? low(f) : -1; }
    if (b == 2 && r == 0) for (U t = f; t; t &= t - 1) { Position q = p; g->takeBlue(q, low(t)); if (pairs(q, f & ~(t & (0 - t)))) return low(t); }
    return -1;
  }
  // Alice to move, Bob threatens something. Does he win against every line she can take, with at most d more forcing moves?
  bool alice(const Position& p, int d, int covers) {
    U T = threats(p), safe = 0;
    if (!T) return false;
    for (U t = T; t; t &= t - 1) {
      int v = low(t) / 4; U f = g->at[v] & p.free; int b = p.nb >> 4 * v & 15, r = p.nr >> 4 * v & 15;
      if (b == 2) for (U s = f; s; s &= s - 1) { Position q = p; g->takeBlue(q, low(s)); safe |= harmless(q, f & ~(s & (0 - s))); }
      else if (r == 0) safe |= harmless(p, f);
      else { Position q = p; g->takeBlue(q, low(f)); safe |= harmless(q, 0); }
    }
    U rest = p.free & ~safe, parry = g->at[low(T) / 4];
    for (int pass = 0; pass < 2; pass++) for (U s = rest & (pass ? ~parry : parry); s; s &= s - 1) {
      Position q = p; g->takeRed(q, low(s));
      if (!afterReply(q, T, d, covers)) return false;
    }
    return true;
  }
  // Bob to move after a reply of Alice. T = the dots he was threatening.
  bool afterReply(const Position& p, U T, int d, int covers) {
    U bare = is(p.nb, 0) & g->dots;
    if (bare & is(p.nr, 5)) return false;
    if (U full = bare & is(p.nr, 4)) {          // Alice is about to get 5 lines at a dot: Bob has to take the last one
      U last = 0; for (U t = full; t; t &= t - 1) last |= g->at[low(t) / 4] & p.free;
      if (count(last) != 1) return false;
      Position q = p; g->takeBlue(q, low(last));
      if (finishedAt(q) >= 0) return true;
      return covers <= 3 && alice(q, d, covers + 1);
    }
    for (U t = threats(p) & T; t; t &= t - 1) if (finish(p, low(t) / 4) != -1) return true;
    return bob(p, d) >= 0;
  }
  int finishedAt(const Position& p) {           // a dot where (A) and (B) are certain even with Alice to move, or -1
    for (U t = is(p.nb, 4) | is(p.nb, 5) | (is(p.nb, 3) & is(p.nr, 0)); t; t &= t - 1) if (finish(p, low(t) / 4) == -2) return low(t) / 4;
    return -1;
  }
  // Bob to move: a forcing move that wins with at most d forcing moves in all, or -1.
  int bob(const Position& p, int d) {
    if (gaveUp || d <= 0) return -1;
    if (++visited > 3000000) { gaveUp = true; return -1; }
    if (is(p.nb, 0) & is(p.nr, 4) & g->dots) return -1;
    U h = p.blue * 0x9E3779B97F4A7C15ull ^ ((p.red << 31) | (p.red >> 33)) * 0xC2B2AE3D27D4EB4Full; h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ull;
    Entry& known = table[h >> 48]; const U LOW = (1ull << 40) - 1;
    if (known.blue == (p.blue | search << 40) && (known.red & LOW) == p.red) {
      if (known.red >> 48) return (int)(known.red >> 48) - 1;
      if ((int)(known.red >> 40 & 255) >= d) return -1;
    }
    U R = ready(p), once = 0, twice = 0, untouched = is(p.nb, 0) & is(p.nr, 0), even = is(p.nb, 1) & is(p.nr, 1), two = is(p.nb, 2);
    for (U t = R; t; t &= t - 1) { U a = g->at[low(t) / 4]; twice |= once & a; once |= a; }
    once &= p.free; twice &= p.free;
    int line[40], score[40], k = 0, win = -1;   // most promising lines first
    for (U s = d == 1 ? twice : once; s; s &= s - 1) {
      int l = low(s), x = 10;
      if (l == killer[d]) x = -1;
      else if (twice >> l & 1) x = 0;           // two threats at once
      else {
        int z = (R >> 4 * g->end[l][0] & 1) ? g->end[l][0] : g->end[l][1], w = g->other(l, z);
        if (untouched >> 4 * w & 1) x = (g->at[w] & once & ~(1ull << l)) ? 1 : 6; else if (even >> 4 * w & 1) x = 5;
        if (two >> 4 * z & 1) x++;
      }
      line[k] = l; score[k++] = x;
    }
    for (int i = 0; i < k && win < 0; i++) {
      int j = i; for (int q = i + 1; q < k; q++) if (score[q] < score[j]) j = q;
      std::swap(line[i], line[j]); std::swap(score[i], score[j]);
      Position q = p; g->takeBlue(q, line[i]);
      if (alice(q, d - 1, 0)) { win = line[i]; killer[d] = win; }
      if (gaveUp) return -1;
    }
    known.blue = p.blue | search << 40; known.red = p.red | (U)d << 40 | (U)(win + 1) << 48;
    return win;
  }

  // Is the quiet line f a winning answer? (p: Alice has taken her first line.)
  bool answer(const Position& p0, int f) {
    Position p = p0; g->takeBlue(p, f);
    if (++search >= 1ull << 24) { search = 1; std::fill(table.begin(), table.end(), Entry{0, 0}); }
    visited = 0; gaveUp = false;
    U near = g->at[g->end[f][0]] | g->at[g->end[f][1]]; int order[40], k = 0;
    if (lastRefutation >= 0 && (p.free >> lastRefutation & 1)) order[k++] = lastRefutation;
    for (int pass = 0; pass < 2; pass++) for (U s = p.free & (pass ? ~near : near); s; s &= s - 1) if (low(s) != lastRefutation) order[k++] = low(s);
    for (int i = 0; i < k; i++) {
      Position q = p; g->takeRed(q, order[i]); bool ok = false;
      for (int d = 1; d <= 6 && !ok && !gaveUp; d++) ok = bob(q, d) >= 0;
      if (!ok) { lastRefutation = order[i]; return false; }
    }
    return true;
  }
  int firstAnswer(int e, Position& p) {         // Bob's answer to Alice's first line e, or -1. Lines far away from e are tried first.
    p = Position{(1ull << g->m) - 1, 0, 0, 0, 0}; g->takeRed(p, e); lastRefutation = -1;
    auto joined = [&](int x, int y) { return (g->at[x] & g->at[y]) != 0 && x != y; };
    std::vector<std::array<int, 2>> c; int a = g->end[e][0], b = g->end[e][1];
    for (int f = 0; f < g->m; f++) if (!(g->ends[f] & g->ends[e])) {
      int u = g->end[f][0], v = g->end[f][1], s = 4 * (joined(u, a) + joined(u, b) + joined(v, a) + joined(v, b));
      for (int z = 0; z < g->n; z++) s += z != a && z != b && joined(u, z) && joined(v, z);
      c.push_back({s, f});
    }
    std::sort(c.begin(), c.end());
    for (auto& q : c) if (answer(p, q[1])) return q[1];
    return -1;
  }
};

static std::vector<Code> readGraphs(const char* file) {
  std::vector<Code> all; FILE* in = fopen(file, "rb"); Code k;
  if (!in) { printf("cannot read %s\n", file); exit(1); }
  while (fread(&k, 16, 1, in) == 1) all.push_back(k);
  fclose(in);
  return all;
}

static int solve(const char* file, int n, int threads, size_t part, size_t parts) {
  std::vector<Code> all = readGraphs(file); std::vector<Code> mine;
  for (size_t i = part; i < all.size(); i += parts) mine.push_back(all[i]);
  std::atomic<size_t> next(0); std::atomic<long long> openings(0), without(0), bad(0); std::vector<std::thread> pool; std::mutex print;
  for (int t = 0; t < threads; t++) pool.emplace_back([&] {
    Solver s; Board g; Position p;
    for (size_t i; (i = next++) < mine.size();) {
      if (!g.load(mine[i], n)) { bad++; continue; }
      s.g = &g;
      for (int e = 0; e < g.m; e++) {
        openings++;
        if (s.firstAnswer(e, p) >= 0) continue;
        without++;
        std::lock_guard<std::mutex> hold(print);
        printf("no answer found to %d-%d on", g.end[e][0], g.end[e][1]);
        for (int l = 0; l < g.m; l++) printf(" %d-%d", g.end[l][0], g.end[l][1]);
        printf("\n");
      }
    }
  });
  for (auto& t : pool) t.join();
  printf("n = %d, part %zu of %zu: %zu graphs, %lld first lines, %lld without a winning answer, %lld bad graphs\n", n, part, parts, mine.size(), openings.load(), without.load(), bad.load());
  return without.load() || bad.load() ? 1 : 0;
}

// The whole game tree, for graphs with at most 20 lines. Alice wins when her largest star is strictly larger than Bob's.
struct Full {
  Board g; std::vector<U> table = std::vector<U>(1 << 24); U positions = 0;
  bool bobWins(U red, U blue, bool alice) {     // with best play by both, from here on
    U free = ((1ull << g.m) - 1) & ~(red | blue); int r = 0, b = 0, rMost = 0, bMost = 0;  // largest stars now, and at most
    for (int v = 0; v < g.n; v++) {
      int x = count(g.at[v] & red), y = count(g.at[v] & blue), f = count(g.at[v] & free);
      r = std::max(r, x); b = std::max(b, y); rMost = std::max(rMost, x + f); bMost = std::max(bMost, y + f);
    }
    if (rMost <= b) return true;
    if (bMost < r) return false;
    U key = (red << 21 | blue << 1 | (U)alice) + 1, &known = table[(key * 0x9E3779B97F4A7C15ull) >> 40];
    if (known >> 1 == key) return known & 1;
    positions++;
    std::vector<std::array<int, 2>> order;      // lines at the dots that matter first
    for (U t = free; t; t &= t - 1) {
      int l = low(t), s = 0;
      for (int v : g.end[l]) { int x = count(g.at[v] & red), y = count(g.at[v] & blue); s += std::max(x * (y < 2 ? 3 : 1), y * (x < 2 ? 3 : 1)); }
      order.push_back({-s, l});
    }
    std::sort(order.begin(), order.end());
    bool result = alice;                        // Bob wins if every line of Alice, or some line of his, leads to a win
    for (auto& o : order) {
      U l = 1ull << o[1]; bool w = alice ? bobWins(red | l, blue, false) : bobWins(red, blue | l, true);
      if (w != alice) { result = w; break; }
    }
    table[(key * 0x9E3779B97F4A7C15ull) >> 40] = key << 1 | (U)result;
    return result;
  }
};
static int full(const char* file, int n) {
  int lost = 0, openings = 0; Full s; std::vector<Code> all = readGraphs(file);
  for (auto& k : all) {
    if (!s.g.load(k, n) || s.g.m > 20) { printf("this search is only for graphs with 6 or 8 dots\n"); return 1; }
    std::fill(s.table.begin(), s.table.end(), 0);
    for (int e = 0; e < s.g.m; e++) { openings++; if (!s.bobWins(1ull << e, 0, false)) lost++; }
  }
  printf("n = %d: %zu graphs, %d first lines, Alice wins after %d of them (plain search, %llu positions)\n", n, all.size(), openings, lost, (unsigned long long)s.positions);
  return lost ? 1 : 0;
}

// Whole games. Bob: his answer to the first line, then the forcing moves, then the pairs. Alice: a mixture of random lines, lines at the
// dot Bob threatens and lines at the dots where she has the most. At the end the two largest stars are compared.
static int play(const char* file, int n, long long games, unsigned seed) {
  std::vector<Code> all = readGraphs(file); std::mt19937_64 rng(seed); Solver s; Board g; long long lost = 0, stuck = 0, forced = 0, longest = 0;
  auto pick = [&](U set) { int k = (int)(rng() % count(set)); while (k--) set &= set - 1; return low(set); };
  for (long long game = 0; game < games; game++) {
    if (!g.load(all[rng() % all.size()], n)) return 1;
    s.g = &g; Position p; int f = s.firstAnswer((int)(rng() % g.m), p), style = (int)(rng() % 4), last = -1, v = -1, steps = 0; bool sure = false;
    if (f < 0) { stuck++; continue; }
    g.takeBlue(p, f);
    U kept = 0, T = 0; int own[40]; std::fill(own, own + 40, -1);
    while (p.free) {
      U want = p.free;                          // Alice
      if (style == 1 && rng() % 4) { U x = 0; for (U t = threats(p); t; t &= t - 1) x |= g.at[low(t) / 4]; if (x & p.free) want = x & p.free; }
      if (style >= 2 && rng() % 5) { int best = -1; for (int w = 0; w < n; w++) if (!(p.nb >> 4 * w & 15) && (g.at[w] & p.free) && (int)(p.nr >> 4 * w & 15) > best) { best = (int)(p.nr >> 4 * w & 15); want = g.at[w] & p.free; } }
      if (style == 3) { U x = 0; for (U t = threats(p); t; t &= t - 1) x |= g.at[low(t) / 4]; if (x & p.free && rng() % 3) want = x & p.free; }
      last = pick(want); g.takeRed(p, last);
      if (!p.free) break;
      if (!sure) {                              // Bob, still attacking
        U bare = is(p.nb, 0) & g.dots, full = bare & is(p.nr, 4); int l = -1;
        if (full) { l = low(g.at[low(full) / 4] & p.free); g.takeBlue(p, l); v = s.finishedAt(p); sure = v >= 0; T = threats(p); }
        else {
          for (U t = threats(p) & T; t && !sure; t &= t - 1) { int r = s.finish(p, low(t) / 4); if (r != -1) { v = low(t) / 4; sure = true; if (r >= 0) { g.takeBlue(p, r); l = r; } } }
          if (!sure) {
            s.search++; s.visited = 0; s.gaveUp = false;
            for (int d = 1; d <= 6 && l < 0; d++) l = s.bob(p, d);
            if (l < 0) { stuck++; break; }
            g.takeBlue(p, l); T = threats(p); steps++; forced++;
          }
        }
        if (sure) {                             // share out the pairs for the rest of the game
          kept = (p.nb >> 4 * v & 15) == 3 ? g.at[v] & p.free : 0;
          if (!s.pairs(p, kept, true)) { stuck++; break; }
          std::copy(s.owner, s.owner + 40, own);
          if (l < 0) {                          // he did not need a line for that, so he has one to spare
            U spare = p.free & ~kept; int x = spare ? pick(spare) : pick(p.free);
            g.takeBlue(p, x);
          }
        }
        continue;
      }
      int l = -1;                               // Bob, holding on to what he has
      if (kept >> last & 1) { if (kept & p.free) l = low(kept & p.free); }
      else if (own[last] >= 0 && !(p.nb >> 4 * own[last] & 15)) for (U t = p.free; t; t &= t - 1) if (own[low(t)] == own[last]) l = low(t);
      if (l < 0) l = pick(p.free & ~kept ? p.free & ~kept : p.free);
      g.takeBlue(p, l);
    }
    if (p.free) continue;                       // counted as stuck
    int red = 0, blue = 0;
    for (int w = 0; w < n; w++) { red = std::max(red, (int)(p.nr >> 4 * w & 15)); blue = std::max(blue, (int)(p.nb >> 4 * w & 15)); }
    if (red > blue) lost++;
    longest = std::max<long long>(longest, steps);
  }
  printf("n = %d: %lld whole games, Alice won %lld, Bob did not know what to do in %lld, forcing moves %lld (at most %lld in one game)\n", n, games, lost, stuck, forced, longest);
  return lost || stuck ? 1 : 0;
}

static int text(const char* file, int n, const char* out) {
  FILE* f = fopen(out, "w"); if (!f) { printf("cannot write %s\n", out); return 1; }
  for (auto& k : readGraphs(file)) {
    for (int i = 0, p = 0; i < n; i++) for (int j = 0; j < i; j++, p++) if (k.has(p)) fprintf(f, "%d-%d ", j, i);
    fprintf(f, "\n");
  }
  return fclose(f) ? 1 : 0;
}

int main(int argc, char** argv) {
  std::string what = argc > 1 ? argv[1] : "";
  if (what == "graphs" && argc == 5) return makeGraphs(atoi(argv[2]), std::max(1, atoi(argv[3])), argv[4]);
  if (what == "solve" && argc >= 5) return solve(argv[2], atoi(argv[3]), std::max(1, atoi(argv[4])), argc > 6 ? atoi(argv[5]) : 0, argc > 6 ? atoi(argv[6]) : 1);
  if (what == "full" && argc == 4) return full(argv[2], atoi(argv[3]));
  if (what == "play" && argc == 6) return play(argv[2], atoi(argv[3]), atoll(argv[4]), (unsigned)atoi(argv[5]));
  if (what == "text" && argc == 5) return text(argv[2], atoi(argv[3]), argv[4]);
  printf("five_regular graphs N THREADS OUT.bin | full IN.bin N | solve IN.bin N THREADS [PART PARTS] | play IN.bin N GAMES SEED | text IN.bin N OUT.txt\n");
  return 2;
}
