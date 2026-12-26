// cubic_cuts.cpp - the connected cubic graphs that are NOT 3-connected: some one or two lines cut them into two parts.
// Companion of cubic_star.cpp (same folder), whose solvers it uses. The text is Star-game-cubic-graphs.pdf.
//
//   cubic_cuts claw NMAX THREADS           on which of these graphs can the first player force a claw?
//   cubic_cuts star NMAX THREADS [BITS]    the star game for every graph and every first line of Alice, then Bob's strategy is replayed
//   cubic_cuts second NMAX THREADS         on which connected cubic graphs can Maker force a claw even if Breaker moves first? (3-connected ones too)
//   cubic_cuts all NMAX THREADS FILE       writes all connected cubic graphs to FILE, including the 3-connected ones (for the second program)
//
// "Ring of diamonds": 4k dots, k >= 2 copies of K_4 minus a line (diamonds), joined to a ring by k lines.
// The program is an error (exit code 1) if the first player can force a claw on a graph with at most 8 dots or on a ring of
// diamonds, if he can't on any other graph, or if Alice wins a star game.
//
// How the graphs are made. All pieces are simple graphs; "rooted" means: every dot has 3 lines, only the root has 2.
//  * With a cut line: two rooted pieces and a line between the roots. A rooted piece is (i) a connected cubic graph with a new dot,
//    the root, on one of its lines; or (ii) a smaller rooted piece whose root is replaced by a triangle, the new root being the free
//    corner; or (iii) a smaller rooted piece with a diamond hanging at its root, the new root being the far end of the diamond.
//  * Without a cut line, but with a cut of two lines: (M minus a line), then a ladder with j >= 0 rungs, then (H minus a line), where
//    M is 3-connected (a smallest side of such a cut) and H is a smaller connected cubic graph without cut line.
//  Together with the 3-connected ones there must be 1, 2, 5, 19, 85, 509, 4060, 41301, 510489 graphs with 4, 6, ..., 20 dots (OEIS A002851).
//
// Compile:  g++ -O2 -std=c++17 -pthread cubic_cuts.cpp -o cubic_cuts      or      cl /O2 /std:c++17 /EHsc cubic_cuts.cpp
#define main cubic_star_main
#include "cubic_star.cpp"
#undef main

typedef std::set<std::string> Set;
struct Rooted { Graph g; int root; };

static std::string whole(Canon& can, const Graph& g) {                      // canonical form of a graph without a marked line
  std::string best;
  for (int e = 0; e < g.m; e++) { std::string s = can.run(g, e); if (best.empty() || s < best) best = s; }
  return best;
}
static void copy(Graph& h, const Graph& g, int shift, int skip = -1) { for (int e = 0; e < g.m; e++) if (e != skip) h.line(g.a[e] + shift, g.b[e] + shift); }
static List pairsOf(const List& graphs) {                                   // all (graph, line) up to isomorphism; the line becomes line 0
  Set s;
  Canon can;
  Graph g;
  for (auto& x : graphs) { decode(x, g); for (int e = 0; e < g.m; e++) s.insert(can.run(g, e)); }
  return List(s.begin(), s.end());
}
template <class F> static List pooled(size_t count, int threads, F f) {     // f(i, can, set) for all i < count, on several threads
  Set all;
  std::mutex mu;
  std::atomic<size_t> next(0);
  auto work = [&]() {
    Canon can;
    Set mine;
    for (;;) { size_t i = next++; if (i >= count) break; f(i, can, mine); }
    std::lock_guard<std::mutex> lock(mu);
    all.insert(mine.begin(), mine.end());
  };
  std::vector<std::thread> pool;
  for (int t = 0; t < threads; t++) pool.emplace_back(work);
  for (auto& t : pool) t.join();
  return List(all.begin(), all.end());
}
static bool ringOfDiamonds(const Graph& g) {                                // the middle lines of diamonds are the lines whose ends have two common neighbours
  int middle = 0;
  for (int e = 0; e < g.m; e++) {
    int common = 0;
    for (int v = 0; v < g.n; v++) common += v != g.a[e] && v != g.b[e] && g.find(v, g.a[e]) >= 0 && g.find(v, g.b[e]) >= 0;
    middle += common == 2;
  }
  return g.n >= 8 && 4 * middle == g.n;
}

struct Builder {
  int nmax, threads;
  std::vector<List> three, two, one;                                        // 3-connected; no cut line but a cut of two lines; with a cut line
  std::vector<List> threePairs, bridgelessPairs;
  std::vector<std::vector<Rooted>> rooted;
  Builder(int nmax_, int threads_) : nmax(nmax_), threads(threads_), three(nmax + 3), two(nmax + 3), one(nmax + 3), threePairs(nmax + 3), bridgelessPairs(nmax + 3), rooted(nmax + 3) {}

  void build(int n) {                                                       // call it for n = 4, 6, 8, ... in turn
    Canon c0;
    if (n == 4) { Graph g; g.clear(4); for (int x = 0; x < 4; x++) for (int y = x + 1; y < 4; y++) g.line(x, y); three[4].push_back(whole(c0, g)); }
    else if (n <= nmax - 4) {                                               // as in cubic_star.cpp: a new line between the middles of two lines
      const List& f = three[n - 2];
      three[n] = pooled(f.size(), threads, [&](size_t i, Canon& can, Set& mine) {
        Graph g, h;
        decode(f[i], g);
        for (int x = 0; x < g.m; x++) for (int y = x + 1; y < g.m; y++) {
          h.clear(n);
          for (int e = 0; e < g.m; e++) if (e != x && e != y) h.line(g.a[e], g.b[e]);
          h.line(g.a[x], n - 2); h.line(n - 2, g.b[x]); h.line(g.a[y], n - 1); h.line(n - 1, g.b[y]); h.line(n - 2, n - 1);
          mine.insert(whole(can, h));
        }
      });
    }
    struct Two { const std::string *m, *h; int rungs; };
    std::vector<Two> jobs;
    for (int k = 4; k <= n - 4; k += 2) for (int j = 0; n - k - 2 * j >= 4; j++) for (auto& a : threePairs[k]) for (auto& b : bridgelessPairs[n - k - 2 * j]) jobs.push_back({&a, &b, j});
    two[n] = pooled(jobs.size(), threads, [&](size_t i, Canon& can, Set& mine) {
      Graph a, b, h;
      decode(*jobs[i].m, a);
      decode(*jobs[i].h, b);
      for (int turn = 0; turn < 2; turn++) {                                // the two sides can be joined in two ways
        h.clear(n);
        copy(h, a, 0, 0);
        copy(h, b, a.n, 0);
        int p = a.a[0], q = a.b[0], d = a.n + b.n;
        for (int r = 0; r < jobs[i].rungs; r++, d += 2) { h.line(p, d); h.line(q, d + 1); h.line(d, d + 1); p = d; q = d + 1; }
        h.line(p, a.n + (turn ? b.b[0] : b.a[0]));
        h.line(q, a.n + (turn ? b.a[0] : b.b[0]));
        mine.insert(whole(can, h));
      }
    });
    std::vector<std::pair<const Rooted*, const Rooted*>> sides;
    for (int k = 5; k <= n - k; k += 2) for (auto& a : rooted[k]) for (auto& b : rooted[n - k]) sides.push_back({&a, &b});
    one[n] = pooled(sides.size(), threads, [&](size_t i, Canon& can, Set& mine) {
      const Rooted &a = *sides[i].first, &b = *sides[i].second;
      Graph h;
      h.clear(n);
      copy(h, a.g, 0);
      copy(h, b.g, a.g.n);
      h.line(a.root, a.g.n + b.root);
      mine.insert(whole(can, h));
    });
    if (n > nmax - 4) return;
    List l = three[n];
    threePairs[n] = pairsOf(l);
    l.insert(l.end(), two[n].begin(), two[n].end());
    bridgelessPairs[n] = pairsOf(l);
    l.insert(l.end(), one[n].begin(), one[n].end());
    Graph g;
    for (auto& x : pairsOf(l)) {                                            // (i)
      decode(x, g);
      Rooted r;
      r.g.clear(n + 1);
      copy(r.g, g, 0, 0);
      r.g.line(g.a[0], n); r.g.line(n, g.b[0]);
      r.root = n;
      rooted[n + 1].push_back(r);
    }
    for (auto& a : rooted[n - 1]) {                                         // (ii) the old root and the new dots n-1, n are the triangle
      Rooted r;
      r.g.clear(n + 1);
      int w[2], k = 0;
      for (int e = 0; e < a.g.m; e++) if (a.g.ends(e) >> a.root & 1) w[k++] = a.g.other(e, a.root); else r.g.line(a.g.a[e], a.g.b[e]);
      r.g.line(a.root, w[0]); r.g.line(n - 1, w[1]); r.g.line(a.root, n - 1); r.g.line(n, a.root); r.g.line(n, n - 1);
      r.root = n;
      rooted[n + 1].push_back(r);
    }
    if (n >= 8) for (auto& a : rooted[n - 3]) {                             // (iii) the diamond is n-3, n-2, n-1, n
      Rooted r;
      r.g.clear(n + 1);
      copy(r.g, a.g, 0);
      r.g.line(a.root, n - 3); r.g.line(n - 3, n - 2); r.g.line(n - 3, n - 1); r.g.line(n - 2, n - 1); r.g.line(n, n - 2); r.g.line(n, n - 1);
      r.root = n;
      rooted[n + 1].push_back(r);
    }
  }
};

static int claw(int nmax, int threads) {
  double t0 = now();
  Builder B(nmax, threads);
  int wrong = 0;
  for (int n = 4; n <= nmax; n += 2) {
    B.build(n);
    List all = B.two[n];
    all.insert(all.end(), B.one[n].begin(), B.one[n].end());
    std::atomic<size_t> next(0), first(0), rings(0), bad(0);
    auto work = [&]() {
      Attack att(17);
      Graph g;
      for (;;) {
        size_t i = next++;
        if (i >= all.size()) break;
        decode(all[i], g);
        att.start(g);
        bool win = att.win(g.lines(), g.dots()), ring = ringOfDiamonds(g);
        first += win;
        rings += ring;
        if (win == (ring || n <= 8)) bad++;
      }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    wrong += (int)bad;
    printf("n = %2d: %6d graphs with a cut line, %6d others with a cut of two lines; the first player can force a claw on %6d; %d ring of diamonds; exceptions to the theorem: %d, %.0f s\n",
           n, (int)B.one[n].size(), (int)B.two[n].size(), (int)first, (int)rings, (int)bad, now() - t0);
    fflush(stdout);
  }
  return wrong != 0;
}

static int writeAll(int nmax, int threads, const char* file) {
  Builder B(nmax + 4, threads);                                             // the builder makes 3-connected graphs only up to 4 dots below its limit
  FILE* out = fopen(file, "wt");
  if (!out) return 1;
  for (int n = 4; n <= nmax; n += 2) {
    B.build(n);
    size_t count = 0;
    for (const List* l : {&B.three[n], &B.two[n], &B.one[n]}) {
      count += l->size();
      for (auto& s : *l) { fprintf(out, "%d", n); for (unsigned char c : s) fprintf(out, " %d", c); fprintf(out, "\n"); }
    }
    printf("n = %2d: %6d connected cubic graphs, %6d of them 3-connected\n", n, (int)count, (int)B.three[n].size());
  }
  fclose(out);
  return 0;
}

static int starAll(int nmax, int threads, int bits) {
  double t0 = now();
  Builder B(nmax, threads);
  int wrong = 0;
  for (int n = 4; n <= nmax; n += 2) {
    B.build(n);
    List all = B.two[n];
    all.insert(all.end(), B.one[n].begin(), B.one[n].end());
    std::atomic<size_t> next(0), openings(0), solved(0), bob(0), alice(0), bad(0);
    std::atomic<u64> steps(0), checked(0);
    std::mutex mu;
    double told = now();
    auto work = [&]() {
      Star S(bits, 17);
      Attack fresh(17);
      Canon can;
      Graph g, h;
      for (;;) {
        size_t i = next++;
        if (i >= all.size()) break;
        decode(all[i], g);
        Set done;
        for (int e = 0; e < g.m; e++) {
          std::string c = can.run(g, e);
          if (!done.insert(c).second) continue;                             // the same first line up to symmetry
          openings++;
          if (attackWorks(S.att, g, e)) continue;                           // Bob forces a blue claw
          solved++;
          decode(c, h);
          S.start(h);
          Pos p{h.lines(), h.dots(), h.dots()};
          S.play(p, 0, false);
          int r = S.solve(p, true);
          steps += S.steps;
          if (r != Star::BOB) {
            alice++;
            std::lock_guard<std::mutex> lock(mu);
            printf("ALICE WINS: %d", n);
            for (unsigned char x : c) printf(" %d", x);
            printf("\n");
            continue;
          }
          bob++;
          fresh.start(h);
          S.seen.clear();
          S.tidy(p);
          if (!S.replay(p, fresh)) { bad++; printf("REPLAY FAILED\n"); }
          checked += S.seen.size();
        }
        std::lock_guard<std::mutex> lock(mu);
        if (now() - told > 60) { told = now(); printf("   ... %d of %d graphs, %d star games, Alice %d, %.0f s\n", (int)std::min(next.load(), all.size()), (int)all.size(), (int)solved, (int)alice, now() - t0); fflush(stdout); }
      }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    wrong += (int)alice + (int)bad;
    printf("n = %2d: %6d graphs with a cut of one or two lines, %7d first lines; Bob's attack fails after %7d of them, star games: Bob wins %d, Alice wins %d, replays that failed %d, %llu steps, %llu positions replayed, %.0f s\n",
           n, (int)all.size(), (int)openings, (int)solved, (int)bob, (int)alice, (int)bad, (unsigned long long)steps, (unsigned long long)checked, now() - t0);
    fflush(stdout);
  }
  return wrong != 0;
}

static int second(int nmax, int threads) {
  Builder B(nmax + 4, threads);
  bool shown = false;
  for (int n = 4; n <= nmax; n += 2) {
    B.build(n);
    List all = B.three[n];
    all.insert(all.end(), B.two[n].begin(), B.two[n].end());
    all.insert(all.end(), B.one[n].begin(), B.one[n].end());
    std::atomic<size_t> next(0);
    std::vector<char> maker(all.size(), 0);
    auto work = [&]() {
      Attack att(17);
      Graph g;
      for (;;) {
        size_t i = next++;
        if (i >= all.size()) break;
        decode(all[i], g);
        att.start(g);
        bool every = true;
        for (int e = 0; e < g.m && every; e++) every = attackWorks(att, g, e);
        maker[i] = every;
      }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    size_t count = std::count(maker.begin(), maker.end(), 1);
    printf("n = %2d: %6d connected cubic graphs, Maker wins as the second player on %d of them\n", n, (int)all.size(), (int)count);
    if (count && !shown) {                                                  // the smallest ones: the three neighbours of the dots 0, 1, 2, ...
      shown = true;
      for (size_t i = 0; i < all.size(); i++) if (maker[i]) { printf("  "); for (unsigned char c : all[i]) printf(" %d", c); printf("\n"); }
    }
    fflush(stdout);
  }
  return 0;
}

int main(int argc, char** argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  if (mode == "claw" && argc > 3) return claw(atoi(argv[2]), atoi(argv[3]));
  if (mode == "second" && argc > 3) return second(atoi(argv[2]), atoi(argv[3]));
  if (mode == "all" && argc > 4) return writeAll(atoi(argv[2]), atoi(argv[3]), argv[4]);
  if (mode == "star" && argc > 3) return starAll(atoi(argv[2]), atoi(argv[3]), argc > 4 ? atoi(argv[4]) : 18);
  printf("usage: cubic_cuts claw NMAX THREADS | star NMAX THREADS [BITS] | second NMAX THREADS | all NMAX THREADS FILE\n");
  return 1;
}
