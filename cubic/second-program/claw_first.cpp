// claw_first.cpp - the claw game on all connected cubic graphs of a file, solved with the second program's solver (mb64.h).
// usage: claw_first FILE     (one graph per line: the number n of dots, then the three neighbours of each dot, as "cubic_cuts all" writes them)
// Theorem 2: moving first, Maker wins, except on graphs with at most 8 dots and on rings of diamonds. Exit code 1 if any graph disagrees.
// Corollary 5: on how many graphs (up to 16 dots) does Maker win even if Breaker moves first? None up to 12 dots, 5 with 14 dots, 1682 with 16.
#include "mb64.h"
#include <map>
int main(int argc, char** argv) {
  FILE* f = argc > 1 ? fopen(argv[1], "rt") : nullptr;
  if (!f) { printf("usage: claw_first FILE\n"); return 1; }
  struct Count { int graphs = 0, maker = 0, rings = 0, wrong = 0, second = 0; };
  std::map<int, Count> counts;
  static char buf[4096];
  MB m(18);
  while (fgets(buf, 4096, f)) {
    char* q = buf;
    int n = strtol(q, &q, 10), diamonds = 0;
    std::vector<std::pair<int, int>> E;
    for (int i = 0; i < n; i++) for (int j = 0; j < 3; j++) { int w = strtol(q, &q, 10); if (w > i) E.push_back({i, w}); }
    if ((int)E.size() * 2 != 3 * n) { printf("bad line: %s", buf); return 1; }
    std::vector<u32> nb(n, 0);
    for (auto& e : E) { nb[e.first] |= 1u << e.second; nb[e.second] |= 1u << e.first; }
    for (auto& e : E) diamonds += pc(nb[e.first] & nb[e.second]) == 2;       // the middle line of a diamond: its ends have two common neighbours
    bool ring = n >= 8 && 4 * diamonds == n;
    m.init(n, E);
    bool maker = m.mwin((1ull << m.L) - 1, (1ull << n) - 1);
    Count& c = counts[n];
    c.graphs++;
    c.maker += maker;
    c.rings += ring;
    c.wrong += maker == (ring || n <= 8);
    if (n > 16) continue;
    bool every = true;
    for (int e = 0; e < m.L && every; e++) every = m.mwin(((1ull << m.L) - 1) & ~(1ull << e), ((1ull << n) - 1) & ~(1ull << m.eu[e]) & ~(1ull << m.ew[e]));
    c.second += every;
  }
  int wrong = 0;
  for (auto& x : counts) {
    printf("n = %2d: %6d graphs, Maker wins on %6d; %d ring of diamonds; exceptions to the theorem: %d", x.first, x.second.graphs, x.second.maker, x.second.rings, x.second.wrong);
    if (x.first <= 16) printf("; Maker wins as the second player on %d", x.second.second);
    printf("\n");
    wrong += x.second.wrong;
    if (x.first <= 16 && x.second.second != (x.first == 14 ? 5 : x.first == 16 ? 1682 : 0)) wrong++;
  }
  return wrong != 0;
}
