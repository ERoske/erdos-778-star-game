// star_first.cpp - the star game on every connected cubic graph with a cut of one or two lines, solved with the second program's solver (pnstar.cpp).
// usage: star_first FILE [PART PARTS]     (FILE as written by "cubic_cuts all": the number n of dots, then the three neighbours of each dot)
// Graphs without such a cut are skipped, because openings.sh covers them. PART PARTS = work on every PARTS-th graph only.
// Alice takes each line of the graph in turn as her first line, Bob moves next. Exit code 1 unless Bob wins every time.
#define main pnstar_main
#include "pnstar.cpp"
#undef main
#include <map>
typedef std::vector<std::pair<int, int>> Lines;
static bool connected(int n, const Lines& E, int skip1, int skip2) {
  std::vector<int> p(n);
  for (int i = 0; i < n; i++) p[i] = i;
  auto root = [&](int x) { while (p[x] != x) x = p[x] = p[p[x]]; return x; };
  int parts = n;
  for (int e = 0; e < (int)E.size(); e++) if (e != skip1 && e != skip2) { int a = root(E[e].first), b = root(E[e].second); if (a != b) { p[a] = b; parts--; } }
  return parts == 1;
}
int main(int argc, char** argv) {
  FILE* f = argc > 1 ? fopen(argv[1], "rt") : nullptr;
  if (!f) { printf("usage: star_first FILE [PART PARTS]\n"); return 1; }
  int part = argc > 3 ? atoi(argv[2]) : 0, parts = argc > 3 ? atoi(argv[3]) : 1;
  struct Count { long long graphs = 0, first = 0, attack = 0, bob = 0, alice = 0, open = 0, steps = 0; };
  std::map<int, Count> counts;
  static char buf[4096];
  Star S(18, 20);
  PN N(S, 20);
  N.limit = 200000000;
  long long line = 0;
  while (fgets(buf, 4096, f)) {
    if (line++ % parts != part) continue;
    char* q = buf;
    int n = strtol(q, &q, 10);
    Lines E;
    for (int i = 0; i < n; i++) for (int j = 0; j < 3; j++) { int w = strtol(q, &q, 10); if (w > i) E.push_back({i, w}); }
    if ((int)E.size() * 2 != 3 * n) { printf("bad line: %s", buf); return 1; }
    bool cut = false;
    for (int a = 0; a < (int)E.size() && !cut; a++) for (int b = a + 1; b < (int)E.size() && !cut; b++) cut = !connected(n, E, a, b);
    if (!cut) continue;
    Count& c = counts[n];
    c.graphs++;
    S.init(n, E);
    for (int e = 0; e < S.m.L; e++) {
      auto p = S.start();
      S.play(p, e, 0);
      c.first++;
      Pos t = p;
      S.norm(t);
      if (S.m.mwin(t.fr, t.B)) { c.attack++; continue; }      // Bob can force a claw
      N.clear();
      int r = N.solve(p);
      c.steps += N.mids;
      if (r == 1) c.bob++; else { if (r == 2) c.alice++; else c.open++; printf("%s after line %d-%d: %s", r == 2 ? "ALICE WINS" : "not decided", S.m.eu[e], S.m.ew[e], buf); }
    }
  }
  bool good = true;
  for (auto& x : counts) {
    Count& c = x.second;
    printf("n = %d : %lld graphs with a cut, %lld first lines, Bob forces a claw after %lld ; of the others Bob wins %lld , Alice wins %lld , not decided %lld ( %lld steps)\n", x.first, c.graphs, c.first, c.attack, c.bob, c.alice, c.open, c.steps);
    if (c.alice || c.open || c.attack + c.bob != c.first) good = false;
  }
  return good ? 0 : 1;
}
