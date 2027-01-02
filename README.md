# Erdős #778: the star game

Alice and Bob take turns drawing lines on a graph, one line per turn, Alice in red and going first, Bob in blue, until every line is taken. Alice wins the star game if the most red lines at any one dot is strictly more than the most blue lines at any one dot. Otherwise Bob wins. On the complete graph with `n` dots that's `Star(n)`, and who wins it is one of the questions in [Erdős Problem #778](https://www.erdosproblems.com/778). It's still open.

Cambie and Provoost [conjecture](https://arxiv.org/abs/2505.03497) that Bob wins on every regular graph (same number of lines at every dot) except `K_2` and `K_3`. Nothing here settles that, but there are 7 pieces of it in this repository (all the graphs with 2, 3 or 4 lines at every dot, and for 5 lines at every dot, all the small ones, almost all of the big ones, every single gigantic one that has no triangles in it, and every one that isn't connected).

## Bob wins on every 4-regular graph

I haven't seen this one anywhere else. If you have, please open an issue and tell me.

**Proof.** Orient the edges so that every vertex has 2 going out and 2 coming in (an Euler tour of each component does it). Whenever Alice takes an edge, Bob takes the other edge going out of the same vertex. So every vertex ends up with at least 1 blue edge, and no red degree is above 3. The number of edges is even, so both colors get the same number and the average red degree is exactly 2.

- If some vertex has 3 red edges, some other vertex has at most 1, which means at least 3 blue ones. Bob wins.
- If no vertex has 3 red edges, every vertex has exactly 2 of each. That's a tie, and ties go to Bob. ∎

The pairing trick is a standard one (see the introduction of [Győrffy's paper](https://arxiv.org/abs/2608.11007)). All that's added here is the averaging.

**2-regular graphs** are just cycles, and Bob wins on all of them except a single triangle. Say Alice's first edge is `e`. Bob takes an edge `g` that shares no vertex with `e`, on the same cycle if it has 4 or more edges and on another cycle if it's a triangle. Alice can only take 1 of the 2 edges next to `g`, so Bob takes the other one. Now he has a vertex with 2 blue edges, and nobody can do better than 2.

[`check_regular.py`](check_regular.py) tests both on small graphs.

## Bob wins on every cubic graph

This one is new as of December 29, 2026, and I haven't seen it anywhere else either. Cubic means 3 lines at every dot (so there's never an odd number of dots).

The proof is in [its own PDF](Star-game-cubic-graphs.pdf) and, unlike the 4-regular one, it needs a computer. It has 2 halves, and which one you're in depends on whether the graph comes apart when you cut 1 or 2 lines.

**It doesn't come apart** (which is true of nearly every big cubic graph). Once Bob has all 3 lines at some dot he can't lose, so he goes after one right away, and if there are 32 or more dots he always gets it, no matter where Alice starts. With 30 or fewer, there are 13,784 openings (a graph plus Alice's first line, not counting the same one drawn a different way) where she can stop that attack, so a program checked every single one of them against everything Alice can do from there. Bob wins all 13,784. This half has been up here since December 26.

**It does come apart.** Cut it there and swap the piece that comes off for a tiny one that's no better for Bob, so if he can win with the tiny one, he can win with the real one. The simplest swap is a diamond (4 dots with 5 of the 6 possible lines between them), which you can always replace with a single line, and that's the one that made the rest work. When there's nothing left to swap you're down to 1,644 small boards (Bob wins them all) and 200+ really small ones (he wins the ones he needs), and a program solved those.

I also had a program play all 2,856,753 openings on the 114,339 connected cubic graphs with 20 dots that do come apart, which doesn't use the second half at all (it's just a test), and Bob never lost.

## Bob wins on almost every 5-regular graph

This is the next one up, and it isn't finished, but as of December 31, 2026 we have a proof that takes care of almost all of them (no, I haven't seen this one anywhere else either). It's in [its own PDF](Star-game-5-regular-graphs.pdf), it's 8 pages, and it doesn't need a computer. It says 2 things:

- If the shortest loop in the graph has at least 23 lines, Bob wins.
- If you pick a 5-regular graph with `n` dots at random, the chance that it's one Bob wins goes to 100% as `n` gets bigger.

In fairness, both of those are about ridiculously big graphs (if there's no loop shorter than 23, the graph has at least 6,990,506 dots, so please don't try to draw one).

Bob wins if he gets 4 blue lines at some dot and at least 1 at every dot, because then Alice can't have 5 anywhere. Pairing takes care of the 1 at every dot, same as before, and it leaves him just enough room to go for a walk. He starts from a dot with 1 blue line and takes a line to a new dot. Now he's threatening to get 4 at the dot he just left, so Alice has to answer over there, and he does the whole thing again from the new one. What the proof does is keep a score of how many good steps he has left, minus everything that's gone wrong so far, and show that it never drops to 0. The graph runs out of lines eventually, so at some point Alice can't answer and he wins. The only way she can trip him up is to use up a whole chunk of the graph that touches his path in 2 places, and if there aren't any short loops around, that chunk has to be so big that he comes out ahead anyway.

## Bob wins on every gigantic 5-regular graph without triangles

"Almost every" still leaves room for exceptions, and this one (from January 1, 2027, so happy new year!) gets rid of a whole class of them. I haven't seen it anywhere else. If a 5-regular graph has no triangles in it and it's big enough, Bob wins, and there are no exceptions. We got there in 2 steps on the same day, so there are 2 PDFs (and neither one needs a computer):

- If there are no squares in it either, 10^200 dots is big enough. That one is [11 pages](Star-game-5-regular-girth-5.pdf).
- If there are squares, 10^(10^10) dots is big enough. That one is [17 pages](Star-game-5-regular-triangle-free.pdf).

Yes, 10^200 is a silly number (the part of the universe we can see only has something like 10^80 atoms in it, and that's just peanuts to 10^200). The other one is a 1 with 10 billion zeros after it, and you'd need about 3 million pages just to print it. Nobody tried very hard to make either one smaller. What I like about these 2 is how short the loops can be. If you hand the proof above one particular graph, it can't tell you anything unless the loops have at least 23 lines (it can live with a few short ones if they're out of the way), and now we're down to 4.

Bob still goes for a walk, except this time he knows where he's going. His first line gives him 2 dots with 1 blue line each and no red ones, and if the graph is big enough he can pick it so that there's always another way to get from one dot to the other, no matter what Alice does next. So he walks it. Every step threatens 4 blue lines at the dot he's leaving, which means Alice has to answer there, and when he gets to the other end he's threatening 2 things at once and she can only stop 1. The main thing that gets in his way is a dot that already has a red line and touches his path in 3 or 4 places, because then he can't count on getting a blue line there. So before he starts walking, he takes the line from that dot to the middle of his path. Now the dot has its blue line, and he's got a second place to start from (the middle), and if you count the ones that go through that dot there are 4 different routes he can take (5 in the shorter PDF). She gets 1 line to ruin all of them, and it takes about half of the 17 pages to show that she can't.

Squares make it harder, because then a little clump of dots that nobody has touched yet can hang onto his path in too many places, too. So he takes the shortest path he can find, and if there's a tie, he takes the one with the most lines to the 2 dots Alice just damaged (I know, it sounds backwards). Next to a path like that, there are only 3 kinds of clumps that even come close to being a problem, and the biggest one has 3 dots.

Triangles break this proof in a lot of places. The next section gets around that, but only if the graph isn't connected.

## Bob wins on every 5-regular graph that isn't connected

Not connected just means it comes in 2 or more separate pieces with no lines between them. If there are 5 lines at every dot and the graph looks like that, Bob wins, and for once it doesn't matter how big it is or whether it has triangles in it. This one's from January 2, 2027, and I haven't seen it anywhere else (I should get that printed on a T-shirt). [The PDF](Star-game-5-regular-disconnected.pdf) is 20 pages and doesn't need a computer.

Wherever Alice starts, there's a piece she hasn't touched, so that's where Bob goes, and in that piece he's the one who gets to go first. He wants 4 blue lines at some dot over there, and at least 1 at every dot on the whole graph, because then Alice can't get 5 anywhere, and if she gets to 4 in her own piece it's only a tie (and he wins ties). So the whole proof comes down to showing that if Bob goes first, he can always get both of those.

If you only want Bob to win when he goes first, that's not news. There's an old trick for it called strategy stealing, and it's about a paragraph long. But the trick doesn't tell you he gets the 4 or a line at every dot, and without those Alice could still beat him from the other piece. (If the 2 pieces look exactly alike, it's even easier, because he can copy everything she does.)

He's still walking from one dot to another one, same as above. But with triangles around, it only takes Alice a couple of lines to cut his path, and then he's stuck in a corner of the graph with just a few lines leading out of it. It turns out that's usually fine. If his dot has 2 lines into that corner, he can still win in there as long as no more than 5 others lead out of it, and if it only has 1, he can handle 6 (unless the corner is a single dot, because then there isn't much to win in there). Those numbers are exact, too. With 1 more line leading out, a program found corners where he really is stuck. So the last part of the proof is mostly counting lines, to show that she can't push him into a bad corner without leaving him a good one somewhere else.

What's left with 5 lines at every dot is the connected graphs: the gigantic ones that do have triangles, plus just about everything that's bigger than 14 dots and smaller than ridiculous.

## Bob wins on every 5-regular graph with up to 14 dots

This is the other end (from December 30). There are 3,467,299 graphs with 5 lines at every dot and 14 dots or fewer, counting the few that come in 2 separate pieces. Alice has 121,315,555 ways to start on them, and a program found Bob a winning answer to every single one.

So if the conjecture is wrong for 5 lines at every dot, the smallest graph where it goes wrong has at least 16 dots (5-regular graphs never have an odd number of them). And I won't get to 16 by checking every graph, because you'd have to go through 2,585,136,675 connected ones with that many dots (my laptop has other things to do).

The program plays the same way as the "almost every" proof. Bob answers her first line with one somewhere else that doesn't threaten anything yet, and after that he only makes moves she has to answer, until he's sure of the 4 and of the 1 at every dot. The program follows everything she could possibly do in between. With 6 or 8 dots there isn't enough room to play like that, so on those 4 graphs it searches the whole game instead.

## Who can get all 3 lines at a dot?

Bob's attack is a game of its own (the claw game), and people were already studying it. Forget the red and blue stars for a minute. The first player wants all 3 lines at some dot, any dot, and the second player tries to stop it. [Győrffy's paper](https://arxiv.org/abs/2608.11007) asks which cubic graphs the second player can do that on, and conjectures that the Petersen graph isn't one of them.

The same PDF has the complete answer (also new as of December 26, and it needs the computer, too). On a connected cubic graph, the second player can stop it if there are 8 dots or fewer, or if the graph is a ring of diamonds (the same diamonds as above, and a ring of them is exactly what it sounds like), and on all the rest the first player wins. The Petersen graph has 10 dots and no diamonds, so Győrffy's conjecture is right.

You can also give the first move to the player who's trying to stop it, which is much harder on the attacker. A [2019 paper](https://arxiv.org/abs/1903.11411) by Dowden, Kang, Mikalački and Stojaković asks how big a share of the dots the attacker can still get on a cubic graph. They proved it's never more than 1/8 and had an example with 1/24. The smallest cubic graphs where the attacker gets anything at all have 14 dots (there are exactly 5 of those), so 1/14 is possible too (that's also new as of December 26, and it took the computer again). As far as I know, the biggest possible share is still open (it's somewhere from 1/14 to 1/8).

## On the complete graph: a third step

Malekshahian and Spiro proved that if Alice wins `Star(n)` and `n ≥ 3`, then Bob wins `Star(n+1)` and `Star(n+2)`. The third step: **if Alice wins `Star(n)` and `n ≥ 4`, Bob wins `Star(n+3)` too**, so he wins at least 3 of any 4 sizes in a row (from 4 on).

**Other people posted this before I did.** Fahd AfwAllah [posted](https://github.com/srfahd/erdos-778) the step for `n ≢ 3 (mod 4)`, the 3/4 density and the sizes up to 13 on December 22, 2026 (and now claims every size up to 20). Alejandro Perez-Valseca [posted](https://github.com/alejandroperezvalseca/erdos-778) a Lean proof of the step for every `n ≥ 4` on December 23. If you want the complete version in Lean, use that one. What's here was done separately and gets the same answers.

- **[The PDF](Star-game-n-plus-3-step.pdf)** (6 pages) proves the step for every `n ≥ 4`, and also that Bob wins `Star(9)` to `Star(13)`. The `n ≡ 3 (mod 4)` case and the 5 sizes rely on computer searches, and they are not in Lean.
- **The Lean 4 files** check everything in this table:

| Checked in Lean | What it says |
| --- | --- |
| `star_add_three` | If Alice wins `Star(n)`, `n ≥ 4` and `n ≢ 3 (mod 4)`, then Bob wins `Star(n+3)`. |
| `star_three_of_four` | For every `k ≥ 1`, Bob wins at least 3 of the 4 games `Star(4k)`, `Star(4k+1)`, `Star(4k+2)`, `Star(4k+3)`. |
| `star_density_three_quarters` | The set of `n` for which Bob wins `Star(n)` has lower density at least 3/4. |
| `star_mirror_bound` | For `n ≥ 2`, Alice can't force her largest star to beat Bob's by 2 or more. (Cambie and Provoost's Proposition 1 already says this for every graph.) |

## How this was made

I'm a data scientist (MSDS from SMU) with an interest in number theory and mathematics, and I've been working on this problem with AI (Anthropic's Claude). Claude wrote the proofs and the code. I've read the PDF on the third step and checked the 4-regular proof by hand, and Lean has accepted everything in the table. The cubic proofs and the 5-regular ones are brand new, so I haven't checked those by hand yet. For the cubic ones I do have 2 separately written programs that agree on the computer part, and GitHub [reran both](https://github.com/ERoske/erdos-778-star-game/actions/workflows/cubic.yml) on its own machines. The proof for almost every 5-regular graph has nothing in it for a computer to redo, so I had 2 more copies of Claude go through it line by line looking for holes (the first one found a mistake, and it's fixed), and a program tries most of its steps on random positions (174 million checks on my laptop, plus [GitHub's own run](https://github.com/ERoske/erdos-778-star-game/actions/workflows/five-regular-proof.yml)). The one without triangles or squares got the same treatment from 2 more copies (they split it up between them, and neither one found a mistake), and a program tried Bob's way of picking a route against every answer Alice has on 84 million random boards, and he always ended up with a good route (that has [its own GitHub run](https://github.com/ERoske/erdos-778-star-game/actions/workflows/five-regular-girth5.yml), too). The longer one without triangles went to 3 more copies. They found 3 sentences that weren't true the way they were written (a few words fixed each one), and the test program for that proof tried every answer Alice has on 390 million random boards without Bob ever getting stuck ([GitHub's run](https://github.com/ERoske/erdos-778-star-game/actions/workflows/triangle-free5.yml)). The one for graphs that aren't connected went to 3 more, and they found nothing false this time, but there were 2 places where a step needed another sentence to hold up (it has them now). A program also played Bob's plan on every single connected graph with 14 dots or fewer, all 3,467,295 of them, against every answer Alice has, until he had a route she couldn't block or 2 threats at once, and he always got there ([GitHub's run](https://github.com/ERoske/erdos-778-star-game/actions/workflows/disconnected5.yml)). The graphs with up to 14 dots are nothing but a program, and [here's GitHub's rerun](https://github.com/ERoske/erdos-778-star-game/actions/workflows/five-regular.yml) of that one. As far as I know, no mathematician has read any of it yet, so if you find a mistake, please open an issue.

## Check it yourself

For the cubic graphs you need a C++ compiler and about 15 minutes (the 6 in each command is the number of threads, so change it to fit your machine):

```bash
g++ -O2 -std=c++17 -pthread cubic/cubic_star.cpp -o cubic_star
./cubic_star lists 36 6 lists.txt        # finds the 13,784 openings from scratch
./cubic_star star lists.txt 24 6         # solves the ones with 24 dots (use 4, 6, ... 30 for the rest)
g++ -O2 -std=c++17 -pthread cubic/cubic_cuts.cpp -o cubic_cuts
./cubic_cuts claw 18 6                   # the claw game on the graphs you can split by cutting 1 or 2 lines
./cubic_cuts second 14 6                 # the claw game with the other player going first (5 graphs with 14 dots, none smaller)
```

The second half of the proof takes about 40 more minutes:

```bash
g++ -O2 -std=c++17 -pthread cubic/cubic_pieces.cpp -o cubic_pieces
g++ -O2 -std=c++17 -pthread cubic/cubic_swap.cpp -o cubic_swap
./cubic_pieces parts parts.txt 6         # the pieces Bob can't just attack (1,438, and 211 that matter)
./cubic_swap parts.txt 6                 # the swaps
./cubic_pieces cases lists.txt 6         # the 1,644 small boards
./cubic_pieces small parts.txt 6         # the really small ones
```

The 5-regular graphs with up to 12 dots take about a minute:

```bash
g++ -O2 -std=c++17 -pthread five-regular/five_regular.cpp -o five_regular
for n in 6 8 10 12; do ./five_regular graphs $n 6 g$n.bin; done    # every graph with that many dots
for n in 6 8; do ./five_regular full g$n.bin $n; done              # these get a search of the whole game
for n in 10 12; do ./five_regular solve g$n.bin $n 6; done         # Bob's answer to every first line
./five_regular play g12.bin 12 100000 1                            # 100,000 whole games against a random Alice
```

14 dots works the same way (`graphs 14` and then `solve`), but plan on a day.

For the proof about almost every 5-regular graph you need a pencil (that's the only real way to check it). If you'd rather have the computer look for a mistake first, this tries a lot of its steps on random positions for a minute:

```bash
g++ -O2 -std=c++17 five-regular-proof/step_tests.cpp -o step_tests
./step_tests N 1 60                      # N is the kind of test, 1 is the seed, 60 is the seconds
```

Same thing for the one without triangles or squares:

```bash
g++ -O2 -std=c++17 five-regular-girth5/joining_tests.cpp -o joining_tests
./joining_tests 0 60 1 14                # Bob's plan against every answer, 60 seconds (run it again with a 1 in place of the 0)
python3 five-regular-girth5/contact_orders.py
python3 five-regular-girth5/detours.py 1 10
```

And for the one where squares are fine:

```bash
g++ -O2 -std=c++17 triangle-free5/route_tests.cpp -o route_tests
./route_tests 0 60 1 14                  # same idea, and again there's a case 0 and a case 1
python3 triangle-free5/small_checks.py clusters 9      # every clump with up to 9 dots
python3 triangle-free5/small_checks.py narrow 12       # the small pieces where he could get stuck looking for a first line
python3 triangle-free5/detours.py 1 10
```

For the graphs that aren't connected, this tests Bob's plan for the piece where he goes first:

```bash
g++ -O2 -std=c++17 disconnected5/strategy.cpp -o strategy
./five_regular text g12.bin 12 g12.txt   # the same graphs with 12 dots as above, one per line
./strategy file g12.txt 0 1 0 1          # his plan on every one of them
./strategy rand 20 1 60 4                # and on random ones with 20 dots for 60 seconds
./strategy w 2 5 18 1 60                 # just the corners (2 lines in, up to 5 leading out)
```

For the Lean part you need [Lean 4](https://lean-lang.org/install/), about 10 GB of free memory and about 11 GB of disk (mostly Lean and Mathlib).

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

The build prints a lot of deprecation warnings (mostly from the 6 copied files), and you can ignore those. If the last command prints nothing, Lean has accepted every theorem in the table, and none of them rests on anything beyond Lean's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Lean can't tell you whether the statements say what you think they say. For that you only have to read 2 short files: [`Erdos778Proof/Defs.lean`](Erdos778Proof/Defs.lean), which defines the game, and [`Check.lean`](Check.lean), which writes out each theorem in full.

## What's in here

| Path | What it is |
| --- | --- |
| [`Star-game-n-plus-3-step.pdf`](Star-game-n-plus-3-step.pdf) | The third step in ordinary mathematical prose. The Lean proof follows Section 2. Section 3 is the case `n ≡ 3 (mod 4)`, and Section 5 is the sizes 9 to 13 |
| [`Star-game-cubic-graphs.pdf`](Star-game-cubic-graphs.pdf) | The proofs for cubic graphs: Bob wins on all of them, the complete answer to Győrffy's question, and the 1/14 from the claw game with the other player going first |
| [`Star-game-5-regular-graphs.pdf`](Star-game-5-regular-graphs.pdf) | The proof for almost every 5-regular graph |
| [`Star-game-5-regular-girth-5.pdf`](Star-game-5-regular-girth-5.pdf) | The proof for every gigantic 5-regular graph without triangles or squares |
| [`Star-game-5-regular-triangle-free.pdf`](Star-game-5-regular-triangle-free.pdf) | The proof for every gigantic 5-regular graph without triangles |
| [`Star-game-5-regular-disconnected.pdf`](Star-game-5-regular-disconnected.pdf) | The proof for every 5-regular graph that isn't connected |
| `cubic/` | The programs for those proofs (`cubic_star.cpp` and `cubic_cuts.cpp`, plus `cubic_pieces.cpp` and `cubic_swap.cpp` for the second half), the 13,784 openings (`fail-lists.txt`), the 1,438 pieces (`parts.txt`), the logs of the full runs (`run.txt` and `run-pieces.txt`), a plain search of all 112 connected cubic graphs with up to 12 dots (`cubic_plain.py`), a script that follows the case analysis on all the small ones (`shrink.py`), and a second set of programs, written separately, that double checks the first (`second-program/`, with the second half in its folders `pieces/` and `rules/`) |
| `five-regular/` | The program for the 5-regular graphs (`five_regular.cpp`), the version I had before that one (`older_program.cpp`, which gets the same answers on everything with 10 or 12 dots and on 2,400 random graphs with 14), and the logs (`run.txt`) |
| `five-regular-proof/` | The program that tries most of the steps of the "almost every" proof on random positions (`step_tests.cpp`), and its log (`run.txt`) |
| `five-regular-girth5/` | The programs that test the proof for the gigantic ones: Bob's plan against every answer on random boards (`joining_tests.cpp`), the 600 ways 2 dots can touch the path (`contact_orders.py`) and how he picks his first line (`detours.py`), and their log (`run.txt`) |
| `triangle-free5/` | The same kind of tests for the longer proof without triangles: Bob's plan against every answer on random boards (`route_tests.cpp`), the clumps next to his path and the other small cases (`small_checks.py`), how he picks his first line (`detours.py`), and their log (`run.txt`) |
| `disconnected5/` | The program that plays Bob's plan for the graphs that aren't connected (`strategy.cpp`, which also has 5 deliberate mistakes you can switch on to see if it notices them), and its log (`run.txt`) |
| [`check_regular.py`](check_regular.py) | A small test of the 2-regular and 4-regular results (Python with `networkx`, runs in seconds) |
| `Erdos778Star/` | Our Lean files, about 1,500 lines. The game argument is in `Steal.lean`, Bob's pairing in `Pairs.lean`, the degree counts in `Degree.lean` and `NotWin.lean`, the opening moves in `Opening.lean`, the final theorems in `StarAddThree.lean`, `Density.lean`, `ThreeOfFour.lean` and `Mirror.lean` |
| `Erdos778Proof/` | 6 files copied unchanged from [YeiSimon/erdos-778-variants](https://github.com/YeiSimon/erdos-778-variants): the definitions and the `n+1` and `n+2` steps |

## Credits

- The problem is Erdős's. The `n+1` and `n+2` steps and the 2/3 bound are from A. Malekshahian and S. Spiro, [On a clique-building game of Erdős](https://arxiv.org/abs/2410.18304).
- The conjecture on regular graphs and the sizes up to 8 are from S. Cambie and M. Provoost, [On edge-colouring-games by Erdős, and Bensmail and Mc Inerney](https://arxiv.org/abs/2505.03497).
- The claw game belongs to other people. M. Kutz [solved](https://dmtcs.episciences.org/3422) games of this kind in 2005, and F. Galliot, S. Gravier and I. Sivignon [went further](https://arxiv.org/abs/2209.12819). C. Dowden, M. Kang, M. Mikalački and M. Stojaković [studied it](https://arxiv.org/abs/1903.11411) with the other player going first. J. C. Brinkmann [settled](https://arxiv.org/abs/2610.21878) every maximum degree except 3 (in October 2026), and L. Győrffy [asked](https://arxiv.org/abs/2608.11007) which cubic graphs are safe from it.
- The Lean definitions come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), and the 6 files in `Erdos778Proof/` are by YEH LI WEI. See [`NOTICE`](NOTICE).
- License: Apache 2.0.
