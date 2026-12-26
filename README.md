# Erdős #778: the star game

Alice and Bob take turns drawing lines on a graph, one line per turn, Alice in red and going first, Bob in blue, until every line is taken. Alice wins the star game if the most red lines at any one dot is strictly more than the most blue lines at any one dot. Otherwise Bob wins. On the complete graph with `n` dots that's `Star(n)`, and who wins it is one of the questions in [Erdős Problem #778](https://www.erdosproblems.com/778). It's still open.

Cambie and Provoost [conjecture](https://arxiv.org/abs/2505.03497) that Bob wins on every regular graph (same number of lines at every dot) except `K_2` and `K_3`. Nothing here settles that, but there are 3 pieces of it in this repository (the graphs with 2 lines at every dot, the ones with 4, and nearly all the big ones with 3).

## Bob wins on every 4-regular graph

I haven't seen this one anywhere else. If you have, please open an issue and tell me.

**Proof.** Orient the edges so that every vertex has 2 going out and 2 coming in (an Euler tour of each component does it). Whenever Alice takes an edge, Bob takes the other edge going out of the same vertex. So every vertex ends up with at least 1 blue edge, and no red degree is above 3. The number of edges is even, so both colors get the same number and the average red degree is exactly 2.

- If some vertex has 3 red edges, some other vertex has at most 1, which means at least 3 blue ones. Bob wins.
- If no vertex has 3 red edges, every vertex has exactly 2 of each. That's a tie, and ties go to Bob. ∎

The pairing trick is a standard one (see the introduction of [Győrffy's paper](https://arxiv.org/abs/2608.11007)). All that's added here is the averaging.

**2-regular graphs** are just cycles, and Bob wins on all of them except a single triangle. Say Alice's first edge is `e`. Bob takes an edge `g` that shares no vertex with `e`, on the same cycle if it has 4 or more edges and on another cycle if it's a triangle. Alice can only take 1 of the 2 edges next to `g`, so Bob takes the other one. Now he has a vertex with 2 blue edges, and nobody can do better than 2.

[`check_regular.py`](check_regular.py) tests both on small graphs.

## Bob wins on every 3-connected cubic graph

This one is new as of December 26, 2026, and I haven't seen it anywhere else either. Cubic means 3 lines at every dot (so there's never an odd number of dots), and 3-connected means the graph stays in one piece no matter which 2 lines you cut, which is true of nearly every big cubic graph.

The proof is in [its own PDF](Star-game-cubic-graphs.pdf) and, unlike the 4-regular one, it needs a computer. Once Bob has all 3 lines at some dot he can't lose, so he goes after one right away, and if there are 32 or more dots he always gets it, no matter where Alice starts. With 30 or fewer, there are 13,784 openings (a graph plus Alice's first line, not counting the same one drawn a different way) where she can stop that attack, so a program checked every single one of them against everything Alice can do from there. Bob wins all 13,784.

What's left for cubic graphs is the ones where cutting 1 or 2 lines breaks a piece off. Bob wins on all of those too, up to 18 dots, but I don't have a proof for the bigger ones.

## Who can get all 3 lines at a dot?

Bob's attack is a game of its own (the claw game), and people were already studying it. Forget the red and blue stars for a minute. The first player wants all 3 lines at some dot, any dot, and the second player tries to stop it. [Győrffy's paper](https://arxiv.org/abs/2608.11007) asks which cubic graphs the second player can do that on, and conjectures that the Petersen graph isn't one of them.

The same PDF has the complete answer (also new as of December 26, and it needs the computer, too). On a connected cubic graph, the second player can stop it if there are 8 dots or fewer, or if the graph is a ring of diamonds (a diamond is 4 dots with 5 of the 6 possible lines between them, and a ring of them is exactly what it sounds like), and on all the rest the first player wins. The Petersen graph has 10 dots and no diamonds, so Győrffy's conjecture is right.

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

I'm a data scientist (MSDS from SMU) with an interest in number theory and mathematics, and I've been working on this problem with AI (Anthropic's Claude). Claude wrote the proofs and the code. I've read the PDF on the third step and checked the 4-regular proof by hand, and Lean has accepted everything in the table. The cubic proofs are brand new, so I haven't checked those by hand yet, but I do have 2 separately written programs that agree on the computer part, and GitHub [reran both](https://github.com/ERoske/erdos-778-star-game/actions/workflows/cubic.yml) on its own machines. As far as I know, no mathematician has read any of it yet, so if you find a mistake, please open an issue.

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
| [`Star-game-cubic-graphs.pdf`](Star-game-cubic-graphs.pdf) | The proofs for cubic graphs: Bob wins on the 3-connected ones, the complete answer to Győrffy's question, and the 1/14 from the claw game with the other player going first |
| `cubic/` | The programs for those proofs (`cubic_star.cpp` and `cubic_cuts.cpp`), the 13,784 openings (`fail-lists.txt`), the log of the full run (`run.txt`), a plain search of all 112 connected cubic graphs with up to 12 dots (`cubic_plain.py`), a script that follows the case analysis on all the small ones (`shrink.py`), and a second set of programs, written separately, that double checks the first (`second-program/`) |
| [`check_regular.py`](check_regular.py) | A small test of the 2-regular and 4-regular results (Python with `networkx`, runs in seconds) |
| `Erdos778Star/` | Our Lean files, about 1,500 lines. The game argument is in `Steal.lean`, Bob's pairing in `Pairs.lean`, the degree counts in `Degree.lean` and `NotWin.lean`, the opening moves in `Opening.lean`, the final theorems in `StarAddThree.lean`, `Density.lean`, `ThreeOfFour.lean` and `Mirror.lean` |
| `Erdos778Proof/` | 6 files copied unchanged from [YeiSimon/erdos-778-variants](https://github.com/YeiSimon/erdos-778-variants): the definitions and the `n+1` and `n+2` steps |

## Credits

- The problem is Erdős's. The `n+1` and `n+2` steps and the 2/3 bound are from A. Malekshahian and S. Spiro, [On a clique-building game of Erdős](https://arxiv.org/abs/2410.18304).
- The conjecture on regular graphs and the sizes up to 8 are from S. Cambie and M. Provoost, [On edge-colouring-games by Erdős, and Bensmail and Mc Inerney](https://arxiv.org/abs/2505.03497).
- The claw game belongs to other people. M. Kutz [solved](https://dmtcs.episciences.org/3422) games of this kind in 2005, and F. Galliot, S. Gravier and I. Sivignon [went further](https://arxiv.org/abs/2209.12819). C. Dowden, M. Kang, M. Mikalački and M. Stojaković [studied it](https://arxiv.org/abs/1903.11411) with the other player going first. J. C. Brinkmann [settled](https://arxiv.org/abs/2610.21878) every maximum degree except 3 (in October 2026), and L. Győrffy [asked](https://arxiv.org/abs/2608.11007) which cubic graphs are safe from it.
- The Lean definitions come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), and the 6 files in `Erdos778Proof/` are by YEH LI WEI. See [`NOTICE`](NOTICE).
- License: Apache 2.0.
