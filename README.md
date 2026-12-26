# Erdős #778: the star game

Alice and Bob take turns drawing lines on a graph, one line per turn, Alice in red and going first, Bob in blue, until every line is taken. Alice wins the star game if the most red lines at any one dot is strictly more than the most blue lines at any one dot. Otherwise Bob wins. On the complete graph with `n` dots that's `Star(n)`, and who wins it is one of the questions in [Erdős Problem #778](https://www.erdosproblems.com/778). It's still open.

Cambie and Provoost [conjecture](https://arxiv.org/abs/2505.03497) that Bob wins on every regular graph (same number of lines at every dot) except `K_2` and `K_3`. Nothing here settles that, but there are 2 pieces of it in this repository.

## Bob wins on every 4-regular graph

I haven't seen this one anywhere else. If you have, please open an issue and tell me.

**Proof.** Orient the edges so that every vertex has 2 going out and 2 coming in (an Euler tour of each component does it). Whenever Alice takes an edge, Bob takes the other edge going out of the same vertex. So every vertex ends up with at least 1 blue edge, and no red degree is above 3. The number of edges is even, so both colors get the same number and the average red degree is exactly 2.

- If some vertex has 3 red edges, some other vertex has at most 1, which means at least 3 blue ones. Bob wins.
- If no vertex has 3 red edges, every vertex has exactly 2 of each. That's a tie, and ties go to Bob. ∎

The pairing trick is a standard one (see the introduction of [Győrffy's paper](https://arxiv.org/abs/2608.11007)). All that's added here is the averaging.

**2-regular graphs** are just cycles, and Bob wins on all of them except a single triangle. Say Alice's first edge is `e`. Bob takes an edge `g` that shares no vertex with `e`, on the same cycle if it has 4 or more edges and on another cycle if it's a triangle. Alice can only take 1 of the 2 edges next to `g`, so Bob takes the other one. Now he has a vertex with 2 blue edges, and nobody can do better than 2.

[`check_regular.py`](check_regular.py) tests both on small graphs.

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

I'm a data scientist (MSDS from SMU) with an interest in number theory and mathematics, and I've been working on this problem with AI (Anthropic's Claude). Claude wrote the proofs and the code. I've read the PDF and checked the 4-regular proof by hand, and Lean has accepted everything in the table. As far as I know, no mathematician has read any of it yet, so if you find a mistake, please open an issue.

## Check it yourself

You need [Lean 4](https://lean-lang.org/install/), about 10 GB of free memory and about 11 GB of disk (mostly Lean and Mathlib).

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
| [`check_regular.py`](check_regular.py) | A small test of the 2-regular and 4-regular results (Python with `networkx`, runs in seconds) |
| `Erdos778Star/` | Our Lean files, about 1,500 lines. The game argument is in `Steal.lean`, Bob's pairing in `Pairs.lean`, the degree counts in `Degree.lean` and `NotWin.lean`, the opening moves in `Opening.lean`, the final theorems in `StarAddThree.lean`, `Density.lean`, `ThreeOfFour.lean` and `Mirror.lean` |
| `Erdos778Proof/` | 6 files copied unchanged from [YeiSimon/erdos-778-variants](https://github.com/YeiSimon/erdos-778-variants): the definitions and the `n+1` and `n+2` steps |

## Credits

- The problem is Erdős's. The `n+1` and `n+2` steps and the 2/3 bound are from A. Malekshahian and S. Spiro, [On a clique-building game of Erdős](https://arxiv.org/abs/2410.18304).
- The conjecture on regular graphs and the sizes up to 8 are from S. Cambie and M. Provoost, [On edge-colouring-games by Erdős, and Bensmail and Mc Inerney](https://arxiv.org/abs/2505.03497).
- The Lean definitions come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), and the 6 files in `Erdos778Proof/` are by YEH LI WEI. See [`NOTICE`](NOTICE).
- License: Apache 2.0.
