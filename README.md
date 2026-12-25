# Erdős #778, the star game: a third step

Alice and Bob take turns drawing lines between `n` dots, one line per turn, Alice in red and going first, Bob in blue, until every pair of dots is joined. Alice wins `Star(n)` if the most red lines at any one dot is strictly more than the most blue lines at any one dot. Otherwise Bob wins. Who wins is one of the questions in [Erdős Problem #778](https://www.erdosproblems.com/778), and it's still open.

Malekshahian and Spiro proved that if Alice wins `Star(n)` and `n ≥ 3`, then Bob wins `Star(n+1)` and `Star(n+2)`. This repository adds a third step: **if Alice wins `Star(n)` and `n ≥ 4`, then Bob wins `Star(n+3)` too.**

There are 2 kinds of proof in here, and you should trust them differently:

- **The Lean 4 files** check the third step for every `n` except those with `n ≡ 3 (mod 4)`, so 3 cases out of 4, and everything in the table below.
- **[The PDF](Star-game-n-plus-3-step.pdf)** (6 pages) proves the step for every `n ≥ 4`, and also that Bob wins `Star(9)` to `Star(13)`. The `n ≡ 3 (mod 4)` case and the 5 sizes are ordinary proofs that rely on computer searches. They are not in Lean.

| Checked in Lean | What it says |
| --- | --- |
| `star_add_three` | If Alice wins `Star(n)`, `n ≥ 4` and `n ≢ 3 (mod 4)`, then Bob wins `Star(n+3)`. |
| `star_three_of_four` | For every `k ≥ 1`, Bob wins at least 3 of the 4 games `Star(4k)`, `Star(4k+1)`, `Star(4k+2)`, `Star(4k+3)`. |
| `star_density_three_quarters` | The set of `n` for which Bob wins `Star(n)` has lower density at least 3/4. The published bound is 2/3. |
| `star_mirror_bound` | For `n ≥ 2`, Alice can't force her largest star to beat Bob's by 2 or more. |

None of this solves the problem. Nobody knows a size `n ≥ 4` that Alice wins, and nobody has proved that there isn't one.

## How this was made

An AI (Anthropic's Claude) found the proofs and wrote the new Lean files, mostly unattended. I'm a data scientist (with an MS in Data Science), I contributed the laptop, and as far as I know no mathematician has read any of it. Lean says there's no gap in the part it checked. For the rest, all you've got is 2 more sessions of the same AI reading it line by line, plus searches repeated with separately written programs, which is good but isn't Lean. None of it can say whether the result is new, so if you've seen it somewhere before, please open an issue and tell me.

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
| [`Star-game-n-plus-3-step.pdf`](Star-game-n-plus-3-step.pdf) | The proof in ordinary mathematical prose, 6 pages. The Lean proof follows Section 2. Section 3 is the case `n ≡ 3 (mod 4)`, and Section 5 is the sizes 9 to 13 |
| `Erdos778Star/` | The new Lean files, about 1,500 lines. The game argument is in `Steal.lean`, Bob's pairing in `Pairs.lean`, the degree counts in `Degree.lean` and `NotWin.lean`, the opening moves in `Opening.lean`, the final theorems in `StarAddThree.lean`, `Density.lean`, `ThreeOfFour.lean` and `Mirror.lean` |
| `Erdos778Proof/` | 6 files copied unchanged from [YeiSimon/erdos-778-variants](https://github.com/YeiSimon/erdos-778-variants): the definitions and the `n+1` and `n+2` steps |

## Credits

- The problem is Erdős's. The `n+1` and `n+2` steps and the 2/3 bound are from A. Malekshahian and S. Spiro, [On a clique-building game of Erdős](https://arxiv.org/abs/2410.18304).
- S. Cambie and M. Provoost, [On edge-colouring-games by Erdős, and Bensmail and Mc Inerney](https://arxiv.org/abs/2505.03497), settled the sizes up to 8 and conjecture that Bob wins the star game on every regular graph except `K_2` and `K_3`.
- The Lean definitions come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), and the 6 files in `Erdos778Proof/` are by YEH LI WEI. See [`NOTICE`](NOTICE).
- License: Apache 2.0.
