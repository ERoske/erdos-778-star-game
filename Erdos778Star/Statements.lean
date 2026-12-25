/-
The statements that are proved in this library.

The definitions (`AliceWinsStar`, `BiasedFirstWins`, `graphOf`, `Set.lowerDensity`) come from
`Erdos778Proof/Defs.lean`, which copies them from the Formal Conjectures project
(google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/778.lean`).

"Bob wins Star(n)" is `¬ AliceWinsStar n`: the game is finite, and Alice wins exactly when her
largest star is strictly larger than Bob's.
-/
module

public import Erdos778Proof.Defs

@[expose] public section

namespace Erdos778

/-- **The n+3 star step, even case.** If Alice wins `Star(n)` for an even `n ≥ 4`, then Bob wins
`Star(n + 3)`. This case alone gives the density corollary below (only `n ≡ 0 (mod 4)` is used
there). -/
def StarAddThreeEven : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → AliceWinsStar n → ¬ AliceWinsStar (n + 3)

/-- **The n+3 star step, case `n ≡ 1 (mod 4)`.** -/
def StarAddThreeOneModFour : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 4 = 1 → AliceWinsStar n → ¬ AliceWinsStar (n + 3)

/-- **The n+3 star step.** Let `n ≥ 4` with `n ≢ 3 (mod 4)`. If Alice wins `Star(n)`,
then Bob wins `Star(n + 3)`. -/
def StarAddThree : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 4 ≠ 3 → AliceWinsStar n → ¬ AliceWinsStar (n + 3)

/-- **The corollary.** The set of `n` for which Bob wins `Star(n)` has lower density at least
`3/4`. (The published bound, `erdos_778.variants.star_density`, is `2/3`.) -/
def StarDensityThreeQuarters : Prop :=
  (3 / 4 : ℝ) ≤ ({n : ℕ | ¬ AliceWinsStar n} : Set ℕ).lowerDensity

open scoped Classical in
/-- **The mirror bound.** On every board with at least 2 vertices, Alice cannot force her largest
star to exceed Bob's by 2 or more. -/
def StarMirrorBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ BiasedFirstWins n 1 1
    (fun red blue ↦ (graphOf blue).maxDegree + 1 < (graphOf red).maxDegree)

/-- The n+3 step follows from its two parity cases: `n ≢ 3 (mod 4)` means that
`n` is even or `n ≡ 1 (mod 4)`. -/
theorem starAddThree_of_cases (h0 : StarAddThreeEven) (h1 : StarAddThreeOneModFour) :
    StarAddThree := by
  intro n hn hmod hA
  rcases Nat.even_or_odd n with he | ho
  · exact h0 n hn he hA
  · obtain ⟨k, hk⟩ := ho
    exact h1 n hn (by omega) hA

end Erdos778
