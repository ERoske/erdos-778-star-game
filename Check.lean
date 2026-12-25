import Erdos778Star.StarAddThree
import Erdos778Star.Density
import Erdos778Star.ThreeOfFour
import Erdos778Star.Mirror
import Erdos778Star.Sanity

/-!
Run this with `lake env lean Check.lean`. No output and exit code 0 means that everything is fine.

Each `example` writes one theorem out in full, using only names from `Erdos778Proof/Defs.lean`, and
gives the theorem from this repository as its proof. So this file compiles only if the theorems prove
exactly these statements. The `#guard_msgs` lines fail if a proof rests on anything beyond Lean's
three standard axioms (a `sorry` would show up as `sorryAx`).
-/

open Erdos778

-- 1. If Alice wins Star(n), n ≥ 4 and n ≢ 3 (mod 4), then Bob wins Star(n + 3).
example : ∀ n : ℕ, 4 ≤ n → n % 4 ≠ 3 → AliceWinsStar n → ¬ AliceWinsStar (n + 3) :=
  Erdos778Star.star_add_three

-- 2. For every k ≥ 1, Bob wins at least three of Star(4k), Star(4k+1), Star(4k+2), Star(4k+3).
open scoped Classical in
example : ∀ k ≥ 1, 3 ≤ ((Finset.range 4).filter fun i ↦ ¬ AliceWinsStar (4 * k + i)).card :=
  Erdos778Star.star_three_of_four

-- 3. The set of n for which Bob wins Star(n) has lower density at least 3/4.
example : (3 / 4 : ℝ) ≤ ({n : ℕ | ¬ AliceWinsStar n} : Set ℕ).lowerDensity :=
  Erdos778Star.star_density_three_quarters

-- 4. For n ≥ 2, Alice cannot force her largest star to exceed Bob's by 2 or more.
open scoped Classical in
example : ∀ n : ℕ, 2 ≤ n → ¬ BiasedFirstWins n 1 1
    (fun red blue ↦ (graphOf blue).maxDegree + 1 < (graphOf red).maxDegree) :=
  Erdos778Star.star_mirror_bound

-- 5. A sanity check of the definitions: Alice wins on 2 and 3 vertices and loses on 4 and 5.
example : AliceWinsStar 2 ∧ AliceWinsStar 3 ∧ ¬ AliceWinsStar 4 ∧ ¬ AliceWinsStar 5 :=
  ⟨Erdos778Star.aliceWinsStar_two, Erdos778Star.aliceWinsStar_three,
    Erdos778Star.not_aliceWinsStar_four_five⟩

/-- info: 'Erdos778Star.star_add_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos778Star.star_add_three

/-- info: 'Erdos778Star.star_three_of_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos778Star.star_three_of_four

/-- info: 'Erdos778Star.star_density_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos778Star.star_density_three_quarters

/-- info: 'Erdos778Star.star_mirror_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos778Star.star_mirror_bound
