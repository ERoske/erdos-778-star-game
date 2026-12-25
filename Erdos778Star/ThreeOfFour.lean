/-
For every `k ≥ 1` Bob wins Star on at least three of the sizes `4k, 4k+1, 4k+2, 4k+3`.  This says
nothing about which three, and nothing about sizes below 4.  It is the block fact behind
`star_density_three_quarters`, counted inside one block.
-/
module

public import Erdos778Star.Density

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- Two sizes `x < y ≥ 4` in the same block of four: if Alice wins `Star(x)`, Bob wins `Star(y)`.
(`y = x+1`, `x+2`: the known star steps; `y = x+3` forces `x ≡ 0 (mod 4)`: our n+3 step.) -/
theorem block_not_both {x y : ℕ} (hx : 4 ≤ x) (hxy : x < y) (hdiv : x / 4 = y / 4)
    (hA : AliceWinsStar x) : ¬ AliceWinsStar y := by
  rcases (show y = x + 1 ∨ y = x + 2 ∨ (y = x + 3 ∧ x % 4 = 0) by omega) with
    rfl | rfl | ⟨rfl, hmod⟩
  · exact not_star_succ1 (by omega) hA
  · exact not_star_succ2 (by omega) hA
  · exact star_add_three_even x hx ⟨x / 2, by omega⟩ hA

open scoped Classical in
/-- For every `k ≥ 1`, Bob wins Star on at least three of the sizes
`4k, 4k+1, 4k+2, 4k+3`. -/
theorem star_three_of_four :
    ∀ k ≥ 1, 3 ≤ ((Finset.range 4).filter fun i ↦ ¬ AliceWinsStar (4 * k + i)).card := by
  intro k hk
  have h1 : ((Finset.range 4).filter fun i ↦ AliceWinsStar (4 * k + i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact block_not_both (x := 4 * k + i) (y := 4 * k + j) (by omega) (by omega) (by omega)
        hi.2 hj.2
    · exact block_not_both (x := 4 * k + j) (y := 4 * k + i) (by omega) (by omega) (by omega)
        hj.2 hi.2
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range 4)
    (fun i ↦ AliceWinsStar (4 * k + i))
  rw [Finset.card_range] at h2
  omega

end Erdos778Star
