/-
Is `AliceWinsStar` ever true?  Yes: Alice wins the star game on 2 and on 3 vertices.  The known step
`star_succ` then gives that she loses on 4 and on 5.
-/
module

public import Erdos778Star.Degree

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- Red is ahead if one red degree is larger than every blue degree. -/
theorem winS_of_vertex {m : ℕ} {R B : Finset (Sym2 (Fin m))} (v : Fin m)
    (h : ∀ w, (graphOf B).degree w < (graphOf R).degree v) : winS m R B := by
  have : Nonempty (Fin m) := ⟨v⟩
  obtain ⟨w, hw⟩ := (graphOf B).exists_maximal_degree_vertex
  unfold winS
  rw [hw]
  exact lt_of_lt_of_le (h w) ((graphOf R).degree_le_maxDegree v)

/-- The same with the degrees written as sums, so that small boards can be decided. -/
theorem winS_of_sum {m : ℕ} {R B : Finset (Sym2 (Fin m))} (hR : R ⊆ boardEdges m)
    (hB : B ⊆ boardEdges m) (v : Fin m)
    (h : ∀ w, ∑ x : Fin m, ind B s(w, x) < ∑ x : Fin m, ind R s(v, x)) : winS m R B := by
  refine winS_of_vertex v fun w => ?_
  rw [degree_eq_sum hR, degree_eq_sum hB]
  exact h w

theorem aliceWinsStar_two : AliceWinsStar 2 := by
  change FirstWins 2 1 1 (winS 2) (boardEdges 2).card true ∅ ∅
  have hc : (boardEdges 2).card = 0 + 1 := by rw [card_boardEdges]; rfl
  rw [hc, firstwins_succ, if_neg (by decide), if_pos rfl]
  refine ⟨{s(0, 1)}, by decide, by decide, ?_⟩
  exact winS_of_sum (by decide) (by decide) 0 (by decide)

theorem aliceWinsStar_three : AliceWinsStar 3 := by
  change FirstWins 3 1 1 (winS 3) (boardEdges 3).card true ∅ ∅
  have hc : (boardEdges 3).card = 2 + 1 := by rw [card_boardEdges]; rfl
  rw [hc, firstwins_succ, if_neg (by decide), if_pos rfl]
  refine ⟨{s(0, 1)}, by decide, by decide, ?_⟩
  rw [firstwins_succ, if_neg (by decide), if_neg (by decide)]
  intro S hS hcard
  have hS1 : S.card = 1 := move_card (by decide) hcard
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hS1
  have he : e = s(0, 2) ∨ e = s(1, 2) := by
    have h1 : e ∈ boardEdges 3 \ ((∅ ∪ {s(0, 1)}) ∪ ∅) := hS (Finset.mem_singleton_self e)
    revert h1
    revert e
    decide
  rcases he with rfl | rfl
  · rw [firstwins_succ, if_neg (by decide), if_pos rfl]
    refine ⟨{s(1, 2)}, by decide, by decide, ?_⟩
    exact winS_of_sum (by decide) (by decide) 1 (by decide)
  · rw [firstwins_succ, if_neg (by decide), if_pos rfl]
    refine ⟨{s(0, 2)}, by decide, by decide, ?_⟩
    exact winS_of_sum (by decide) (by decide) 0 (by decide)

/-- Upstream's `star_succ` at `n = 3`: Bob wins the star game on 4 and on 5 vertices. -/
theorem not_aliceWinsStar_four_five : ¬ AliceWinsStar 4 ∧ ¬ AliceWinsStar 5 :=
  star_succ_proof (le_refl 3) aliceWinsStar_three

end Erdos778Star
