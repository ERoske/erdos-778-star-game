/-
The mirror bound (the statement `StarMirrorBound` of `Statements.lean`).

Bob pairs every edge `u v` with its mirror image `u' v'`, where `'` is `Fin.rev`, and answers inside the
pairs.  This is `steal` with an empty small board.  Only "no pair is all red" is needed.
-/
module

public import Erdos778Star.Degree
public import Erdos778Star.Statements

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- Bob's pairs: an edge and its mirror image, unless they are the same edge. -/
def MirrorPairs (n : ℕ) (e f : Sym2 (Fin n)) : Prop :=
  e ∈ boardEdges n ∧ f = e.map Fin.rev ∧ f ≠ e

theorem map_rev_rev {n : ℕ} (e : Sym2 (Fin n)) : (e.map Fin.rev).map Fin.rev = e := by
  induction e using Sym2.ind with
  | _ a b => simp [Fin.rev_rev]

theorem map_rev_board {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    e.map Fin.rev ∈ boardEdges n := by
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp he
  exact mem_boardEdges_iff.mpr ⟨a.rev, b.rev, fun h => hab (Fin.rev_injective h), rfl⟩

theorem mirror_pairing (n : ℕ) (lift : Sym2 (Fin 0) → Sym2 (Fin n)) :
    Pairing lift (MirrorPairs n) where
  inj := fun x => by induction x using Sym2.ind with | _ a b => exact a.elim0
  lift_board := fun x => by induction x using Sym2.ind with | _ a b => exact a.elim0
  symm := by
    rintro e f ⟨he, rfl, hne⟩
    exact ⟨map_rev_board he, (map_rev_rev e).symm, hne.symm⟩
  uniq := by
    rintro e f g ⟨_, rfl, _⟩ ⟨_, rfl, _⟩
    rfl
  board := by
    rintro e f ⟨he, rfl, _⟩
    exact map_rev_board he
  side := fun _ _ _ x => by induction x using Sym2.ind with | _ a b => exact a.elim0
  ne := by
    rintro e f ⟨_, _, h⟩
    exact h.symm

/-- When no mirror pair is all red, the red degree of `v` is at most the blue degree of its mirror
image plus 1 (the 1 is for the edge between them). -/
theorem mirror_degree {n : ℕ} {R B : Finset (Sym2 (Fin n))} (hR : R ⊆ boardEdges n)
    (hB : B ⊆ boardEdges n) (hfull : boardEdges n \ (R ∪ B) = ∅)
    (hpair : ∀ e f, MirrorPairs n e f → e ∈ R → f ∉ R) (v : Fin n) :
    (graphOf R).degree v ≤ (graphOf B).degree v.rev + 1 := by
  rw [degree_eq_sum hR, degree_eq_sum hB]
  have h1 : ∑ w : Fin n, ind B s(v.rev, w.rev) = ∑ w, ind B s(v.rev, w) :=
    Equiv.sum_comp Fin.revPerm (fun w => ind B s(v.rev, w))
  have h2 : ∑ w, ind R s(v, w) ≤ ∑ w, (ind B s(v.rev, w.rev) + if w = v.rev then 1 else 0) := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : s(v, w) ∈ R
    · by_cases hwv : w = v.rev
      · rw [ite_eq_left hwv]
        simp [ind, hw]
      · have hne : v ≠ w := ne_of_mem_board (hR hw)
        have hf : s(v.rev, w.rev) ∉ R := by
          refine hpair _ _ ⟨hR hw, rfl, fun h => ?_⟩ hw
          rcases Sym2.eq_iff.mp h with ⟨h3, h4⟩ | ⟨h3, _⟩
          · have h5 := congrArg Fin.val h3
            have h6 := congrArg Fin.val h4
            simp only [Fin.val_rev] at h5 h6
            exact hne (Fin.ext (by omega))
          · exact hwv h3.symm
        have hmem : s(v.rev, w.rev) ∈ B := by
          by_contra hh
          have h3 : s(v.rev, w.rev) ∈ boardEdges n \ (R ∪ B) := by
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
            exact ⟨map_rev_board (hR hw), hf, hh⟩
          rw [hfull] at h3
          exact absurd h3 (Finset.notMem_empty _)
        simp [ind, hw, hmem]
    · simp [ind, hw]
  rw [Finset.sum_add_distrib, h1] at h2
  simpa using h2

/-- **The mirror bound.** On every board with at least 2 vertices Alice cannot force her largest star
to exceed Bob's by 2 or more. -/
theorem star_mirror_bound : Erdos778.StarMirrorBound := by
  intro n hn hW
  refine steal (n := 0) (m := n) (lift := Sym2.map fun a : Fin 0 => a.elim0)
    (Pr := MirrorPairs n) (W := fun _ _ => True) (B0 := ∅) (mirror_pairing n _) ?_
    (boardEdges n).card 0 ∅ ∅ ∅ ∅ (by simp) ?_ hW
  · intro R B b a h hwin
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w, hw⟩ := (graphOf R).exists_maximal_degree_vertex
    have h1 := mirror_degree h.hR h.hB h.full h.pair w
    have h2 := (graphOf B).degree_le_maxDegree w.rev
    have h3 : (graphOf B).maxDegree + 1 < (graphOf R).maxDegree := hwin
    omega
  · exact
      { hR := Finset.empty_subset _
        hB := Finset.empty_subset _
        disj := Finset.disjoint_empty_left _
        start := Finset.empty_subset _
        pair := fun _ _ _ h => absurd h (Finset.notMem_empty _)
        hb := Finset.empty_subset _
        ha := Finset.empty_subset _
        dis := Finset.disjoint_empty_left _
        card := by simp
        red := fun x => by induction x using Sym2.ind with | _ a b => exact a.elim0
        blue := fun _ h => absurd h (Finset.notMem_empty _)
        fuel := le_of_eq (by rw [Finset.empty_union, Finset.sdiff_empty, card_boardEdges]; rfl)
        virt := trivial }

end Erdos778Star
