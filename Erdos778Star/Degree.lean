/-
The n+3 star step: degrees on a finished board.

`deg_even`, `deg_one_mod_four`: on the small board the winner's largest degree is large (Claim 2 of
the written proof, `Star-game-n-plus-3-step.pdf`).
-/
module

public import Erdos778Proof.StarSucc
public import Erdos778Star.Pairs

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- A finished position of the small board. -/
structure Done (n : ℕ) (b a : Finset (Sym2 (Fin n))) : Prop where
  full : boardEdges n \ (b ∪ a) = ∅
  hb : b ⊆ boardEdges n
  ha : a ⊆ boardEdges n
  dis : Disjoint b a
  card : b.card ≤ a.card + 1

theorem deg_total {n : ℕ} {S : Finset (Sym2 (Fin n))} (hS : S ⊆ boardEdges n) :
    ∑ w : Fin n, (graphOf S).degree w = 2 * S.card :=
  deg_sum fun _ he => mem_boardEdges_iff.mp (hS he)

theorem deg_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) {b a : Finset (Sym2 (Fin n))}
    (h : Done n b a) (z0 : Fin n)
    (hz : ∀ z, (graphOf a).degree z < (graphOf b).degree z0) :
    n + 2 ≤ 2 * (graphOf b).degree z0 := by
  by_contra hlt
  obtain ⟨r, hr⟩ := he
  have hle : ∀ z ∈ (Finset.univ : Finset (Fin n)),
      (graphOf a).degree z + 1 ≤ (graphOf b).degree z := by
    intro z _
    have h1 := deg_sum_terminal z h.full h.dis
    have h2 := hz z
    omega
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, deg_total h.hb, deg_total h.ha] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  have := h.card
  omega

theorem deg_one_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 1) {b a : Finset (Sym2 (Fin n))}
    (h : Done n b a) (z0 : Fin n)
    (hz : ∀ z, (graphOf a).degree z < (graphOf b).degree z0) :
    n + 3 ≤ 2 * (graphOf b).degree z0 := by
  by_contra hlt
  have hle : ∀ z ∈ (Finset.univ : Finset (Fin n)),
      (graphOf a).degree z ≤ (graphOf b).degree z := by
    intro z _
    have h1 := deg_sum_terminal z h.full h.dis
    have h2 := hz z
    omega
  have hs := Finset.sum_lt_sum hle ⟨z0, Finset.mem_univ _, hz z0⟩
  have ht : ∑ z : Fin n, ((graphOf b).degree z + (graphOf a).degree z) = n * (n - 1) := by
    rw [Finset.sum_congr rfl fun z _ => deg_sum_terminal z h.full h.dis]
    simp
  rw [Finset.sum_add_distrib] at ht
  rw [deg_total h.hb, deg_total h.ha] at hs ht
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have h4 : (4 * k + 1) * (4 * k + 1 - 1) = 4 * ((4 * k + 1) * k) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [h4] at ht
  have := h.card
  omega

/-- 1 if the edge belongs to the set, 0 if not. -/
def ind {m : ℕ} (S : Finset (Sym2 (Fin m))) (e : Sym2 (Fin m)) : ℕ := if e ∈ S then 1 else 0

theorem degree_eq_sum {m : ℕ} {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) (w : Fin m) :
    (graphOf S).degree w = ∑ u, ind S s(w, u) := by
  rw [degree_graphOf, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : s(w, u) ∈ S
  · have : u ≠ w := (ne_of_mem_board (hS h)).symm
    simp [ind, h, this]
  · simp [ind, h]

theorem ind_loop {m : ℕ} {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) (w : Fin m) :
    ind S s(w, w) = 0 := by
  have : s(w, w) ∉ S := fun h => ne_of_mem_board (hS h) rfl
  simp [ind, this]

section

variable {n m : ℕ} (ψ : Fin n ⊕ Fin 3 ≃ Fin m)

theorem degree_split {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) (w : Fin m) :
    (graphOf S).degree w = ∑ z, ind S s(w, ψ (.inl z)) +
      (ind S s(w, ψ (.inr 0)) + ind S s(w, ψ (.inr 1)) + ind S s(w, ψ (.inr 2))) := by
  rw [degree_eq_sum hS, ← Equiv.sum_comp ψ, Fintype.sum_sum_type, Fin.sum_univ_three]

theorem degree_S {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) (z : Fin n) :
    (graphOf S).degree (ψ (.inl z)) = ∑ z', ind S (lift ψ s(z, z')) +
      (ind S ((Sd.A z).val ψ) + ind S ((Sd.B z).val ψ) + ind S ((Sd.C z).val ψ)) := by
  rw [degree_split ψ hS]
  simp only [lift, Sd.val, Sym2.map_mk, Sym2.eq_swap (a := ψ (.inl z)) (b := ψ (.inr _))]

theorem degree_u1 {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) :
    (graphOf S).degree (ψ (.inr 0)) = ∑ z, ind S ((Sd.A z).val ψ) +
      (ind S (Sd.AB.val ψ) + ind S (Sd.AC.val ψ)) := by
  rw [degree_split ψ hS, ind_loop hS]
  simp only [Sd.val, zero_add]

theorem degree_u2 {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) :
    (graphOf S).degree (ψ (.inr 1)) = ∑ z, ind S ((Sd.B z).val ψ) +
      (ind S (Sd.AB.val ψ) + ind S (Sd.BC.val ψ)) := by
  rw [degree_split ψ hS, ind_loop hS, Sym2.eq_swap (a := ψ (.inr 1)) (b := ψ (.inr 0))]
  simp only [Sd.val, add_zero]

theorem degree_u3 {S : Finset (Sym2 (Fin m))} (hS : S ⊆ boardEdges m) :
    (graphOf S).degree (ψ (.inr 2)) = ∑ z, ind S ((Sd.C z).val ψ) +
      (ind S (Sd.AC.val ψ) + ind S (Sd.BC.val ψ)) := by
  rw [degree_split ψ hS, ind_loop hS, Sym2.eq_swap (a := ψ (.inr 2)) (b := ψ (.inr 0)),
    Sym2.eq_swap (a := ψ (.inr 2)) (b := ψ (.inr 1))]
  simp only [Sd.val, add_zero]

end

end Erdos778Star
