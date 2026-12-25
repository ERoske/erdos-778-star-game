/-
The n+3 star step: the opening moves and the choice of the special vertices.
-/
module

public import Erdos778Star.NotWin
public import Erdos778Star.Statements

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- Match `f, f+1, f+2, ...` in consecutive pairs and leave `0, ..., f-1` alone. -/
def mate {n f : ℕ} (hf : ∃ k, n = f + 2 * k) (z : Fin n) : Fin n :=
  if h1 : z.val < f then z
  else if h2 : (z.val - f) % 2 = 0 then
    ⟨z.val + 1, by obtain ⟨k, hk⟩ := hf; have := z.isLt; omega⟩
  else ⟨z.val - 1, by omega⟩

theorem mate_val {n f : ℕ} (hf : ∃ k, n = f + 2 * k) (z : Fin n) :
    (mate hf z).val =
      if z.val < f then z.val else if (z.val - f) % 2 = 0 then z.val + 1 else z.val - 1 := by
  unfold mate
  split_ifs <;> rfl

theorem mate_mate {n f : ℕ} (hf : ∃ k, n = f + 2 * k) (z : Fin n) : mate hf (mate hf z) = z := by
  apply Fin.ext
  rw [mate_val, mate_val]
  split_ifs <;> omega

theorem mate_eq {n f : ℕ} (hf : ∃ k, n = f + 2 * k) {z : Fin n} (hz : z.val < f) :
    mate hf z = z := by
  apply Fin.ext
  rw [mate_val, ite_eq_left hz]

theorem mate_fix {n f : ℕ} (hf : ∃ k, n = f + 2 * k) :
    (Finset.univ.filter fun z : Fin n => mate hf z = z).card ≤ f := by
  have h : ∀ z ∈ Finset.univ.filter (fun z : Fin n => mate hf z = z),
      z.val ∈ Finset.range f := by
    intro z hz
    have h1 := congrArg Fin.val (Finset.mem_filter.mp hz).2
    rw [mate_val] at h1
    rw [Finset.mem_range]
    split_ifs at h1 <;> omega
  have := Finset.card_le_card_of_injOn Fin.val h Fin.val_injective.injOn
  rwa [Finset.card_range] at this

theorem fresh {m : ℕ} (s : Finset (Fin m)) (h : s.card < m) : ∃ v, v ∉ s := by
  by_contra hh
  push Not at hh
  rw [Finset.eq_univ_iff_forall.mpr hh, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The special vertices and two vertices of the sub-board can be put anywhere. -/
theorem exists_layout {n : ℕ} (hn : 2 ≤ n) {v1 v2 v3 v4 v5 : Fin (n + 3)}
    (hv : [v1, v2, v3, v4, v5].Nodup) :
    ∃ ψ : Fin n ⊕ Fin 3 ≃ Fin (n + 3), ψ (.inr 0) = v1 ∧ ψ (.inr 1) = v2 ∧ ψ (.inr 2) = v3 ∧
      ψ (.inl ⟨0, by omega⟩) = v4 ∧ ψ (.inl ⟨1, by omega⟩) = v5 := by
  let x : Fin 5 → Fin n ⊕ Fin 3 :=
    ![.inr 0, .inr 1, .inr 2, .inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩]
  have hx : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x]
  let y : Fin 5 → Fin (n + 3) := ![v1, v2, v3, v4, v5]
  have hy : Function.Injective y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    intro i j
    fin_cases i <;> fin_cases j <;> simp [y] <;> tauto
  have := Equiv.Perm.isMultiplyPretransitive (Fin (n + 3)) 5
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin (n + 3)))
    (⟨fun i => finSumFinEquiv (x i), finSumFinEquiv.injective.comp hx⟩ : Fin 5 ↪ Fin (n + 3))
    ⟨y, hy⟩
  have h : ∀ i, g (finSumFinEquiv (x i)) = y i := fun i => DFunLike.congr_fun hg i
  exact ⟨finSumFinEquiv.trans g, h 0, h 1, h 2, h 3, h 4⟩

section

variable {n m f : ℕ} (ψ : Fin n ⊕ Fin 3 ≃ Fin m)

/-- The position after Bob's second move: Bob has the sub-board edge `t` and `u1 u2`, and all of
Alice's edges are unpaired side edges. -/
theorem core (hn : 0 < n) (hA : AliceWinsStar n) {q : Option (Fin n)} {μ : Fin n → Fin n}
    (hμ : ∀ z, μ (μ z) = z) (hq : ∀ z, q = some z → μ z = z)
    (hfix : (Finset.univ.filter fun z => μ z = z).card ≤ f)
    (hdeg : ∀ b a : Finset (Sym2 (Fin n)), Done n b a → ∀ z0,
      (∀ z, (graphOf a).degree z < (graphOf b).degree z0) → n + f ≤ 2 * (graphOf b).degree z0)
    {t : Sym2 (Fin n)} (ht : t ∈ boardEdges n) {R : Finset (Sym2 (Fin m))}
    (hR : ∀ e ∈ R, ∃ s : Sd n, partner q μ s = s ∧ s ≠ .AB ∧ s.val ψ = e) {j : ℕ}
    (hj : (boardEdges m \ (R ∪ ({lift ψ t} ∪ {Sd.AB.val ψ}))).card ≤ j) :
    ¬ FirstWins m 1 1 (winS m) j true R ({lift ψ t} ∪ {Sd.AB.val ψ}) := by
  obtain ⟨N, hN⟩ : ∃ N, (boardEdges n).card = N + 1 :=
    ⟨(boardEdges n).card - 1, by have := Finset.card_pos.mpr ⟨t, ht⟩; omega⟩
  rw [alicewins_star_unfold, hN] at hA
  have hvirt := firstwins_forcing hA ht
  refine steal (W := winS n) (B0 := {Sd.AB.val ψ}) (pairing ψ hμ hq)
    (fun R B b a h => not_win ψ hn hμ hq hfix hdeg h) j N R _ {t} ∅ hj ?_
  exact
    { hR := fun e he => by
        obtain ⟨s, _, _, rfl⟩ := hR e he
        exact val_board ψ s
      hB := Finset.union_subset (Finset.singleton_subset_iff.mpr (lift_board ψ t ht))
        (Finset.singleton_subset_iff.mpr (val_board ψ _))
      disj := Finset.disjoint_left.mpr fun e he hb => by
        obtain ⟨s, _, hs, rfl⟩ := hR e he
        rcases Finset.mem_union.mp hb with hb | hb
        · exact lift_ne_val ψ t s (Finset.mem_singleton.mp hb).symm
        · exact hs (val_inj ψ (Finset.mem_singleton.mp hb))
      start := Finset.subset_union_right
      pair := by
        rintro e f ⟨s, hs, rfl, rfl⟩ he
        obtain ⟨s', hs', _, h1⟩ := hR _ he
        rw [val_inj ψ h1] at hs'
        exact absurd hs' hs
      hb := Finset.singleton_subset_iff.mpr ht
      ha := Finset.empty_subset _
      dis := Finset.disjoint_empty_right _
      card := by simp
      red := fun x _ => by
        constructor
        · intro h
          exact absurd h (Finset.notMem_empty _)
        · intro h
          obtain ⟨s, _, _, h1⟩ := hR _ h
          exact absurd h1.symm (lift_ne_val ψ x s)
      blue := fun x hx => by
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      fuel := by
        rw [Finset.union_empty, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ht),
          Finset.card_singleton, hN]
        omega
      virt := hvirt }

/-- The position before Bob's second move. -/
theorem second_reply (hn : 0 < n) (hA : AliceWinsStar n) {q : Option (Fin n)} {μ : Fin n → Fin n}
    (hμ : ∀ z, μ (μ z) = z) (hq : ∀ z, q = some z → μ z = z)
    (hfix : (Finset.univ.filter fun z => μ z = z).card ≤ f)
    (hdeg : ∀ b a : Finset (Sym2 (Fin n)), Done n b a → ∀ z0,
      (∀ z, (graphOf a).degree z < (graphOf b).degree z0) → n + f ≤ 2 * (graphOf b).degree z0)
    {c d : Fin m} (hcd : c ≠ d) (hc : ∀ i, c ≠ ψ (.inr i)) (hd : ∀ i, d ≠ ψ (.inr i))
    {R : Finset (Sym2 (Fin m))}
    (hR : ∀ e ∈ R, ∃ s : Sd n, partner q μ s = s ∧ s ≠ .AB ∧ s.val ψ = e) {j : ℕ}
    (hj : (boardEdges m \ (R ∪ {s(c, d)})).card ≤ j) :
    ¬ FirstWins m 1 1 (winS m) j false R {s(c, d)} := by
  intro hW
  have hit : ∀ v, (∀ i, v ≠ ψ (.inr i)) → ∃ z, ψ (.inl z) = v := by
    intro v hv
    obtain ⟨x, rfl⟩ := ψ.surjective v
    rcases x with z | i
    · exact ⟨z, rfl⟩
    · exact absurd rfl (hv i)
  obtain ⟨c', rfl⟩ := hit c hc
  obtain ⟨d', rfl⟩ := hit d hd
  have ht : s(c', d') ∈ boardEdges n :=
    mem_boardEdges_iff.mpr ⟨c', d', fun h => hcd (by rw [h]), rfl⟩
  have hl : s(ψ (.inl c'), ψ (.inl d')) = lift ψ s(c', d') := rfl
  rw [hl] at hW hj
  have hfree : Sd.AB.val ψ ∈ boardEdges m \ (R ∪ {lift ψ s(c', d')}) := by
    refine Finset.mem_sdiff.mpr ⟨val_board ψ _, fun hh => ?_⟩
    rcases Finset.mem_union.mp hh with hh | hh
    · obtain ⟨s, _, hs, h1⟩ := hR _ hh
      exact hs (val_inj ψ h1)
    · exact lift_ne_val ψ _ _ (Finset.mem_singleton.mp hh).symm
  have hpos := Finset.card_pos.mpr ⟨_, hfree⟩
  have hW' := blue_ply (by omega) (Finset.nonempty_iff_ne_empty.mp ⟨_, hfree⟩) hfree hW
  have hcard := free_right_card hfree
  exact core ψ hn hA hμ hq hfix hdeg ht hR (by omega) hW'

end

end Erdos778Star
