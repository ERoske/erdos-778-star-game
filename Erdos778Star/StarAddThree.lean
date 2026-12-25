/-
The n+3 star step: the two opening cases and the theorems `StarAddThreeEven`,
`StarAddThreeOneModFour` and `StarAddThree` of `Statements.lean`.
-/
module

public import Erdos778Star.Opening

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

section

variable {n f : ℕ} (hn : 4 ≤ n) (hf : ∃ k, n = f + 2 * k) (hf2 : 2 ≤ f) (hA : AliceWinsStar n)
  (hdeg : ∀ b a : Finset (Sym2 (Fin n)), Done n b a → ∀ z0,
    (∀ z, (graphOf a).degree z < (graphOf b).degree z0) → n + f ≤ 2 * (graphOf b).degree z0)

include hn hf hf2 hA hdeg

/-- Case B2 of the written proof: Alice's first two edges share the vertex `a`. -/
theorem case_B2 {a b x c d : Fin (n + 3)} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hcd : c ≠ d) (hca : c ≠ a) (hda : d ≠ a) {j : ℕ}
    (hj : (boardEdges (n + 3) \ ({s(a, b)} ∪ {s(a, x)} ∪ {s(c, d)})).card ≤ j) :
    ¬ FirstWins (n + 3) 1 1 (winS (n + 3)) j false ({s(a, b)} ∪ {s(a, x)}) {s(c, d)} := by
  obtain ⟨z1, hz1⟩ := fresh ({a, b, x, c, d} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_five (a := a) (b := b) (c := x) (d := c) (e := d)
    omega)
  obtain ⟨z2, hz2⟩ := fresh ({a, b, x, c, d, z1} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_six (a := a) (b := b) (c := x) (d := c) (e := d) (f := z1)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
  obtain ⟨z1a, z1b, z1x, z1c, z1d⟩ := hz1
  obtain ⟨z2a, z2b, z2x, z2c, z2d, z21⟩ := hz2
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_layout (n := n) (by omega)
    (v1 := z1) (v2 := z2) (v3 := a) (v4 := b) (v5 := x) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨Ne.symm z21, z1a, z1b, z1x⟩, ⟨z2a, z2b, z2x⟩, ⟨hab, hax⟩, hbx⟩)
  have hsp : ∀ v, v ≠ z1 → v ≠ z2 → v ≠ a → ∀ i, v ≠ ψ (.inr i) := by
    intro v hv1 hv2 hv3 i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [h1]; exact hv1
    · rw [h2]; exact hv2
    · rw [h3]; exact hv3
  refine second_reply ψ (by omega) hA (q := none) (mate_mate hf) (by simp) (mate_fix hf) hdeg hcd
    (hsp c (Ne.symm z1c) (Ne.symm z2c) hca) (hsp d (Ne.symm z1d) (Ne.symm z2d) hda) ?_ hj
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · refine ⟨.C ⟨0, by omega⟩, ?_, by simp, ?_⟩
    · have : mate hf (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := mate_eq hf (by simp; omega)
      simp [partner, this]
    · rw [Finset.mem_singleton.mp he]
      simp only [Sd.val, h3, h4]
  · refine ⟨.C ⟨1, by omega⟩, ?_, by simp, ?_⟩
    · have : mate hf (⟨1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := mate_eq hf (by simp; omega)
      simp [partner, this]
    · rw [Finset.mem_singleton.mp he]
      simp only [Sd.val, h3, h5]

/-- Case B1 of the written proof: Alice's first two edges `a b` and `e x` are disjoint, and `e` is
not on Bob's edge `c d`. -/
theorem case_B1 {a b e x c d : Fin (n + 3)} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hec : e ≠ c) (hed : e ≠ d) (hex : e ≠ x) (hxa : x ≠ a) (hxb : x ≠ b)
    (hcd : c ≠ d) (hca : c ≠ a) (hda : d ≠ a) {j : ℕ}
    (hj : (boardEdges (n + 3) \ ({s(a, b)} ∪ {s(e, x)} ∪ {s(c, d)})).card ≤ j) :
    ¬ FirstWins (n + 3) 1 1 (winS (n + 3)) j false ({s(a, b)} ∪ {s(e, x)}) {s(c, d)} := by
  obtain ⟨z2, hz2⟩ := fresh ({a, b, x, c, d, e} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_six (a := a) (b := b) (c := x) (d := c) (e := d) (f := e)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz2
  obtain ⟨z2a, z2b, z2x, z2c, z2d, z2e⟩ := hz2
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_layout (n := n) (by omega)
    (v1 := e) (v2 := z2) (v3 := a) (v4 := b) (v5 := x) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨Ne.symm z2e, hea, heb, hex⟩, ⟨z2a, z2b, z2x⟩, ⟨hab, Ne.symm hxa⟩, Ne.symm hxb⟩)
  have hsp : ∀ v, v ≠ e → v ≠ z2 → v ≠ a → ∀ i, v ≠ ψ (.inr i) := by
    intro v hv1 hv2 hv3 i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [h1]; exact hv1
    · rw [h2]; exact hv2
    · rw [h3]; exact hv3
  have hm1 : mate hf (⟨1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := mate_eq hf (by simp; omega)
  refine second_reply ψ (by omega) hA (q := some ⟨1, by omega⟩) (mate_mate hf) ?_ (mate_fix hf)
    hdeg hcd (hsp c (Ne.symm hec) (Ne.symm z2c) hca) (hsp d (Ne.symm hed) (Ne.symm z2d) hda) ?_ hj
  · intro z hz
    rw [← Option.some.inj hz]
    exact hm1
  intro e' he
  rcases Finset.mem_union.mp he with he | he
  · refine ⟨.C ⟨0, by omega⟩, ?_, by simp, ?_⟩
    · have : mate hf (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := mate_eq hf (by simp; omega)
      simp [partner, this]
    · rw [Finset.mem_singleton.mp he]
      simp only [Sd.val, h3, h4]
  · refine ⟨.A ⟨1, by omega⟩, by simp [partner], by simp, ?_⟩
    rw [Finset.mem_singleton.mp he]
    simp only [Sd.val, h1, h5]

/-- The step from `n` to `n + 3`, with the parity input `hdeg` left open. -/
theorem step : ¬ AliceWinsStar (n + 3) := by
  intro hW
  rw [alicewins_star_unfold] at hW
  have hne := boardEdges_nonempty (m := n + 3) (by omega)
  have hN := Finset.card_pos.mpr hne
  have h00 : (boardEdges (n + 3) \ (∅ ∪ ∅)).card = (boardEdges (n + 3)).card := by simp
  -- Alice's first edge `a b`
  obtain ⟨e1, he1, h1⟩ := red_ply hN (by simpa using hne.ne_empty) hW
  have hc1 := free_left_card he1
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp (Finset.mem_sdiff.mp he1).1
  rw [Finset.empty_union] at h1 hc1
  -- Bob's answer `c d`
  obtain ⟨c, hc⟩ := fresh ({a, b} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_two (a := a) (b := b)
    omega)
  obtain ⟨d, hd⟩ := fresh ({a, b, c} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_three (a := a) (b := b) (c := c)
    omega)
  obtain ⟨g, hg⟩ := fresh ({a, b, c, d} : Finset (Fin (n + 3))) (by
    have := Finset.card_le_four (a := a) (b := b) (c := c) (d := d)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd hg
  obtain ⟨hca, hcb⟩ := hc
  obtain ⟨hda, hdb, hdc⟩ := hd
  obtain ⟨hga, hgb, hgc, hgd⟩ := hg
  have hcdf : s(c, d) ∈ boardEdges (n + 3) \ ({s(a, b)} ∪ ∅) := by
    refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨c, d, Ne.symm hdc, rfl⟩, ?_⟩
    simp [hca, hcb]
  have h2 := blue_ply (by
    have := Finset.card_pos.mpr ⟨_, hcdf⟩
    omega) (Finset.nonempty_iff_ne_empty.mp ⟨_, hcdf⟩) hcdf h1
  have hc2 := free_right_card hcdf
  rw [Finset.empty_union] at h2 hc2
  -- Alice's second edge `x y`
  have hagf : s(a, g) ∈ boardEdges (n + 3) \ ({s(a, b)} ∪ {s(c, d)}) := by
    refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨a, g, Ne.symm hga, rfl⟩, ?_⟩
    simp [hgb, hgd, hgc, hab]
  obtain ⟨e2, he2, h3⟩ := red_ply (by
    have := Finset.card_pos.mpr ⟨_, hagf⟩
    omega) (Finset.nonempty_iff_ne_empty.mp ⟨_, hagf⟩) h2
  have hc3 := free_left_card he2
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp (Finset.mem_sdiff.mp he2).1
  have hx := (Finset.mem_sdiff.mp he2).2
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hj : (boardEdges (n + 3) \ ({s(a, b)} ∪ {s(x, y)} ∪ {s(c, d)})).card
      ≤ (boardEdges (n + 3)).card - 1 - 1 - 1 := by omega
  have e1 : s(a, b) = s(b, a) := Sym2.eq_swap
  have e2 : s(x, y) = s(y, x) := Sym2.eq_swap
  by_cases hxa : x = a
  · rw [hxa] at h3 hj hx1 hxy
    exact case_B2 hn hf hf2 hA hdeg hab hxy (fun h => hx1 (by rw [h])) (Ne.symm hdc) hca hda hj h3
  by_cases hxb : x = b
  · rw [hxb] at h3 hj hx1 hxy
    rw [e1] at h3 hj hx1
    exact case_B2 hn hf hf2 hA hdeg (Ne.symm hab) hxy (fun h => hx1 (by rw [h]))
      (Ne.symm hdc) hcb hdb hj h3
  by_cases hya : y = a
  · rw [e2, hya] at h3 hj
    exact case_B2 hn hf hf2 hA hdeg hab (Ne.symm hxa) (Ne.symm hxb) (Ne.symm hdc) hca hda hj h3
  by_cases hyb : y = b
  · rw [e2, hyb, e1] at h3 hj
    exact case_B2 hn hf hf2 hA hdeg (Ne.symm hab) (Ne.symm hxb) (Ne.symm hxa)
      (Ne.symm hdc) hcb hdb hj h3
  by_cases hxcd : x = c ∨ x = d
  · have hy : y ≠ c ∧ y ≠ d := by
      rcases hxcd with h | h
      · exact ⟨fun h' => hxy (by rw [h, h']), fun h' => hx2 (by rw [h, h'])⟩
      · exact ⟨fun h' => hx2 (by rw [h, h']; exact Sym2.eq_swap), fun h' => hxy (by rw [h, h'])⟩
    rw [e2] at h3 hj
    exact case_B1 hn hf hf2 hA hdeg hab hya hyb hy.1 hy.2 (Ne.symm hxy) hxa hxb
      (Ne.symm hdc) hca hda hj h3
  · simp only [not_or] at hxcd
    exact case_B1 hn hf hf2 hA hdeg hab hxa hxb hxcd.1 hxcd.2 hxy hya hyb
      (Ne.symm hdc) hca hda hj h3

end

/-- **The n+3 star step, even case.** -/
theorem star_add_three_even : Erdos778.StarAddThreeEven := by
  intro n hn he hA
  obtain ⟨r, hr⟩ := he
  exact step (f := 2) hn ⟨r - 1, by omega⟩ le_rfl hA
    (fun b a h z0 hz => deg_even hn ⟨r, hr⟩ h z0 hz)

/-- **The n+3 star step, case n = 1 (mod 4).** -/
theorem star_add_three_one_mod_four : Erdos778.StarAddThreeOneModFour := by
  intro n hn hmod hA
  exact step (f := 3) hn ⟨(n - 3) / 2, by omega⟩ (by omega) hA
    (fun b a h z0 hz => deg_one_mod_four hn hmod h z0 hz)

/-- **The n+3 star step.** -/
theorem star_add_three : Erdos778.StarAddThree :=
  starAddThree_of_cases star_add_three_even star_add_three_one_mod_four

end Erdos778Star
