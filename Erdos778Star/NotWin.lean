/-
The n+3 star step: no finished board that Bob's play can lead to is a win for Alice (Claims 1 and 3
and the conclusion of the written proof).
-/
module

public import Erdos778Star.Degree

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

variable {n m : ℕ} (ψ : Fin n ⊕ Fin 3 ≃ Fin m)

theorem not_win (hn : 0 < n) {q : Option (Fin n)} {μ : Fin n → Fin n} {f : ℕ}
    (hμ : ∀ z, μ (μ z) = z) (hq : ∀ z, q = some z → μ z = z)
    (hfix : (Finset.univ.filter fun z => μ z = z).card ≤ f)
    (hdeg : ∀ b a : Finset (Sym2 (Fin n)), Done n b a → ∀ z0,
      (∀ z, (graphOf a).degree z < (graphOf b).degree z0) → n + f ≤ 2 * (graphOf b).degree z0)
    {R B : Finset (Sym2 (Fin m))} {b a : Finset (Sym2 (Fin n))}
    (h : Final (lift ψ) (Pairs ψ q μ) (winS n) {Sd.AB.val ψ} R B b a) : ¬ winS m R B := by
  intro hwin
  have hwin' := h.win
  unfold winS at hwin hwin'
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- `z0` has the largest degree of the small game's winner
  obtain ⟨z0, hz0⟩ := (graphOf b).exists_maximal_degree_vertex
  have hz : ∀ z, (graphOf a).degree z < (graphOf b).degree z0 := fun z =>
    lt_of_le_of_lt ((graphOf a).degree_le_maxDegree z) (hz0 ▸ hwin')
  have hbig := hdeg b a ⟨h.vfull, h.hb, h.ha, h.dis, h.card⟩ z0 hz
  -- `w` has Alice's largest degree on the real board
  have : Nonempty (Fin m) := ⟨ψ (.inl z0)⟩
  obtain ⟨w, hw⟩ := (graphOf R).exists_maximal_degree_vertex
  have hv : ∀ v, (graphOf B).degree v < (graphOf R).degree w := fun v =>
    lt_of_le_of_lt ((graphOf B).degree_le_maxDegree v) (hw ▸ hwin)
  -- every edge is red or blue
  have hcover : ∀ e ∈ boardEdges m, e ∉ R → e ∈ B := by
    intro e he heR
    by_contra hh
    have h1 : e ∈ boardEdges m \ (R ∪ B) := by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨he, heR, hh⟩
    rw [h.full] at h1
    exact absurd h1 (Finset.notMem_empty _)
  have hrl : ∀ s : Sd n, ind R (s.val ψ) + ind B (s.val ψ) = 1 := by
    intro s
    by_cases h1 : s.val ψ ∈ R
    · have h2 := Finset.disjoint_left.mp h.disj h1
      simp [ind, h1, h2]
    · have h2 := hcover _ (val_board ψ s) h1
      simp [ind, h1, h2]
  -- Claim 1
  have hpair : ∀ s : Sd n, partner q μ s ≠ s →
      ind R (s.val ψ) + ind R ((partner q μ s).val ψ) ≤ 1 := by
    intro s hs
    by_cases h1 : s.val ψ ∈ R
    · have h2 := h.pair _ _ ⟨s, hs, rfl, rfl⟩ h1
      simp [ind, h1, h2]
    · have h2 := hrl (partner q μ s)
      have h3 : ind R (s.val ψ) = 0 := by simp [ind, h1]
      omega
  have hAB : ind B (Sd.AB.val ψ) = 1 := by
    have h1 : Sd.AB.val ψ ∈ B := h.start (Finset.mem_singleton_self _)
    simp [ind, h1]
  -- the sub-board
  have hSred : ∀ z, ∑ z', ind R (lift ψ s(z, z')) ≤ (graphOf a).degree z := by
    intro z
    rw [degree_eq_sum h.ha]
    refine Finset.sum_le_sum fun z' _ => ?_
    by_cases h1 : lift ψ s(z, z') ∈ R
    · have hne : z ≠ z' := fun hh => ne_of_mem_board (h.hR h1) (by rw [hh])
      have h2 := h.red _ (mem_boardEdges_iff.mpr ⟨z, z', hne, rfl⟩) h1
      simp [ind, h1, h2]
    · simp [ind, h1]
  have hSblue : (graphOf b).degree z0 ≤ ∑ z', ind B (lift ψ s(z0, z')) := by
    rw [degree_eq_sum h.hb]
    refine Finset.sum_le_sum fun z' _ => ?_
    by_cases h1 : s(z0, z') ∈ b
    · have h2 := hcover _ (lift_board ψ _ (h.hb h1))
        fun hh => Finset.disjoint_left.mp h.dis h1 (h.red _ (h.hb h1) hh)
      simp [ind, h1, h2]
    · simp [ind, h1]
  -- Claim 3 (1): a vertex of the sub-board has a pair among its three cross edges
  have hthree : ∀ z, ind R ((Sd.A z).val ψ) + ind R ((Sd.B z).val ψ) + ind R ((Sd.C z).val ψ)
      ≤ 2 := by
    intro z
    have hA := hrl (.A z)
    have hC := hrl (.C z)
    by_cases h1 : q = some z
    · have e : partner q μ (.B z) = .C z := by simp [partner, h1]
      have h2 := hpair (.B z) (by rw [e]; simp)
      rw [e] at h2
      omega
    · have e : partner q μ (.A z) = .B z := by simp [partner, h1]
      have h2 := hpair (.A z) (by rw [e]; simp)
      rw [e] at h2
      omega
  have hin : ind R (Sd.AC.val ψ) + ind R (Sd.BC.val ψ) ≤ 1 := hpair .AC (by simp [partner])
  -- Claim 3 (2)
  have hone : ∑ z, (if q = some z then 1 else 0) ≤ 1 := by
    cases q with
    | none => simp
    | some z1 => simp
  have hsumA : ∑ z, ind R ((Sd.A z).val ψ) ≤ ∑ z, ind B ((Sd.B z).val ψ) + 1 := by
    have h1 : ∑ z, ind R ((Sd.A z).val ψ) ≤
        ∑ z, (ind B ((Sd.B z).val ψ) + if q = some z then 1 else 0) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hA := hrl (.A z)
      have hB := hrl (.B z)
      by_cases h1 : q = some z
      · rw [ite_eq_left h1]
        omega
      · have e : partner q μ (.A z) = .B z := by simp [partner, h1]
        have h2 := hpair (.A z) (by rw [e]; simp)
        rw [e] at h2
        rw [ite_eq_right h1]
        omega
    rw [Finset.sum_add_distrib] at h1
    omega
  have hsumB : ∑ z, ind R ((Sd.B z).val ψ) ≤ ∑ z, ind B ((Sd.A z).val ψ) + 1 := by
    have h1 : ∑ z, ind R ((Sd.B z).val ψ) ≤
        ∑ z, (ind B ((Sd.A z).val ψ) + if q = some z then 1 else 0) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hA := hrl (.A z)
      have hB := hrl (.B z)
      by_cases h1 : q = some z
      · rw [ite_eq_left h1]
        omega
      · have e : partner q μ (.A z) = .B z := by simp [partner, h1]
        have h2 := hpair (.A z) (by rw [e]; simp)
        rw [e] at h2
        rw [ite_eq_right h1]
        omega
    rw [Finset.sum_add_distrib] at h1
    omega
  -- Claim 3 (3): the matched edges at `u3`
  have hC : 2 * ∑ z, ind R ((Sd.C z).val ψ) ≤ n + f := by
    have h1 : ∑ z, ind R ((Sd.C (μ z)).val ψ) = ∑ z, ind R ((Sd.C z).val ψ) :=
      Function.Bijective.sum_comp (Function.Involutive.bijective hμ)
        (fun z => ind R ((Sd.C z).val ψ))
    have h2 : ∑ z, (ind R ((Sd.C z).val ψ) + ind R ((Sd.C (μ z)).val ψ)) ≤
        ∑ z : Fin n, (1 + if μ z = z then 1 else 0) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hCz := hrl (.C z)
      by_cases h3 : μ z = z
      · rw [ite_eq_left h3, h3]
        omega
      · have h4 : q ≠ some z := fun hh => h3 (hq z hh)
        have e : partner q μ (.C z) = .C (μ z) := by simp [partner, h4]
        have h5 := hpair (.C z) (by rw [e]; simpa using h3)
        rw [e] at h5
        rw [ite_eq_right h3]
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, ← Finset.card_filter] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  -- Bob's degree at `z0`
  have hz0B := degree_S ψ h.hB z0
  have hz0v := hv (ψ (.inl z0))
  have h3 := hthree z0
  have hA0 := hrl (.A z0)
  have hB0 := hrl (.B z0)
  have hC0 := hrl (.C z0)
  have hrAB := hrl .AB
  have hrAC := hrl .AC
  have hrBC := hrl .BC
  obtain ⟨x, rfl⟩ := ψ.surjective w
  rcases x with z | i
  · have h4 := degree_S ψ h.hR z
    have h5 := hSred z
    have h6 := hz z
    have h7 := hthree z
    omega
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · have h4 := degree_u1 ψ h.hR
      have h5 := degree_u2 ψ h.hB
      have h6 := hv (ψ (.inr 1))
      omega
    · have h4 := degree_u2 ψ h.hR
      have h5 := degree_u1 ψ h.hB
      have h6 := hv (ψ (.inr 0))
      omega
    · have h4 := degree_u3 ψ h.hR
      omega

end Erdos778Star
