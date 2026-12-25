/-
The corollary: Bob wins Star(n) for a set of n of lower density at least 3/4 (the statement
`StarDensityThreeQuarters` of `Statements.lean`).

`density_of_count` is the second half of `Erdos778Proof.density_lowerBound` in
`Erdos778Proof/Density.lean` (Copyright 2026 YEH LI WEI, Apache License 2.0), with the counting
bound as a hypothesis.  `count_block` replaces the gap condition by "at most one per block of k":
that is what the n+3 step gives, because it is missing for n = 3 (mod 4).
-/
module

public import Erdos778Proof.Density
public import Erdos778Star.StarAddThree

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- At most one size per block of `k` from `s` on: the count up to `N`. -/
theorem count_block {P : ℕ → Prop} {s k : ℕ}
    (hblock : ∀ x y, s ≤ x → x < y → x / k = y / k → P x → ¬ P y) (N : ℕ) :
    ({n | P n} ∩ Set.Iio N).ncard ≤ s + N / k + 1 := by
  have h1 : ({n | P n} ∩ Set.Iio N) ⊆ Set.Iio s ∪ ({n | P n} ∩ Set.Ico s N) := by
    rintro x ⟨hx, hxN⟩
    rcases Nat.lt_or_ge x s with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx, h, hxN⟩
  have hfin : ({n | P n} ∩ Set.Ico s N).Finite :=
    (Set.finite_Ico s N).subset Set.inter_subset_right
  have h2 : ({n | P n} ∩ Set.Ico s N).ncard ≤ N / k + 1 := by
    have hIio : (Set.Iio (N / k + 1)).ncard = N / k + 1 := Set.ncard_Iio_nat _
    rw [← hIio]
    refine Set.ncard_le_ncard_of_injOn (fun w : ℕ => w / k) ?_ ?_ (Set.finite_Iio _)
    · rintro w ⟨_, hw⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hw.2.le)
    · intro x hx y hy hxy
      rcases Nat.lt_trichotomy x y with h | h | h
      · exact absurd hy.1 (hblock x y hx.2.1 h hxy hx.1)
      · exact h
      · exact absurd hx.1 (hblock y x hy.2.1 h hxy.symm hy.1)
  have h3 := Set.ncard_le_ncard h1 ((Set.finite_Iio s).union hfin)
  have h4 := Set.ncard_union_le (Set.Iio s) ({n | P n} ∩ Set.Ico s N)
  rw [Set.ncard_Iio_nat] at h4
  omega

/-- If the count of `P` below `N` is at most `s + N / k + 1`, the lower density of the complement is
at least `1 - 1 / k`. -/
theorem density_of_count {P : ℕ → Prop} {s k : ℕ} (hk : 0 < k)
    (hcnt : ∀ N, ({n | P n} ∩ Set.Iio N).ncard ≤ s + N / k + 1) :
    (1 - 1 / (k : ℝ)) ≤ {n | ¬ P n}.lowerDensity := by
  have hD : ∀ N : ℕ, 0 < N →
      (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N ≤
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N := by
    intro N hN
    have hkey : Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N
        = (((({n | ¬ P n} : Set ℕ) ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ)
          / (((Set.univ ∩ Set.Iio N).ncard : ℝ)) := rfl
    have hcomp : (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N).ncard
        = N - ({n | P n} ∩ Set.Iio N).ncard := by
      have hdisj : Disjoint (({n | P n} : Set ℕ) ∩ Set.Iio N)
          (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N) := by
        rw [Set.disjoint_left]
        intro x hx hy
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy
        exact hy.1 hx.1
      have hunion : (({n | P n} : Set ℕ) ∩ Set.Iio N)
          ∪ (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N) = Set.Iio N := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
        tauto
      have h2 := Set.ncard_union_eq hdisj
        (Set.Finite.subset (Set.finite_Iio N) Set.inter_subset_right)
        (Set.Finite.subset (Set.finite_Iio N) Set.inter_subset_right)
      rw [hunion, Set.ncard_Iio_nat] at h2
      omega
    have hcle : ({n | P n} ∩ Set.Iio N).ncard ≤ N := by
      have h := Set.ncard_le_ncard
        (Set.inter_subset_right : ({n | P n} ∩ Set.Iio N) ⊆ Set.Iio N) (Set.finite_Iio N)
      rwa [Set.ncard_Iio_nat] at h
    rw [hkey, Set.inter_univ, Set.univ_inter, hcomp, Nat.cast_sub hcle, Set.ncard_Iio_nat]
    have hcb : ((({n | P n} ∩ Set.Iio N).ncard : ℝ)) ≤ (s : ℝ) + ((N / k : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcnt N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hk0 : k ≠ 0 := by omega
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hNne : (N : ℝ) ≠ 0 := by
      have h : N ≠ 0 := by omega
      exact_mod_cast h
    have hNk : ((N / k : ℕ) : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
      have h := Nat.div_mul_le_self N k
      have h2 : (((N / k) * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_mul] at h2
    have hNk1 : ((N / k : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (k : ℝ) := by
      field_simp
      linarith
    have hmono : ((({n | P n} ∩ Set.Iio N).ncard : ℝ)) / (N : ℝ)
        ≤ ((s : ℝ) + ((N / k : ℕ) : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcb hNpos.le
    have hsplit : (((s : ℝ) + ((N / k : ℕ) : ℝ) + 1) / (N : ℝ))
        = (s : ℝ) / (N : ℝ) + ((N / k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    have hsum : ((s : ℝ) + 1) / (N : ℝ) = (s : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    have hmove : ((N : ℝ) - (({n | P n} ∩ Set.Iio N).ncard : ℝ)) / (N : ℝ)
        = 1 - (({n | P n} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by field_simp
    linarith
  have hB : ∀ᶠ N in Filter.atTop,
      (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N ≤
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hD N (by omega)
  have hu : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) Filter.atTop
      (fun N : ℕ => (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N) :=
    ⟨(1 - 1 / (k : ℝ)) - ((s : ℝ) + 1), Filter.eventually_map.mpr
      (Filter.eventually_ge_atTop 1 |>.mono fun N hN => by
        have h1 : ((s : ℝ) + 1) / N ≤ ((s : ℝ) + 1) :=
          div_le_self (by positivity) (by exact_mod_cast hN)
        linarith)⟩
  have hv : Filter.IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) Filter.atTop
      (fun N : ℕ => Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N) := by
    refine ⟨1, fun a hav => ?_⟩
    have hav' : ∀ᶠ N : ℕ in Filter.atTop,
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N ≥ a :=
      Filter.eventually_map.mp hav
    have hle : ∀ᶠ N : ℕ in Filter.atTop,
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N ≤ 1 :=
      Filter.eventually_atTop.mpr ⟨0, fun N _ => Set.partialDensity_le_one _ _ N⟩
    obtain ⟨N, h1, h2⟩ := (hav'.and hle).exists
    exact h1.trans h2
  have h1 := Filter.liminf_le_liminf hB hu hv
  have ht : Filter.Tendsto (fun N : ℕ => (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N) Filter.atTop
      (nhds (1 - 1 / (k : ℝ))) := by
    have h0 : Filter.Tendsto (fun N : ℕ => ((s : ℝ) + 1) / N) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using Filter.Tendsto.const_sub _ h0
  have h2 := ht.liminf_eq
  rw [Set.lowerDensity]
  linarith

/-- **The corollary.** Bob wins `Star(n)` for a set of `n` of lower density at least `3/4`. -/
theorem star_density_three_quarters : Erdos778.StarDensityThreeQuarters := by
  have hblock : ∀ x y, 4 ≤ x → x < y → x / 4 = y / 4 → AliceWinsStar x → ¬ AliceWinsStar y := by
    intro x y hx hxy hdiv hA
    rcases (show y = x + 1 ∨ y = x + 2 ∨ (y = x + 3 ∧ x % 4 = 0) by omega) with
      rfl | rfl | ⟨rfl, hmod⟩
    · exact not_star_succ1 (by omega) hA
    · exact not_star_succ2 (by omega) hA
    · exact star_add_three_even x hx ⟨x / 2, by omega⟩ hA
  have h := density_of_count (k := 4) (s := 4) (by omega) (count_block hblock)
  rw [show (1 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num] at h
  exact h

end Erdos778Star
