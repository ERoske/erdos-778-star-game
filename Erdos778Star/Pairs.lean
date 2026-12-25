/-
The n+3 star step: the three special vertices and Bob's pairing.

The real board has the vertices `ψ (inl z)` (the sub-board `S`, `n` vertices) and the special
vertices `u1 = ψ (inr 0)`, `u2 = ψ (inr 1)`, `u3 = ψ (inr 2)`.
-/
module

public import Erdos778Star.Steal

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

/-- The edges that touch a special vertex: `A z = u1 z`, `B z = u2 z`, `C z = u3 z` for `z` in `S`,
and the three edges between special vertices. -/
inductive Sd (n : ℕ)
  | A (z : Fin n) | B (z : Fin n) | C (z : Fin n) | AB | AC | BC
  deriving DecidableEq

/-- The pairing, as a map on those edges.  Fixed points are unpaired.  `q = some z` is case B1 of the
written proof (`u1 z` is already red, and `u2 z`, `u3 z` are a pair); `q = none` is case B2.
`μ` matches the edges at `u3` among themselves. -/
def partner {n : ℕ} (q : Option (Fin n)) (μ : Fin n → Fin n) : Sd n → Sd n
  | .A z => if q = some z then .A z else .B z
  | .B z => if q = some z then .C z else .A z
  | .C z => if q = some z then .B z else .C (μ z)
  | .AB => .AB
  | .AC => .BC
  | .BC => .AC

theorem partner_partner {n : ℕ} {q : Option (Fin n)} {μ : Fin n → Fin n}
    (hμ : ∀ z, μ (μ z) = z) (hq : ∀ z, q = some z → μ z = z) (s : Sd n) :
    partner q μ (partner q μ s) = s := by
  cases s with
  | A z => by_cases h : q = some z <;> simp [partner, h]
  | B z => by_cases h : q = some z <;> simp [partner, h]
  | C z =>
    by_cases h : q = some z
    · simp [partner, h]
    · have h' : q ≠ some (μ z) := fun hh => h (by
        have := hq _ hh
        rw [hμ] at this
        rw [this]
        exact hh)
      simp [partner, h, h', hμ]
  | AB => rfl
  | AC => rfl
  | BC => rfl

section

variable {n m : ℕ} (ψ : Fin n ⊕ Fin 3 ≃ Fin m)

/-- The edge of the real board. -/
def Sd.val : Sd n → Sym2 (Fin m)
  | .A z => s(ψ (.inr 0), ψ (.inl z))
  | .B z => s(ψ (.inr 1), ψ (.inl z))
  | .C z => s(ψ (.inr 2), ψ (.inl z))
  | .AB => s(ψ (.inr 0), ψ (.inr 1))
  | .AC => s(ψ (.inr 0), ψ (.inr 2))
  | .BC => s(ψ (.inr 1), ψ (.inr 2))

/-- An edge of the small board, as an edge of the real board. -/
def lift (x : Sym2 (Fin n)) : Sym2 (Fin m) := x.map (fun z => ψ (.inl z))

theorem lift_inj : Function.Injective (lift ψ) :=
  Sym2.map.injective (fun _ _ h => Sum.inl_injective (ψ.injective h))

theorem lift_board (x : Sym2 (Fin n)) (hx : x ∈ boardEdges n) : lift ψ x ∈ boardEdges m := by
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp hx
  exact mem_boardEdges_iff.mpr ⟨ψ (.inl a), ψ (.inl b),
    fun h => hab (Sum.inl_injective (ψ.injective h)), rfl⟩

theorem val_board (s : Sd n) : s.val ψ ∈ boardEdges m := by
  cases s <;> exact mem_boardEdges_iff.mpr ⟨_, _, by simp [ψ.injective.eq_iff], rfl⟩

theorem val_inj {s s' : Sd n} (h : s.val ψ = s'.val ψ) : s = s' := by
  cases s <;> cases s' <;> simp_all [Sd.val, ψ.injective.eq_iff]

theorem lift_ne_val (x : Sym2 (Fin n)) (s : Sd n) : lift ψ x ≠ s.val ψ := by
  induction x using Sym2.ind with
  | _ a b => cases s <;> simp [lift, Sd.val, ψ.injective.eq_iff]

/-- Bob's pairs. -/
def Pairs (q : Option (Fin n)) (μ : Fin n → Fin n) (e f : Sym2 (Fin m)) : Prop :=
  ∃ s : Sd n, partner q μ s ≠ s ∧ s.val ψ = e ∧ (partner q μ s).val ψ = f

theorem pairing {q : Option (Fin n)} {μ : Fin n → Fin n}
    (hμ : ∀ z, μ (μ z) = z) (hq : ∀ z, q = some z → μ z = z) :
    Pairing (lift ψ) (Pairs ψ q μ) where
  inj := lift_inj ψ
  lift_board := lift_board ψ
  symm := by
    rintro e f ⟨s, hs, rfl, rfl⟩
    refine ⟨partner q μ s, ?_, rfl, ?_⟩
    · rw [partner_partner hμ hq]
      exact hs.symm
    · rw [partner_partner hμ hq]
  uniq := by
    rintro e f g ⟨s, hs, rfl, rfl⟩ ⟨s', hs', h1, rfl⟩
    rw [val_inj ψ h1]
  board := by
    rintro e f ⟨s, hs, rfl, rfl⟩
    exact val_board ψ _
  side := by
    rintro e f ⟨s, hs, rfl, rfl⟩ x
    exact lift_ne_val ψ x s
  ne := by
    rintro e f ⟨s, hs, rfl, rfl⟩ h
    exact hs (val_inj ψ h).symm

end

end Erdos778Star
