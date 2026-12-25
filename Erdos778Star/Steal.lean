/-
The game part of the n+3 star step, for any winning condition.

`steal`: Bob copies a first-player winning strategy of the small board `K_n` onto a sub-board of
`K_m` and answers every other edge of Alice by its partner in a fixed pairing `Pr`.  If no finished
board that such play can produce is a win for Alice, then Alice does not win.
No degrees occur here.
-/
module

public import Erdos778Proof.GameCore

@[expose] public section

namespace Erdos778Star

open Erdos778 Erdos778Proof

theorem card_add_one {α : Type*} [DecidableEq α] {s : Finset α} {e : α} (h : e ∉ s) :
    (s ∪ {e}).card = s.card + 1 := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h), Finset.card_singleton]

/-- Any position of the small game that the first player wins can be played to the end. -/
theorem finish {n : ℕ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} :
    ∀ (k : ℕ) (t : Bool) (b a : Finset (Sym2 (Fin n))),
      (boardEdges n \ (b ∪ a)).card ≤ k → b ⊆ boardEdges n → a ⊆ boardEdges n → Disjoint b a →
      b.card ≤ a.card + (if t then 0 else 1) → FirstWins n 1 1 W k t b a →
      ∃ b' a' : Finset (Sym2 (Fin n)), b ⊆ b' ∧ a ⊆ a' ∧ boardEdges n \ (b' ∪ a') = ∅ ∧
        b' ⊆ boardEdges n ∧ a' ⊆ boardEdges n ∧ Disjoint b' a' ∧ b'.card ≤ a'.card + 1 ∧
        W b' a' := by
  intro k
  induction k with
  | zero =>
    intro t b a hk hb ha hd hc h
    have h0 : boardEdges n \ (b ∪ a) = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨b, a, subset_rfl, subset_rfl, h0, hb, ha, hd, ?_, (firstwins_free_empty h0).mp h⟩
    split_ifs at hc <;> omega
  | succ k ih =>
    intro t b a hk hb ha hd hc h
    by_cases h0 : boardEdges n \ (b ∪ a) = ∅
    · refine ⟨b, a, subset_rfl, subset_rfl, h0, hb, ha, hd, ?_, (firstwins_free_empty h0).mp h⟩
      split_ifs at hc <;> omega
    · cases t with
      | true =>
        obtain ⟨e, he, h'⟩ := red_ply (Nat.succ_pos k) h0 h
        have hcard := free_left_card he
        have he' := he
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he'
        have hadd := card_add_one he'.2.1
        simp only [ite_true] at hc
        obtain ⟨b', a', h1, h2, h3⟩ := ih false (b ∪ {e}) a (by omega)
          (Finset.union_subset hb (Finset.singleton_subset_iff.mpr he'.1)) ha
          (Finset.disjoint_union_left.mpr ⟨hd, Finset.disjoint_singleton_left.mpr he'.2.2⟩)
          (by simp only [Bool.false_eq_true, ite_false]; omega) h'
        exact ⟨b', a', Finset.subset_union_left.trans h1, h2, h3⟩
      | false =>
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have h' := blue_ply (Nat.succ_pos k) h0 he h
        have hcard := free_right_card he
        have he' := he
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he'
        have hadd := card_add_one he'.2.2
        simp only [Bool.false_eq_true, ite_false] at hc
        obtain ⟨b', a', h1, h2, h3⟩ := ih true b (a ∪ {e}) (by omega) hb
          (Finset.union_subset ha (Finset.singleton_subset_iff.mpr he'.1))
          (Finset.disjoint_union_right.mpr ⟨hd, Finset.disjoint_singleton_right.mpr he'.2.1⟩)
          (by simp only [ite_true]; omega) h'
        exact ⟨b', a', h1, Finset.subset_union_left.trans h2, h3⟩

section

variable {n m : ℕ} (lift : Sym2 (Fin n) → Sym2 (Fin m))
  (Pr : Sym2 (Fin m) → Sym2 (Fin m) → Prop)
  (W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) (B0 : Finset (Sym2 (Fin m)))

/-- What holds after every move of Bob.  Real board: Alice `R`, Bob `B`.  Imaginary small board:
first player (Bob) `b`, second player (Alice) `a`; the second player is to move. -/
structure Inv (R B : Finset (Sym2 (Fin m))) (b a : Finset (Sym2 (Fin n))) (k : ℕ) : Prop where
  hR : R ⊆ boardEdges m
  hB : B ⊆ boardEdges m
  disj : Disjoint R B
  start : B0 ⊆ B
  pair : ∀ e f, Pr e f → e ∈ R → f ∈ B
  hb : b ⊆ boardEdges n
  ha : a ⊆ boardEdges n
  dis : Disjoint b a
  card : b.card ≤ a.card + 1
  red : ∀ x ∈ boardEdges n, x ∈ a ↔ lift x ∈ R
  blue : ∀ x ∈ b, lift x ∈ B
  fuel : (boardEdges n \ (b ∪ a)).card ≤ k
  virt : FirstWins n 1 1 W k false b a

/-- The rules the sub-board and the pairing have to obey. -/
structure Pairing : Prop where
  inj : Function.Injective lift
  lift_board : ∀ x ∈ boardEdges n, lift x ∈ boardEdges m
  symm : ∀ e f, Pr e f → Pr f e
  uniq : ∀ e f g, Pr e f → Pr e g → f = g
  board : ∀ e f, Pr e f → f ∈ boardEdges m
  side : ∀ e f, Pr e f → ∀ x, lift x ≠ e
  ne : ∀ e f, Pr e f → e ≠ f

/-- A finished board that Bob's play can lead to, with a finished imaginary board next to it. -/
structure Final (R B : Finset (Sym2 (Fin m))) (b a : Finset (Sym2 (Fin n))) : Prop where
  full : boardEdges m \ (R ∪ B) = ∅
  hR : R ⊆ boardEdges m
  hB : B ⊆ boardEdges m
  disj : Disjoint R B
  start : B0 ⊆ B
  pair : ∀ e f, Pr e f → e ∈ R → f ∉ R
  vfull : boardEdges n \ (b ∪ a) = ∅
  hb : b ⊆ boardEdges n
  ha : a ⊆ boardEdges n
  dis : Disjoint b a
  card : b.card ≤ a.card + 1
  red : ∀ x ∈ boardEdges n, lift x ∈ R → x ∈ a
  win : W b a

variable {lift Pr W B0}

theorem Inv.final {R B : Finset (Sym2 (Fin m))} {b a : Finset (Sym2 (Fin n))} {k : ℕ}
    (h : Inv lift Pr W B0 R B b a k) (h0 : boardEdges m \ (R ∪ B) = ∅) :
    ∃ b' a', Final lift Pr W B0 R B b' a' := by
  obtain ⟨b', a', _, h2, h3, h4, h5, h6, h7, h8⟩ := finish k false b a h.fuel h.hb h.ha h.dis
    (by simpa using h.card) h.virt
  exact ⟨b', a', h0, h.hR, h.hB, h.disj, h.start,
    fun e f hp he hf => Finset.disjoint_left.mp h.disj hf (h.pair e f hp he),
    h3, h4, h5, h6, h7, fun x hx hl => h2 ((h.red x hx).mpr hl), h8⟩

/-- Alice claims `e`.  Then there is a set `D` of at most one free edge such that the invariant
holds again as soon as Bob owns `D`, whatever else he owns. -/
theorem Inv.round (hP : Pairing lift Pr)
    {R B : Finset (Sym2 (Fin m))} {b a : Finset (Sym2 (Fin n))}
    {k : ℕ} (h : Inv lift Pr W B0 R B b a k) {e : Sym2 (Fin m)}
    (he : e ∈ boardEdges m \ (R ∪ B)) :
    ∃ (D : Finset (Sym2 (Fin m))) (b' a' : Finset (Sym2 (Fin n))) (k' : ℕ),
      D ⊆ boardEdges m \ (R ∪ {e} ∪ B) ∧ D.card ≤ 1 ∧
      ∀ B', B ∪ D ⊆ B' → B' ⊆ boardEdges m → Disjoint (R ∪ {e}) B' →
        Inv lift Pr W B0 (R ∪ {e}) B' b' a' k' := by
  have he' := he
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he'
  obtain ⟨heb, heR, heB⟩ := he'
  have hR' : R ∪ {e} ⊆ boardEdges m :=
    Finset.union_subset h.hR (Finset.singleton_subset_iff.mpr heb)
  have hfuel := h.fuel
  have hcard := h.card
  by_cases hS : ∃ x ∈ boardEdges n, lift x = e
  · -- an edge of the sub-board: it is the second player's move in the imaginary game
    obtain ⟨x, hx, rfl⟩ := hS
    have hxa : x ∉ a := fun hh => heR ((h.red x hx).mp hh)
    have hxb : x ∉ b := fun hh => heB (h.blue x hh)
    have hxf : x ∈ boardEdges n \ (b ∪ a) := by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨hx, hxb, hxa⟩
    have hne : boardEdges n \ (b ∪ a) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hxf⟩
    have hk : 0 < k := lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hxf⟩) h.fuel
    have hv := blue_ply hk hne hxf h.virt
    have hc := free_right_card hxf
    have hadd := card_add_one hxa
    have ha1 : a ∪ {x} ⊆ boardEdges n :=
      Finset.union_subset h.ha (Finset.singleton_subset_iff.mpr hx)
    have hd1 : Disjoint b (a ∪ {x}) :=
      Finset.disjoint_union_right.mpr ⟨h.dis, Finset.disjoint_singleton_right.mpr hxb⟩
    have hred : ∀ y ∈ boardEdges n, y ∈ a ∪ {x} ↔ lift y ∈ R ∪ {lift x} := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_singleton, h.red y hy, hP.inj.eq_iff]
    have hpair : ∀ e f, Pr e f → e ∈ R ∪ {lift x} → f ∈ B := by
      intro e f hp he
      rcases Finset.mem_union.mp he with he | he
      · exact h.pair e f hp he
      · exact absurd (Finset.mem_singleton.mp he).symm (hP.side e f hp x)
    by_cases h1 : boardEdges n \ (b ∪ (a ∪ {x})) = ∅
    · -- the imaginary game is over
      refine ⟨∅, b, a ∪ {x}, k - 1, Finset.empty_subset _, by simp, fun B' hB' hb' hd' => ?_⟩
      have hBB : B ⊆ B' := Finset.union_subset_left hB'
      exact ⟨hR', hb', hd', h.start.trans hBB, fun e f hp he => hBB (hpair e f hp he), h.hb, ha1,
        hd1, by omega, hred, fun y hy => hBB (h.blue y hy), by omega,
        (firstwins_free_empty h1).mpr ((firstwins_free_empty h1).mp hv)⟩
    · -- the strategy answers `t`
      obtain ⟨t, ht, hv2⟩ := red_ply (by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h1)
        omega) h1 hv
      have hc2 := free_left_card ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.mp ht
      have htb : t ∉ b := fun hh => ht2 (Finset.mem_union_left _ hh)
      have hta : t ∉ a ∪ {x} := fun hh => ht2 (Finset.mem_union_right _ hh)
      have hadd2 := card_add_one htb
      have htR : lift t ∉ R ∪ {lift x} := fun hh => hta ((hred t ht1).mpr hh)
      refine ⟨{lift t} \ B, b ∪ {t}, a ∪ {x}, k - 1 - 1, ?_, ?_, fun B' hB' hb' hd' => ?_⟩
      · intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
        rw [Finset.mem_singleton.mp hy1] at hy2 ⊢
        refine Finset.mem_sdiff.mpr ⟨hP.lift_board t ht1, fun hh => ?_⟩
        rcases Finset.mem_union.mp hh with hh | hh
        · exact htR hh
        · exact hy2 hh
      · exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      · have hBB : B ⊆ B' := Finset.union_subset_left hB'
        refine ⟨hR', hb', hd', h.start.trans hBB, fun e f hp he => hBB (hpair e f hp he),
          Finset.union_subset h.hb (Finset.singleton_subset_iff.mpr ht1), ha1,
          Finset.disjoint_union_left.mpr ⟨hd1, Finset.disjoint_singleton_left.mpr hta⟩,
          by omega, hred, fun y hy => ?_, by omega, hv2⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hBB (h.blue y hy)
        · rw [Finset.mem_singleton.mp hy]
          by_cases htB : lift t ∈ B
          · exact hBB htB
          · exact hB' (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, htB⟩))
  · -- an edge at a special vertex: Bob answers with its partner
    have hred : ∀ y ∈ boardEdges n, y ∈ a ↔ lift y ∈ R ∪ {e} := by
      intro y hy
      rw [h.red y hy]
      constructor
      · exact fun hh => Finset.mem_union_left _ hh
      · intro hh
        rcases Finset.mem_union.mp hh with hh | hh
        · exact hh
        · exact absurd ⟨y, hy, Finset.mem_singleton.mp hh⟩ hS
    by_cases hf : ∃ f, Pr e f ∧ f ∉ B
    · obtain ⟨f, hf, hfB⟩ := hf
      refine ⟨{f}, b, a, k, ?_, by simp, fun B' hB' hb' hd' => ?_⟩
      · intro y hy
        rw [Finset.mem_singleton.mp hy]
        refine Finset.mem_sdiff.mpr ⟨hP.board e f hf, fun hh => ?_⟩
        rcases Finset.mem_union.mp hh with hh | hh
        · rcases Finset.mem_union.mp hh with hh | hh
          · exact heB (h.pair f e (hP.symm e f hf) hh)
          · exact hP.ne e f hf (Finset.mem_singleton.mp hh).symm
        · exact hfB hh
      · have hBB : B ⊆ B' := Finset.union_subset_left hB'
        refine ⟨hR', hb', hd', h.start.trans hBB, fun e' f' hp he' => ?_, h.hb, h.ha, h.dis,
          hcard, hred, fun y hy => hBB (h.blue y hy), hfuel, h.virt⟩
        rcases Finset.mem_union.mp he' with he' | he'
        · exact hBB (h.pair e' f' hp he')
        · rw [Finset.mem_singleton.mp he'] at hp
          rw [hP.uniq e f' f hp hf]
          exact hB' (Finset.mem_union_right _ (Finset.mem_singleton_self f))
    · refine ⟨∅, b, a, k, Finset.empty_subset _, by simp, fun B' hB' hb' hd' => ?_⟩
      have hBB : B ⊆ B' := Finset.union_subset_left hB'
      refine ⟨hR', hb', hd', h.start.trans hBB, fun e' f' hp he' => hBB ?_, h.hb, h.ha, h.dis,
        hcard, hred, fun y hy => hBB (h.blue y hy), hfuel, h.virt⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact h.pair e' f' hp he'
      · rw [Finset.mem_singleton.mp he'] at hp
        by_contra hh
        exact hf ⟨f', hp, hh⟩

/-- The general theorem. -/
theorem steal (hP : Pairing lift Pr)
    {Wm : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
    (hfin : ∀ R B b a, Final lift Pr W B0 R B b a → ¬ Wm R B) :
    ∀ (j k : ℕ) (R B : Finset (Sym2 (Fin m))) (b a : Finset (Sym2 (Fin n))),
      (boardEdges m \ (R ∪ B)).card ≤ j → Inv lift Pr W B0 R B b a k →
      ¬ FirstWins m 1 1 Wm j true R B := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k R B b a hj hI hW
    by_cases h0 : boardEdges m \ (R ∪ B) = ∅
    · obtain ⟨b', a', hF⟩ := hI.final h0
      exact hfin _ _ _ _ hF ((firstwins_free_empty h0).mp hW)
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      obtain ⟨e, he, hW1⟩ := red_ply (by omega) h0 hW
      have hc1 := free_left_card he
      obtain ⟨D, b', a', k', hD, hD1, hI'⟩ := hI.round hP he
      have he' := he
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he'
      have hR1 : Disjoint (R ∪ {e}) B :=
        Finset.disjoint_union_left.mpr ⟨hI.disj, Finset.disjoint_singleton_left.mpr he'.2.2⟩
      by_cases h1 : boardEdges m \ (R ∪ {e} ∪ B) = ∅
      · have hD0 : D = ∅ := Finset.subset_empty.mp (h1 ▸ hD)
        have hI1 := hI' B (by simp [hD0]) hI.hB hR1
        obtain ⟨b'', a'', hF⟩ := hI1.final h1
        exact hfin _ _ _ _ hF ((firstwins_free_empty h1).mp hW1)
      · -- Bob takes the edge of `D`, or any free edge when `D` is empty
        obtain ⟨g, hg, hDg⟩ : ∃ g ∈ boardEdges m \ (R ∪ {e} ∪ B), D ⊆ {g} := by
          have : Nonempty (Sym2 (Fin m)) := ⟨e⟩
          rcases Finset.card_le_one_iff_subset_singleton.mp hD1 with ⟨g, hg⟩
          by_cases hgD : g ∈ D
          · exact ⟨g, hD hgD, hg⟩
          · obtain ⟨g', hg'⟩ := Finset.nonempty_iff_ne_empty.mpr h1
            refine ⟨g', hg', fun x hx => ?_⟩
            exact absurd (Finset.mem_singleton.mp (hg hx) ▸ hx) hgD
        have hW2 := blue_ply (by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h1)
          omega) h1 hg hW1
        have hc2 := free_right_card hg
        have hg' := hg
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hg'
        refine ih (j - 1 - 1) (by omega) k' (R ∪ {e}) (B ∪ {g}) b' a' (by omega) ?_ hW2
        refine hI' _ (Finset.union_subset_union_right hDg)
          (Finset.union_subset hI.hB (Finset.singleton_subset_iff.mpr hg'.1)) ?_
        refine Finset.disjoint_union_right.mpr ⟨hR1, Finset.disjoint_singleton_right.mpr ?_⟩
        simp only [Finset.mem_union, not_or]
        exact hg'.2.1

end

end Erdos778Star
