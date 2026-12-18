/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Wider.OneStep
import InfinitaryLogic.Wider.PureSets

/-!
# No finite level of the one-element game gives level 1 on pure sets

`BFOne.toBF` (`OneStep.lean`) says that, for nonempty structures, `(M, a) ≤¹_{ω·γ} (N, b)` implies
`(M, a) ≤_γ (N, b)`. This file shows that the factor `ω` cannot be replaced by any finite number at
`γ = 1`, already for pure sets (structures in `Language.empty`).

* `bfOne_of_le_compl` : if `a`, `b` have the same equality pattern and both complements
  `M ∖ ran a`, `N ∖ ran b` have at least `k` elements (in `ℕ∞`), then `(M, a) ≤¹_k (N, b)`
  (and, the hypothesis being symmetric, also `(N, b) ≤¹_k (M, a)`). Tuples of any length.
* `bfOne_nil_of_le_card` : the empty-tuple case: two sets with at least `k` elements each are
  `≤¹_k`-related.
* `bfOne_fin` : with `M = Fin k` and `N = Fin (k+1)` (lifted to universe `w`), `≤¹_k` holds in
  both orientations.
* `not_bf_one_fin` : `(Fin k) ≤_1 (Fin (k+1))` fails (challenges in the larger set);
  `bf_one_fin_rev` : the other orientation holds.
* `not_exists_bfOne_le_bf_one` : there is no `k : ℕ` such that `≤¹_k` implies `≤_1` for all pure
  sets (empty tuples). So the `ω` in `BFOne.toBF` is needed at `γ = 1`.
* `bfOne_omega_bf_one` : for nonempty pure sets, `≤¹_ω` does imply `≤_1` (`BFOne.toBF` at `γ = 1`).
-/

universe w

namespace FirstOrder

namespace Language

namespace WiderOneStepSharp

open Set Ordinal WiderPureSets

section General

variable {X Y : Type*} {n : ℕ}

/-- Extending two tuples with the same equality pattern. -/
theorem eqPat_snoc {a : Fin n → X} {b : Fin n → Y} {x : X} {y : Y} (hab : EqPat a b)
    (h : ∀ i, a i = x ↔ b i = y) :
    EqPat (Fin.snoc a x : Fin (n + 1) → X) (Fin.snoc b y : Fin (n + 1) → Y) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc, eq_comm (a := x), eq_comm (a := y), h, hab _ _]

/-- Appending an element already in the tuple does not change the range. -/
theorem range_snoc_of_mem {a : Fin n → X} {x : X} (hx : x ∈ range a) :
    range (Fin.snoc a x : Fin (n + 1) → X) = range a := by
  rw [Fin.range_snoc, insert_eq_of_mem hx]

/-- Appending a new element removes exactly one point from the complement. -/
theorem encard_compl_range_snoc_add_one {a : Fin n → X} {x : X} (hx : x ∉ range a) :
    (range (Fin.snoc a x : Fin (n + 1) → X))ᶜ.encard + 1 = (range a)ᶜ.encard := by
  have hset : (range (Fin.snoc a x : Fin (n + 1) → X))ᶜ = (range a)ᶜ \ {x} := by
    rw [Fin.range_snoc]
    ext z
    simp only [mem_compl_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, not_or]
    tauto
  rw [hset]
  exact encard_sdiff_singleton_add_one (mem_compl hx)

end General

section BFOne

/-- **Sufficiency at finite levels.** Same equality pattern and at least `k` elements outside the
tuple on each side give `(M, a) ≤¹_k (N, b)`. The hypothesis is symmetric, so the other
orientation holds as well. -/
theorem bfOne_of_le_compl (k : ℕ) :
    ∀ {M N : Type w} [Language.empty.Structure M] [Language.empty.Structure N] {n : ℕ}
      {a : Fin n → M} {b : Fin n → N}, EqPat a b →
      (k : ℕ∞) ≤ (range a)ᶜ.encard → (k : ℕ∞) ≤ (range b)ᶜ.encard →
      Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) a b := by
  induction k with
  | zero =>
    intro M N _ _ n a b hab _ _
    rw [Nat.cast_zero, bfOne_zero_iff]
    exact sameAtomicType_iff.2 hab
  | succ k ih =>
    intro M N _ _ n a b hab ha hb
    rw [Nat.cast_succ, bfOne_add_one_iff]
    refine ⟨sameAtomicType_iff.2 hab, fun y => ?_⟩
    by_cases hy : y ∈ range b
    · obtain ⟨i, rfl⟩ := hy
      have hk : (k : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ k
      refine ⟨a i, ih (eqPat_snoc hab.symm fun j => (hab j i).symm) ?_ ?_⟩ <;>
        rw [range_snoc_of_mem ⟨i, rfl⟩]
      exacts [hk.trans hb, hk.trans ha]
    · -- a new element on each side: each complement loses one point
      have drop : ∀ {X : Type w} {c : Fin n → X} {z : X}, z ∉ range c →
          ((k + 1 : ℕ) : ℕ∞) ≤ (range c)ᶜ.encard →
          (k : ℕ∞) ≤ (range (Fin.snoc c z : Fin (n + 1) → X))ᶜ.encard := fun hz hc => by
        rw [← encard_compl_range_snoc_add_one hz] at hc
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast hc)
      obtain ⟨x, hx⟩ : ((range a)ᶜ).Nonempty :=
        encard_pos.1 (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) ha)
      exact ⟨x, ih (eqPat_snoc hab.symm fun j => ⟨fun e => (hy ⟨j, e⟩).elim,
        fun e => (hx ⟨j, e⟩).elim⟩) (drop hy hb) (drop hx ha)⟩

/-- **Empty tuples.** Two sets with at least `k` elements each are `≤¹_k`-related. -/
theorem bfOne_nil_of_le_card (k : ℕ) {M N : Type w} [Language.empty.Structure M]
    [Language.empty.Structure N] (hM : (k : ℕ∞) ≤ ENat.card M) (hN : (k : ℕ∞) ≤ ENat.card N) :
    Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N) := by
  refine bfOne_of_le_compl k (fun i => i.elim0) ?_ ?_ <;>
    rwa [range_eq_empty, compl_empty, encard_univ]

attribute [local instance] Language.emptyStructure

theorem enatCard_ulift_fin (k : ℕ) : ENat.card (ULift.{w} (Fin k)) = k := by
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_ulift, Fintype.card_fin]

/-- `Fin k` and `Fin (k+1)` are `≤¹_k`-related in both orientations (empty tuples). -/
theorem bfOne_fin (k : ℕ) :
    Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) (Fin.elim0 : Fin 0 → ULift.{w} (Fin k))
        (Fin.elim0 : Fin 0 → ULift.{w} (Fin (k + 1))) ∧
      Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) (Fin.elim0 : Fin 0 → ULift.{w} (Fin (k + 1)))
        (Fin.elim0 : Fin 0 → ULift.{w} (Fin k)) := by
  have h1 : (k : ℕ∞) ≤ ENat.card (ULift.{w} (Fin k)) := (enatCard_ulift_fin k).ge
  have h2 : (k : ℕ∞) ≤ ENat.card (ULift.{w} (Fin (k + 1))) := by
    rw [enatCard_ulift_fin]
    exact_mod_cast Nat.le_succ k
  exact ⟨bfOne_nil_of_le_card k h1 h2, bfOne_nil_of_le_card k h2 h1⟩

/-- `(Fin k) ≤₁ (Fin (k+1))` fails: the challenge side is the larger set. -/
theorem not_bf_one_fin (k : ℕ) :
    ¬ Language.empty.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → ULift.{w} (Fin k))
        (Fin.elim0 : Fin 0 → ULift.{w} (Fin (k + 1))) := by
  rw [bf_one_iff_card]
  rintro ⟨_, h⟩
  rw [enatCard_ulift_fin, enatCard_ulift_fin] at h
  have h' : k + 1 ≤ k := by exact_mod_cast h
  omega

/-- The other orientation, `(Fin (k+1)) ≤₁ (Fin k)`, holds. -/
theorem bf_one_fin_rev (k : ℕ) :
    Language.empty.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → ULift.{w} (Fin (k + 1)))
      (Fin.elim0 : Fin 0 → ULift.{w} (Fin k)) := by
  rw [bf_one_iff_card]
  refine ⟨fun i => i.elim0, ?_⟩
  rw [enatCard_ulift_fin, enatCard_ulift_fin]
  exact_mod_cast Nat.le_succ k

/-- **No finite level suffices.** There is no `k : ℕ` such that `≤¹_k` implies `≤₁` for all pure
sets (empty tuples). Hence the `ω` in `BFOne.toBF` cannot be lowered to a finite level at
`γ = 1`. -/
theorem not_exists_bfOne_le_bf_one :
    ¬ ∃ k : ℕ, ∀ (M N : Type w) [Language.empty.Structure M] [Language.empty.Structure N]
      (a : Fin 0 → M) (b : Fin 0 → N),
      Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) a b → Language.empty.BF (1 : Ordinal.{w}) a b := by
  rintro ⟨k, hk⟩
  exact not_bf_one_fin k (hk _ _ _ _ (bfOne_fin k).1)

/-- Same statement, restricted to nonempty sets (the setting of `BFOne.toBF`): `Fin (k+1)` and
`Fin (k+2)` already witness it. -/
theorem not_exists_bfOne_le_bf_one_nonempty :
    ¬ ∃ k : ℕ, ∀ (M N : Type w) [Language.empty.Structure M] [Language.empty.Structure N]
      [Nonempty M] [Nonempty N] (a : Fin 0 → M) (b : Fin 0 → N),
      Language.empty.BFOne ((k : ℕ) : Ordinal.{w}) a b → Language.empty.BF (1 : Ordinal.{w}) a b := by
  rintro ⟨k, hk⟩
  have hb := (bfOne_fin.{w} (k + 1)).1.mono
    (show ((k : ℕ) : Ordinal.{w}) ≤ ((k + 1 : ℕ) : Ordinal.{w}) by exact_mod_cast Nat.le_succ k)
  exact not_bf_one_fin (k + 1) (hk _ _ _ _ hb)

/-- The positive side, for contrast: for nonempty pure sets `≤¹_ω` gives `≤₁`
(`BFOne.toBF` at `γ = 1`). -/
theorem bfOne_omega_bf_one {M N : Type w} [Language.empty.Structure M]
    [Language.empty.Structure N] [Nonempty M] [Nonempty N] {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : Language.empty.BFOne (ω : Ordinal.{w}) a b) :
    Language.empty.BF (1 : Ordinal.{w}) a b :=
  BFOne.toBF (by rwa [mul_one])

end BFOne

end WiderOneStepSharp

end Language

end FirstOrder
