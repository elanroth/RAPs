/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.LowerBound.GammaZeroRows
import AbelianPGroups.BackForth.Lemmas

/-!
# Direct sums of back-and-forth relations, and cancellation of a summand with finite socle

All relations are parameter-free: `A ≤_γ B` is
`BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)`, with the challenges in the right-hand
group as everywhere in the library.

## Main results
* `bfRel_prod_elim0`: `A ≤_γ B` and `C ≤_γ D` give `A × C ≤_γ B × D`, for every `γ` and
  arbitrary abelian groups (no countability, no `p`-primary hypothesis).
* `bfRel_odd_cancel`, `bfRel_even_cancel`, `bfRel_limit_cancel`: for countable abelian
  `p`-groups and `α < ω₁`, a summand `C` with finite socle (`dim P^C_0 < ℵ₀`) cancels at levels
  `2α + 1`, `2α + 2` and `α` (a limit): `A × C ≤_γ B × C` implies `A ≤_γ B`.
* `bfRel_odd_prod_iff`, `bfRel_even_prod_iff`, `bfRel_limit_prod_iff`: the two directions together.

The cancellation proofs read the relation through Theorem C (`TheoremC.oddPart`, `evenPart`,
`limitPart`), split each invariant of a product as a sum (`ulmDim_prod_eq`, `socleDim_prod_eq`),
bound every invariant of `C` by `dim P^C_0` (`ulmDim_le_socleDim`, `socleDim_antitone`), and
cancel the finite summand (`Cardinal.add_right_inj_of_lt_aleph0`,
`Cardinal.add_le_add_iff_of_lt_aleph0`).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T16

/-! ### Sums of relations -/

section Sum

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- The empty tuples in a relation can be replaced by any other empty tuples. -/
theorem bfRel_fin_zero_congr {A' B' : Type u} [AddCommGroup A'] [AddCommGroup B']
    {γ : Ordinal.{u}} {a : Fin 0 → A'} {b : Fin 0 → B'} (a' : Fin 0 → A') (b' : Fin 0 → B')
    (h : BFRel γ a b) : BFRel γ a' b' := by
  rwa [Subsingleton.elim a' a, Subsingleton.elim b' b]

/-- Adding a summand on the right: `A ≤_γ B` gives `A × C ≤_γ B × C`, for every `γ` and arbitrary
abelian groups. -/
theorem bfRel_prod_right_elim0 {γ : Ordinal.{u}}
    (h : BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    BFRel γ (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C) := by
  have h1 := BFRel.directSum (C := C) (Fin.elim0 : Fin 0 → C) h
  have h2 := h1.map_addEquiv (AddEquiv.prodComm (M := C) (N := A))
    (AddEquiv.prodComm (M := C) (N := B))
  exact bfRel_fin_zero_congr _ _ h2

/-- Adding a summand on the left: `C ≤_γ D` gives `A × C ≤_γ A × D`, for every `γ` and arbitrary
abelian groups. -/
theorem bfRel_prod_left_elim0 {γ : Ordinal.{u}}
    (h : BFRel γ (Fin.elim0 : Fin 0 → C) (Fin.elim0 : Fin 0 → D)) :
    BFRel γ (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → A × D) :=
  bfRel_fin_zero_congr _ _ (BFRel.directSum (C := A) (Fin.elim0 : Fin 0 → A) h)

/-- **Sums of relations.** `A ≤_γ B` and `C ≤_γ D` give `A ⊕ C ≤_γ B ⊕ D`, for every
ordinal `γ` and arbitrary abelian groups (no countability, no `p`-primary hypothesis). Proof:
`A × C ≤_γ B × C ≤_γ B × D`. -/
theorem bfRel_prod_elim0 {γ : Ordinal.{u}}
    (hAB : BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (hCD : BFRel γ (Fin.elim0 : Fin 0 → C) (Fin.elim0 : Fin 0 → D)) :
    BFRel γ (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × D) :=
  (bfRel_prod_right_elim0 hAB).trans (bfRel_prod_left_elim0 hCD)

end Sum

/-! ### Cancellation of a summand with finite socle -/

section Cancel

variable {p : ℕ} [Fact p.Prime] {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C]

/-- Every socle dimension of `C` is at most `dim P^C_0`. -/
theorem socleDim_le_socleDim_zero (β : Ordinal.{u}) : socleDim p C β ≤ socleDim p C 0 :=
  socleDim_antitone (zero_le (a := β))

/-- Every Ulm invariant of `C` is at most `dim P^C_0`. -/
theorem ulmDim_le_socleDim_zero (β : Ordinal.{u}) : ulmDim p C β ≤ socleDim p C 0 :=
  (ulmDim_le_socleDim β).trans (socleDim_le_socleDim_zero β)

variable (hC : socleDim p C 0 < ℵ₀)
include hC

theorem ulmDim_prod_cancel {β : Ordinal.{u}} (h : ulmDim p (A × C) β = ulmDim p (B × C) β) :
    ulmDim p A β = ulmDim p B β := by
  rw [ulmDim_prod_eq, ulmDim_prod_eq] at h
  exact (Cardinal.add_right_inj_of_lt_aleph0 ((ulmDim_le_socleDim_zero β).trans_lt hC)).1 h

theorem socleDim_prod_cancel {β : Ordinal.{u}}
    (h : socleDim p (A × C) β = socleDim p (B × C) β) : socleDim p A β = socleDim p B β := by
  rw [socleDim_prod_eq, socleDim_prod_eq] at h
  exact (Cardinal.add_right_inj_of_lt_aleph0 ((socleDim_le_socleDim_zero β).trans_lt hC)).1 h

theorem ulmDim_prod_cancel_le {β : Ordinal.{u}} (h : ulmDim p (B × C) β ≤ ulmDim p (A × C) β) :
    ulmDim p B β ≤ ulmDim p A β := by
  rw [ulmDim_prod_eq, ulmDim_prod_eq] at h
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 ((ulmDim_le_socleDim_zero β).trans_lt hC)).1 h

theorem socleDim_prod_cancel_le {β : Ordinal.{u}}
    (h : socleDim p (B × C) β ≤ socleDim p (A × C) β) : socleDim p B β ≤ socleDim p A β := by
  rw [socleDim_prod_eq, socleDim_prod_eq] at h
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 ((socleDim_le_socleDim_zero β).trans_lt hC)).1 h

/-- The clauses (a), (c) of Theorem C cancel a summand with finite socle. -/
theorem cBase_prod_cancel {α : Ordinal.{u}} (h : CBase p (A × C) (B × C) α) : CBase p A B α :=
  ⟨fun β hβ => ulmDim_prod_cancel hC (h.a_ulm β hβ),
    fun β hβ => socleDim_prod_cancel hC (h.c_socle β hβ)⟩

/-- The clauses of Theorem C, part 1, cancel a summand with finite socle. -/
theorem cOddClauses_prod_cancel {α : Ordinal.{u}} (h : COddClauses p (A × C) (B × C) α) :
    COddClauses p A B α :=
  { cBase_prod_cancel hC h.toCBase with
    b1_socle := fun β h1 h2 => socleDim_prod_cancel_le hC (h.b1_socle β h1 h2) }

/-- The clauses of Theorem C, part 2, cancel a summand with finite socle. -/
theorem cEvenClauses_prod_cancel {α : Ordinal.{u}} (h : CEvenClauses p (A × C) (B × C) α) :
    CEvenClauses p A B α :=
  { cBase_prod_cancel hC h.toCBase with
    b2_ulm := fun β h1 h2 => ulmDim_prod_cancel_le hC (h.b2_ulm β h1 h2)
    b2_socle := fun β h1 h2 => socleDim_prod_cancel hC (h.b2_socle β h1 h2) }

variable [IsPPrimary p A] [IsPPrimary p B] [IsPPrimary p C] [Countable A] [Countable B]
  [Countable C]

/-- **Cancellation at odd levels.** For countable abelian `p`-groups `A`, `B`, `C` with
`C[p]` finite (`dim P^C_0 < ℵ₀`) and `α < ω₁`: if `A ⊕ C ≤_{2α+1} B ⊕ C` then `A ≤_{2α+1} B`. -/
theorem bfRel_odd_cancel {α : Ordinal.{u}} (hα : α < ω₁)
    (h : BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C)) :
    BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  (TheoremC.oddPart p α hα).2
    (cOddClauses_prod_cancel hC ((TheoremC.oddPart p (A := A × C) (B := B × C) α hα).1 h))

/-- **Cancellation at even levels.** For countable abelian `p`-groups `A`, `B`, `C` with
`C[p]` finite and `α < ω₁`: if `A ⊕ C ≤_{2α+2} B ⊕ C` then `A ≤_{2α+2} B`. -/
theorem bfRel_even_cancel {α : Ordinal.{u}} (hα : α < ω₁)
    (h : BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C)) :
    BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  (TheoremC.evenPart p α hα).2
    (cEvenClauses_prod_cancel hC ((TheoremC.evenPart p (A := A × C) (B := B × C) α hα).1 h))

/-- **Cancellation at limit levels.** For countable abelian `p`-groups `A`, `B`, `C` with
`C[p]` finite and a limit ordinal `α < ω₁`: if `A ⊕ C ≤_α B ⊕ C` then `A ≤_α B`. -/
theorem bfRel_limit_cancel {α : Ordinal.{u}} (hα : α < ω₁) (hl : Order.IsSuccLimit α)
    (h : BFRel α (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C)) :
    BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  (TheoremC.limitPart p α hα hl).2
    (cBase_prod_cancel hC ((TheoremC.limitPart p (A := A × C) (B := B × C) α hα hl).1 h))

/-- **Cancellation at odd levels, both directions.** Under the hypotheses of `bfRel_odd_cancel`,
`A ⊕ C ≤_{2α+1} B ⊕ C` iff `A ≤_{2α+1} B`. -/
theorem bfRel_odd_prod_iff {α : Ordinal.{u}} (hα : α < ω₁) :
    BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C) ↔
      BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  ⟨bfRel_odd_cancel hC hα, bfRel_prod_right_elim0⟩

/-- **Cancellation at even levels, both directions.** Under the hypotheses of
`bfRel_even_cancel`, `A ⊕ C ≤_{2α+2} B ⊕ C` iff `A ≤_{2α+2} B`. -/
theorem bfRel_even_prod_iff {α : Ordinal.{u}} (hα : α < ω₁) :
    BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C) ↔
      BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  ⟨bfRel_even_cancel hC hα, bfRel_prod_right_elim0⟩

/-- **Cancellation at limit levels, both directions.** Under the hypotheses of
`bfRel_limit_cancel`, `A ⊕ C ≤_α B ⊕ C` iff `A ≤_α B`. -/
theorem bfRel_limit_prod_iff {α : Ordinal.{u}} (hα : α < ω₁) (hl : Order.IsSuccLimit α) :
    BFRel α (Fin.elim0 : Fin 0 → A × C) (Fin.elim0 : Fin 0 → B × C) ↔
      BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  ⟨bfRel_limit_cancel hC hα hl, bfRel_prod_right_elim0⟩

end Cancel

end AbelianPGroups.Applications.T16
