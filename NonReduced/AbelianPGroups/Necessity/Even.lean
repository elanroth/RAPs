/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.TheoremW
import AbelianPGroups.Filtration.Proper
import AbelianPGroups.BackForth.Transfer

/-!
# Necessity of the even clauses of Theorem W

[BF, Theorem 3.1], part 2: if `(A, ā) ≤_{2α+2} (B, b̄)` then the clauses
(a), (b*), (c), (d) (Hill domination and room equality on the window) and (e) of Theorem W part 2
hold. [BF] argues through formula transfer ((T1), (T2) and the table of Section 3); here every
transfer is a direct game argument from `BackForth/Transfer.lean`, so no formulas are used.

Orientation (`BackForth/Defs.lean`): in `BFRel γ a b` the challenge is played in the right-hand
group `B` and answered in the left-hand group `A`, and the recursive call has `B` on the left. So
`Σ` facts flow right to left (`B` to `A`), `Π` facts left to right.

## Main results
* One lemma per clause: (a) is `BFRel.qfEquiv`; `EvenNec.bstar_socle` (b*), `EvenNec.c_ulm` (c),
  `EvenNec.d_hill` and `EvenNec.d_room` (d), `EvenNec.e_height` (e).
* `EvenNec.evenClauses_of_bfRel`, and `TheoremW.evenNecessity : TheoremW.EvenNecessity p`, the
  target.
-/

universe u

open Ordinal Order Cardinal

namespace AbelianPGroups

namespace EvenNec

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-! ### The clauses of Theorem W part 2, one at a time -/

variable [Countable A] [Countable B]

/-- **Clause (b*).** `dim P^A_β = dim P^B_β` for every `β < θ = ω·α`. -/
theorem bstar_socle [Fact p.Prime] {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : ∀ β < ω * α, socleDim p A β = socleDim p B β := by
  intro β hβ
  have hδ : β / ω < α := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ
  exact socleDim_eq_of_bfRel (h.mono (two_mul_add_one_lt_two_mul_add_two α).le)
    (h.swap_of_lt (two_mul_add_one_lt_two_mul_add_two α))
    ((two_mul_add_one_lt_two_mul_add_one hδ).trans' (Order.lt_add_one_iff.2 le_rfl))
    (lt_omega0_mul_div_add β)

/-- **Clause (c).** `u_B(β) = u_A(β)` for every `β < θ = ω·α`. -/
theorem c_ulm [Fact p.Prime] {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : ∀ β < ω * α, ulmDim p B β = ulmDim p A β := by
  intro β hβ
  have hδ : β / ω < α := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ
  exact ulmDim_eq_of_bfRel (h.mono (two_mul_add_one_lt_two_mul_add_two α).le)
    (h.swap_of_lt (two_mul_add_one_lt_two_mul_add_two α)) (two_mul_add_one_lt_two_mul_add_one hδ)
    (lt_omega0_mul_div_add β)

omit [Countable A] in
/-- **Clause (d), Hill part.** `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` on the window. -/
theorem d_hill [Fact p.Prime] {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : ∀ β, ω * α ≤ β → β < ω * α + ω →
      hillDim p (tupleSpan b) β ≤ hillDim p (tupleSpan a) β := fun _ _ h2 =>
  Cardinal.le_of_forall_natCast_le (fpDim_le_aleph0 _ _) fun _ hN =>
    h.natCast_le_hillDim (two_mul_add_one_lt_two_mul_add_two α) h2 hN

/-- **Clause (d), room part.** `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` on the window. -/
theorem d_room [Fact p.Prime] {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : ∀ β, ω * α ≤ β → β < ω * α + ω →
      roomDim p (tupleSpan b) β = roomDim p (tupleSpan a) β := fun _ _ h2 =>
  Cardinal.eq_of_forall_natCast_le_iff (fpDim_le_aleph0 _ _) (fpDim_le_aleph0 _ _) fun _ =>
    ⟨fun hN => h.natCast_le_roomDim
      ((Order.lt_add_one_iff.2 le_rfl).trans (two_mul_add_one_lt_two_mul_add_two α)) h2 hN,
    fun hN => (h.swap_of_lt (two_mul_add_one_lt_two_mul_add_two α)).natCast_le_roomDim
      (Order.lt_add_one_iff.2 le_rfl) h2 hN⟩

omit [Countable A] [Countable B] in
/-- **Clause (e).** For every `b' ∈ ⟨b̄⟩` and `a' = g(b')`: `h(b') = h(a') < θ + ω`, or both
`≥ θ + ω`. Heights below `θ + ω` are `Σ_{2α+1}`/`Π_{2α}` facts, which pass both ways at `2α + 2`;
the bound `θ + ω` itself is a limit. -/
theorem e_height {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : ∀ c : Fin n → ℤ,
      (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
          ulmHeight p B (tupleComb b c) < ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
        (((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
          ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c)) := by
  have hiff : ∀ c : Fin n → ℤ, ∀ β < ω * α + ω,
      (tupleComb b c ∈ ulmSubgroup p B β ↔ tupleComb a c ∈ ulmSubgroup p A β) := fun c β hβ =>
    h.tupleComb_mem_ulmSubgroup_iff (two_mul_add_one_lt_two_mul_add_two α) hβ c
  refine (limit_height_iff_htPresBelow (l := ω * α + ω)).2 fun c => ?_
  refine min_ulmHeight_eq_min_iff.2 fun β hβ => ?_
  rcases (WithTop.coe_le_coe.1 hβ).lt_or_eq with hlt | rfl
  · exact hiff c β hlt
  · have hl := isSuccLimit_omega0_mul_add_omega0 α
    rw [mem_ulmSubgroup_of_isSuccLimit hl, mem_ulmSubgroup_of_isSuccLimit hl]
    exact forall₂_congr fun β' hβ' => hiff c β' hβ'

/-- **Necessity, part 2** ([BF, Theorem 3.1] at `γ = 2α + 2`): all the clauses. -/
theorem evenClauses_of_bfRel [Fact p.Prime] {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : EvenClauses p α a b where
  a_iso := h.qfEquiv
  c_ulm := c_ulm h
  d_hill := d_hill h
  d_room := d_room h
  e_height := e_height h
  bstar_socle := bstar_socle h

end EvenNec

/-- **Theorem W, part 2, necessity** ([BF, Theorem 3.1]): the target
`TheoremW.EvenNecessity`. -/
theorem TheoremW.evenNecessity (p : ℕ) [Fact p.Prime] : TheoremW.EvenNecessity.{u} p :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => EvenNec.evenClauses_of_bfRel h

end AbelianPGroups
