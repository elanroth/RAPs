/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Statements
import AbelianPGroups.Necessity.Limit

/-!
# The limit step of sufficiency

[BF, Theorem W], part 3, sufficiency at a limit level. At a limit `α` the relation
`≤_α` is the conjunction of `≤_γ` for all `γ < α` (`bfRel_iff_forall_lt_of_isSuccLimit`). The
limit clauses at `α` give `AgreeBelow (ω·α)` (`LimitClauses.agreeBelow`), hence the clauses
`C_γ` at every `γ ≤ 2·α = α` (`AgreeBelow.wClauses`, the content of Remark 3.3,
`clauseMonotonicity`), and the induction hypothesis at `γ < α` turns `C_γ` into `≤_γ`. At `α = 0`
this is (M0), `limitSufficiencyAt_zero`.

This route differs from the proof of the limit case in [BF] ((M3) and Proposition
4.3): no game is played here. The work sits in the clause monotonicity of Remark 3.3, proved in
`Necessity/Limit.lean`, and in the induction hypothesis at the levels below `α`.

## Main result
* `limitStep : Sufficiency.LimitStep p`.
-/

universe u

open Ordinal Order Cardinal

namespace AbelianPGroups.Sufficiency

variable {p : ℕ} [Fact p.Prime]

/-- Sufficiency at a game level `γ < α` from the induction hypothesis, for any clause structure
`C_γ`, given `γ < ω₁`. -/
theorem SufficiencyBelow.bfRel_of_wClauses {α γ : Ordinal.{u}} (ih : SufficiencyBelow p α)
    (hγ : γ < α) {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A]
    [IsPPrimary p B] [Countable A] [Countable B] (hγ1 : γ < ω₁) {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (h : Targets.WClauses p γ a b) : BFRel γ a b := by
  rcases h with ⟨δ, rfl, ho⟩ | ⟨δ, rfl, he⟩ | ⟨hl, hlim⟩
  · exact ih.odd hγ (((le_mul_right δ zero_lt_two).trans le_self_add).trans_lt hγ1) a b ho
  · exact ih.even hγ (((le_mul_right δ zero_lt_two).trans le_self_add).trans_lt hγ1) a b he
  · exact ih.limit hγ hγ1 hl a b hlim

/-- **Limit step**: sufficiency below `α` gives Theorem W, part 3, sufficiency at `α`. -/
theorem limitStep : Sufficiency.LimitStep.{u} p := by
  intro α ih A B _ _ _ _ _ _ hα hl n a b h
  rcases hl with hl | rfl
  · rw [bfRel_iff_forall_lt_of_isSuccLimit hl]
    intro γ hγ
    have hw : Targets.WClauses p γ a b :=
      h.agreeBelow.wClauses (by rw [two_mul_of_isSuccLimit hl]; exact hγ.le)
    exact ih.bfRel_of_wClauses hγ (hγ.trans hα) hw
  · exact limitSufficiencyAt_zero p hα (Or.inr rfl) a b h

end AbelianPGroups.Sufficiency
