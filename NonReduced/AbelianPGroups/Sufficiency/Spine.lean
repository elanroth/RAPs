/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Statements
import AbelianPGroups.Assembly.Necessity
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.ForMathlib.Ordinal

/-!
# Sufficiency of Theorem W: the induction spine

One transfinite induction over the game level `γ` turns the three step forms of
`Sufficiency/Statements.lean` into the three sufficiency targets; with necessity
(`Assembly/Necessity.lean`) that is `TheoremW.Statement`, and through `Assembly.cFromW`
`TheoremC.Statement`. The reductions `OddStepOfO2`, `EvenStepOfE2`, `E2OfO2` are assembled here
into the same two theorems, so only those `Prop`s remain to be supplied.

## Main results
* `suffAtLevel_of_steps`: `OddStep`, `EvenStep`, `LimitStep` give `SuffAtLevel p γ` for every `γ`.
* `sufficiency_of_steps`: the three targets `TheoremW.{Odd,Even,Limit}Sufficiency`.
* `theoremW_of_steps`, `theoremC_of_steps`: `TheoremW.Statement`, `TheoremC.Statement`.
* `theoremE2At_of_e2OfO2`: the induction hypothesis below `2 * α + 2` contains part 1 at `α`, so
  `E2OfO2` gives the hypothesis of `EvenStepOfE2`.
* `theoremW_of_pieces`, `theoremC_of_pieces`: Theorems W and C from `OddStepOfO2`, `TheoremO2`,
  `EvenStepOfE2`, `E2OfO2`, `LimitStep`.
* `OddClauses.cases`: the odd case split (`Targets.OddCaseSplit`, proved as `oddCaseSplit`) read
  off `OddClauses`, in the shape `OddStepOfO2` uses.
* Sanity: `suffAtLevel_zero` (level `0` needs nothing).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency

variable {p : ℕ} [Fact p.Prime]

/-! ### The induction -/

/-- **The spine**: the three step forms give sufficiency at every game level, by well-founded
induction on `γ`. -/
theorem suffAtLevel_of_steps (ho : OddStep.{u} p) (he : EvenStep.{u} p) (hl : LimitStep.{u} p)
    (γ : Ordinal.{u}) : SuffAtLevel p γ := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    refine ⟨?_, ?_, hl γ ih⟩
    · rintro α rfl
      exact ho α ih
    · rintro α rfl
      exact he α ih

/-- The three sufficiency targets of Theorem W from the step forms. -/
theorem sufficiency_of_steps (ho : OddStep.{u} p) (he : EvenStep.{u} p) (hl : LimitStep.{u} p) :
    TheoremW.OddSufficiency.{u} p ∧ TheoremW.EvenSufficiency.{u} p ∧
      TheoremW.LimitSufficiency.{u} p :=
  ⟨(oddSufficiency_iff p).mpr fun α => (suffAtLevel_of_steps ho he hl _).1 α rfl,
    (evenSufficiency_iff p).mpr fun α => (suffAtLevel_of_steps ho he hl _).2.1 α rfl,
    (limitSufficiency_iff p).mpr fun α => (suffAtLevel_of_steps ho he hl α).2.2⟩

/-- **Theorem W** from the step forms (necessity is `Assembly.theoremW_necessity`). -/
theorem theoremW_of_steps (ho : OddStep.{u} p) (he : EvenStep.{u} p) (hl : LimitStep.{u} p) :
    TheoremW.Statement.{u} p :=
  let h := sufficiency_of_steps ho he hl
  Assembly.theoremW_of_sufficiency p h.1 h.2.1 h.2.2

/-- **Theorem C** from the step forms, through `Assembly.cFromW` (Corollary 1.2(ii)). -/
theorem theoremC_of_steps (ho : OddStep.{u} p) (he : EvenStep.{u} p) (hl : LimitStep.{u} p) :
    TheoremC.Statement.{u} p :=
  Assembly.cFromW p (theoremW_of_steps ho he hl)

/-! ### How the pieces fit -/

/-- The odd step from `OddStepOfO2` and Theorem O2. -/
theorem oddStep_of_o2 (hr : OddStepOfO2.{u} p) (h : TheoremO2.{u} p) : OddStep.{u} p := hr h

/-- The induction hypothesis below `2 * α + 2` contains part 1 at `α`; so `E2OfO2` gives
Theorem E2 at `α` under that hypothesis (the form `EvenStepOfE2` takes). -/
theorem theoremE2At_of_e2OfO2 (h : E2OfO2.{u} p) (α : Ordinal.{u})
    (ih : SufficiencyBelow p (2 * α + 2)) : TheoremE2At p α :=
  h α (ih.odd (Ordinal.two_mul_add_one_lt_two_mul_add_two α))

/-- The even step from `EvenStepOfE2` and `E2OfO2`. -/
theorem evenStep_of_e2 (hr : EvenStepOfE2.{u} p) (h : E2OfO2.{u} p) : EvenStep.{u} p :=
  hr (theoremE2At_of_e2OfO2 h)

/-- **Theorem W from the pieces** `OddStepOfO2`, `TheoremO2`, `EvenStepOfE2`, `E2OfO2`,
`LimitStep`. -/
theorem theoremW_of_pieces (hro : OddStepOfO2.{u} p) (hO2 : TheoremO2.{u} p)
    (hre : EvenStepOfE2.{u} p) (hE2 : E2OfO2.{u} p) (hl : LimitStep.{u} p) :
    TheoremW.Statement.{u} p :=
  theoremW_of_steps (oddStep_of_o2 hro hO2) (evenStep_of_e2 hre hE2) hl

/-- **Theorem C from the pieces** `OddStepOfO2`, `TheoremO2`, `EvenStepOfE2`, `E2OfO2`,
`LimitStep`. -/
theorem theoremC_of_pieces (hro : OddStepOfO2.{u} p) (hO2 : TheoremO2.{u} p)
    (hre : EvenStepOfE2.{u} p) (hE2 : E2OfO2.{u} p) (hl : LimitStep.{u} p) :
    TheoremC.Statement.{u} p :=
  Assembly.cFromW p (theoremW_of_pieces hro hO2 hre hE2 hl)

/-! ### The odd case split, read off `OddClauses` -/

/-- **Lemma 6.1 for `OddClauses`** (`Targets.OddCaseSplit`, proved as `oddCaseSplit hZ hU`):
under the clauses of part 1, case (L) with `Room(B, θ)`, or case (O1) with `A ≅ B` and `g` height
preserving, or case (O2) with both lengths in the window (the hypotheses of `TheoremO2`). -/
theorem OddClauses.cases (hZ : Targets.ZippinB.{u} p) (hU : Targets.Ulm.{u} p)
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] {α : Ordinal.{u}} (hα : α < ω₁) {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (h : OddClauses p α a b) :
    (Room p A (ω * α + ω) ∧ Room p B (ω * α)) ∨
    (reducedLength p A < ω * α ∧ divisibleRank p A < ℵ₀ ∧ Nonempty (A ≃+ B) ∧
      ∀ c : Fin n → ℤ, ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c)) ∨
    (ω * α ≤ reducedLength p A ∧ reducedLength p A < ω * α + ω ∧ ¬ Room p A (ω * α + ω) ∧
      ω * α ≤ reducedLength p B ∧ reducedLength p B < ω * α + ω) := by
  obtain ⟨⟨hcase, -⟩, hL, hO1, hO2⟩ :=
    oddCaseSplit hZ hU α hα a b h.c_ulm h.d_room h.e_height h.bstar_socle
  rcases hcase with hc | hc | hc
  · exact Or.inl ⟨hc, hL hc⟩
  · exact Or.inr (Or.inl ⟨hc.1, hc.2, hO1 hc⟩)
  · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2, hO2 hc⟩)

/-! ### Sanity -/

variable (p) in
/-- Level `0` needs nothing: it is neither `2 * α + 1` nor `2 * α + 2`, and part 3 at `0` is
(M0). -/
theorem suffAtLevel_zero : SuffAtLevel.{u} p 0 :=
  ⟨fun α h => ((add_pos_of_right zero_lt_one (2 * α)).ne' h).elim,
    fun α h => ((add_pos_of_right zero_lt_two (2 * α)).ne' h).elim,
    limitSufficiencyAt_zero p⟩

/-- Sanity: the step forms are consistent with the targets: each target gives its step form
(`oddStep_of_oddSufficiency` etc. in `Statements.lean`), and the steps give back the targets. -/
example : (OddStep.{u} p ∧ EvenStep.{u} p ∧ LimitStep.{u} p) ↔
    (TheoremW.OddSufficiency.{u} p ∧ TheoremW.EvenSufficiency.{u} p ∧
      TheoremW.LimitSufficiency.{u} p) :=
  ⟨fun h => sufficiency_of_steps h.1 h.2.1 h.2.2,
    fun h => ⟨oddStep_of_oddSufficiency p h.1, evenStep_of_evenSufficiency p h.2.1,
      limitStep_of_limitSufficiency p h.2.2⟩⟩

end AbelianPGroups.Sufficiency
