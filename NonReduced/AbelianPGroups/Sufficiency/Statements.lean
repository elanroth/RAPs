/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.TheoremW

/-!
# Sufficiency of Theorem W: the intermediate statements

[BF, Section 6] ("Sufficiency, second proof"). Sufficiency at a level is proved
from sufficiency at the levels below it (one transfinite induction, `Sufficiency/Spine.lean`), and
the work at one level is split into the pieces of [BF]. This file fixes those pieces as
`def … : Prop`, in the style of `Targets/`; nothing here is proved except sanity lemmas.

Levels are the game levels `γ` of `BFRel γ`: part 1 of Theorem W lives at `γ = 2 * α + 1`, part 2
at `γ = 2 * α + 2`, part 3 at `γ = α` for `α` a limit or `0`. Every ordinal is exactly one of these
(`Ordinal.cases_two_mul_add`); the induction runs over `γ`.

## Per-level sufficiency (the three targets with `α` fixed)
* `OddSufficiencyAt p α`, `EvenSufficiencyAt p α`, `LimitSufficiencyAt p α`: the bodies of
  `TheoremW.OddSufficiency`, `EvenSufficiency`, `LimitSufficiency` with the level `α` taken out of
  the binder list and put first; everything after it (groups, instances, `α < ω₁`, the limit
  hypothesis, tuples, clauses) is copied from the target unchanged.
  `oddSufficiency_iff`, `evenSufficiency_iff`, `limitSufficiency_iff` check this.
* `SuffAtLevel p γ`: sufficiency at the game level `γ` (whichever part `γ` belongs to).
* `SufficiencyBelow p γ`: `SuffAtLevel p γ'` for every `γ' < γ` (the induction hypothesis).

## Step forms (what the spine needs)
* `OddStep p`: `SufficiencyBelow p (2 * α + 1) → OddSufficiencyAt p α`, for every `α`.
* `EvenStep p`: `SufficiencyBelow p (2 * α + 2) → EvenSufficiencyAt p α`, for every `α`.
* `LimitStep p`: `SufficiencyBelow p α → LimitSufficiencyAt p α`, for every `α`.

## The intermediate theorems of [BF]
* `TheoremO2 p`: [BF, Theorem 6.2] in case (O2) of Lemma 6.1, the climbing argument.
  [BF] truncates the reach at `μ = max λ_A λ_B`; the Lean proof reads it on the A side at
  `λ_A` and needs no truncation at `μ` (`Sufficiency.theoremO2_window`, `Sufficiency/O2.lean`).
  The name covers only case (O2); the full [BF, Theorem 6.2] (all of part 1 at `α`) is
  `OddSufficiencyAt p α`.
* `TheoremE2At p α`, `TheoremE2 p`: [BF, Theorem 6.4] in case (E).
* `E2OfO2 p`: [BF, Theorem 6.4] in case (E) at `α` from [BF, Theorem 6.2] (odd sufficiency) at
  `α`, which the proof applies to the swapped pair `(B, A)`.

## Reductions (stated here, proved in other files)
* `OddStepOfO2 p`: `TheoremO2 p → OddStep p` (cases (L) by (M1), (O1) by Lemma V, (O2) by O2;
  the case split is `Targets.OddCaseSplit`, proved as `oddCaseSplit hZ hU`).
* `EvenStepOfE2 p`: Theorem E2 at `α` given the induction hypothesis below `2 * α + 2` gives
  `EvenStep p` (the case "all window socles infinite" by (M2), case (E) by E2).

The case split of the odd step is **not** restated: `Targets.OddCaseSplit` is exactly Lemma 6.1
(under 1(c), 1(d), 1(e), (b*), exactly one of (L), (O1), (O2), with their consequences), and
`OddClauses` contains those four clauses. `Sufficiency/Spine.lean` restates it for `OddClauses`
(`OddClauses.cases`).

Orientation: `BFRel γ a b` is `(A, ā) ≤_γ (B, b̄)`, challenges in `B` (the group of `b`), answers
in `A`. Every target `def` takes `[Fact p.Prime]`, tagged `@[nolint unusedArguments]`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency

/-! ### Per-level sufficiency -/

/-- Theorem W, part 1, sufficiency at the fixed level `α` (game level `2 * α + 1`): the body of
`TheoremW.OddSufficiency` after its `(α : Ordinal)` binder, with `α` moved to the front. -/
@[nolint unusedArguments]
def OddSufficiencyAt (p : ℕ) [Fact p.Prime] (α : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), OddClauses p α a b → BFRel (2 * α + 1) a b

/-- Theorem W, part 2, sufficiency at the fixed level `α` (game level `2 * α + 2`). -/
@[nolint unusedArguments]
def EvenSufficiencyAt (p : ℕ) [Fact p.Prime] (α : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), EvenClauses p α a b → BFRel (2 * α + 2) a b

/-- Theorem W, part 3, sufficiency at the fixed level `α` (game level `α`, `α` a limit or `0`;
the limit hypothesis stays inside, as in the target). -/
@[nolint unusedArguments]
def LimitSufficiencyAt (p : ℕ) [Fact p.Prime] (α : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], α < ω₁ → (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), LimitClauses p α a b → BFRel α a b

/-- Sufficiency at the game level `γ`: part 1 if `γ = 2 * α + 1`, part 2 if `γ = 2 * α + 2`, part 3
if `γ` is a limit or `0` (that hypothesis is inside `LimitSufficiencyAt`). -/
def SuffAtLevel (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) : Prop :=
  (∀ α : Ordinal.{u}, 2 * α + 1 = γ → OddSufficiencyAt p α) ∧
    (∀ α : Ordinal.{u}, 2 * α + 2 = γ → EvenSufficiencyAt p α) ∧
    LimitSufficiencyAt p γ

/-- The induction hypothesis: sufficiency at every game level below `γ`. -/
def SufficiencyBelow (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) : Prop :=
  ∀ γ' < γ, SuffAtLevel p γ'

/-! ### Step forms -/

/-- **Odd step**: sufficiency below the game level `2 * α + 1` gives Theorem W, part 1, sufficiency
at `α`. With `α` fixed, the conclusion is quantified exactly as `TheoremW.OddSufficiency`. -/
def OddStep (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α : Ordinal.{u}, SufficiencyBelow p (2 * α + 1) → OddSufficiencyAt p α

/-- **Even step**: sufficiency below `2 * α + 2` (in particular part 1 at the same `α`, since
`2 * α + 1 < 2 * α + 2`) gives part 2, sufficiency at `α`. -/
def EvenStep (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α : Ordinal.{u}, SufficiencyBelow p (2 * α + 2) → EvenSufficiencyAt p α

/-- **Limit step**: sufficiency below `α` gives part 3, sufficiency at `α` (for `α` a limit or `0`,
a hypothesis inside `LimitSufficiencyAt`). -/
def LimitStep (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α : Ordinal.{u}, SufficiencyBelow p α → LimitSufficiencyAt p α

/-! ### Theorem O2 (case (O2)) and Theorem E2 (case (E)) -/

/-- **Theorem O2, case (O2)** ([BF, Theorem 6.2], the part of its proof after the case split).
Countable `p`-groups, `α < ω₁`, `θ = ω * α`, the clauses of
part 1 (`OddClauses`), and case (O2) of Lemma 6.1 (`Targets.OddCaseSplit`): `θ ≤ λ_A < θ + ω`,
`Room(A, θ + ω)` fails, and its consequence `θ ≤ λ_B < θ + ω`. Then
`(A, ā) ≤_{2α+1} (B, b̄)`.
Proof sketch: Steps 1-3 with the truncated reach `r(x) = max_{b ∈ B₀} min (h(x + b), μ)`,
`μ = max λ_A λ_B`, then Lemma M at `2α` for `(B, A)`. It calls no sufficiency at lower levels.
Cases (L) and (O1) are not part of this statement (`OddStepOfO2`).
The truncation at `μ` is not needed: the Lean proof reads a level above `λ_A` at `λ_A` (on the A
side) and uses only `θ ≤ λ_A < θ + ω`; `¬Room(A, θ + ω)`, `θ ≤ λ_B`, `λ_B < θ + ω`, `α < ω₁` and
`[Countable B]` are unused (`Sufficiency.theoremO2_window`).
Name: this is only case (O2) of [BF, Theorem 6.2]; `E2OfO2` consumes all of part 1 at `α`
(`OddSufficiencyAt p α`), not `TheoremO2`. -/
@[nolint unusedArguments]
def TheoremO2 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), OddClauses p α a b →
    ω * α ≤ reducedLength p A → reducedLength p A < ω * α + ω → ¬ Room p A (ω * α + ω) →
    ω * α ≤ reducedLength p B → reducedLength p B < ω * α + ω →
    BFRel (2 * α + 1) a b

/-- **Theorem E2 at `α`, case (E)** ([BF, Theorem 6.4], the part of its proof after "either
`Room(A, θ+ω)` and `Room(B, θ+ω)`, and (M2) applies; or case (E)"). Countable `p`-groups,
`α < ω₁`, `θ = ω * α`, the clauses of part 2 (`EvenClauses`),
and case (E): `d_A = d_B` finite and `λ_A, λ_B < θ + ω` ([BF] derives these from the failure
of `Room` in the window by Lemma 3.2(ii), Fact S and finite cancellation). Then
`(A, ā) ≤_{2α+2} (B, b̄)`.
Proof sketch: Lemma X (`Targets.LemmaX`) gives `Ψ : B → A`; part 1 holds for `(B, b̄d̄; A, āΨd̄)`;
Theorem O2 for that swapped pair at the same `α`. -/
@[nolint unusedArguments]
def TheoremE2At (p : ℕ) [Fact p.Prime] (α : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), EvenClauses p α a b →
    divisibleRank p A < ℵ₀ → divisibleRank p A = divisibleRank p B →
    reducedLength p A < ω * α + ω → reducedLength p B < ω * α + ω →
    BFRel (2 * α + 2) a b

/-- **Theorem E2, case (E)**, at every level ([BF, Theorem 6.4] as stated, restricted to
case (E)). -/
def TheoremE2 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α : Ordinal.{u}, TheoremE2At p α

/-- **E2 from O2**: at each `α`, [BF, Theorem 6.2] (part 1 sufficiency, `OddSufficiencyAt p α`, for
all pairs, so in particular the swapped pair `(B, A)`) gives Theorem E2 in case (E) at `α`. This is
the remark of [BF] "in case (E), this proof depends on Theorem O2 for the swapped pair", with the
dependence made a hypothesis. The proof also uses Lemma X (from `FuchsLemma39`).
The hypothesis is all of part 1 at `α`, not `TheoremO2` (which is only case (O2)): in case (E)
the swapped pair need not be in case (O2). -/
def E2OfO2 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α : Ordinal.{u}, OddSufficiencyAt p α → TheoremE2At p α

/-! ### The reductions that fix how the pieces fit -/

/-- **Odd step from O2**: Theorem O2 (case (O2)) gives the odd step. Proof sketch: the case split
`Targets.OddCaseSplit` (Lemma 6.1); case (L) by (M1) (`LemmaM.m1`); case (O1) by Lemma V
(`Targets.LemmaV`) as in Proposition 4.3; case (O2) by `TheoremO2`. The induction hypothesis is
not needed. -/
def OddStepOfO2 (p : ℕ) [Fact p.Prime] : Prop :=
  TheoremO2.{u} p → OddStep.{u} p

/-- **Even step from E2**: if Theorem E2 in case (E) holds at `α` whenever sufficiency holds below
`2 * α + 2`, the even step holds. Proof sketch: by Lemma 3.2(ii) (`Targets.LemmaSocle`), either all
window socles are infinite on both sides, and (M2) (`LemmaM.m2`) applies, with Ulm domination from
Hill domination ([M, Lemma 2.9]); or some window socle is finite, and Fact S, Fact T and Lemma
3.2(ii) give case (E). `E2OfO2` supplies the hypothesis (`Spine.lean`,
`theoremE2At_of_e2OfO2`). -/
def EvenStepOfE2 (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ α : Ordinal.{u}, SufficiencyBelow p (2 * α + 2) → TheoremE2At p α) → EvenStep.{u} p

/-! ### Sanity: the per-level forms are the targets -/

variable (p : ℕ) [Fact p.Prime]

theorem oddSufficiency_iff :
    TheoremW.OddSufficiency.{u} p ↔ ∀ α : Ordinal.{u}, OddSufficiencyAt p α :=
  ⟨fun h α _ _ _ _ _ _ _ _ hα _ a b => h α hα a b,
    fun h _ _ _ _ _ _ _ _ α hα _ a b => h α hα a b⟩

theorem evenSufficiency_iff :
    TheoremW.EvenSufficiency.{u} p ↔ ∀ α : Ordinal.{u}, EvenSufficiencyAt p α :=
  ⟨fun h α _ _ _ _ _ _ _ _ hα _ a b => h α hα a b,
    fun h _ _ _ _ _ _ _ _ α hα _ a b => h α hα a b⟩

theorem limitSufficiency_iff :
    TheoremW.LimitSufficiency.{u} p ↔ ∀ α : Ordinal.{u}, LimitSufficiencyAt p α :=
  ⟨fun h α _ _ _ _ _ _ _ _ hα hl _ a b => h α hα hl a b,
    fun h _ _ _ _ _ _ _ _ α hα hl _ a b => h α hα hl a b⟩

/-- Sanity (not vacuous at the bottom): part 3 at `α = 0` is (M0), `BFRel 0 ↔ QFEquiv`, so the
limit step at `0` needs no induction hypothesis. -/
theorem limitSufficiencyAt_zero : LimitSufficiencyAt.{u} p 0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => bfRel_zero_iff.mpr h.a_iso

/-- Sanity: the induction hypothesis at `0` is empty. -/
theorem sufficiencyBelow_zero : SufficiencyBelow.{u} p 0 :=
  fun _ h => absurd h (not_lt_zero)

/-! ### Sanity: the pieces are no stronger than Theorem W (so they are true if it is) -/

/-- Theorem O2 (case (O2)) is a special case of part 1 sufficiency. -/
theorem theoremO2_of_oddSufficiency (h : TheoremW.OddSufficiency.{u} p) : TheoremO2.{u} p :=
  fun _ _ _ _ _ _ _ _ α hα _ a b hc _ _ _ _ _ => h α hα a b hc

/-- Theorem E2 (case (E)) at `α` is a special case of part 2 sufficiency. -/
theorem theoremE2At_of_evenSufficiency (h : TheoremW.EvenSufficiency.{u} p) (α : Ordinal.{u}) :
    TheoremE2At p α :=
  fun _ _ _ _ _ _ _ _ hα _ a b hc _ _ _ _ => h α hα a b hc

/-- `E2OfO2` is implied by part 2 sufficiency. -/
theorem e2OfO2_of_evenSufficiency (h : TheoremW.EvenSufficiency.{u} p) : E2OfO2.{u} p :=
  fun α _ => theoremE2At_of_evenSufficiency p h α

/-- The step forms are implied by the targets (each ignores its induction hypothesis). -/
theorem oddStep_of_oddSufficiency (h : TheoremW.OddSufficiency.{u} p) : OddStep.{u} p :=
  fun α _ => (oddSufficiency_iff p).mp h α

theorem evenStep_of_evenSufficiency (h : TheoremW.EvenSufficiency.{u} p) : EvenStep.{u} p :=
  fun α _ => (evenSufficiency_iff p).mp h α

theorem limitStep_of_limitSufficiency (h : TheoremW.LimitSufficiency.{u} p) :
    LimitStep.{u} p :=
  fun α _ => (limitSufficiency_iff p).mp h α

/-! ### Reading the induction hypothesis -/

variable {p}

/-- From the induction hypothesis: part 1 at every `α'` with `2 * α' + 1 < γ`. -/
theorem SufficiencyBelow.odd {γ : Ordinal.{u}} (h : SufficiencyBelow p γ) {α' : Ordinal.{u}}
    (hα' : 2 * α' + 1 < γ) : OddSufficiencyAt p α' :=
  (h _ hα').1 α' rfl

/-- From the induction hypothesis: part 2 at every `α'` with `2 * α' + 2 < γ`. -/
theorem SufficiencyBelow.even {γ : Ordinal.{u}} (h : SufficiencyBelow p γ) {α' : Ordinal.{u}}
    (hα' : 2 * α' + 2 < γ) : EvenSufficiencyAt p α' :=
  (h _ hα').2.1 α' rfl

/-- From the induction hypothesis: part 3 at every `η < γ`. -/
theorem SufficiencyBelow.limit {γ : Ordinal.{u}} (h : SufficiencyBelow p γ) {η : Ordinal.{u}}
    (hη : η < γ) : LimitSufficiencyAt p η :=
  (h _ hη).2.2

/-- The induction hypothesis passes to smaller levels. -/
theorem SufficiencyBelow.mono {γ γ' : Ordinal.{u}} (h : SufficiencyBelow p γ) (hle : γ' ≤ γ) :
    SufficiencyBelow p γ' :=
  fun γ'' hγ'' => h γ'' (hγ''.trans_le hle)

end AbelianPGroups.Sufficiency
