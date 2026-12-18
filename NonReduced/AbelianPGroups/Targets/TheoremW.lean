/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Basic.PPrimary

/-!
# Targets: Theorem W (back-and-forth relations with parameters)

[BF, Theorem 1.1] ("Theorem W"). Every
target in this file is proved with no hypothesis beyond `[Fact p.Prime]`: `theoremW` and its
parts in `Assembly/Main.lean`, necessity in `Necessity/`, sufficiency by the induction of
`Sufficiency/Spine.lean`. For countable abelian `p`-groups `A`, `B` (not assumed reduced), a
countable ordinal `α`, `θ = ω * α`, and tuples `a : Fin n → A`, `b : Fin n → B`:

1. `OddPart`: `(A, ā) ≤_{2α+1} (B, b̄) ↔ OddClauses p α a b`;
2. `EvenPart`: `(A, ā) ≤_{2α+2} (B, b̄) ↔ EvenClauses p α a b`;
3. `LimitPart`: for `α` a limit or `0`, `(A, ā) ≤_α (B, b̄) ↔ LimitClauses p α a b`.

Each part is stated as necessity, sufficiency, and the iff. (The parts are named `OddPart`,
`EvenPart`, `LimitPart`, not `Odd`/`Even`/`Limit`, which would clash with Mathlib's `Odd`/`Even`
under `open AbelianPGroups.TheoremW`.)

Every target `def` here takes `[Fact p.Prime]` without using it in its body: it records the
standing hypothesis, which the proofs need. Convention: keep it, and
silence Batteries' `unusedArguments` linter with `@[nolint unusedArguments]`.

These are `def ... : Prop`; the theorems proving them are named in each docstring. Proofs:
necessity is [BF, Theorem 3.1]; sufficiency is [BF, Corollary 5.7] (first proof) or
[BF, Theorems 6.2 and 6.4] (second proof; the one formalized).

What they rest on (all proved): Lemma M (`Targets/LemmaM.lean`), Lemma V and Lemma X
(`Targets/Extension.lean`), facts T, S, (F) (`Targets/Structure.lean`), the classical inputs
(`Targets/Classical.lean`), and for necessity the formula transfer (`(T1)`, `(T2)`) or direct
game arguments.

Universe: everything in one universe `u`; groups `Type u`, levels `Ordinal.{u}`. The hypothesis
`α < ω₁` is the "countable ordinal" of [BF].
-/

universe u

open Ordinal

namespace AbelianPGroups.TheoremW


/-- Theorem W, part 1, necessity ([BF, Theorem 3.1]).
Proved as `TheoremW.oddNecessity` in `Necessity/Odd.lean`. -/
@[nolint unusedArguments]
def OddNecessity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), BFRel (2 * α + 1) a b → OddClauses p α a b

/-- Theorem W, part 1, sufficiency ([BF, Corollary 5.7, Theorem 6.2]).
Proved as `TheoremW.oddSufficiency` in `Assembly/Main.lean` (the induction of
`Sufficiency/Spine.lean` with the steps in `Sufficiency/`). -/
@[nolint unusedArguments]
def OddSufficiency (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), OddClauses p α a b → BFRel (2 * α + 1) a b

/-- **Theorem W, part 1**: `(A, ā) ≤_{2α+1} (B, b̄)` iff (a), (b*), (c), (d), (e).
Proved as `TheoremW.oddPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def OddPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), BFRel (2 * α + 1) a b ↔ OddClauses p α a b

/-- Theorem W, part 2, necessity.
Proved as `TheoremW.evenNecessity` in `Necessity/Even.lean`. -/
@[nolint unusedArguments]
def EvenNecessity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), BFRel (2 * α + 2) a b → EvenClauses p α a b

/-- Theorem W, part 2, sufficiency ([BF, Corollary 5.7, Theorem 6.4]).
Proved as `TheoremW.evenSufficiency` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def EvenSufficiency (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), EvenClauses p α a b → BFRel (2 * α + 2) a b

/-- **Theorem W, part 2**: `(A, ā) ≤_{2α+2} (B, b̄)` iff (a), (b*), (c), (d) with room equality,
(e).
Proved as `TheoremW.evenPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def EvenPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), BFRel (2 * α + 2) a b ↔ EvenClauses p α a b

/-- Theorem W, part 3, necessity.
Proved as `TheoremW.limitNecessity` in `Necessity/Limit.lean`. -/
@[nolint unusedArguments]
def LimitNecessity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), BFRel α a b → LimitClauses p α a b

/-- Theorem W, part 3, sufficiency ((M3), (M0), [BF, Proposition 4.3]).
Proved as `TheoremW.limitSufficiency` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def LimitSufficiency (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), LimitClauses p α a b → BFRel α a b

/-- **Theorem W, part 3**: for `α` a limit or `0`, `(A, ā) ≤_α (B, b̄)` iff (a), (b*), (c), (d).
Proved as `TheoremW.limitPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def LimitPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), BFRel α a b ↔ LimitClauses p α a b

/-- **Theorem W** ([BF, Theorem 1.1]), all three parts.
Proved, with no hypotheses beyond `[Fact p.Prime]`, as `theoremW` in `Assembly/Main.lean`. -/
def Statement (p : ℕ) [Fact p.Prime] : Prop := OddPart.{u} p ∧ EvenPart.{u} p ∧ LimitPart.{u} p

/-- Sanity: the three iffs follow from necessity and sufficiency. -/
theorem odd_of_nec_suff (p : ℕ) [Fact p.Prime] (h1 : OddNecessity.{u} p)
    (h2 : OddSufficiency.{u} p) : OddPart.{u} p := by
  intro A B _ _ _ _ _ _ α hα n a b
  exact ⟨h1 α hα a b, h2 α hα a b⟩

theorem even_of_nec_suff (p : ℕ) [Fact p.Prime] (h1 : EvenNecessity.{u} p)
    (h2 : EvenSufficiency.{u} p) : EvenPart.{u} p := by
  intro A B _ _ _ _ _ _ α hα n a b
  exact ⟨h1 α hα a b, h2 α hα a b⟩

theorem limit_of_nec_suff (p : ℕ) [Fact p.Prime] (h1 : LimitNecessity.{u} p)
    (h2 : LimitSufficiency.{u} p) : LimitPart.{u} p := by
  intro A B _ _ _ _ _ _ α hα hl n a b
  exact ⟨h1 α hα hl a b, h2 α hα hl a b⟩

end AbelianPGroups.TheoremW
