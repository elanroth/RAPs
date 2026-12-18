/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Scott.AlgebraicTail

/-!
# The case distinction on the tail of the Ulm sequence

Let `G` be a countable reduced abelian `p`-group of length `ω·γ + n` with `n < ω`, and call the
Ulm invariants `f_{ω·γ+k}(G)` with `k < n` the tail of its Ulm sequence. The classification of
Scott complexities in the paper splits into five cases according to the tail:

* `n = 0`;
* every tail invariant is finite;
* exactly one tail invariant is infinite, and all earlier ones are zero;
* exactly one tail invariant is infinite, and some earlier one is nonzero;
* at least two tail invariants are infinite.

This file records that case distinction: the conditions on the tail that define the cases,
and for each case a label given as plain data. A label (`ScottSentenceTemplate`) consists of an
ordinal, one of two flavors, `Π` or `d-Σ`, and a natural number. The library defines no
infinitary formulas, Scott sentences or Scott complexity, so the labels have no meaning inside
Lean beyond their fields, and no statement in this file is a bound on Scott complexity. The
lemmas about the labels hold by definition.

## Main definitions

* `TailAllFinite`, `TailUniqueInfinite`, `TailZeroBelow`, `TailFiniteNonzeroBelow`,
  `TailAtLeastTwoInfinite`: the conditions on the tail invariants that define the cases.
* `ScottFlavor`, `ScottSentenceTemplate`: the labels.
* `scottSentence_limit`, `scottSentence_allFinite`, `scottSentence_uniqueInfinite_zeroBelow`,
  `scottSentence_uniqueInfinite_finiteBelow`, `scottSentence_twoInfinite`: the label recorded
  for each case.
* `scottClassificationTargets γ n`: the five labels in one record.
-/
open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

/-- The two flavors a label can have: `Π`, and `d-Σ` (in logic, the class of conjunctions of
a `Σ` and a `Π` formula). Here they are only names. -/
inductive ScottFlavor
  /-- The flavor `Π`. -/
  | pi
  /-- The flavor `d-Σ`. -/
  | dSigma
  deriving DecidableEq, Repr

/-- A label for a sentence class, as plain data: an ordinal `base`, a flavor and a natural
number `index`. No formula or satisfaction relation is attached to it, and the record does not
fix how `base` and `index` combine into a subscript. -/
structure ScottSentenceTemplate where
  /-- The ordinal entry of the label. -/
  base : Ordinal
  /-- The flavor, `Π` or `d-Σ`. -/
  flavor : ScottFlavor
  /-- The natural-number entry of the label. -/
  index : ℕ

/-- Every tail invariant `f_{ω·γ+k}(G)` with `k < n` is finite. This holds vacuously when
`n = 0`. -/
def TailAllFinite {G : Type u} [AddCommGroup G] (γ : Ordinal) (n : ℕ) : Prop :=
  ∀ k : Fin n, tailInvariant p (G := G) γ k.1 < ℵ₀

/-- Exactly one of the tail invariants `f_{ω·γ+k}(G)` with `k < n` is infinite. -/
def TailUniqueInfinite {G : Type u} [AddCommGroup G] (γ : Ordinal) (n : ℕ) : Prop :=
  ∃! k : Fin n, ℵ₀ ≤ tailInvariant p (G := G) γ k.1

/-- `f_{ω·γ+i}(G) = 0` for every `i < k`. This holds vacuously when `k = 0`. -/
def TailZeroBelow {G : Type u} [AddCommGroup G] (γ : Ordinal) (k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → tailInvariant p (G := G) γ i = 0

/-- Every `f_{ω·γ+i}(G)` with `i < k` is finite, and at least one of them is nonzero. This
fails when `k = 0`. -/
def TailFiniteNonzeroBelow {G : Type u} [AddCommGroup G] (γ : Ordinal) (k : ℕ) : Prop :=
  (∀ i : ℕ, i < k → tailInvariant p (G := G) γ i < ℵ₀) ∧
    ∃ i : ℕ, i < k ∧ tailInvariant p (G := G) γ i ≠ 0

/-- At least two of the tail invariants `f_{ω·γ+k}(G)` with `k < n` are infinite. -/
def TailAtLeastTwoInfinite {G : Type u} [AddCommGroup G] (γ : Ordinal) (n : ℕ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ℵ₀ ≤ tailInvariant p (G := G) γ i.1 ∧
    ℵ₀ ≤ tailInvariant p (G := G) γ j.1

/-- The label recorded for the case in which every tail invariant is finite: base `γ`, flavor
`d-Σ`, index `2n + 1`. -/
def scottSentence_allFinite (γ : Ordinal) (n : ℕ) : ScottSentenceTemplate :=
  ⟨γ, ScottFlavor.dSigma, 2 * n + 1⟩

/-- The label recorded for the case in which exactly one tail invariant is infinite and all
earlier ones are zero: base `γ`, flavor `Π`, index `2n + 2`. -/
def scottSentence_uniqueInfinite_zeroBelow (γ : Ordinal) (n : ℕ) :
    ScottSentenceTemplate :=
  ⟨γ, ScottFlavor.pi, 2 * n + 2⟩

/-- The label recorded for the case in which exactly one tail invariant is infinite and some
earlier one is nonzero: base `γ`, flavor `d-Σ`, index `2n + 2`. -/
def scottSentence_uniqueInfinite_finiteBelow (γ : Ordinal) (n : ℕ) :
    ScottSentenceTemplate :=
  ⟨γ, ScottFlavor.dSigma, 2 * n + 2⟩

/-- The label recorded for the case in which at least two tail invariants are infinite: base
`γ`, flavor `Π`, index `2n + 3`. -/
def scottSentence_twoInfinite (γ : Ordinal) (n : ℕ) : ScottSentenceTemplate :=
  ⟨γ, ScottFlavor.pi, 2 * n + 3⟩

/-- The label recorded for the case `n = 0`, length `ω·γ`: base `γ`, flavor `Π`, index `1`. -/
def scottSentence_limit (γ : Ordinal) : ScottSentenceTemplate :=
  ⟨γ, ScottFlavor.pi, 1⟩

@[simp] theorem scottSentence_allFinite_flavor (γ : Ordinal) (n : ℕ) :
    (scottSentence_allFinite γ n).flavor = ScottFlavor.dSigma := rfl

@[simp] theorem scottSentence_allFinite_index (γ : Ordinal) (n : ℕ) :
    (scottSentence_allFinite γ n).index = 2 * n + 1 := rfl

@[simp] theorem scottSentence_uniqueInfinite_zeroBelow_flavor (γ : Ordinal) (n : ℕ) :
    (scottSentence_uniqueInfinite_zeroBelow γ n).flavor = ScottFlavor.pi := rfl

@[simp] theorem scottSentence_uniqueInfinite_zeroBelow_index (γ : Ordinal) (n : ℕ) :
    (scottSentence_uniqueInfinite_zeroBelow γ n).index = 2 * n + 2 := rfl

@[simp] theorem scottSentence_uniqueInfinite_finiteBelow_flavor (γ : Ordinal) (n : ℕ) :
    (scottSentence_uniqueInfinite_finiteBelow γ n).flavor = ScottFlavor.dSigma := rfl

@[simp] theorem scottSentence_uniqueInfinite_finiteBelow_index (γ : Ordinal) (n : ℕ) :
    (scottSentence_uniqueInfinite_finiteBelow γ n).index = 2 * n + 2 := rfl

@[simp] theorem scottSentence_twoInfinite_flavor (γ : Ordinal) (n : ℕ) :
    (scottSentence_twoInfinite γ n).flavor = ScottFlavor.pi := rfl

@[simp] theorem scottSentence_twoInfinite_index (γ : Ordinal) (n : ℕ) :
    (scottSentence_twoInfinite γ n).index = 2 * n + 3 := rfl

@[simp] theorem scottSentence_limit_flavor (γ : Ordinal) :
    (scottSentence_limit γ).flavor = ScottFlavor.pi := rfl

@[simp] theorem scottSentence_limit_index (γ : Ordinal) :
    (scottSentence_limit γ).index = 1 := rfl

/-- One label for each of the five cases of the tail, collected in a record. It is plain data;
no statement about formulas or Scott sentences is attached to it. -/
structure ScottClassificationTargets where
  /-- The label for the case `n = 0`. -/
  limit : ScottSentenceTemplate
  /-- The label for the case in which every tail invariant is finite. -/
  allFinite : ScottSentenceTemplate
  /-- The label for the case of one infinite tail invariant, all earlier ones zero. -/
  uniqueInfiniteZeroBelow : ScottSentenceTemplate
  /-- The label for the case of one infinite tail invariant, some earlier one nonzero. -/
  uniqueInfiniteFiniteBelow : ScottSentenceTemplate
  /-- The label for the case of at least two infinite tail invariants. -/
  twoInfinite : ScottSentenceTemplate

/-- The record of the five labels `scottSentence_limit γ`, `scottSentence_allFinite γ n`,
`scottSentence_uniqueInfinite_zeroBelow γ n`, `scottSentence_uniqueInfinite_finiteBelow γ n`
and `scottSentence_twoInfinite γ n`. -/
def scottClassificationTargets (γ : Ordinal) (n : ℕ) :
    ScottClassificationTargets where
  limit := scottSentence_limit γ
  allFinite := scottSentence_allFinite γ n
  uniqueInfiniteZeroBelow := scottSentence_uniqueInfinite_zeroBelow γ n
  uniqueInfiniteFiniteBelow := scottSentence_uniqueInfinite_finiteBelow γ n
  twoInfinite := scottSentence_twoInfinite γ n
