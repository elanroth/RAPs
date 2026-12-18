/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Basic.PPrimary
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Targets: classical published results and the reduced theorem of [M]

Published theorems that the proofs use. All of them are proved in this library, with no
hypothesis (`Classical/`, `Characterization/Reduced.lean`, `Assembly/Main.lean`; each docstring
says where). Later results take them as explicit hypotheses (`(hUlm : Targets.Ulm p) → ...`),
never as axioms. Each is stated with the library's own definitions, so the type checker pins its
meaning.

* `Ulm` : countable reduced `p`-groups with equal Ulm invariants are isomorphic ([Ulm];
  [K, Thm 14]).
* `ZippinB` : in a countable reduced group of length `λ`, every `β` with `β + ω ≤ λ` has infinitely
  many nonzero `u(β + j)` (Zippin's theorem (b) in [M]); with it, [M, Prop. 3.4]: `dim P_β = ℵ₀`.
* `KaplanskyEx38` : Lemma V for reduced groups ([K, Exercise 38]).
* `FuchsLemma39` : the nice-extension lemma of [M] ([F, Ch. 11, Lemma 4.5]).
* `Rado` : Rado's theorem in [M], for finitely many subsets of a `ZMod p`-space.
* `M52Odd/Even/Limit` : the characterization theorem of [M] on reduced groups, with the paper's
  length clause.
* `RestrictBstar*` : on reduced groups, given the rest of the clauses, (b*) is equivalent to the
  paper's (b) ([BF, Corollary 1.2(i)]); with `M52*` this gives Theorem W on reduced
  groups.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- **Ulm's theorem** for countable reduced `p`-groups.
Proved as `Classical.ulm` in `Classical/Ulm.lean` (Kaplansky back-and-forth on the trivial
height graph). -/
@[nolint unusedArguments]
def Ulm (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B →
    (Nonempty (A ≃+ B) ↔ ∀ β : Ordinal.{u}, ulmDim p A β = ulmDim p B β)

/-- **Zippin (b)** (Zippin's theorem (b) in [M], the half used): in a countable reduced
`p`-group, for every `β` with `β + ω ≤ λ_G`, infinitely many `j < ω` have `u_G(β + j) ≠ 0`.
Proved as `Classical.zippinB` in `Classical/Zippin.lean`. `[Countable G]` is not used by the
proof. -/
@[nolint unusedArguments]
def ZippinB (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] [Countable G], IsReduced p G →
    ∀ β : Ordinal.{u}, β + ω ≤ reducedLength p G →
      Set.Infinite {j : ℕ | ulmDim p G (β + j) ≠ 0}

/-- **[M, Prop. 3.4]** (from Zippin (b)): in a countable reduced `p`-group, `β + ω ≤ λ_G` gives
`dim P_β = ℵ₀`.
Proved as `Unconditional.infiniteRoom` in `Assembly/Main.lean` (conditional form `infiniteRoom
hZ` in `Structure/FactS.lean`). -/
@[nolint unusedArguments]
def InfiniteRoom (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] [Countable G], IsReduced p G →
    ∀ β : Ordinal.{u}, β + ω ≤ reducedLength p G → socleDim p G β = ℵ₀

/-- **Kaplansky, Exercise 38**: Lemma V for countable reduced `p`-groups.
Proved as `Classical.kaplanskyEx38` in `Classical/Kaplansky.lean`. -/
@[nolint unusedArguments]
def KaplanskyEx38 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] [Countable G], IsReduced p G →
    ∀ (F F' : AddSubgroup G), Finite F → ∀ g : F ≃+ F',
      (∀ x : F, ulmHeight p G (g x) = ulmHeight p G x) →
      ∃ Φ : G ≃+ G, ∀ x : F, Φ x = g x

/-- **Fuchs, Ch. 11, Lemma 4.5** (the nice-extension lemma of [M]): for countable reduced `A`,
`B`, a finite `F ≤ B`, and a height-preserving isomorphism `g : F ≃+ E` with Hill domination at
every `β`, `g` extends to a height-preserving embedding `B → A`.
Proved as `Classical.fuchsLemma39` in `Classical/Fuchs.lean`, via the Ulm-Hill transfer and
Kaplansky's one-step extension. `[Countable A]` is not used by the proof. -/
@[nolint unusedArguments]
def FuchsLemma39 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B →
    ∀ (F : AddSubgroup B) (E : AddSubgroup A), Finite F → ∀ g : F ≃+ E,
      (∀ x : F, ulmHeight p A (g x) = ulmHeight p B x) →
      (∀ β : Ordinal.{u}, hillDim p F β ≤ hillDim p E β) →
      ∃ Ψ : B →+ A, Function.Injective Ψ ∧ (∀ x : F, Ψ x = g x) ∧
        ∀ x : B, ulmHeight p A (Ψ x) = ulmHeight p B x

/-- **Rado's theorem** (as stated in [M]): finitely many subsets `L j` of a `ZMod p`-space admit
linearly independent representatives iff `dim span (⋃_{j ∈ J} L j) ≥ |J|` for every `J`.
Proved as `Classical.rado` in `Classical/RadoTarget.lean`. -/
@[nolint unusedArguments]
def Rado (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃Z : Type u⦄ [AddCommGroup Z] [Module (ZMod p) Z] {n : ℕ} (L : Fin n → Set Z),
    (∃ l : Fin n → Z, (∀ j, l j ∈ L j) ∧ LinearIndependent (ZMod p) l) ↔
      ∀ J : Finset (Fin n), (J.card : Cardinal.{u}) ≤
        Module.rank (ZMod p) (Submodule.span (ZMod p) (⋃ j ∈ J, L j))

/-- **The characterization theorem of [M], part 1**, on countable reduced groups: `≤_{2α+1}` iff
the paper's length clause and (a), (c), (d), (e).
Proved as `m52Odd` in `Assembly/Main.lean`, from Theorem W part 1 by `m52Odd_of_oddPart`
(`Characterization/Reduced.lean`). -/
@[nolint unusedArguments]
def M52Odd (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      BFRel (2 * α + 1) a b ↔ OddCore p α a b ∧ paperLengthOdd p A B α

/-- **The characterization theorem of [M], part 2**, on countable reduced groups.
Proved as `m52Even` in `Assembly/Main.lean`, from Theorem W part 2 by `m52Even_of_evenPart`
(`Characterization/Reduced.lean`). -/
@[nolint unusedArguments]
def M52Even (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      BFRel (2 * α + 2) a b ↔ EvenCore p α a b ∧ paperLengthEven p A B α

/-- **The characterization theorem of [M], part 3**, on countable reduced groups.
Proved as `m52Limit` in `Assembly/Main.lean`, from Theorem W part 3 by `m52Limit_of_limitPart`
(`Characterization/Reduced.lean`). -/
@[nolint unusedArguments]
def M52Limit (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    (Order.IsSuccLimit α ∨ α = 0) → ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      BFRel α a b ↔ LimitCore p α a b ∧ paperLengthLimit p A B α

/-- [BF, Corollary 1.2(i)], odd part: on reduced groups, given (a), (c), (d), (e),
clause (b*) is equivalent to the paper's (b).
Proved as `restrictBstarOdd` in `Characterization/Reduced.lean`. -/
@[nolint unusedArguments]
def RestrictBstarOdd (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), OddCore p α a b →
      ((∀ β < ω * α, socleDim p A β = socleDim p B β) ↔ paperLengthOdd p A B α)

/-- Corollary 1.2(i), even part.
Proved as `restrictBstarEven` in `Characterization/Reduced.lean`. -/
@[nolint unusedArguments]
def RestrictBstarEven (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), EvenCore p α a b →
      ((∀ β < ω * α, socleDim p A β = socleDim p B β) ↔ paperLengthEven p A B α)

/-- Corollary 1.2(i), limit part.
Proved as `restrictBstarLimit` in `Characterization/Reduced.lean`. -/
@[nolint unusedArguments]
def RestrictBstarLimit (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B], IsReduced p A → IsReduced p B → ∀ (α : Ordinal.{u}), α < ω₁ →
    (Order.IsSuccLimit α ∨ α = 0) → ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      LimitCore p α a b →
      ((∀ β < ω * α, socleDim p A β = socleDim p B β) ↔ paperLengthLimit p A B α)

end AbelianPGroups.Targets
