/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Basic.PPrimary

/-!
# Targets: Lemma M (absorption by an infinite socle)

[Sc, Lemma 6.2] (idea from [MS, Lemma 7.1]). Countable abelian `p`-groups `A`, `B`, not assumed
reduced; tuples `a`, `b` with `QFEquiv a b` (so `g : ⟨b̄⟩ → ⟨ā⟩` is an isomorphism); `δ = ω * γ`.

* (M0) `(A, ā) ≤_0 (B, b̄)`: this is `bfRel_zero_iff`.
* (M1) Ulm equality below `δ`, `Room(A, δ + ω)`, `Room(B, δ)`, and the height clause 1(e) at `δ`
  give `(A, ā) ≤_{2γ+1} (B, b̄)`.
* (M2) Ulm equality below `δ`, `u_B ≤ u_A` on `[δ, δ + ω)`, `Room` up to `δ + ω` on both sides,
  and `g` height preserving below `δ + ω` give `(A, ā) ≤_{2γ+2} (B, b̄)`.
* (M3) for `η` a limit: Ulm equality below `ω * η`, `Room(·, ω * η)` on both sides, and `g` height
  preserving below `ω * η` give `(A, ā) ≤_η (B, b̄)`.

The proof is one induction on the level for all pairs at once ((M1) calls (M2)/(M3)/(M0) for the
swapped pair). It needs [M] Lemmas 2.5, 3.10, 3.12, 3.13 in their non-reduced form
([Sc, Lemma 2.3]).

All four are proved, as `LemmaM.m1`, `m2`, `m3`, `statement` in `LemmaM/Main.lean`. The
countability of `A`, `B` and the bound `γ < ω₁` are kept here only to match [Sc]; the proof
does not use them, and `LemmaM.M1At`, `M2At`, `M3At` (`LemmaM/Main.lean`) state the lemma without
them.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.LemmaM

/-- (M1).
Proved as `LemmaM.m1` in `LemmaM/Main.lean`. -/
@[nolint unusedArguments]
def M1 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (γ : Ordinal.{u}), γ < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * γ, ulmDim p A β = ulmDim p B β) →
    Room p A (ω * γ + ω) → Room p B (ω * γ) →
    (∀ c : Fin n → ℤ,
      (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
          ulmHeight p B (tupleComb b c) < ((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
        (((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
          min (ulmHeight p B (tupleComb b c)) ((ω * γ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
            ulmHeight p A (tupleComb a c))) →
    BFRel (2 * γ + 1) a b

/-- (M2).
Proved as `LemmaM.m2` in `LemmaM/Main.lean`. -/
@[nolint unusedArguments]
def M2 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (γ : Ordinal.{u}), γ < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * γ, ulmDim p A β = ulmDim p B β) →
    (∀ β, ω * γ ≤ β → β < ω * γ + ω → ulmDim p B β ≤ ulmDim p A β) →
    Room p A (ω * γ + ω) → Room p B (ω * γ + ω) →
    HtPresBelow p a b (ω * γ + ω) →
    BFRel (2 * γ + 2) a b

/-- (M3).
Proved as `LemmaM.m3` in `LemmaM/Main.lean`. -/
@[nolint unusedArguments]
def M3 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (η : Ordinal.{u}), η < ω₁ → Order.IsSuccLimit η →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * η, ulmDim p A β = ulmDim p B β) →
    Room p A (ω * η) → Room p B (ω * η) →
    HtPresBelow p a b (ω * η) →
    BFRel η a b

/-- **Lemma M** ([Sc, Lemma 6.2]): (M1), (M2), (M3).
Proved as `LemmaM.statement` in `LemmaM/Main.lean`. -/
def Statement (p : ℕ) [Fact p.Prime] : Prop := M1.{u} p ∧ M2.{u} p ∧ M3.{u} p

end AbelianPGroups.LemmaM
