/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban
import InfinitaryLogic.Montalban.OmittingIsolation

/-!
# Montalbán's theorem and Miller's theorem, unconditionally

`Montalban.statement : Montalban.Statement L` (Montalbán, "A robuster Scott rank", Proc. AMS 2015,
Theorem 1.1 (U2) ⇒ (U1); AGHT Theorem 1.2): in a countable language, a countable structure with a
`Π_{η+1}` Scott sentence has every automorphism orbit `Σ_η`-definable.

Proof: `Montalban.statement_of_isolationLemma` (`Montalban/Reduction.lean`) and
`Montalban.isolationLemma` (`Montalban/OmittingIsolation.lean`, a Henkin construction for the one
Scott sentence, built in `OmittingForcing`, `OmittingGeneric`, `OmittingModel`).

`Miller.statement : Miller.Statement L` follows by `Miller.of_montalban`.

`Montalban.hasScottSentence_pi_succ_iff`: both directions, for `η ≠ 0` (the backward one is
`Montalban.hasScottSentence_pi_succ_of_orbitDefinable`, `Montalban/Converse.lean`).

Universe parameters are declared as `u v w₁ w` (language, level, structure), so the theorems
take them in the order of the target `def`s (`Statement.{u₁, v₁, w₁, w₁'}`).
-/

universe u v w₁ w

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

/-- **Montalbán's theorem** (direction (1 ⇒ 2)), unconditionally. -/
theorem Montalban.statement : Montalban.Statement.{u, v, w₁, w} L :=
  Montalban.statement_of_isolationLemma Montalban.isolationLemma

/-- **Miller's theorem**, unconditionally. -/
theorem Miller.statement : Miller.Statement.{u, v, w₁, w} L :=
  Miller.of_montalban Montalban.statement

/-- **Montalbán's theorem, both directions**: for `η ≠ 0`, a countable structure in a countable
language has a `Π_{η+1}` Scott sentence iff every automorphism orbit is `Σ_η`-definable. -/
theorem Montalban.hasScottSentence_pi_succ_iff (hL : Countable L.Symbols) {M : Type w}
    [L.Structure M] [Countable M] {η : Ordinal.{w₁}} (hη : η ≠ 0) :
    L.HasScottSentenceIn (ComplexityClass.pi (η + 1)) M ↔
      ∀ (n : ℕ) (a : Fin n → M), L.OrbitDefinable η a := by
  -- function symbols: Mathlib's instance `Language.Countable.countable_functions`
  have : Countable (Σ l, L.Relations l) :=
    Function.Injective.countable (f := (Sum.inr : _ → L.Symbols)) Sum.inr_injective
  exact ⟨fun hpi _ a => orbitDefinable_of_forall_isIsolated hη
      (Montalban.isolationLemma hL M η hη hpi) a,
    hasScottSentence_pi_succ_of_orbitDefinable hη⟩

/-- Alias of `Montalban.hasScottSentence_pi_succ_iff`. -/
theorem Montalban.hasScottSentence_pi_succ_iff' (hL : Countable L.Symbols) {M : Type w}
    [L.Structure M] [Countable M] {η : Ordinal.{w₁}} (hη : η ≠ 0) :
    L.HasScottSentenceIn (ComplexityClass.pi (η + 1)) M ↔
      ∀ (n : ℕ) (a : Fin n → M), L.OrbitDefinable η a :=
  Montalban.hasScottSentence_pi_succ_iff hL hη

end Language

end FirstOrder
