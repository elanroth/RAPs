/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Orbits
import InfinitaryLogic.Montalban.LevelZero

/-!
# Montalbán's theorem, stage 3: reduction of the hard direction to the isolation lemma

`Montalban.Statement` (direction (1 ⇒ 2): a `Π_{η+1}` Scott sentence makes every orbit
`Σ_η`-definable) is reduced here to one lemma.

* `Montalban.IsolationLemma L`: in a countable language, a `Π_{η+1}` Scott sentence (`η ≠ 0`)
  leaves no tuple `η`-free. With stage 2 (`orbitDefinable_of_forall_isIsolated`) and the case
  `η = 0` (`orbitDefinable_zero`) it gives the theorem (`Montalban.statement_of_isolationLemma`);
  conversely the theorem gives it (`Montalban.isolationLemma_of_statement`). So it is exactly the
  content of the hard direction (`Montalban.statement_iff_isolationLemma`).

The isolation lemma is proved (`Montalban.isolationLemma`, `OmittingIsolation.lean`) by a
Henkin construction for the one Scott sentence: if a tuple `a` were free, build a
countable `B` satisfying the Scott sentence of `M` in which the `Π_η`-type of `a` is omitted; then
`B ≅ M`, and the image of `a` realizes the type. With `statement_of_isolationLemma` this gives
`Montalban.statement` (`MontalbanProof.lean`).
-/

universe u v w w₁

namespace FirstOrder

namespace Language

open BoundedFormulaω ComplexityClass

namespace Montalban

/-- **The isolation lemma** (Montalbán, "(U2) ⇒ (U4)"): in a countable language, if a countable
structure has a `Π_{η+1}` Scott sentence and `η ≠ 0`, no tuple is `η`-free: the `Π_η`-type of
every tuple is isolated in `M` by a `Σ_η` formula. Equivalent to `Montalban.Statement`
(`statement_of_isolationLemma`, `isolationLemma_of_statement`). Proved as
`Montalban.isolationLemma` in `OmittingIsolation.lean`. -/
def IsolationLemma.{u₂, v₂, w₂, w₂'} (L : Language.{u₂, v₂}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₂') [L.Structure M] [Countable M] (η : Ordinal.{w₂}), η ≠ 0 →
      L.HasScottSentenceIn (pi (η + 1)) M → ∀ (n : ℕ) (a : Fin n → M), L.IsIsolated η a

variable {L : Language.{u, v}}

/-- **Reduction**: the isolation lemma gives Montalbán's theorem (stage 2 for `η ≠ 0`,
`orbitDefinable_zero` for `η = 0`). -/
theorem statement_of_isolationLemma (h : IsolationLemma.{u, v, w₁, w} L) :
    Montalban.Statement.{u, v, w₁, w} L := by
  intro hL M _ _ η hpi n a
  rcases eq_or_ne η 0 with rfl | hη
  · rw [zero_add] at hpi
    exact orbitDefinable_zero hpi a
  · exact orbitDefinable_of_forall_isIsolated hη (h hL M η hη hpi) a

/-- The isolation lemma is no stronger than the theorem: definable orbits isolate types. -/
theorem isolationLemma_of_statement (h : Montalban.Statement.{u, v, w₁, w} L) :
    IsolationLemma.{u, v, w₁, w} L := by
  intro hL M _ _ η _ hpi n a
  exact OrbitDefinable.isIsolated (h hL M η hpi n a)

/-- `Montalban.Statement` is equivalent to the isolation lemma. -/
theorem statement_iff_isolationLemma :
    Montalban.Statement.{u, v, w₁, w} L ↔ IsolationLemma.{u, v, w₁, w} L :=
  ⟨isolationLemma_of_statement, statement_of_isolationLemma⟩

end Montalban

end Language

end FirstOrder
