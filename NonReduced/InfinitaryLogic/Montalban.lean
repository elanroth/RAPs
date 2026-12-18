/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Omitting
import InfinitaryLogic.Montalban.Converse
import InfinitaryLogic.Miller

/-!
# Montalbán's theorem: the pieces

`Montalban.Statement L` (`Targets.lean`; Montalbán, "A robuster Scott rank", Proc. AMS 2015,
Theorem 1.1 (U2) ⇒ (U1); AGHT Theorem 1.2): in a countable language, a countable structure with a
`Π_{η+1}` Scott sentence has every automorphism orbit `Σ_η`-definable.

The theorem is proved, with no hypothesis: `Montalban.statement` and `Miller.statement`, together
with the two-sided form `Montalban.hasScottSentence_pi_succ_iff`, are in `MontalbanProof.lean`.
This file only gathers the pieces that do not depend on the Henkin construction.

* `Montalban/Defs.lean`: the syntactic relation `PiTypeLE` (`≤_η` on `Π_η`-types),
  isolated and free tuples (`IsIsolated`, `IsFree`, Montalbán's `IsMontalbanFree`), definable
  orbits (`OrbitDefinable`), with sanity lemmas.
* `exists_equiv_of_backForth` (`ScottExistence.lean`): back and forth from a given pair of tuples
  (an isomorphism sending `a` to `b`).
* `Montalban/Orbits.lean`: no free tuple ⇒ every orbit `Σ_η`-definable
  (`orbitDefinable_of_forall_isIsolated`), `η ≠ 0`.
* `Montalban/LevelZero.lean`: the case `η = 0` (`orbitDefinable_zero`).
* `Montalban/Converse.lean`: the easy direction (2 ⇒ 1),
  `Montalban.hasScottSentence_pi_succ_of_orbitDefinable`.
* `Montalban/Reduction.lean`: `Montalban.statement_iff_isolationLemma`, the theorem is
  equivalent to the isolation lemma `Montalban.IsolationLemma`.
* `Montalban/Omitting.lean`: the `Π_{η+1}`-theory of a countable structure described by types
  (`forall_realize_pi_succ_iff`); not used by the proof.
* `Miller.lean`: `Miller.of_montalban`.

The isolation lemma itself (`Montalban.isolationLemma`) is proved in `Montalban/OmittingForcing`,
`OmittingGeneric`, `OmittingModel` and `OmittingIsolation`.
-/
