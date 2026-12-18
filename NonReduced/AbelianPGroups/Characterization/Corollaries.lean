/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Reduced

/-!
# Corollaries of Theorem W

Every result here is a short composition: Theorem W necessity is proved
(`Assembly/Necessity.lean`), Theorem W sufficiency is taken as an explicit hypothesis, so that from
`TheoremW.{Odd,Even,Limit}Sufficiency` or `TheoremW.Statement` (proved in `Assembly/Main.lean`)
each target below is one application.

## Main results
* `TheoremW.oddPart_of_oddSufficiency`, `evenPart_of_evenSufficiency`,
  `limitPart_of_limitSufficiency` : each part of Theorem W from its sufficiency half.
* `TheoremC.oddPart_of_oddPart`, `evenPart_of_evenPart`, `limitPart_of_limitPart` : each part of
  Theorem C from the same part of Theorem W (empty tuples, [BF, Corollary 1.2(ii)]).
* `TheoremC.statement_of_sufficiency` : `TheoremC.Statement` from the three sufficiency halves of
  Theorem W (with `Assembly.cFromW`).
* `m52_of_statement` : the three targets `Targets.M52*` from `TheoremW.Statement`;
  `m52_of_sufficiency` from the three sufficiency halves.
-/

universe u

open Ordinal

namespace AbelianPGroups

variable (p : ℕ) [Fact p.Prime]

/-- Theorem W, part 1, from its sufficiency half (necessity is proved). -/
theorem TheoremW.oddPart_of_oddSufficiency (h : TheoremW.OddSufficiency.{u} p) :
    TheoremW.OddPart.{u} p :=
  TheoremW.odd_of_nec_suff p (TheoremW.oddNecessity p) h

/-- Theorem W, part 2, from its sufficiency half. -/
theorem TheoremW.evenPart_of_evenSufficiency (h : TheoremW.EvenSufficiency.{u} p) :
    TheoremW.EvenPart.{u} p :=
  TheoremW.even_of_nec_suff p (TheoremW.evenNecessity p) h

/-- Theorem W, part 3, from its sufficiency half. -/
theorem TheoremW.limitPart_of_limitSufficiency (h : TheoremW.LimitSufficiency.{u} p) :
    TheoremW.LimitPart.{u} p :=
  TheoremW.limit_of_nec_suff p (TheoremW.limitNecessity p) h

/-- **Target `TheoremC.OddPart`** from Theorem W, part 1 (empty tuples,
`TheoremC.oddClausesElim0_iff`). -/
theorem TheoremC.oddPart_of_oddPart (h : TheoremW.OddPart.{u} p) : TheoremC.OddPart.{u} p :=
  fun _ _ _ _ _ _ _ _ α hα => (h α hα _ _).trans (TheoremC.oddClausesElim0_iff p α)

/-- **Target `TheoremC.EvenPart`** from Theorem W, part 2. -/
theorem TheoremC.evenPart_of_evenPart (h : TheoremW.EvenPart.{u} p) : TheoremC.EvenPart.{u} p :=
  fun _ _ _ _ _ _ _ _ α hα => (h α hα _ _).trans (TheoremC.evenClausesElim0_iff p α)

/-- **Target `TheoremC.LimitPart`** from Theorem W, part 3. -/
theorem TheoremC.limitPart_of_limitPart (h : TheoremW.LimitPart.{u} p) :
    TheoremC.LimitPart.{u} p :=
  fun _ _ _ _ _ _ _ _ α hα hl => (h α hα (Or.inl hl) _ _).trans (limitClauses_elim0_iff _ _)

/-- **Target `TheoremC.Statement`** from the three sufficiency halves of Theorem W. -/
theorem TheoremC.statement_of_sufficiency (ho : TheoremW.OddSufficiency.{u} p)
    (he : TheoremW.EvenSufficiency.{u} p) (hl : TheoremW.LimitSufficiency.{u} p) :
    TheoremC.Statement.{u} p :=
  Assembly.cFromW p (Assembly.theoremW_of_sufficiency p ho he hl)

/-- **Targets `M52Odd`, `M52Even`, `M52Limit`** (the characterization theorem of [M]) from
Theorem W. -/
theorem m52_of_statement (h : TheoremW.Statement.{u} p) :
    Targets.M52Odd.{u} p ∧ Targets.M52Even.{u} p ∧ Targets.M52Limit.{u} p :=
  ⟨m52Odd_of_oddPart p h.1, m52Even_of_evenPart p h.2.1, m52Limit_of_limitPart p h.2.2⟩

/-- **Targets `M52*`** from the three sufficiency halves of Theorem W. -/
theorem m52_of_sufficiency (ho : TheoremW.OddSufficiency.{u} p)
    (he : TheoremW.EvenSufficiency.{u} p) (hl : TheoremW.LimitSufficiency.{u} p) :
    Targets.M52Odd.{u} p ∧ Targets.M52Even.{u} p ∧ Targets.M52Limit.{u} p :=
  ⟨m52Odd_of_oddSufficiency p ho, m52Even_of_evenSufficiency p he,
    m52Limit_of_limitSufficiency p hl⟩

end AbelianPGroups
