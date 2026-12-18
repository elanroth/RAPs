/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Spine
import AbelianPGroups.Sufficiency.O2
import AbelianPGroups.Sufficiency.OddStep
import AbelianPGroups.Sufficiency.E2
import AbelianPGroups.Sufficiency.EvenStep
import AbelianPGroups.Sufficiency.LimitStep
import AbelianPGroups.Classical.Zippin
import AbelianPGroups.Classical.Fuchs
import AbelianPGroups.Classical.Ulm
import AbelianPGroups.Classical.Kaplansky
import AbelianPGroups.Assembly.Necessity
import AbelianPGroups.Characterization.Reduced
import AbelianPGroups.Characterization.Corollaries
import AbelianPGroups.Extension.LemmaV
import AbelianPGroups.Extension.LemmaX
import AbelianPGroups.Structure.FactS
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.Scott.UpperBound

/-!
# Assembly: Theorem W and Theorem C, unconditional

This file only composes proved pieces. The five sufficiency pieces (`Sufficiency.oddStepOfO2`,
`Sufficiency.theoremO2`, `Sufficiency.evenStepOfE2`, `Sufficiency.e2OfO2`, `Sufficiency.limitStep`)
go through the spine (`Sufficiency/Spine.lean`), and the classical inputs are the proved theorems
`Classical.zippinB`, `Classical.ulm`, `Classical.kaplanskyEx38`, `Classical.fuchsLemma39`.

## Main results (each needs only `[Fact p.Prime]`)
- `theoremW_sufficiency`: the three sufficiency halves together, from the spine.
- `TheoremW.oddSufficiency`, `evenSufficiency`, `limitSufficiency`; `TheoremW.oddPart`,
  `evenPart`, `limitPart`; `theoremW : TheoremW.Statement p` ([BF, Theorem 1.1]).
- `TheoremC.oddPart`, `evenPart`, `limitPart`; `theoremC : TheoremC.Statement p`
  ([Sc, Theorem 8.1]).
- `m52Odd`, `m52Even`, `m52Limit` (the characterization theorem of [M], the reduced case).
- In `AbelianPGroups.Unconditional`, the targets proved elsewhere from a classical hypothesis, with
  that hypothesis discharged: `lemmaV`, `lemmaX`, `isoCase`, `factS`, `infiniteRoom`, `lemmaShort`,
  `oddCaseSplit`, `socleClause_iff`, `upperBound`. (The short names in `AbelianPGroups` are taken
  by the conditional forms.)
-/

universe u

namespace AbelianPGroups

variable (p : ℕ) [Fact p.Prime]

/-! ### Sufficiency -/

/-- The three sufficiency halves of Theorem W, unconditional (the spine fed with the five
sufficiency pieces and the proved classical inputs). -/
theorem theoremW_sufficiency :
    TheoremW.OddSufficiency.{u} p ∧ TheoremW.EvenSufficiency.{u} p ∧
      TheoremW.LimitSufficiency.{u} p :=
  Sufficiency.sufficiency_of_steps
    (Sufficiency.oddStep_of_o2 Sufficiency.oddStepOfO2 (Sufficiency.theoremO2 Classical.zippinB))
    (Sufficiency.evenStep_of_e2 Sufficiency.evenStepOfE2
      (Sufficiency.e2OfO2 p (Classical.fuchsLemma39 p)))
    Sufficiency.limitStep

/-- **Target `TheoremW.OddSufficiency`**, unconditional form. -/
theorem TheoremW.oddSufficiency : TheoremW.OddSufficiency.{u} p := (theoremW_sufficiency p).1

/-- **Target `TheoremW.EvenSufficiency`**, unconditional form. -/
theorem TheoremW.evenSufficiency : TheoremW.EvenSufficiency.{u} p := (theoremW_sufficiency p).2.1

/-- **Target `TheoremW.LimitSufficiency`**, unconditional form. -/
theorem TheoremW.limitSufficiency : TheoremW.LimitSufficiency.{u} p :=
  (theoremW_sufficiency p).2.2

/-! ### Theorem W -/

/-- **Target `TheoremW.OddPart`** (Theorem W, part 1), unconditional form. -/
theorem TheoremW.oddPart : TheoremW.OddPart.{u} p :=
  TheoremW.oddPart_of_oddSufficiency p (TheoremW.oddSufficiency p)

/-- **Target `TheoremW.EvenPart`** (Theorem W, part 2), unconditional form. -/
theorem TheoremW.evenPart : TheoremW.EvenPart.{u} p :=
  TheoremW.evenPart_of_evenSufficiency p (TheoremW.evenSufficiency p)

/-- **Target `TheoremW.LimitPart`** (Theorem W, part 3), unconditional form. -/
theorem TheoremW.limitPart : TheoremW.LimitPart.{u} p :=
  TheoremW.limitPart_of_limitSufficiency p (TheoremW.limitSufficiency p)

/-- **Theorem W** (`TheoremW.Statement`, [BF, Theorem 1.1]), unconditional form. -/
theorem theoremW : TheoremW.Statement.{u} p :=
  Assembly.theoremW_of_sufficiency p (TheoremW.oddSufficiency p) (TheoremW.evenSufficiency p)
    (TheoremW.limitSufficiency p)

/-! ### Theorem C -/

/-- **Theorem C** (`TheoremC.Statement`, [Sc, Theorem 8.1]), unconditional
form, from Theorem W through `Assembly.cFromW`. -/
theorem theoremC : TheoremC.Statement.{u} p := Assembly.cFromW p (theoremW p)

/-- **Target `TheoremC.OddPart`**, unconditional form. -/
theorem TheoremC.oddPart : TheoremC.OddPart.{u} p := (theoremC p).1

/-- **Target `TheoremC.EvenPart`**, unconditional form. -/
theorem TheoremC.evenPart : TheoremC.EvenPart.{u} p := (theoremC p).2.1

/-- **Target `TheoremC.LimitPart`**, unconditional form. -/
theorem TheoremC.limitPart : TheoremC.LimitPart.{u} p := (theoremC p).2.2

/-! ### The reduced case: the characterization theorem of [M] -/

/-- **Target `Targets.M52Odd`**, unconditional form. -/
theorem m52Odd : Targets.M52Odd.{u} p := m52Odd_of_oddPart p (TheoremW.oddPart p)

/-- **Target `Targets.M52Even`**, unconditional form. -/
theorem m52Even : Targets.M52Even.{u} p := m52Even_of_evenPart p (TheoremW.evenPart p)

/-- **Target `Targets.M52Limit`**, unconditional form. -/
theorem m52Limit : Targets.M52Limit.{u} p := m52Limit_of_limitPart p (TheoremW.limitPart p)

/-! ### Targets with their classical hypotheses discharged -/

namespace Unconditional

/-- **Target `Targets.LemmaV`** ([BF, Lemma 4.1]), unconditional form (Kaplansky's Ex. 38
proved). -/
theorem lemmaV : Targets.LemmaV.{u} p := AbelianPGroups.lemmaV (Classical.kaplanskyEx38 p)

/-- **Target `Targets.LemmaX`** ([BF, Lemma 6.3]), unconditional form (Fuchs' lemma proved). -/
theorem lemmaX : Targets.LemmaX.{u} p := AbelianPGroups.lemmaX (Classical.fuchsLemma39 p)

/-- **Target `Targets.IsoCase`** ([BF, Proposition 4.3]), unconditional form. -/
theorem isoCase : Targets.IsoCase.{u} p :=
  Assembly.isoCase (Classical.kaplanskyEx38 p) Classical.zippinB (Classical.ulm p)

/-- **Target `Targets.FactS`** ([BF, §6]), unconditional form (Zippin (b) proved). -/
theorem factS : Targets.FactS.{u} p := AbelianPGroups.factS Classical.zippinB

/-- **Target `Targets.InfiniteRoom`** ([M, Proposition 3.4]), unconditional form. -/
theorem infiniteRoom : Targets.InfiniteRoom.{u} p := AbelianPGroups.infiniteRoom Classical.zippinB

/-- **Target `Targets.LemmaShort`** ([BF, Lemma 4.2]), unconditional form. -/
theorem lemmaShort : Targets.LemmaShort.{u} p :=
  AbelianPGroups.lemmaShort Classical.zippinB (Classical.ulm p)

/-- **Target `Targets.OddCaseSplit`** ([BF, Lemma 6.1]), unconditional form. -/
theorem oddCaseSplit : Targets.OddCaseSplit.{u} p :=
  AbelianPGroups.oddCaseSplit Classical.zippinB (Classical.ulm p)

/-- **Target `TheoremC.SocleClause_iff`** ([Sc, Theorem 8.1]), unconditional form. -/
theorem socleClause_iff : TheoremC.SocleClause_iff.{u} p :=
  AbelianPGroups.TheoremC.socleClause_iff Classical.zippinB (Classical.ulm p)

/-- **Target `AbelianPGroups.UpperBound`** ([Sc, Theorem 3.3, Corollary 3.4]), unconditional form
(Ulm's theorem proved for every prime). -/
theorem upperBound : UpperBound.{u} := AbelianPGroups.upperBound fun q _ => Classical.ulm q

end Unconditional

end AbelianPGroups
