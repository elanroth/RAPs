/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Main
import AbelianPGroups.Scott.ClassificationAssembled
import AbelianPGroups.Scott.Classification
import AbelianPGroups.Classical.ZippinAProof

/-!
# The classification, proved

[Sc, Theorem 1.2] (`Classification`). Scope: countable abelian `p`-groups with
a nonzero divisible part (`d ≥ 1`); reduced groups are covered by `reducedClassification`
(`Scott/Remaining/ReducedFinal.lean`). With row 4 at `γ ≥ 1` proved
(`classification_case4_succ`, `Scott/RowFour/Main.lean`), the assembled reduction
`classification_of_zippinA_row4` (`Scott/ClassificationAssembled.lean`) has only `ZippinA` left,
and Zippin's existence theorem is proved (`Classical.zippinA`, `Classical/ZippinAProof.lean`).

## Main results
* `classification_of_zippinA` : `Classification` from `ZippinA` at every prime.
* `classification : Classification`, no hypothesis.
* `noSigma_of_reducedClassification`, `successorClasses_of_reducedClassification` : `NoSigma`
  and `SuccessorClasses` from `ReducedClassification` (the reduced case, [M] Theorem 6.1). It is
  proved in `Scott/Remaining/ReducedFinal.lean` (`reducedClassification`), which also gives the
  closed forms `noSigma` and `successorClasses`.
-/

universe u

namespace AbelianPGroups

/-- **`Classification` from Zippin's existence theorem** (everything but row 4 at
`γ ≠ 0`: `classification_of_zippinA_row4`; row 4 at `γ ≠ 0`: `classification_case4_succ`).
`classification` discharges `hZA`. -/
theorem classification_of_zippinA (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p) :
    Classification.{u} :=
  classification_of_zippinA_row4 hZA fun p _ _ _ _ _ _ n hγ hl hd i j hij hi hj =>
    classification_case4_succ (hZA p) hγ n hl hd i j hij hi hj

/-- **The classification** ([Sc, Theorem 1.2]), with no hypothesis. Scope: it
covers the countable abelian `p`-groups with a nonzero divisible part (`divisibleRank p G ≠ 0` is a
hypothesis inside `Classification`); reduced groups are covered by `reducedClassification`. -/
theorem classification : Classification.{u} :=
  classification_of_zippinA fun _ _ => Classical.zippinA

/-- `NoSigma` (Corollary 1.3, first part) from `ReducedClassification`. -/
theorem noSigma_of_reducedClassification (hR : ReducedClassification.{u}) : NoSigma.{u} :=
  noSigma_of_classification classification hR

/-- `SuccessorClasses` (Corollary 1.3, second part) from `ReducedClassification`. -/
theorem successorClasses_of_reducedClassification (hR : ReducedClassification.{u}) :
    SuccessorClasses.{u} :=
  successorClasses_of_classification classification hR

/-- **Target `TheoremA`** ([Sc, Theorem 5.1]), with no hypothesis: `theoremA`
with Zippin's existence theorem discharged by `Classical.zippinA`. -/
theorem theoremA_unconditional : TheoremA.{u} :=
  theoremA fun _ _ => Classical.zippinA

end AbelianPGroups
