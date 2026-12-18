/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Remaining.ChainCase2b
import AbelianPGroups.Scott.Remaining.ChainCase2d
import AbelianPGroups.Scott.ClassificationFinal

/-!
# The reduced classification and Corollary 1.3

`ReducedClassification` (the reduced classification of [M]) is proved in
`Scott/Remaining/Reduced.lean` from two chain lower bounds, `RedCase2bZero` and `RedCase2d`. Both
are proved (`redCase2bZero`, `Scott/Remaining/ChainCase2b.lean`; `redCase2d`,
`Scott/Remaining/ChainCase2d.lean`), so the reduced classification holds with no hypothesis, and
with `classification` (`Scott/ClassificationFinal.lean`) so do `NoSigma` and `SuccessorClasses`
([Sc, Corollary 1.3]).

## Main results
* `reducedClassification : ReducedClassification`.
* `noSigma : NoSigma`.
* `successorClasses : SuccessorClasses`.
-/

universe u

namespace AbelianPGroups

/-- **The reduced classification of [M]**, with no hypothesis. -/
theorem reducedClassification : ReducedClassification.{u} :=
  reducedClassification_of redCase2bZero redCase2d

/-- **`NoSigma`** ([Sc, Corollary 1.3], first part), with no hypothesis. -/
theorem noSigma : NoSigma.{u} :=
  noSigma_of_reducedClassification reducedClassification

/-- **`SuccessorClasses`** ([Sc, Corollary 1.3], second part), with no
hypothesis. -/
theorem successorClasses : SuccessorClasses.{u} :=
  successorClasses_of_reducedClassification reducedClassification

end AbelianPGroups
