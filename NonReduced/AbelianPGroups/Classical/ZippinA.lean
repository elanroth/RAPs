/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.Decomposition
import AbelianPGroups.Classical.ZippinA.Reduction
import AbelianPGroups.Classical.ZippinA.DirectSum

/-!
# Zippin's existence theorem (`Targets.ZippinA`)

* `Classical/ZippinA/Decomposition.lean` : every admissible `(l, f)` is a countable sum of top
  blocks (`exists_topBlock_decomposition`; pure ordinal combinatorics).
* `Classical/ZippinA/Reduction.lean` : `DirectSumUlm p → TopBlockExistence p → Targets.ZippinA p`
  (`zippinA_of_topBlockExistence`), and `TopBlockExistence` is a special case of `ZippinA`
  (`topBlockExistence_of_zippinA`).
* `Classical/ZippinA/DirectSum.lean` : `DirectSumUlm p` is proved (`directSumUlm`), so
  `TopBlockExistence p → Targets.ZippinA p` (`zippinA_of_topBlockExistence'`).

`ZippinA.TopBlockExistence p` (groups of length `β + 1` with Ulm invariants `1` exactly on a
prescribed admissible support `insert β S`, the generalized Prüfer groups with prescribed support)
is proved too (`topBlockExistence`, `Classical/ZippinA/BlockInduction.lean`), so
`Targets.ZippinA p` holds with no hypothesis: `Classical.zippinA` (`Classical/ZippinAProof.lean`).
-/
