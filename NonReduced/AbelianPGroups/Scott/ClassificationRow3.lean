/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.ClassificationFull
import AbelianPGroups.Scott.LowerBound.RowThree

/-!
# The classification with row 3 discharged

`classification_of_succ_rows` (`Scott/ClassificationFull.lean`) reduces `Classification` to
Miller's theorem, `TheoremA`, `ZippinA`, and two further pieces, `h3` (row 3, `γ ≠ 0`,
infinite entry not last) and `h4` (row 4, `γ ≠ 0`). Row 3 is proved in full from `ZippinA`
(`classification_case3`, `Scott/LowerBound/RowThree.lean`), so `h3` is dropped here. Row 4 and
every other hypothesis are proved elsewhere; the closed theorem is `classification`
(`Scott/ClassificationFinal.lean`).

## Main results
* `classification_of_row4`: `Classification` from Miller, `TheoremA`, `ZippinA` and row 4 for
  `γ ≠ 0`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

/-- **`Classification` with row 3 discharged.** Hypotheses: Miller's
theorem, `TheoremA`, Zippin's existence theorem at every prime, and row 4 of `Classification`
for `γ ≠ 0` (`h4`). The hypothesis-free form is `classification`. -/
theorem classification_of_row4 (hM : Miller.Statement.{0, 0, u, u} Language.addGroup)
    (hA : TheoremA.{u}) (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
      [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 → reducedLength p G = ω * γ + n →
      divisibleRank p G ≠ 0 → ∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i →
      ℵ₀ ≤ windowSeq p G γ n j → Language.addGroup.IsScottComplexity G (pi (2 * γ + 3))) :
    Classification.{u} :=
  classification_of_succ_rows hM hA hZA
    (fun _ _ _ _ _ _ γ n _ hl hd k _ hk hi hj => classification_case3 hZA γ n hl hd k hk hi hj)
    h4

end AbelianPGroups
