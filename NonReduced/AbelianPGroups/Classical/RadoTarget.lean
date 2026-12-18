/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.Rado
import AbelianPGroups.Targets.Classical

/-!
# `Targets.Rado` from Rado's theorem

`Classical/Rado.lean` proves Rado's theorem in any vector space with cardinal ranks
(`Rado.rado_iff`) and imports only Mathlib. This file instantiates it at `K = ZMod p` and proves the
target `Targets.Rado p` (Rado's theorem in [M] and the remark after it). It is separate so that
the linear algebra files (`Rado`, `HeightRado`, `FilteredBasis`) do not import the `Targets` layer.

## Main results
* `AbelianPGroups.Classical.rado` : `Targets.Rado p` for every prime `p`.
-/

universe u

namespace AbelianPGroups.Classical

/-- **`Targets.Rado` holds**: Rado's theorem for finitely many subsets of a `ZMod p`-space,
`p` prime, with cardinal dimensions ([M]). -/
theorem rado (p : ℕ) [Fact p.Prime] : Targets.Rado.{u} p := by
  intro Z _ _ n L
  exact Rado.rado_iff (K := ZMod p) L

end AbelianPGroups.Classical
