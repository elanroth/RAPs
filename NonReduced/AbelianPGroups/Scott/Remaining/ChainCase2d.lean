/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Main
import AbelianPGroups.Scott.Remaining.Reduced
import AbelianPGroups.Classical.ZippinAProof

/-!
# Case 2(d) of the reduced classification at `γ ≠ 0`

The reduced classification of [M], case 2(d): a countable reduced `p`-group of length
`ω·γ + n`, `γ ≠ 0`, with two infinite window invariants `u(ω·γ + k₁)`, `u(ω·γ + k₂)` (`k₁ < k₂ < n`) has no
d-`Σ_{2γ+2}` Scott sentence.

This is exactly the lower bound of row 4 of the non-reduced classification,
`RowFour.not_hasScottSentenceIn_dSigma`, which never uses `d ≠ 0`: its chain
`T_m = D × {x | x_o ∈ W_o for o > m}` works with `D = 0` (the divisible part of a reduced group).
Its hypothesis `ZippinA` is discharged by `Classical.zippinA`.

## Main results
* `redCase2d : RedCase2d` (no hypothesis).
-/

universe u

open Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups

/-- **Target hypothesis `RedCase2d`**, proved: case 2(d) of [M] Theorem 6.1 at `γ ≠ 0` has no
d-`Σ_{2γ+2}` Scott sentence (the row-4 chain with `D = 0`). -/
theorem redCase2d : RedCase2d.{u} := by
  intro p _ G _ _ _ _ γ n hγ hl k₁ k₂ h12 h2n h1 h2
  have h1n : k₁ < n := h12.trans h2n
  let i : Fin (n + 1) := ⟨k₁, by omega⟩
  let j : Fin (n + 1) := ⟨k₂, by omega⟩
  exact RowFour.not_hasScottSentenceIn_dSigma Classical.zippinA hγ hl i j h12
    (h1.trans (windowSeq_of_lt p G γ i h1n).ge) (h2.trans (windowSeq_of_lt p G γ j h2n).ge)

end AbelianPGroups
