/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.ClassificationFinal
import AbelianPGroups.Examples.Prufer
import AbelianPGroups.Examples.Example22

/-!
# Two Scott complexities, read off the classification

Two Scott complexities are instances of `AbelianPGroups.classification`
([Sc, Theorem 1.2]):

* `Z(p^∞)` (reduced length `0 = ω·0 + 0`, `d = 1`, window `(1)`, row 1 at `γ = 0`) has Scott
  complexity `Π₂`;
* the group `A = Z(p^∞) ⊕ H_{ω+1} ⊕ S` of [BF, Example 2.2] (reduced length `ω + 1 = ω·1 + 1`,
  `d = 1`, window `(u(ω), d) = (1, 1)`, row 1 at `γ = 1`) has Scott complexity `Π₄`.

## Main results
* `scottComplexity_prufer` : `IsScottComplexity (Prufer p) (pi (2 : Ordinal.{0}))`.
* `ulmDim_ex22A_omega0` : `u_A(ω) = 1`.
* `scottComplexity_ex22A` : `IsScottComplexity (Ex22A p) (pi (4 : Ordinal.{0}))`.
-/

open Ordinal Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups.Applications.T10

open AbelianPGroups.Targets

variable (p : ℕ) [Fact p.Prime]

/-- **`Z(p^∞)` has Scott complexity `Π₂`**: it has a `Π₂` Scott sentence among countable
structures, and no Scott sentence of any class strictly below `Π₂` (in particular none of
class d-`Σ₁`). Row 1 of the classification with `γ = 0`, `n = 0`: the window is `(d) = (1)`. -/
theorem scottComplexity_prufer :
    Language.addGroup.IsScottComplexity (Prufer p) (pi (2 : Ordinal.{0})) := by
  have hl : reducedLength p (Prufer p) = ω * (0 : Ordinal.{0}) + ((0 : ℕ) : Ordinal.{0}) := by
    simp [reducedLength_prufer]
  have hd : divisibleRank p (Prufer p) ≠ 0 := by simp [divisibleRank_prufer]
  have h := (classification.{0} p (Prufer p) 0 0 hl hd).1 (fun i => by
    rw [Fin.fin_one_eq_zero i, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, windowSeq_last,
      divisibleRank_prufer]
    exact one_lt_aleph0)
  simpa using h

/-- **`u_A(ω) = 1`** for Example 2.2's `A = Z(p^∞) ⊕ H_{ω+1} ⊕ S`: from
`dim P_ω = u(ω) + dim P_{ω+1}`, with `dim P_ω = 2` and `dim P_{ω+1} = 1` (finite cancellation). -/
theorem ulmDim_ex22A_omega0 : ulmDim p (Ex22A p) ω = 1 := by
  have h := socleDim_eq_ulmDim_add_socleDim_add_one (p := p) (G := Ex22A p) ω
  rw [socleDim_ex22A_omega0, ← one_add_one_eq_two, (by
    simpa using socleDim_ex22A_omega0_add p 1 le_rfl : socleDim p (Ex22A p) (ω + 1) = 1)] at h
  exact (Cardinal.add_one_inj.1 h).symm

/-- **Example 2.2's `A = Z(p^∞) ⊕ H_{ω+1} ⊕ S` has Scott complexity `Π₄`**: a `Π₄` Scott sentence
among countable structures and none of any class strictly below `Π₄` (in particular none of class
d-`Σ₃`). Row 1 of the classification with `γ = 1`, `n = 1`: the reduced length is `ω + 1`, and
the window `(u(ω), d) = (1, 1)` is finite. -/
theorem scottComplexity_ex22A :
    Language.addGroup.IsScottComplexity (Ex22A p) (pi (4 : Ordinal.{0})) := by
  have hl : reducedLength p (Ex22A p) = ω * (1 : Ordinal.{0}) + ((1 : ℕ) : Ordinal.{0}) := by
    simp [reducedLength_ex22A]
  have hd : divisibleRank p (Ex22A p) ≠ 0 := by simp [divisibleRank_ex22A]
  have h := (classification.{0} p (Ex22A p) 1 1 hl hd).1 (fun i => by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h0 | h1
    · rw [h0, windowSeq_of_lt p (Ex22A p) 1 0 (by simp)]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, mul_one]
      rw [ulmDim_ex22A_omega0]; exact one_lt_aleph0
    · rw [h1, show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, windowSeq_last, divisibleRank_ex22A]
      exact one_lt_aleph0)
  rwa [show (2 : Ordinal.{0}) * 1 + 2 = 4 by norm_num] at h

end AbelianPGroups.Applications.T10
