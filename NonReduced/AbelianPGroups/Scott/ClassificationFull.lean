/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Classification
import AbelianPGroups.Scott.LowerBound.GammaZeroChain
import AbelianPGroups.Scott.LowerBound.WindowComparison

/-!
# The classification: the `γ = 0` slice in full, and the reduction for `γ ≥ 1`

[Sc, Theorem 1.2] (`Classification`). What is proved here, and from what:

* `classification_zero`: **all four rows of `Classification` at `γ = 0`** ([Div, Theorem 4.1]),
  from Miller's theorem only (used in row 4 to exclude `Σ₃`).
  Rows 1–3 need no hypothesis.
* `classification_case1_of_theoremA`, `classification_case2_of_theoremA`: rows 1 and 2 for every
  `γ`, from Miller's theorem and `TheoremA` (Ulm's theorem is discharged, `Classical.ulm`).
* `classification_of_succ_rows`: `Classification` from Miller, `TheoremA`, `ZippinA`, and two
  further pieces stated as explicit hypotheses: row 3 for `γ ≠ 0` with the infinite entry not last
  (`h3`; `d` finite, [Sc, Prop. 4.1] case 2(c)) and row 4 for `γ ≠ 0` (`h4`; [Sc, Prop. 4.1] case
  2(d) and [Sc, Cor. 6.8(3)]). Row 3 with the infinite entry last is `classification_case3_last`
  (from `ZippinA`).

Every hypothesis named here is proved: Miller (`Miller.statement`), `ZippinA`
(`Classical.zippinA`), `TheoremA` (`theoremA`), row 3 (`classification_case3`) and row 4
(`classification_case4_succ`); the closed theorem is `classification`
(`Scott/ClassificationFinal.lean`).
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

section

variable (hM : Miller.Statement.{0, 0, u, u} Language.addGroup)
include hM

/-- **The classification at `γ = 0`** (all four rows of `Classification` with `γ = 0`;
[Div, Theorem 4.1]). Hypothesis: Miller's theorem (row 4 only). -/
theorem classification_zero (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
    [IsPPrimary p G] (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) :
    ((∀ i, windowSeq p G 0 n i < ℵ₀) →
        Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u}))) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G 0 n k → (∀ i, i ≠ k → windowSeq p G 0 n i < ℵ₀) →
        (∀ j < k, windowSeq p G 0 n j = 0) →
        Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u}))) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G 0 n k → (∀ i, i ≠ k → windowSeq p G 0 n i < ℵ₀) →
        (∃ j < k, windowSeq p G 0 n j ≠ 0) →
        Language.addGroup.IsScottComplexity G (dSigma (2 * 0 + 2 : Ordinal.{u}))) ∧
      (∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G 0 n i → ℵ₀ ≤ windowSeq p G 0 n j →
        Language.addGroup.IsScottComplexity G (pi (2 * 0 + 3 : Ordinal.{u}))) :=
  ⟨classification_case1_zero' n hl hd, classification_case2_zero' n hl hd,
    classification_case3_zero n hl hd, classification_case4_zero hM n hl hd⟩

variable (hA : TheoremA.{u})
include hA

/-- **Row 1 of `Classification`, every `γ`**, from Miller and `TheoremA` (Ulm discharged). -/
theorem classification_case1_of_theoremA {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    [Countable G] [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (h1 : ∀ i, windowSeq p G γ n i < ℵ₀) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) :=
  classification_case1 ulm_all hM hA γ n hl hd h1

/-- **Row 2 of `Classification`, every `γ`**, from Miller and `TheoremA` (Ulm discharged). -/
theorem classification_case2_of_theoremA {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    [Countable G] [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1))
    (hk : ℵ₀ ≤ windowSeq p G γ n k) (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀)
    (hz : ∀ j < k, windowSeq p G γ n j = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) :=
  classification_case2 ulm_all hM hA γ n hl hd k hk hi hz

/-- **`Classification` from rows 3 and 4 at `γ ≠ 0`.** With Miller's theorem,
`TheoremA` and `ZippinA`, row 3 for `γ ≠ 0` with the infinite entry not last (`h3`) and row 4
for `γ ≠ 0` (`h4`) give the whole classification: rows 1 and 2 are
`classification_case{1,2}_of_theoremA`, row 3 with the infinite entry last is
`classification_case3_last`, and `γ = 0` is `classification_zero`. The hypothesis-free form is
`classification` (`Scott/ClassificationFinal.lean`). -/
theorem classification_of_succ_rows (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p)
    (h3 : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
      [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 → reducedLength p G = ω * γ + n →
      divisibleRank p G ≠ 0 → ∀ k, k ≠ Fin.last n → ℵ₀ ≤ windowSeq p G γ n k →
      (∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) → (∃ j < k, windowSeq p G γ n j ≠ 0) →
      Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2)))
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
      [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 → reducedLength p G = ω * γ + n →
      divisibleRank p G ≠ 0 → ∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i →
      ℵ₀ ≤ windowSeq p G γ n j → Language.addGroup.IsScottComplexity G (pi (2 * γ + 3))) :
    Classification.{u} := by
  intro p _ G _ _ _ γ n hl hd
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact classification_zero hM p G n hl hd
  · refine ⟨classification_case1_of_theoremA hM hA γ n hl hd,
      classification_case2_of_theoremA hM hA γ n hl hd, fun k hk hi hj => ?_,
      h4 p G γ n hγ hl hd⟩
    by_cases hkl : k = Fin.last n
    · subst hkl
      exact classification_case3_last (hZA p) γ n hl hd hk hi hj
    · exact h3 p G γ n hγ hl hd k hkl hk hi hj

end

end AbelianPGroups
