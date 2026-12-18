/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.ClassificationRow3
import AbelianPGroups.Scott.TheoremA
import InfinitaryLogic.MontalbanProof

/-!
# The classification, assembled from what is proved

[Sc, Theorem 1.2] (`Classification`). Composition only. The inputs proved elsewhere: `theoremA`
(from `ZippinA`, `Scott/TheoremA.lean`) and Miller's theorem (`Miller.statement`,
`InfinitaryLogic/MontalbanProof.lean`, no hypothesis).

## Main results
* `classification_zero'`: the slice `γ = 0` (all four rows), **no hypothesis**.
* `classification_case1_of_zippinA`, `classification_case2_of_zippinA`: rows 1 and 2 at every `γ`,
  from `ZippinA` only.
* `classification_of_miller_zippinA_row4`: `Classification` from Miller, `ZippinA` and row 4 at
  `γ ≠ 0` (`TheoremA` discharged).
* `classification_of_zippinA_row4`: `Classification` from exactly two hypotheses, `ZippinA` at
  every prime and row 4 at `γ ≠ 0` (Miller discharged as well).

Both hypotheses are proved (`Classical.zippinA`; row 4: `classification_case4_succ`,
`Scott/RowFour/Main.lean`), and `classification` (`Scott/ClassificationFinal.lean`) is the closed
theorem.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

/-- Miller's theorem for the language of groups (an instance of `Miller.statement`). -/
theorem miller_addGroup : Miller.Statement.{0, 0, u, u} Language.addGroup :=
  Miller.statement

/-- **The classification at `γ = 0`**, all four rows, with no hypothesis (Miller discharged). -/
theorem classification_zero' (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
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
  classification_zero miller_addGroup p G n hl hd

section

variable (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p)
include hZA

/-- **Row 1 of `Classification`, every `γ`**, from `ZippinA` only. -/
theorem classification_case1_of_zippinA {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    [Countable G] [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (h1 : ∀ i, windowSeq p G γ n i < ℵ₀) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) :=
  classification_case1_of_theoremA miller_addGroup (theoremA hZA) γ n hl hd h1

/-- **Row 2 of `Classification`, every `γ`**, from `ZippinA` only. -/
theorem classification_case2_of_zippinA {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    [Countable G] [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1))
    (hk : ℵ₀ ≤ windowSeq p G γ n k) (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀)
    (hz : ∀ j < k, windowSeq p G γ n j = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) :=
  classification_case2_of_theoremA miller_addGroup (theoremA hZA) γ n hl hd k hk hi hz

end

/-- **`Classification` from Miller, `ZippinA` and row 4 at `γ ≠ 0`** (`TheoremA` discharged by
`theoremA`). The hypothesis-free form is `classification`. -/
theorem classification_of_miller_zippinA_row4
    (hM : Miller.Statement.{0, 0, u, u} Language.addGroup)
    (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
      [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 → reducedLength p G = ω * γ + n →
      divisibleRank p G ≠ 0 → ∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i →
      ℵ₀ ≤ windowSeq p G γ n j → Language.addGroup.IsScottComplexity G (pi (2 * γ + 3))) :
    Classification.{u} :=
  classification_of_row4 hM (theoremA hZA) hZA h4

/-- **`Classification` from exactly two hypotheses**: Zippin's existence theorem at every prime
(`hZA`) and row 4 of `Classification` at `γ ≠ 0` (`h4`). Miller's theorem and `TheoremA` are
discharged. The hypothesis-free form is `classification`. -/
theorem classification_of_zippinA_row4
    (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G]
      [IsPPrimary p G] (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 → reducedLength p G = ω * γ + n →
      divisibleRank p G ≠ 0 → ∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i →
      ℵ₀ ≤ windowSeq p G γ n j → Language.addGroup.IsScottComplexity G (pi (2 * γ + 3))) :
    Classification.{u} :=
  classification_of_miller_zippinA_row4 miller_addGroup hZA h4

end AbelianPGroups
