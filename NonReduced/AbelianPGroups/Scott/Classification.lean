/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.GammaZero

/-!
# Assembly of the Scott complexity classification

[Sc], Section 7 (proof of Theorem 1.2) and Corollary 1.3. What is proved here,
and from what:

* `classification_case1`, `classification_case2`: **rows 1 and 2 of `Classification` for every
  `γ`** (`Π_{2γ+2}`), from Ulm's theorem (upper bound), Miller's theorem (`Σ_{2γ+2}` is excluded by
  (B4)) and `TheoremA` (no d-`Σ_{2γ+1}` for `γ ≥ 1`). At `γ = 0` they use neither Miller nor
  `TheoremA`: `NoSigmaTwoTorsion` (proved) gives the lower bound
  (`classification_case1_zero`, `classification_case2_zero` in `LowerBound/GammaZero.lean`).
  They take `TheoremA` as a hypothesis; it is proved from `ZippinA` (`theoremA`), which is proved
  (`Classical.zippinA`), so the closed forms are in `ClassificationFinal.lean`.
* `exists_isScottComplexity_succ`: from `Classification` and `ReducedClassification`, every
  countable abelian `p`-group has a Scott complexity `Π_{β+1}` or d-`Σ_{β+1}`. The cases of both
  theorems are exhaustive (`window_cases`; the reduced case split is done inline).
* (`FirstOrder.Language.eq_of_isScottComplexity`, the uniqueness of the Scott complexity when
  it is `Π_η` or d-`Σ_η`, `η ≠ 0`, used below, is in `InfinitaryLogic/Scott.lean`.)
* `noSigma_of_classification : Classification → ReducedClassification → NoSigma` and
  `successorClasses_of_classification`: Corollary 1.3, first two parts, as reductions to the two
  classification targets. Both targets are proved (`classification`,
  `Scott/ClassificationFinal.lean`; `reducedClassification`, `Scott/Remaining/ReducedFinal.lean`),
  and the closed forms are `noSigma` and `successorClasses` (`Scott/Remaining/ReducedFinal.lean`).
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

/-! ### Rows 1 and 2 for every `γ` -/

section Rows

variable (hU : ∀ (p : ℕ) [Fact p.Prime], Targets.Ulm.{u} p)
  (hM : Miller.Statement.{0, 0, u, u} Language.addGroup) (hA : TheoremA.{u})
  {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

include hM hA in
/-- Exactness at `Π_{2γ+2}` from the upper bound, for `γ ≠ 0`: `TheoremA` excludes d-`Σ_{2γ+1}`
and Miller excludes `Σ_{2γ+2}`. -/
theorem isScottComplexity_pi_of_theoremA {γ : Ordinal.{u}} (hγ : γ ≠ 0) {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (hub : Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) := by
  rw [two_mul_add_two_eq] at hub ⊢
  refine isScottComplexity_pi_succ_of_miller hM inferInstance hub ?_
  exact hA p G γ hγ hd (hl ▸ le_self_add)

include hU hM hA in
/-- **Row 1 of `Classification`, every `γ`** (no window entry infinite): `Π_{2γ+2}`. From Ulm's
theorem, Miller's theorem and `TheoremA` (the last two only for `γ ≠ 0`). -/
theorem classification_case1 (γ : Ordinal.{u}) (n : ℕ) (hl : reducedLength p G = ω * γ + n)
    (hd : divisibleRank p G ≠ 0) (h1 : ∀ i, windowSeq p G γ n i < ℵ₀) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact classification_case1_zero hU n hl hd h1
  · exact isScottComplexity_pi_of_theoremA hM hA hγ hl hd
      ((upperBound hU p G γ n hl hd).1 h1)

include hU hM hA in
/-- **Row 2 of `Classification`, every `γ`** (exactly one infinite entry, zeros below):
`Π_{2γ+2}`. From Ulm's theorem, Miller's theorem and `TheoremA` (the last two only for `γ ≠ 0`). -/
theorem classification_case2 (γ : Ordinal.{u}) (n : ℕ) (hl : reducedLength p G = ω * γ + n)
    (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1)) (hk : ℵ₀ ≤ windowSeq p G γ n k)
    (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) (hz : ∀ j < k, windowSeq p G γ n j = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact classification_case2_zero hU n hl hd k hk hi hz
  · exact isScottComplexity_pi_of_theoremA hM hA hγ hl hd
      ((upperBound hU p G γ n hl hd).2.1 k hk hi hz)

end Rows

/-! ### The cases are exhaustive -/

section Cases

/-- The four cases of `Classification` cover every window sequence. -/
theorem window_cases {n : ℕ} (a : Fin (n + 1) → Cardinal.{u}) :
    (∀ i, a i < ℵ₀) ∨
      (∃ k, ℵ₀ ≤ a k ∧ (∀ i, i ≠ k → a i < ℵ₀) ∧ ∀ j < k, a j = 0) ∨
      (∃ k, ℵ₀ ≤ a k ∧ (∀ i, i ≠ k → a i < ℵ₀) ∧ ∃ j < k, a j ≠ 0) ∨
      (∃ i j, i ≠ j ∧ ℵ₀ ≤ a i ∧ ℵ₀ ≤ a j) := by
  by_cases h1 : ∀ i, a i < ℵ₀
  · exact Or.inl h1
  push Not at h1
  obtain ⟨k, hk⟩ := h1
  by_cases h4 : ∃ i, i ≠ k ∧ ℵ₀ ≤ a i
  · obtain ⟨i, hik, hi⟩ := h4
    exact Or.inr (Or.inr (Or.inr ⟨i, k, hik, hi, hk⟩))
  push Not at h4
  by_cases h3 : ∃ j < k, a j ≠ 0
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, h4, h3⟩))
  push Not at h3
  exact Or.inr (Or.inl ⟨k, hk, h4, h3⟩)

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- In a group with `d = 0` and `λ_G = ω·γ + n`, if `dim P_{ω·γ}` is infinite then some window
Ulm invariant `u(ω·γ + k)`, `k < n`, is infinite: `dim P_{ω·γ} = ∑_{k<n} u(ω·γ+k) + dim P_λ`
and `P_λ = D[p] = 0`. -/
theorem exists_aleph0_le_ulmDim_of_socleDim {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G = 0)
    (hs : ¬socleDim p G (ω * γ) < ℵ₀) : ∃ k < n, ℵ₀ ≤ ulmDim p G (ω * γ + k) := by
  by_contra hne
  push Not at hne
  apply hs
  rw [socleDim_eq_sum_add (ω * γ) n, ← hl]
  have hlam : socleDim p G (reducedLength p G) = 0 := by
    rw [socleDim, socle, ulmSubgroup_reducedLength, ← hd]; rfl
  rw [hlam, add_zero]
  refine Finset.sum_induction _ (· < ℵ₀) (fun a b ha hb => Cardinal.add_lt_aleph0 ha hb)
    Cardinal.aleph0_pos fun k hk => hne k (Finset.mem_range.1 hk)

end Cases

/-! ### Every group has a successor Scott complexity -/

section Exists

variable (hC : Classification.{u}) (hR : ReducedClassification.{u})

include hC hR in
/-- **From the two classifications, every countable abelian `p`-group has Scott complexity
`Π_{β+1}` or d-`Σ_{β+1}`** for some `β`. -/
theorem exists_isScottComplexity_succ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G]
    [Countable G] [IsPPrimary p G] :
    ∃ β : Ordinal.{u}, Language.addGroup.IsScottComplexity G (pi (β + 1)) ∨
      Language.addGroup.IsScottComplexity G (dSigma (β + 1)) := by
  -- `λ_G = ω·γ + n`
  obtain ⟨n, hl⟩ := Ordinal.exists_natCast_eq_omega0_mul_div_add (reducedLength p G)
  generalize reducedLength p G / ω = γ at hl
  have e2 : 2 * γ + 2 = 2 * γ + 1 + 1 := two_mul_add_two_eq γ
  have e3 : 2 * γ + 3 = 2 * γ + 2 + 1 := by rw [add_assoc]; norm_num
  rcases eq_or_ne (divisibleRank p G) 0 with hd | hd
  · -- reduced: `ReducedClassification`
    obtain ⟨r1, r2, r3, r4, r5⟩ := hR p G hd γ n hl
    rcases eq_or_ne n 0 with hn0 | hn0
    · exact ⟨2 * γ, Or.inl (r1 hn0)⟩
    by_cases hs : socleDim p G (ω * γ) < ℵ₀
    · exact ⟨2 * γ, Or.inr (r2 hn0 hs)⟩
    obtain ⟨k, hkn, hk⟩ := exists_aleph0_le_ulmDim_of_socleDim hl hd hs
    by_cases h5 : ∃ i < n, i ≠ k ∧ ℵ₀ ≤ ulmDim p G (ω * γ + i)
    · obtain ⟨i, hin, hik, hi⟩ := h5
      refine ⟨2 * γ + 2, Or.inl ?_⟩
      rw [← e3]
      rcases lt_or_gt_of_ne hik with h | h
      · exact r5 i k h hkn hi hk
      · exact r5 k i h hin hk hi
    push Not at h5
    by_cases h4 : ∃ j < k, ulmDim p G (ω * γ + j) ≠ 0
    · exact ⟨2 * γ + 1, Or.inr (e2 ▸ r4 k hkn hk h5 h4)⟩
    push Not at h4
    exact ⟨2 * γ + 1, Or.inl (e2 ▸ r3 k hkn hk h5 h4)⟩
  · -- not reduced: `Classification`
    obtain ⟨c1, c2, c3, c4⟩ := hC p G γ n hl hd
    rcases window_cases (windowSeq p G γ n) with h | ⟨k, hk, hi, hz⟩ | ⟨k, hk, hi, hj⟩ |
        ⟨i, j, hij, hi, hj⟩
    · exact ⟨2 * γ + 1, Or.inl (e2 ▸ c1 h)⟩
    · exact ⟨2 * γ + 1, Or.inl (e2 ▸ c2 k hk hi hz)⟩
    · exact ⟨2 * γ + 1, Or.inr (e2 ▸ c3 k hk hi hj)⟩
    · exact ⟨2 * γ + 2, Or.inl (e3 ▸ c4 i j hij hi hj)⟩

include hC hR in
/-- **Corollary 1.3, first part, from the two classifications**: no countable abelian `p`-group
has Scott complexity `Σ_η`. -/
theorem noSigma_of_classification : NoSigma.{u} := by
  intro p _ G _ _ _ η hs
  obtain ⟨β, h | h⟩ := exists_isScottComplexity_succ hC hR p G
  · cases eq_of_isScottComplexity h hs (by simp) (Or.inl rfl)
  · cases eq_of_isScottComplexity h hs (by simp) (Or.inr rfl)

include hC hR in
/-- **Corollary 1.3, second part, from the two classifications**: every Scott complexity of a
countable abelian `p`-group is `Π_{β+1}` or d-`Σ_{β+1}`. -/
theorem successorClasses_of_classification : SuccessorClasses.{u} := by
  intro p _ G _ _ _ c hc
  obtain ⟨β, h | h⟩ := exists_isScottComplexity_succ hC hR p G
  · exact ⟨β, Or.inl (eq_of_isScottComplexity h hc (by simp) (Or.inl rfl))⟩
  · exact ⟨β, Or.inr (eq_of_isScottComplexity h hc (by simp) (Or.inr rfl))⟩

end Exists

end AbelianPGroups
