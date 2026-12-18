/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.NoSigmaTwo
import AbelianPGroups.Scott.UpperBound
import AbelianPGroups.Scott.Bridge
import AbelianPGroups.LemmaM.Main

/-!
# The classification at `γ = 0`

[Sc, Section 7] (proof of Theorem 1.2, case `γ = 0`, which is [Div, Theorem 4.1]).
At `γ = 0` the reduced part is bounded (length `n`), and `d ≥ 1` makes the group infinite, so
`NoSigmaTwoTorsion` excludes every class `≤ Σ₂`.

## Main results
* `infinite_of_divisibleRank_ne_zero` (a `p`-group with `d ≥ 1` is infinite) is in
  `Invariants/Socle.lean`.
* `isScottComplexity_pi_two_of_torsion`: an infinite countable torsion group with a `Π₂` Scott
  sentence has Scott complexity `Π₂`.
* `classification_case1_zero`, `classification_case2_zero`: **rows 1 and 2 of `Classification` at
  `γ = 0`** (`Π₂`), from Ulm's theorem (for the upper bound).
* `bfRel_two_divisiblePart`: if `d = ℵ₀`, then `(G, ∅) ≤₂ (D, ∅)` (Lemma M, (M2) at `γ = 0`).
* `classification_case3_zero_last`: **row 3 at `γ = 0` when the infinite entry is the last one,
  `k = n`** (so `d = ℵ₀`): d-`Σ₂`, from Ulm's theorem. The lower bound "no `Π₂`" is
  `G ≤₂ D` with `D ≇ G`, the "same proof" of [Sc, Corollary 6.8(2)] at `γ = 0`, with `D` in place of
  `D ⊕ R⁻` (which needs no existence theorem).
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

/-! ### Exactness at level 2 for infinite torsion groups -/

section Exact

variable {G : Type u} [AddCommGroup G] [Countable G] [Infinite G]

/-- An infinite countable torsion group with a `Π₂` Scott sentence has Scott complexity `Π₂`:
everything below `Π₂` lies in `Σ₂` (`NoSigmaTwoTorsion`). No Miller needed. -/
theorem isScottComplexity_pi_two_of_torsion (hT : IsAddTorsion G)
    (h : Language.addGroup.HasScottSentenceIn (pi (2 : Ordinal.{u})) G) :
    Language.addGroup.IsScottComplexity G (pi (2 : Ordinal.{u})) := by
  have e : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
  rw [e] at h ⊢
  refine (isScottComplexity_pi_succ_iff 1).2 ⟨h, fun hd => ?_, fun hs => ?_⟩
  · exact not_hasScottSentenceIn_of_le_sigma_two hT
      (by simpa [one_add_one_eq_two] using dSigma_le_sigma_succ (1 : Ordinal.{u})) hd
  · exact noSigmaTwoTorsion G hT (by rw [e]; exact hs)

/-- An infinite countable torsion group with a d-`Σ₂` Scott sentence and no `Π₂` one has Scott
complexity d-`Σ₂`. -/
theorem isScottComplexity_dSigma_two_of_torsion (hT : IsAddTorsion G)
    (h : Language.addGroup.HasScottSentenceIn (dSigma (2 : Ordinal.{u})) G)
    (hpi : ¬Language.addGroup.HasScottSentenceIn (pi (2 : Ordinal.{u})) G) :
    Language.addGroup.IsScottComplexity G (dSigma (2 : Ordinal.{u})) :=
  (isScottComplexity_dSigma_iff two_ne_zero).2 ⟨h, hpi, noSigmaTwoTorsion G hT⟩

end Exact

/-! ### Rows 1 and 2 at `γ = 0` -/

section Rows

variable (hU : ∀ (p : ℕ) [Fact p.Prime], Targets.Ulm.{u} p)
  {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

include hU

/-- **Row 1 of the classification at `γ = 0`** (no window entry infinite): Scott complexity `Π₂`.
Hypothesis: Ulm's theorem (for the upper bound, `upperBound`). -/
theorem classification_case1_zero (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) (h1 : ∀ i, windowSeq p G 0 n i < ℵ₀) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u})) := by
  have hI := infinite_of_divisibleRank_ne_zero hd
  have hub := (upperBound hU p G 0 n hl hd).1 h1
  simp only [mul_zero, zero_add] at hub ⊢
  exact isScottComplexity_pi_two_of_torsion (isAddTorsion_of_isPPrimary (p := p)) hub

/-- **Row 2 of the classification at `γ = 0`** (exactly one infinite entry `a_k`, zeros below):
Scott complexity `Π₂`. Hypothesis: Ulm's theorem (for the upper bound). -/
theorem classification_case2_zero (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1)) (hk : ℵ₀ ≤ windowSeq p G 0 n k)
    (hi : ∀ i, i ≠ k → windowSeq p G 0 n i < ℵ₀) (hz : ∀ j < k, windowSeq p G 0 n j = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u})) := by
  have hI := infinite_of_divisibleRank_ne_zero hd
  have hub := (upperBound hU p G 0 n hl hd).2.1 k hk hi hz
  simp only [mul_zero, zero_add] at hub ⊢
  exact isScottComplexity_pi_two_of_torsion (isAddTorsion_of_isPPrimary (p := p)) hub

end Rows

/-! ### Row 3 at `γ = 0` with the infinite entry last (`d = ℵ₀`) -/

section Row3

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- **`G ≤₂ D` when `d = ℵ₀`** (Lemma M, (M2) at `γ = 0`, empty tuples): the Ulm invariants of
`D` are `0`, both groups have infinite socles at every level, and the empty map preserves
heights. -/
theorem bfRel_two_divisiblePart [Countable G] [IsPPrimary p G] (hd : ℵ₀ ≤ divisibleRank p G) :
    BFRel (2 : Ordinal.{u}) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → divisiblePart p G) := by
  have h := LemmaM.m2 (p := p) (A := G) (B := divisiblePart p G) 0
    (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)
    Fin.elim0 Fin.elim0 (qfEquiv_elim0 _ _) (fun β hβ => by simp at hβ)
    (fun β _ _ => by rw [ulmDim_divisiblePart]; exact zero_le)
    (room_of_divisibleRank hd _)
    (fun β _ => by
      rw [socleDim_divisiblePart]
      exact le_antisymm (fpDim_le_aleph0 _ _) hd)
    (fun c => by simp [tupleComb_elim0, ulmHeight_zero])
  simpa using h

/-- **Row 3 of the classification at `γ = 0`, last entry infinite** (`k = n`, so `d = ℵ₀`, and
some `a_j ≠ 0` with `j < n`): Scott complexity d-`Σ₂`. Hypothesis: Ulm's theorem (for the upper
bound). Lower bounds: no `Σ₂` (`NoSigmaTwoTorsion`) and no `Π₂` (`G ≤₂ D`, `D ≇ G`). -/
theorem classification_case3_zero_last (hU : ∀ (p : ℕ) [Fact p.Prime], Targets.Ulm.{u} p)
    [Countable G] [IsPPrimary p G] (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) (hk : ℵ₀ ≤ windowSeq p G 0 n (Fin.last n))
    (hi : ∀ i, i ≠ Fin.last n → windowSeq p G 0 n i < ℵ₀)
    (hj : ∃ j < Fin.last n, windowSeq p G 0 n j ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * 0 + 2 : Ordinal.{u})) := by
  have hI := infinite_of_divisibleRank_ne_zero hd
  have hub := (upperBound hU p G 0 n hl hd).2.2.1 (Fin.last n) hk hi hj
  simp only [mul_zero, zero_add] at hub ⊢
  rw [windowSeq_last] at hk
  refine isScottComplexity_dSigma_two_of_torsion (isAddTorsion_of_isPPrimary (p := p)) hub ?_
  -- no `Π₂`: `G ≤₂ D` and `D ≇ G`
  have hbf : Language.addGroup.BF (2 : Ordinal.{u}) (Fin.elim0 : Fin 0 → G)
      (Fin.elim0 : Fin 0 → divisiblePart p G) :=
    (bf_iff_bfRel _ _ _).2 (bfRel_two_divisiblePart hk)
  refine no_pi_scottSentence_of_bf' hbf ⟨fun e => ?_⟩
  -- `n ≥ 1`, so `G` is not divisible
  obtain ⟨j, hjn, -⟩ := hj
  have htop : divisiblePart p G = ⊤ := by
    have := divisiblePart_map_equiv (p := p) e.toAddEquiv.symm
    rw [divisiblePart_divisiblePart, AddSubgroup.map_top_of_surjective _
      e.toAddEquiv.symm.surjective] at this
    exact this.symm
  rw [← reducedLength_eq_zero_iff, hl] at htop
  obtain rfl : n = 0 := by simpa only [mul_zero, zero_add, Nat.cast_eq_zero] using htop
  exact absurd hjn (by simp)

end Row3

end AbelianPGroups
