/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.CyclicSummand
import AbelianPGroups.Classical.Ulm
import AbelianPGroups.Classical.PruferBounded

/-!
# Rows 3 and 4 of the classification at `γ = 0`

[Div, Theorem 4.1], case 4; [Sc, Section 7] (proof
of Theorem 1.2) at `γ = 0`. Case 5 (row 4) is `GammaZeroChain.lean`.

## Main results
* `windowSeq_le_socleDim`: every window entry is at most `dim P` at its level.
* `not_hasScottSentenceIn_pi_two_of_ulmDim` (**[Div, Thm 4.1], case 4, "no `Π₂`"**): if
  `0 < u_G(j) < ℵ₀` and `dim P_j = ℵ₀`, then `G` has no `Π₂` Scott sentence. Proof:
  split `G ≅ H ⊕ ⟨e⟩` with `e` of order `p^{j+1}` (`Classical.pruferBounded`), absorb `⟨e⟩` into `H`
  ([Div, Lemma 2.3], `G ≤₂ H`), and `H ≇ G` since `u_H(j) = u_G(j) - 1`.
* `classification_case3_zero`: **row 3 of `Classification` at `γ = 0`, for every position of the
  infinite entry** (d-`Σ₂`), no hypothesis (Prüfer and Ulm are proved).
* `classification_case1_zero'`, `classification_case2_zero'`: rows 1 and 2 of `GammaZero.lean`
  with Ulm's theorem discharged (`Classical.ulm`).
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

/-! ### Window entries and socles -/

/-- Every window entry is at most `dim P` at its level: `aᵢ ≤ dim P_{ω·γ+i}`. -/
theorem windowSeq_le_socleDim (γ : Ordinal.{u}) {n : ℕ} (k : Fin (n + 1)) :
    windowSeq p G γ n k ≤ socleDim p G (ω * γ + (k : ℕ)) := by
  by_cases hk : (k : ℕ) < n
  · rw [windowSeq_of_lt _ _ _ _ hk]
    exact ulmDim_le_socleDim _
  · rw [show k = Fin.last n from Fin.ext (by have := k.2; rw [Fin.val_last]; omega),
      windowSeq_last]
    exact divisibleRank_le_socleDim _

/-! ### "No `Π₂`" from a finite nonzero Ulm invariant below an infinite socle -/

section NoPiTwo

variable [Countable G] [IsPPrimary p G]

/-- **[Div, Theorem 4.1], case 4, the lower bound "no `Π₂`"**. If `0 < u_G(j) < ℵ₀` and
`dim P_j ≥ ℵ₀`, then `G` has no `Π₂` Scott sentence. Uses Prüfer's theorem for bounded groups
(`Classical.pruferBounded`, proved) to split off `⟨e⟩`. -/
theorem not_hasScottSentenceIn_pi_two_of_ulmDim {j : ℕ}
    (hu0 : ulmDim p G j ≠ 0) (hufin : ulmDim p G j < ℵ₀) (hinf : ℵ₀ ≤ socleDim p G j) :
    ¬Language.addGroup.HasScottSentenceIn (pi (2 : Ordinal.{u})) G := by
  obtain ⟨e, π, he, hπ⟩ := exists_hom_of_ulmDim_ne_zero (Classical.pruferBounded (p := p)) hu0
  let Φ := splitEquiv π e he hπ
  have hC : Finite (AddSubgroup.zmultiples e) := finite_zmultiples π e he hπ hp.out.ne_zero
  have hulm : ulmDim p G j = ulmDim p π.ker j + ulmDim p (AddSubgroup.zmultiples e) j := by
    rw [ulmDim_map_equiv Φ, ulmDim_prod_eq]
  have hHinf : ℵ₀ ≤ socleDim p π.ker j := not_lt.1 fun h => hinf.not_gt <| by
    rw [socleDim_map_equiv Φ, socleDim_prod_eq]
    exact Cardinal.add_lt_aleph0 h (fpDim_lt_aleph0_of_finite _ _)
  have hbf : BFRel (2 : Ordinal.{u}) (Fin.elim0 : Fin 0 → π.ker × AddSubgroup.zmultiples e)
      (Fin.elim0 : Fin 0 → π.ker) :=
    bfRel_two_prod_absorb (isAddTorsion_of_isPPrimary (p := p))
      (fun K₀ hK => exists_absorb_hom (infinite_socle_of_aleph0_le hHinf) _
        (injective_comp_subtype π e he hπ) K₀ hK)
  have hbfG : BFRel (2 : Ordinal.{u}) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → π.ker) :=
    (bfRel_of_addEquiv 2 Φ (fun i => i.elim0)).trans hbf
  refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbfG) ⟨fun g => ?_⟩
  have hGH : ulmDim p G j = ulmDim p π.ker j := ulmDim_map_equiv g.toAddEquiv j
  apply ulmDim_zmultiples_ne_zero π e he hπ
  exact add_left_cancel_of_lt_aleph0 (hGH ▸ hufin) (hulm.symm.trans (hGH.trans (add_zero _).symm))

end NoPiTwo

/-! ### The rows at `γ = 0` -/

section Rows

variable [Countable G] [IsPPrimary p G]

/-- Ulm's theorem at every prime, proved (`Classical.ulm`). -/
theorem ulm_all : ∀ (q : ℕ) [Fact q.Prime], Targets.Ulm.{u} q := fun q _ => Classical.ulm q

/-- **Row 1 at `γ = 0`, no hypothesis.** -/
theorem classification_case1_zero' (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) (h1 : ∀ i, windowSeq p G 0 n i < ℵ₀) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u})) :=
  classification_case1_zero ulm_all n hl hd h1

/-- **Row 2 at `γ = 0`, no hypothesis.** -/
theorem classification_case2_zero' (n : ℕ) (hl : reducedLength p G = ω * 0 + n)
    (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1)) (hk : ℵ₀ ≤ windowSeq p G 0 n k)
    (hi : ∀ i, i ≠ k → windowSeq p G 0 n i < ℵ₀) (hz : ∀ j < k, windowSeq p G 0 n j = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u})) :=
  classification_case2_zero ulm_all n hl hd k hk hi hz

/-- **Row 3 of `Classification` at `γ = 0`, every position `k` of the infinite entry**
([Div, Theorem 4.1], case 4): Scott complexity d-`Σ₂`. No hypothesis (Prüfer's theorem for
bounded groups and Ulm's theorem are proved). Upper bound: `upperBound` (Ulm, proved). Lower
bounds: no `Σ₂` (`NoSigmaTwoTorsion`) and no `Π₂` (`not_hasScottSentenceIn_pi_two_of_ulmDim` at
the `j < k` with `a_j ≠ 0`; `dim P_j ≥ a_k = ℵ₀`). The case `γ = 0` of `classification_case3`
(`Scott/LowerBound/RowThree.lean`, from `ZippinA`); this one needs no hypothesis. -/
theorem classification_case3_zero (n : ℕ)
    (hl : reducedLength p G = ω * 0 + n) (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1))
    (hk : ℵ₀ ≤ windowSeq p G 0 n k) (hi : ∀ i, i ≠ k → windowSeq p G 0 n i < ℵ₀)
    (hj : ∃ j < k, windowSeq p G 0 n j ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * 0 + 2 : Ordinal.{u})) := by
  have hI := infinite_of_divisibleRank_ne_zero hd
  have hub := (upperBound ulm_all p G 0 n hl hd).2.2.1 k hk hi hj
  simp only [mul_zero, zero_add] at hub ⊢
  refine isScottComplexity_dSigma_two_of_torsion (isAddTorsion_of_isPPrimary (p := p)) hub ?_
  obtain ⟨j, hjk, hj0⟩ := hj
  have hjn : (j : ℕ) < n := lt_of_lt_of_le hjk (Fin.le_last k)
  have hjfin : windowSeq p G 0 n j < ℵ₀ := hi j (ne_of_lt hjk)
  have hsk : ℵ₀ ≤ socleDim p G ((j : ℕ) : Ordinal.{u}) := by
    refine (hk.trans (windowSeq_le_socleDim 0 k)).trans ?_
    rw [mul_zero, zero_add]
    exact socleDim_antitone (Nat.cast_le.2 (le_of_lt hjk))
  rw [windowSeq_of_lt _ _ _ _ hjn, mul_zero, zero_add] at hj0 hjfin
  exact not_hasScottSentenceIn_pi_two_of_ulmDim hj0 hjfin hsk

end Rows

end AbelianPGroups
