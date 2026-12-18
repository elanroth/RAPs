/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Step
import InfinitaryLogic.MontalbanProof

/-!
# Row 4 of the classification at every `γ`

[Sc, Theorem 1.2], row 4 (two infinite window entries: Scott complexity
`Π_{2γ+3}`), at `γ ≥ 1`: Corollary 6.8(3) for `d = ℵ₀` and Proposition 4.1 for `d` finite, both
through the chain of [M] Theorem 6.1. At `γ = 0` it is
`classification_case4_zero` (`Scott/LowerBound/GammaZeroChain.lean`).

Proof at `γ ≥ 1`. Let `i < j` be the two infinite window entries and `k = i < n`, so
`u_G(σ + k) = ℵ₀`. Write `G ≅ D × R`, split `R ≅ ⨁ Y_o` (`RowFour.exists_split`), and run the
chain `T_m` of `Scott/RowFour/Chain.lean` in `M = D × ⨁ Y`: `dim P^M_{σ+k+1} ≥ a_j = ℵ₀` since
`σ + k + 1 ≤ σ + j`, which is all the room the elementarity proof needs
(`RowFour.not_hasScottSentenceIn_model`). This works for `d` finite and for `d = ℵ₀` alike. The
upper bound is `upperBound`, and Miller's theorem (proved, `Miller.statement`) turns "no
d-`Σ_{2γ+2}`" into the Scott complexity.

## Main results
* `RowFour.not_hasScottSentenceIn_dSigma` : no d-`Σ_{2γ+2}` Scott sentence (`γ ≠ 0`).
* `classification_case4_succ` : row 4 at `γ ≠ 0`, from `ZippinA`.
* `classification_case4` : row 4 at every `γ`, from `ZippinA`.

`ZippinA` is proved (`Classical.zippinA`); the closed classification is `classification`
(`Scott/ClassificationFinal.lean`).
-/

universe u

open Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups

namespace RowFour

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

/-- **No d-`Σ_{2γ+2}` Scott sentence** when `γ ≠ 0` and two window entries `a_i`, `a_j`
(`i < j`) are infinite. Hypothesis: Zippin's existence theorem at `p`. -/
theorem not_hasScottSentenceIn_dSigma (hZA : Targets.ZippinA.{u} p) {γ : Ordinal.{u}}
    (hγ : γ ≠ 0) {n : ℕ} (hl : reducedLength p G = ω * γ + n) (i j : Fin (n + 1)) (hij : i < j)
    (hi : ℵ₀ ≤ windowSeq p G γ n i) (hj : ℵ₀ ≤ windowSeq p G γ n j) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 2)) G := by
  classical
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  have hRlen : reducedLength p R = ω * γ + n := (reducedLength_eq_of_isCompl hR).trans hl
  set k : ℕ := (i : ℕ) with hkdef
  have hij' : k < (j : ℕ) := hij
  have hk : k < n := lt_of_lt_of_le hij' (Nat.lt_succ_iff.1 j.2)
  have hiG : windowSeq p G γ n i = ulmDim p G (ω * γ + k) := windowSeq_of_lt _ _ _ _ hk
  have huR : ulmDim p R (ω * γ + k) = ℵ₀ :=
    le_antisymm ((ulmDim_le_socleDim _).trans (socleDim_le_aleph0 _))
      ((hi.trans_eq hiG).trans (ulmDim_eq_of_isCompl hR _).le)
  obtain ⟨Y, instY, W, hpp, hc, hW, hWlt, hWk, hYk, htop, ⟨eR⟩⟩ :=
    exists_split hZA hRred hγ hRlen hk huR
  let D := divisiblePart p G
  let eM : (D × DirectSum (ULift.{u} ℕ) Y) ≃+ G :=
    (AddEquiv.prodCongr (AddEquiv.refl D) eR).trans (nonempty_prod_addEquiv_of_isCompl hR).some
  have hMk : ℵ₀ ≤ ulmDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k) := by
    rwa [ulmDim_map_equiv eM, ← hiG]
  have hMτ : ℵ₀ ≤ socleDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k + 1) := by
    rw [socleDim_map_equiv eM]
    have hle : ω * γ + (k : Ordinal.{u}) + 1 ≤ ω * γ + ((j : ℕ) : Ordinal.{u}) := by
      rw [add_assoc]
      gcongr
      exact_mod_cast hij'
    exact hj.trans ((windowSeq_le_socleDim γ j).trans (socleDim_antitone hle))
  have hD : ∀ β, ulmDim p D β = 0 := ulmDim_divisiblePart
  have hγ1 : γ < ω₁ :=
    lt_of_le_of_lt (Ordinal.le_mul_right γ omega0_pos)
      (lt_of_le_of_lt le_self_add (hl ▸ reducedLength_lt_omega_one))
  have hM := not_hasScottSentenceIn_model W (fun o => hW o) htop hMτ hD hWlt hWk hYk hMk hγ1
  rintro ⟨φ, hφc, hsc⟩
  refine hM ⟨φ, ?_, hsc.of_equiv eM.symm.toAddGroupLEquiv⟩
  rwa [add_assoc, one_add_one_eq_two]

end RowFour

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

/-- **Row 4 of `Classification` at `γ ≠ 0`**: two infinite window entries give Scott complexity
`Π_{2γ+3}`. Hypothesis: Zippin's existence theorem at `p`. -/
theorem classification_case4_succ (hZA : Targets.ZippinA.{u} p) {γ : Ordinal.{u}} (hγ : γ ≠ 0)
    (n : ℕ) (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hi : ℵ₀ ≤ windowSeq p G γ n i)
    (hj : ℵ₀ ≤ windowSeq p G γ n j) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 3)) := by
  have hub := (upperBound ulm_all p G γ n hl hd).2.2.2 i j hij hi hj
  have e3 : (2 * γ + 3 : Ordinal.{u}) = 2 * γ + 2 + 1 := by
    rw [add_assoc]; norm_num
  rw [e3] at hub ⊢
  refine isScottComplexity_pi_succ_of_miller Miller.statement inferInstance hub ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact RowFour.not_hasScottSentenceIn_dSigma hZA hγ hl i j h hi hj
  · exact RowFour.not_hasScottSentenceIn_dSigma hZA hγ hl j i h hj hi

/-- **Row 4 of `Classification` at every `γ`** (`γ = 0`: `classification_case4_zero`).
Hypothesis: Zippin's existence theorem at `p` (used only for `γ ≠ 0`). -/
theorem classification_case4 (hZA : Targets.ZippinA.{u} p) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hi : ℵ₀ ≤ windowSeq p G γ n i)
    (hj : ℵ₀ ≤ windowSeq p G γ n j) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 3)) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact classification_case4_zero Miller.statement n hl hd i j hij hi hj
  · exact classification_case4_succ hZA hγ n hl hd i j hij hi hj

end AbelianPGroups
