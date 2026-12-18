/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Main
import AbelianPGroups.Scott.Remaining.Reduced
import AbelianPGroups.Classical.ZippinAProof
import AbelianPGroups.Necessity.Limit

/-!
# Case 2(b) with `k = 0` of the reduced classification at `γ ≠ 0`

The reduced classification of [M], case 2(b) with `k = 0`: a countable reduced `p`-group of length
`ω·γ + n`, `γ ≠ 0`, `n ≥ 1`, with `u(ω·γ) = ℵ₀`, has no d-`Σ_{2γ+1}` Scott sentence.

The proof is the chain of [M] Theorem 6.1 one level lower than in row 4. We reuse the chain of
`Scott/RowFour/` with `k = 0`: split `R ≅ ⨁_o Y_o` (`RowFour.exists_split`, from
Zippin's existence theorem, Ulm and Fuchs), so that every `Y_o` has `u(σ) = 1` (`σ = ω·γ`) and
contains an isotype subgroup `W_o` with the invariants of `Y_o` below `σ` and `u_{W_o}(σ) = 0`;
then `T_m = D × {x | x_o ∈ W_o for o > m}` is increasing with union `M ≅ G`, has the Ulm
invariants of `M` below `σ`, and `u_{T_m}(σ) = m + 1`.

**Elementarity `T_m ⪯_{Σ_{2γ}} T_{m+1}`** (`bfRel_T_two_mul`), by Theorem W with the inclusion
(letters of [M] Theorem 5.2 plus (b*)):
* `γ = γ' + 1`: part 2 (`TheoremW.evenSufficiency`) at `γ'`, level `2γ' + 2 = 2γ`. Its window
  `[ω·γ', ω·γ' + ω) = [ω·γ', σ)` lies below `σ`, where `T_m` and `T_{m+1}` have the same Ulm
  invariants and infinite socles. So (d) Hill follows from the Hill transfer
  (`hillDim_le_of_ulmDim_eq`), (d) room from equal socles (`roomDim_eq_of_socleDim_eq`), (e) and
  the rest from heights being the heights in `M`.
* `γ` a limit: `2γ = γ` and part 3 (`TheoremW.limitSufficiency`) at `γ`, with `θ = σ`.

The socles of `T_m` below `σ` are infinite by [M] Prop. 3.4 (`socleDim_eq_aleph0_of_add_omega0_le`,
from Zippin (b)), since `u_{T_m}(σ) ≠ 0` gives `λ_{T_m} > σ`. Alvir's chain theorem at `η = 2γ`
(`AlvirChain.statement`) then gives no d-`Σ_{2γ+1}` Scott sentence, as `M ≇ T_m`
(`u_M(σ) = ℵ₀`, `u_{T_m}(σ)` finite).

## Main results
* `ReducedChain.bfRel_T_two_mul` : `(T_m, ā) ≤_{2γ} (T_{m+1}, ā)`.
* `ReducedChain.not_hasScottSentenceIn_dSigma_odd` : no d-`Σ_{2γ+1}` Scott sentence when
  `u(ω·γ) = ℵ₀`, `γ ≠ 0`, `λ = ω·γ + n` with `n ≥ 1`.
* `redCase2bZero : RedCase2bZero` (no hypothesis).
-/

universe u

open Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups.ReducedChain

open RowFour

variable {p : ℕ} [hp : Fact p.Prime]

variable {D : Type u} [AddCommGroup D] [IsPPrimary p D] [Countable D]
  {Y : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (Y o)] [∀ o, IsPPrimary p (Y o)]
  [∀ o, Countable (Y o)] [Countable (DirectSum (ULift.{u} ℕ) Y)]
  (W : ∀ o, AddSubgroup (Y o)) {γ : Ordinal.{u}} {k : ℕ}

omit [IsPPrimary p D] [Countable D] [∀ o, IsPPrimary p (Y o)] [∀ o, Countable (Y o)]
  [Countable (DirectSum (ULift.{u} ℕ) Y)] in
/-- `u_{T_m}(σ + k) ≠ 0` (the coordinate `o = 0` contributes `1`). -/
theorem ulmDim_T_ne_zero (hD : ∀ β, ulmDim p D β = 0)
    (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0) (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1)
    (m : ℕ) : ulmDim p (T (D := D) W m) (ω * γ + k) ≠ 0 := by
  simp_rw [ulmDim_T W hD, ulmDim_W'_k W hWk hYk m]
  intro h0
  have h1 := Cardinal.le_sum (fun o : ULift.{u} ℕ => if o.down ≤ m then (1 : Cardinal.{u}) else 0)
    ⟨0⟩
  rw [h0] at h1
  simp at h1

omit [∀ o, Countable (Y o)] in
/-- Below `σ` the socles of every `T_m` are infinite ([M] Prop. 3.4, as `λ_{T_m} > σ`). -/
theorem socleDim_T_of_lt_sigma (hD : ∀ β, ulmDim p D β = 0)
    (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0) (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1)
    (m : ℕ) {β : Ordinal.{u}} (hβ : β < ω * γ) :
    socleDim p (T (D := D) W m) β = ℵ₀ := by
  refine socleDim_eq_aleph0_of_add_omega0_le Classical.zippinB
    ((Ordinal.add_omega0_le_omega0_mul hβ).trans ?_)
  by_contra! h
  exact ulmDim_T_ne_zero W hD hWk hYk m
    (ulmDim_of_reducedLength_le (h.le.trans le_self_add))

omit [∀ o, Countable (Y o)] in
/-- **`T_m ⪯_{Σ_{2γ}} T_{m+1}`**, by Theorem W part 2 (`γ` successor) or part 3 (`γ` limit)
with the inclusion. -/
theorem bfRel_T_two_mul (hW : ∀ o, IsIsotype p (W o)) (hD : ∀ β, ulmDim p D β = 0)
    (hWlt : ∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β)
    (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0) (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1)
    (hγ : γ ≠ 0) (hγ1 : γ < ω₁) (m : ℕ) {n : ℕ} (a : Fin n → T (D := D) W m) :
    BFRel (2 * γ) a (fun i => AddSubgroup.inclusion (T_mono W (Nat.le_succ m)) (a i)) := by
  set ι := AddSubgroup.inclusion (T_mono (D := D) W (Nat.le_succ m))
  set b : Fin n → T (D := D) W (m + 1) := fun i => ι (a i)
  have hqf : QFEquiv a b := qfEquiv_map_of_injective a ι (AddSubgroup.inclusion_injective _)
  have hcomb : ∀ c, tupleComb b c = ι (tupleComb a c) := fun c => tupleComb_map ι a c
  have hmem : ∀ β c, tupleComb b c ∈ ulmSubgroup p (T (D := D) W (m + 1)) β ↔
      tupleComb a c ∈ ulmSubgroup p (T (D := D) W m) β := fun β c => by
    rw [hcomb, (isIsotype_T W hW (m + 1)).mem_iff, (isIsotype_T W hW m).mem_iff]
    rfl
  have hht : ∀ c, ulmHeight p (T (D := D) W (m + 1)) (tupleComb b c) =
      ulmHeight p (T (D := D) W m) (tupleComb a c) := fun c => by
    rw [hcomb, isIsotype_T W hW (m + 1), isIsotype_T W hW m]
    rfl
  have hu : ∀ β < ω * γ, ulmDim p (T (D := D) W (m + 1)) β = ulmDim p (T (D := D) W m) β :=
    fun β hβ => by simp only [ulmDim_T W hD, ulmDim_W'_of_lt W hWlt _ _ hβ]
  have hs : ∀ β < ω * γ, socleDim p (T (D := D) W m) β = socleDim p (T (D := D) W (m + 1)) β :=
    fun β hβ => by
      rw [socleDim_T_of_lt_sigma W hD hWk hYk m hβ, socleDim_T_of_lt_sigma W hD hWk hYk (m + 1) hβ]
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨γ', hγ'⟩ | hlim
  · exact absurd h0 hγ
  · rw [Order.succ_eq_add_one] at hγ'
    subst hγ'
    have hσ : ω * (γ' + 1) = ω * γ' + ω := mul_add_one _ _
    have hγ'1 : γ' < ω₁ := (Order.lt_add_one_iff.2 le_rfl).trans hγ1
    rw [mul_add_one]
    refine TheoremW.evenSufficiency p γ' hγ'1 a b
      { a_iso := hqf
        c_ulm := fun β hβ => hu β (hβ.trans_le (hσ ▸ le_self_add))
        d_hill := fun β _ h2 => hillDim_le_of_ulmDim_eq hqf (fun γ _ c => hmem γ c)
          (hu β (hσ ▸ h2))
        d_room := fun β _ h2 => roomDim_eq_of_socleDim_eq hqf (fun c => hmem β c)
          (hs β (hσ ▸ h2))
        e_height := fun c => ?_
        bstar_socle := fun β hβ => hs β (hβ.trans_le (hσ ▸ le_self_add)) }
    rw [hht]
    exact (lt_or_ge _ _).imp (fun h => ⟨rfl, h⟩) fun h => ⟨h, h⟩
  · rw [Ordinal.two_mul_of_isSuccLimit hlim]
    refine TheoremW.limitSufficiency p γ hγ1 (Or.inl hlim) a b
      { a_iso := hqf
        c_ulm := hu
        d_height := fun c => ?_
        bstar_socle := hs }
    rw [hht]
    exact (lt_or_ge _ _).imp (fun h => ⟨rfl, h⟩) fun h => ⟨h, h⟩

omit [∀ o, Countable (Y o)] in
/-- **No d-`Σ_{2γ+1}` Scott sentence for the model** `M = D × ⨁ Y`, by Alvir's chain theorem
along `T_m` at `η = 2γ`. -/
theorem not_hasScottSentenceIn_model (hW : ∀ o, IsIsotype p (W o)) (hD : ∀ β, ulmDim p D β = 0)
    (hWlt : ∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β)
    (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0) (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1)
    (hMk : ℵ₀ ≤ ulmDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k)) (hγ : γ ≠ 0)
    (hγ1 : γ < ω₁) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1))
      (D × DirectSum (ULift.{u} ℕ) Y) := by
  let M := D × DirectSum (ULift.{u} ℕ) Y
  let S : ℕ → Language.addGroup.Substructure M := fun m =>
    (T (D := D) W m).toAddGroupSubstructure
  have hSm : Monotone S := fun m m' h =>
    AddSubgroup.toAddGroupSubstructure_mono (T_mono W h)
  refine AlvirChain.statement M (2 * γ) S hSm ?_ (fun m => ?_) (fun m => ⟨fun g => ?_⟩)
  · rw [AddSubgroup.toAddGroupSubstructure_iSup_eq_top_iff]
    exact iSup_T W
  · exact sigmaElementary_of_bfRel (T_mono W (Nat.le_succ m))
      (fun n a => bfRel_T_two_mul W hW hD hWlt hWk hYk hγ hγ1 m a) _
  · have g' : M ≃+ T (D := D) W m :=
      (Language.Equiv.comp (AddSubgroup.toAddGroupSubstructureEquiv (T (D := D) W m)) g).toAddEquiv
    have h1 := ulmDim_map_equiv (p := p) g' (ω * γ + k)
    rw [ulmDim_T W hD] at h1
    simp_rw [ulmDim_W'_k W hWk hYk m] at h1
    exact absurd (h1 ▸ hMk) (not_le.2 (sum_ite_le_lt_aleph0 m))

variable {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

/-- **No d-`Σ_{2γ+1}` Scott sentence** when `γ ≠ 0`, `λ_G = ω·γ + n`, `k < n` and
`u_G(ω·γ + k) = ℵ₀` (used with `k = 0`, case 2(b) of [M] Theorem 6.1). The group need not be
reduced. This general form needs no hypothesis on the other window invariants, so the premise
"other window invariants finite" of `RedCase2bZero` is not used by `redCase2bZero`. -/
theorem not_hasScottSentenceIn_dSigma_odd {γ : Ordinal.{u}} (hγ : γ ≠ 0) {n k : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hk : k < n) (hu : ℵ₀ ≤ ulmDim p G (ω * γ + k)) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G := by
  classical
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  have hRlen : reducedLength p R = ω * γ + n := (reducedLength_eq_of_isCompl hR).trans hl
  have huR : ulmDim p R (ω * γ + k) = ℵ₀ :=
    le_antisymm ((ulmDim_le_socleDim _).trans (socleDim_le_aleph0 _))
      (hu.trans (ulmDim_eq_of_isCompl hR _).le)
  obtain ⟨Y, instY, W, hpp, hc, hW, hWlt, hWk, hYk, -, ⟨eR⟩⟩ :=
    exists_split Classical.zippinA hRred hγ hRlen hk huR
  let D := divisiblePart p G
  let eM : (D × DirectSum (ULift.{u} ℕ) Y) ≃+ G :=
    (AddEquiv.prodCongr (AddEquiv.refl D) eR).trans (nonempty_prod_addEquiv_of_isCompl hR).some
  have hMk : ℵ₀ ≤ ulmDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k) := by
    rwa [ulmDim_map_equiv eM]
  have hD : ∀ β, ulmDim p D β = 0 := ulmDim_divisiblePart
  have hγ1 : γ < ω₁ :=
    lt_of_le_of_lt (Ordinal.le_mul_right γ omega0_pos)
      (lt_of_le_of_lt le_self_add (hl ▸ reducedLength_lt_omega_one))
  have hM := not_hasScottSentenceIn_model W (fun o => hW o) hD hWlt hWk hYk hMk hγ hγ1
  rintro ⟨φ, hφc, hsc⟩
  exact hM ⟨φ, hφc, hsc.of_equiv eM.symm.toAddGroupLEquiv⟩

end AbelianPGroups.ReducedChain

namespace AbelianPGroups

/-- **Target hypothesis `RedCase2bZero`**, proved: case 2(b) of [M] Theorem 6.1 with `k = 0` and
`γ ≠ 0` has no d-`Σ_{2γ+1}` Scott sentence (the row-4 chain at `k = 0`, elementary at `2γ`). -/
theorem redCase2bZero : RedCase2bZero.{u} := by
  intro p _ G _ _ _ _ γ n hγ hl hn hu _
  exact ReducedChain.not_hasScottSentenceIn_dSigma_odd hγ hl hn hu

end AbelianPGroups
