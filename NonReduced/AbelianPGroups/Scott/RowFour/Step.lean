/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Chain

/-!
# Row 4 at `γ ≥ 1`, step 3: `T_m ⪯_{Σ_{2γ+1}} T_{m+1}` and Alvir's theorem

See `Scott/RowFour/Chain.lean` for the setting and the plan of the elementarity proof (Theorem W
part 1 with the inclusion; [M] Theorem 6.1, case 2(d)).

## Main results
* `RowFour.bfRel_T` : `(T_m, ā) ≤_{2γ+1} (T_{m+1}, ā)`.
* `RowFour.not_hasScottSentenceIn_model` : `M = D × ⨁ Y` has no d-`Σ_{2γ+2}` Scott sentence.
-/

universe u

open Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups.RowFour

variable {p : ℕ} [hp : Fact p.Prime]

variable {D : Type u} [AddCommGroup D] [IsPPrimary p D] [Countable D]
  {Y : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (Y o)] [∀ o, IsPPrimary p (Y o)]
  [∀ o, Countable (Y o)] [Countable (DirectSum (ULift.{u} ℕ) Y)]
  (W : ∀ o, AddSubgroup (Y o)) {γ : Ordinal.{u}} {k : ℕ}

omit hp [∀ o, IsPPrimary p (Y o)] [∀ o, Countable (Y o)]
  [Countable (DirectSum (ULift.{u} ℕ) Y)] in
/-- Below `σ = ω·γ`, `W'_m o` has the Ulm invariants of `Y_o`. -/
theorem ulmDim_W'_of_lt (hWlt : ∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β)
    (m : ℕ) (o : ULift.{u} ℕ) {β : Ordinal.{u}} (hβ : β < ω * γ) :
    ulmDim p (W' W m o) β = ulmDim p (Y o) β := by
  by_cases h : o.down ≤ m
  · rw [show W' W m o = ⊤ from ite_eq_left h]
    exact ulmDim_map_equiv AddSubgroup.topEquiv β
  · rw [show W' W m o = W o from ite_eq_right h]
    exact hWlt o β hβ

omit hp [∀ o, IsPPrimary p (Y o)] [∀ o, Countable (Y o)]
  [Countable (DirectSum (ULift.{u} ℕ) Y)] in
/-- At `σ + k`, `W'_m o` has Ulm invariant `1` for `o ≤ m` and `0` after. -/
theorem ulmDim_W'_k (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0)
    (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1) (m : ℕ) (o : ULift.{u} ℕ) :
    ulmDim p (W' W m o) (ω * γ + k) = if o.down ≤ m then 1 else 0 := by
  by_cases h : o.down ≤ m
  · rw [show W' W m o = ⊤ from ite_eq_left h, ite_eq_left h]
    exact (ulmDim_map_equiv AddSubgroup.topEquiv _).trans (hYk o)
  · rw [show W' W m o = W o from ite_eq_right h, ite_eq_right h]
    exact hWk o

variable (hW : ∀ o, IsIsotype p (W o))
  (htop : ∀ o : ULift.{u} ℕ, o.down ≠ 0 → ulmSubgroup p (Y o) (ω * γ + k + 1) = ⊥)
  (hMτ : ℵ₀ ≤ socleDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k + 1))
include hW htop hMτ

omit [IsPPrimary p D] [∀ o, IsPPrimary p (Y o)] [∀ o, Countable (Y o)] in
/-- Below `σ + k + 1` every `T_m` has `dim P_β = ℵ₀`. -/
theorem socleDim_T_of_lt (m : ℕ) {β : Ordinal.{u}} (hβ : β < ω * γ + k + 1) :
    socleDim p (T (D := D) W m) β = ℵ₀ :=
  le_antisymm (socleDim_le_aleph0 β)
    (hMτ.trans ((socleDim_T_of_le W hW htop le_rfl m).symm.le.trans (socleDim_antitone hβ.le)))

omit [∀ o, Countable (Y o)] in
/-- **`T_m ⪯_{Σ_{2γ+1}} T_{m+1}`**, by Theorem W part 1 with the inclusion. -/
theorem bfRel_T (hD : ∀ β, ulmDim p D β = 0)
    (hWlt : ∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β) (hγ1 : γ < ω₁) (m : ℕ)
    {n : ℕ} (a : Fin n → T (D := D) W m) :
    BFRel (2 * γ + 1) a (fun i => AddSubgroup.inclusion (T_mono W (Nat.le_succ m)) (a i)) := by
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
  have hσk : ω * γ ≤ ω * γ + k + 1 := le_self_add.trans le_self_add
  refine TheoremW.oddSufficiency p γ hγ1 a b
    { a_iso := hqf
      c_ulm := fun β hβ => by simp only [ulmDim_T W hD, ulmDim_W'_of_lt W hWlt _ _ hβ]
      d_room := fun β _ _ => ?_
      e_height := fun c => ?_
      bstar_socle := fun β hβ => by
        rw [socleDim_T_of_lt W hW htop hMτ m (hβ.trans_le hσk),
          socleDim_T_of_lt W hW htop hMτ (m + 1) (hβ.trans_le hσk)] }
  · have hker : tupleJumpKerDim p a b β = 0 :=
      tupleJumpKerDim_eq_zero_of_reflect hqf fun c h => (hmem β c).2 h
    rw [hker, add_zero]
    by_cases hβτ : β < ω * γ + k + 1
    · rw [ReducedChain.roomDim_tupleSpan_eq_aleph0 a (socleDim_T_of_lt W hW htop hMτ m hβτ)]
      exact (roomDim_le_socleDim _ β).trans (socleDim_le_aleph0 β)
    · rw [not_lt] at hβτ
      have hs : socleDim p (T (D := D) W m) β = socleDim p (T (D := D) W (m + 1)) β :=
        (socleDim_T_of_le W hW htop hβτ m).trans (socleDim_T_of_le W hW htop hβτ (m + 1)).symm
      exact (roomDim_eq_of_socleDim_eq hqf (fun c => hmem β c) hs).le
  · rw [hht]
    exact (lt_or_ge _ _).imp (fun h => ⟨rfl, h⟩) fun h => ⟨h, min_le_left _ _⟩

omit [∀ o, Countable (Y o)] in
/-- **No d-`Σ_{2γ+2}` Scott sentence for the model** `M = D × ⨁ Y`, by Alvir's chain theorem
along `T_m`. -/
theorem not_hasScottSentenceIn_model (hD : ∀ β, ulmDim p D β = 0)
    (hWlt : ∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β)
    (hWk : ∀ o, ulmDim p (W o) (ω * γ + k) = 0) (hYk : ∀ o, ulmDim p (Y o) (ω * γ + k) = 1)
    (hMk : ℵ₀ ≤ ulmDim p (D × DirectSum (ULift.{u} ℕ) Y) (ω * γ + k)) (hγ1 : γ < ω₁) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1 + 1))
      (D × DirectSum (ULift.{u} ℕ) Y) := by
  let M := D × DirectSum (ULift.{u} ℕ) Y
  let S : ℕ → Language.addGroup.Substructure M := fun m =>
    (T (D := D) W m).toAddGroupSubstructure
  have hSm : Monotone S := fun m m' h =>
    AddSubgroup.toAddGroupSubstructure_mono (T_mono W h)
  refine AlvirChain.statement M (2 * γ + 1) S hSm ?_ (fun m => ?_) (fun m => ⟨fun g => ?_⟩)
  · rw [AddSubgroup.toAddGroupSubstructure_iSup_eq_top_iff]
    exact iSup_T W
  · exact sigmaElementary_of_bfRel (T_mono W (Nat.le_succ m))
      (fun n a => bfRel_T W hW htop hMτ hD hWlt hγ1 m a) _
  · have g' : M ≃+ T (D := D) W m :=
      (Language.Equiv.comp (AddSubgroup.toAddGroupSubstructureEquiv (T (D := D) W m)) g).toAddEquiv
    have h1 := ulmDim_map_equiv (p := p) g' (ω * γ + k)
    rw [ulmDim_T W hD] at h1
    simp_rw [ulmDim_W'_k W hWk hYk m] at h1
    exact absurd (h1 ▸ hMk) (not_le.2 (sum_ite_le_lt_aleph0 m))

end AbelianPGroups.RowFour
