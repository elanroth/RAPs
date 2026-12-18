/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.MarkedCorrection
import Ulm.Pure

/-!
# Transfer of marked-graded invariants along a height-preserving isomorphism

Let `G` and `H` be abelian `p`-groups with `P_γ = G[p] ∩ p^γ G`, and let `φ : F ≅ E` be an
isomorphism between subgroups `F ≤ G` and `E ≤ H` that is height preserving below `θ`: for
every `x ∈ F`, either `h(φ x) = h(x) < θ`, or `h(x) ≥ θ` and `h(φ x) ≥ θ`. This is the height
condition of the even and limit cases of the paper's characterization of the back-and-forth
relations.

For `γ < θ`, the Ulm invariant splits as `f_γ(G) = m_γ(G,F) + c_γ(G,F)`, where
`m_γ(G,F) = dim P_γ / (P_{γ+1} + (F ∩ P_γ))` is the marked-graded invariant and
`c_γ(G,F)` is the dimension of the image of `F ∩ P_γ` in `P_γ / P_{γ+1}` (see
`MarkedCorrection`). The isomorphism `φ` maps `F ∩ P_γ` onto `E ∩ P_γ` and `F ∩ P_{γ+1}` onto
`E ∩ P_{γ+1}`, so the corrections agree, `c_γ(G,F) = c_γ(H,E)`. When `F` is finite this common
correction is finite and can be cancelled. So the Ulm invariants of `G` and `H` at `γ` agree
exactly when their marked-graded invariants do. This is the analogue, for the marked-graded
invariant, of the paper's Ulm–Hill Transfer Lemma.

## Main definitions

* `markedPartEquiv p F E φ θ hφ γ hγ`: the isomorphism `F ∩ P_γ(G) ≅ E ∩ P_γ(H)` induced by `φ`.
* `markedPartLayerEquiv p F E φ θ hφ γ hγ`: the induced isomorphism between the images of
  `F ∩ P_γ` and `E ∩ P_γ` in the Ulm layers `P_γ / P_{γ+1}`.

## Main statements

* `mem_ulmSubgroup_equiv_of_heightCondition`: `x ∈ p^δ G ↔ φ x ∈ p^δ H` for `δ ≤ θ`.
* `markedCorrection_rank_eq_of_heightCondition`: `c_γ(G,F) = c_γ(H,E)` for `γ < θ`.
* `markedGradedInvariant_eq_iff_of_finiteHeightEquiv`: for finite `F` and `γ < θ`,
  `f_γ(G) = f_γ(H)` if and only if `m_γ(G,F) = m_γ(H,E)`.
* `crossedInvariantInequalities_eq_of_finiteHeightEquiv`: for finite `F` and `γ < θ`, the
  inequalities `f_γ(H) ≤ f_γ(G)` and `m_γ(G,F) ≤ m_γ(H,E)` together force both equalities.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]

/-- If `φ : F ≅ E` is height preserving below `θ` (`h(φ x) = h(x) < θ`, or both heights are
at least `θ`), then `x ∈ p^δ G ↔ φ x ∈ p^δ H` for every `x ∈ F` and every `δ ≤ θ`. -/
lemma mem_ulmSubgroup_equiv_of_heightCondition
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (δ : Ordinal) (hδ : δ ≤ θ) (x : F) :
    (x : G) ∈ ulmSubgroup p δ (G := G) ↔
      (φ x : H) ∈ ulmSubgroup p δ (G := H) := by
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  obtain ⟨h, -⟩ | ⟨h₁, h₂⟩ := hφ x
  · rw [h]
  · exact iff_of_true ((WithTop.coe_le_coe.2 hδ).trans h₁) ((WithTop.coe_le_coe.2 hδ).trans h₂)

/-- For `γ < θ`, the linear map `F ∩ P_γ(G) → E ∩ P_γ(H)`, `x ↦ φ x`, induced by an
isomorphism `φ : F ≅ E` that is height preserving below `θ`. -/
noncomputable def markedPartMap
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    markedPartSubmodule p F γ →ₗ[ZMod p] markedPartSubmodule p E γ :=
  ({
    toFun := fun x ↦ by
      have hxmark := x.property
      change (x : G) ∈ F ⊓ pSocleAt p γ at hxmark
      let xF : F := ⟨(x : G), hxmark.1⟩
      have hxp := (mem_pSocleAt p γ (x : G)).1 hxmark.2
      have hfil : (φ xF : H) ∈ ulmSubgroup p γ (G := H) :=
        (mem_ulmSubgroup_equiv_of_heightCondition p F E φ θ hφ γ
          (le_of_lt hγ) xF).mp hxp.2
      have htor : p • (φ xF : H) = 0 := by
        change ((p • φ xF : E) : H) = 0
        rw [← map_nsmul]
        have hxF : p • xF = 0 := by
          apply Subtype.ext
          exact hxp.1
        rw [hxF, map_zero]
        rfl
      have hsoc : (φ xF : H) ∈ pSocleAt p γ :=
        (mem_pSocleAt p γ (φ xF : H)).2 ⟨htor, hfil⟩
      refine ⟨⟨(φ xF : H), hsoc⟩, ?_⟩
      change (φ xF : H) ∈ E ⊓ pSocleAt p γ
      exact ⟨(φ xF).property, hsoc⟩
    map_zero' := by
      apply Subtype.ext
      apply Subtype.ext
      change ((φ ⟨(0 : G), F.zero_mem⟩ : E) : H) = 0
      rw [show (⟨(0 : G), F.zero_mem⟩ : F) = 0 from rfl, map_zero]
      rfl
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      change ((φ ⟨(x : G) + (y : G), _⟩ : E) : H) =
        (φ ⟨(x : G), _⟩ : H) + (φ ⟨(y : G), _⟩ : H)
      have hxmark := x.property
      change (x : G) ∈ F ⊓ pSocleAt p γ at hxmark
      have hymark := y.property
      change (y : G) ∈ F ⊓ pSocleAt p γ at hymark
      have hxyF :
          (⟨(x : G) + (y : G), F.add_mem hxmark.1 hymark.1⟩ : F) =
            (⟨(x : G), hxmark.1⟩ : F) + ⟨(y : G), hymark.1⟩ := rfl
      rw [hxyF, map_add]
      rfl
  } : markedPartSubmodule p F γ →+ markedPartSubmodule p E γ).toZModLinearMap p

/-- The map `F ∩ P_γ(G) → E ∩ P_γ(H)` induced by `φ` is bijective. -/
theorem markedPartMap_bijective
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    Function.Bijective (markedPartMap p F E φ θ hφ γ hγ) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h : φ ⟨x, x.2.1⟩ = φ ⟨y, y.2.1⟩ :=
      Subtype.ext (congrArg (fun z : markedPartSubmodule p E γ ↦ (z : H)) hxy)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : F ↦ (z : G)) (φ.injective h)))
  · have hyp := (mem_pSocleAt p γ (y : H)).1 y.2.2
    obtain ⟨xF, hxF⟩ := φ.surjective ⟨y, y.2.1⟩
    have hxsoc : (xF : G) ∈ pSocleAt p γ := (mem_pSocleAt p γ _).2
      ⟨congrArg Subtype.val (φ.injective (Subtype.ext (by simpa [hxF] using hyp.1) :
          φ (p • xF) = φ 0)),
        (mem_ulmSubgroup_equiv_of_heightCondition p F E φ θ hφ γ hγ.le xF).2
          (by simpa [hxF] using hyp.2)⟩
    exact ⟨⟨⟨xF, hxsoc⟩, xF.2, hxsoc⟩,
      Subtype.ext (Subtype.ext (congrArg (fun z : E ↦ (z : H)) hxF))⟩

/-- For `γ < θ`, the isomorphism `F ∩ P_γ(G) ≅ E ∩ P_γ(H)` induced by `φ`. -/
noncomputable def markedPartEquiv
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    markedPartSubmodule p F γ ≃ₗ[ZMod p] markedPartSubmodule p E γ :=
  LinearEquiv.ofBijective (markedPartMap p F E φ θ hφ γ hγ)
    (markedPartMap_bijective p F E φ θ hφ γ hγ)

/-- The map `F ∩ P_γ(G) → E ∩ P_γ(H)` induced by `φ` carries `x` into `P_{γ+1}(H)` exactly when
`x ∈ P_{γ+1}(G)`. This uses height preservation at `γ + 1`, which is why `γ < θ` is
assumed. -/
theorem markedPartMap_mem_layerKernel_iff
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) (x : markedPartSubmodule p F γ) :
    markedPartMap p F E φ θ hφ γ hγ x ∈
        LinearMap.ker ((ulmDenSubmodule p γ).mkQ.domRestrict
          (markedPartSubmodule p E γ)) ↔
      x ∈ LinearMap.ker ((ulmDenSubmodule p γ).mkQ.domRestrict
        (markedPartSubmodule p F γ)) := by
  simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change
    ((markedPartMap p F E φ θ hφ γ hγ x :
        markedPartSubmodule p E γ) : H) ∈ pSocleAt p (Order.succ γ) ↔
      (x : G) ∈ pSocleAt p (Order.succ γ)
  rw [mem_pSocleAt, mem_pSocleAt]
  exact and_congr (iff_of_true (markedPartMap p F E φ θ hφ γ hγ x).1.2.1 x.1.2.1)
    (mem_ulmSubgroup_equiv_of_heightCondition p F E φ θ hφ
      (Order.succ γ) (Order.succ_le_of_lt hγ) ⟨x, x.2.1⟩).symm

/-- The map induced by `φ` from the image of `F ∩ P_γ(G)` in `P_γ(G) / P_{γ+1}(G)` to the
image of `E ∩ P_γ(H)` in `P_γ(H) / P_{γ+1}(H)`. -/
noncomputable def markedPartLayerMap
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    markedPartLayerQuotient p F γ →ₗ[ZMod p] markedPartLayerQuotient p E γ := by
  let KF := LinearMap.ker ((ulmDenSubmodule p γ).mkQ.domRestrict
    (markedPartSubmodule p F γ))
  let KE := LinearMap.ker ((ulmDenSubmodule p γ).mkQ.domRestrict
    (markedPartSubmodule p E γ))
  exact KF.mapQ KE (markedPartMap p F E φ θ hφ γ hγ) (by
    intro x hx
    exact (markedPartMap_mem_layerKernel_iff p F E φ θ hφ γ hγ x).mpr hx)

/-- The map between the images of `F ∩ P_γ` and `E ∩ P_γ` in the Ulm layers is bijective. -/
theorem markedPartLayerMap_bijective
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    Function.Bijective (markedPartLayerMap p F E φ θ hφ γ hγ) := by
  constructor
  · refine (injective_iff_map_eq_zero (markedPartLayerMap p F E φ θ hφ γ hγ)).2 fun q hq => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero, ← markedPartMap_mem_layerKernel_iff p F E φ θ hφ γ hγ,
      ← Submodule.Quotient.mk_eq_zero]
    exact hq
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := (markedPartMap_bijective p F E φ θ hφ γ hγ).2 y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- For `γ < θ`, the isomorphism induced by `φ` between the images of `F ∩ P_γ(G)` and
`E ∩ P_γ(H)` in the Ulm layers `P_γ / P_{γ+1}`. -/
noncomputable def markedPartLayerEquiv
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    markedPartLayerQuotient p F γ ≃ₗ[ZMod p] markedPartLayerQuotient p E γ :=
  LinearEquiv.ofBijective (markedPartLayerMap p F E φ θ hφ γ hγ)
    (markedPartLayerMap_bijective p F E φ θ hφ γ hγ)

/-- For `γ < θ`, the images of `F ∩ P_γ(G)` and `E ∩ P_γ(H)` in the Ulm layers have the same
dimension: the corrections `c_γ(G,F)` and `c_γ(H,E)` agree. -/
theorem markedCorrection_rank_eq_of_heightCondition
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    Module.rank (ZMod p) (markedCorrectionSubmodule p F γ) =
      Module.rank (ZMod p) (markedCorrectionSubmodule p E γ) := by
  rw [markedCorrection_rank_eq_partLayer_rank p F γ,
    markedCorrection_rank_eq_partLayer_rank p E γ]
  exact (markedPartLayerEquiv p F E φ θ hφ γ hγ).rank_eq

/-- **Transfer of marked-graded invariants.** Let `F` be finite and `φ : F ≅ E` height
preserving below `θ`. For `γ < θ`, the Ulm invariants `f_γ(G)` and `f_γ(H)` are equal if and
only if the marked-graded invariants `m_γ(G,F)` and `m_γ(H,E)` are equal: both are obtained by
adding the same finite correction. -/
theorem markedGradedInvariant_eq_iff_of_finiteHeightEquiv
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H)
    (hF : Set.Finite (F : Set G)) (φ : F ≃+ E) (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ) :
    ulmInvariant p γ (G := G) = ulmInvariant p γ (G := H) ↔
      markedGradedInvariant p F γ = markedGradedInvariant p E γ := by
  rw [← markedGradedInvariant_add_correctionInvariant p F γ,
    ← markedGradedInvariant_add_correctionInvariant p E γ,
    ← markedCorrection_rank_eq_of_heightCondition p F E φ θ hφ γ hγ]
  exact Cardinal.add_right_inj_of_lt_aleph0 (markedCorrection_rank_lt_aleph0 p F hF γ)

/-- Let `F` be finite and `φ : F ≅ E` height preserving below `θ`, and let `γ < θ`. If
`f_γ(H) ≤ f_γ(G)` and `m_γ(G,F) ≤ m_γ(H,E)`, then `f_γ(G) = f_γ(H)` and
`m_γ(G,F) = m_γ(H,E)`: since `f_γ = m_γ + c_γ` with the same finite `c_γ` on both sides, the two
inequalities point in opposite directions. -/
theorem crossedInvariantInequalities_eq_of_finiteHeightEquiv
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H)
    (hF : Set.Finite (F : Set G)) (φ : F ≃+ E) (θ : Ordinal)
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal) (hγ : γ < θ)
    (habsolute : ulmInvariant p γ (G := H) ≤ ulmInvariant p γ (G := G))
    (hmarked : markedGradedInvariant p F γ ≤ markedGradedInvariant p E γ) :
    ulmInvariant p γ (G := G) = ulmInvariant p γ (G := H) ∧
      markedGradedInvariant p F γ = markedGradedInvariant p E γ := by
  have hmarkedEq := hmarked.antisymm <|
    (Cardinal.add_le_add_iff_of_lt_aleph0 (markedCorrection_rank_lt_aleph0 p F hF γ)).1 <| by
      rwa [markedGradedInvariant_add_correctionInvariant,
        markedCorrection_rank_eq_of_heightCondition p F E φ θ hφ γ hγ,
        markedGradedInvariant_add_correctionInvariant]
  exact ⟨(markedGradedInvariant_eq_iff_of_finiteHeightEquiv
    p F E hF φ θ hφ γ hγ).2 hmarkedEq, hmarkedEq⟩
