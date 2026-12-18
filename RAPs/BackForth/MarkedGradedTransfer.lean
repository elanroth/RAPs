import RAPs.BackForth.MarkedCorrection
import Ulm.Pure

/-!
# Transfer of marked-graded invariants across a finite height equivalence

This module formalizes the finite-mark transfer used in ACM Lemma 1.3.  It is
deliberately separated into four checkable layers:

1. the height condition preserves filtration membership through the cutoff;
2. the induced linear map identifies the marked parts of one Ulm layer;
3. it identifies their quotients by the successor-layer kernel; and
4. the resulting common finite correction can be cancelled from the dimension
   equations in `MarkedCorrection`.

There is no back-and-forth relation in this file.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]

/-- The ACM height disjunction preserves filtration membership at every level
at or below its cutoff. -/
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

/-- The height equivalence restricted to the part of the `γ`-socle lying in the
marked subgroup. -/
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

/-- The induced equivalence on the marked parts before quotienting by the next
socle layer. -/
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

/-- The marked-part map preserves exactly the vectors killed by the ordinary
Ulm quotient.  The successor level is why `γ < θ`, not merely `γ ≤ θ`, is
needed. -/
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

/-- The induced map after quotienting by the successor-layer kernel. -/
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

/-- The two finite marked subgroups occupy linearly equivalent subspaces of the
ordinary Ulm layer. -/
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

/-- Finite-mark form of ACM Lemma 1.3.

The height equivalence identifies the correction terms in the ordinary Ulm
layers.  Finiteness makes the common correction cancellable in cardinal
addition, yielding equivalence of absolute and marked-graded equality. -/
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

/-- The oppositely oriented absolute and marked inequalities collapse to
equalities when the common marked correction is finite.

This is the pointwise linear-algebra reason the crossed even package is much
stronger than either inequality in isolation. -/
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
