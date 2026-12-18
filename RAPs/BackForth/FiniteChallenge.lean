import RAPs.BackForth.FiniteEmbedding

/-!
# Finite challenges with ambient Ulm heights

This file localizes the finite marked-embedding construction to a finite
subgroup `D` of a possibly infinite ambient source `B`.  The finite source
space is the image of `D ∩ P₀(B)` in the ambient room `R_{B,F}(0)`.  Its reach
filtration is pulled back from the ambient reachable filtration, so no
intrinsic subgroup height is introduced.
-/

noncomputable section

open Module Ordinal

universe u v

variable (p : ℕ) [hp : Fact p.Prime]

namespace FiniteChallenge

section SourceSpace

variable {B : Type u} [AddCommGroup B]

/-- The order-`p` elements of the finite challenge `D`, kept as a subspace of
the ambient socle `P₀(B)`. -/
noncomputable def challengeSocle (D : AddSubgroup B) :
    Submodule (ZMod p) (pSocleAt p (0 : Ordinal.{0}) (G := B)) :=
  AddSubgroup.toZModSubmodule p
    (D.comap (pSocleAt p (0 : Ordinal.{0}) (G := B)).subtype)

/-- Map the challenge socle into the ambient marked room. -/
noncomputable def challengeToRoom (F D : AddSubgroup B) :
    challengeSocle p D →ₗ[ZMod p] room p F 0 :=
  (roomSubmodule p F 0).mkQ.comp (challengeSocle p D).subtype

/-- The finite challenge quotient, realized as its concrete image inside the
ambient height-zero room. -/
noncomputable def challengeRoom (F D : AddSubgroup B) :
    Submodule (ZMod p) (room p F 0) :=
  LinearMap.range (challengeToRoom p F D)

/-- The quotient map from the actual challenge socle onto its concrete room. -/
noncomputable def challengeQuotientMap (F D : AddSubgroup B) :
    challengeSocle p D →ₗ[ZMod p] challengeRoom p F D :=
  (challengeToRoom p F D).rangeRestrict

theorem challengeQuotientMap_surjective (F D : AddSubgroup B) :
    Function.Surjective (challengeQuotientMap p F D) :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- Pull back the ambient reachable filtration to the finite challenge room.
This is the source filtration used by the local Height--Rado theorem. -/
noncomputable def challengeReach (F D : AddSubgroup B) (β : Ordinal.{0}) :
    Submodule (ZMod p) (challengeRoom p F D) :=
  (reachableSubspace p F β).comap (challengeRoom p F D).subtype

theorem challengeReach_antitone (F D : AddSubgroup B) :
    Antitone (challengeReach p F D) :=
  fun _ _ h _ hq ↦ reachableSubspace_antitone p F h hq

theorem challengeReach_zero_eq_top (F D : AddSubgroup B) :
    challengeReach p F D 0 = ⊤ := by
  rw [challengeReach, FiniteEmbedding.reachableSubspace_zero_eq_top]
  rfl

/-- Membership in the local reach filtration has the expected ambient
translate form: a challenge-socle representative can be translated by the
old marked subgroup into the ambient Ulm tail. -/
theorem mem_challengeReach_iff
    {F D : AddSubgroup B}
    (x : challengeSocle p D) (β : Ordinal.{0}) :
    challengeQuotientMap p F D x ∈ challengeReach p F D β ↔
      ∃ e : F, (x : B) - (e : B) ∈ ulmSubgroup p β (G := B) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ :=
      (reachableDenSubmodule p F 0 β).mkQ_surjective c
    have hcxF : (c : B) - (x : B) ∈ F := ((Submodule.Quotient.eq (roomSubmodule p F 0)).mp hc).1
    obtain ⟨a, ha, z, hz, haz⟩ := AddSubgroup.mem_sup.mp c.property.2
    have : (x : B) - (a - (c - x)) = z := by
      rw [← haz]
      abel
    exact ⟨⟨_, F.sub_mem ha hcxF⟩, this ▸ hz⟩
  · rintro ⟨e, he⟩
    exact ⟨(reachableDenSubmodule p F 0 β).mkQ
      ⟨x, x.1.2, AddSubgroup.mem_sup.mpr ⟨e, e.2, _, he, by abel⟩⟩, rfl⟩

/-- A finite challenge subgroup makes its concrete room finite-dimensional,
without any finiteness assumption on the ambient source group. -/
theorem challengeRoom_finiteDimensional
    {F D : AddSubgroup B} (hD : Set.Finite (D : Set B)) :
    FiniteDimensional (ZMod p) (challengeRoom p F D) := by
  have : Finite D := hD.to_subtype
  have : Finite (challengeSocle p D) := Finite.of_injective (fun x ↦ (⟨x, x.2⟩ : D))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have := Finite.of_surjective _ (challengeQuotientMap_surjective p F D)
  infer_instance

end SourceSpace

section TransfiniteFilteredBasis

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A finite-dimensional antitone ordinal filtration admits one basis which
simultaneously spans every filtration member by a subfamily.  Unlike the
finite-ambient wrapper in `FiniteEmbedding`, this lemma does not assume the
filtration dies at a natural stage.

The proof reindexes the (possibly transfinite) chain by the finite dimensions
of its members.  In a chain, two members with the same finite dimension are
equal, so the reindexed natural filtration retains every original level. -/
theorem exists_basis_spans_antitone
    [FiniteDimensional K V]
    (X : Ordinal.{0} → Submodule K V) (hX : Antitone X)
    (hzero : X 0 = ⊤) :
    ∃ (s : Set V) (b : Basis s K V),
      Finite s ∧ ∀ β : Ordinal.{0},
        ∃ I : Set s, Submodule.span K (b '' I) = X β := by
  let N := Module.finrank K V
  let Y : ℕ → Submodule K V := fun k ↦
    ⨆ β : Ordinal.{0}, ⨆ (_h : Module.finrank K (X β) ≤ k), X β
  have hY : Monotone Y := fun k l hkl ↦
    iSup₂_mono' fun β hβ ↦ ⟨β, hβ.trans hkl, le_rfl⟩
  have hYtop : Y N = ⊤ :=
    top_unique (hzero ▸ le_iSup₂_of_le (f := fun β (_ : _ ≤ N) ↦ X β) 0
      (Submodule.finrank_le _) le_rfl)
  obtain ⟨s, b, hs, hb⟩ :=
    FilteredBasis.exists_compatible_basis Y hY N hYtop
  refine ⟨s, b, hs, fun β ↦ ?_⟩
  have hYX : Y (Module.finrank K (X β)) = X β := by
    refine le_antisymm (iSup₂_le fun γ hγ ↦ ?_) (le_iSup₂_of_le β le_rfl le_rfl)
    rcases le_total β γ with hβγ | hγβ
    · exact hX hβγ
    · exact (Submodule.eq_of_le_of_finrank_eq (hX hγβ)
        ((Submodule.finrank_mono (hX hγβ)).antisymm hγ)).ge
  obtain ⟨I, hI⟩ := hb _ (Submodule.finrank_le (X β))
  exact ⟨I, hI.trans hYX⟩

end TransfiniteFilteredBasis

section AmbientReachBasis

variable {B : Type u} [AddCommGroup B]

/-- A nonzero class in the finite challenge room has an attained maximal
ambient reach.  The maximum is taken over the finite marked coset, and every
height in that coset is an ambient `B`-height. -/
theorem exists_exact_challengeReach
    (hB : IsReducedPGroup p B)
    {F D : AddSubgroup B} (hD : Set.Finite (D : Set B))
    (hFD : F ≤ D) (q : challengeRoom p F D) (hq : q ≠ 0) :
    ∃ ρ : Ordinal.{0}, ∀ β : Ordinal.{0},
      q ∈ challengeReach p F D β ↔ β ≤ ρ := by
  obtain ⟨x, rfl⟩ := challengeQuotientMap_surjective p F D q
  have : Finite F := (hD.subset hFD).to_subtype
  have : Fintype F := Fintype.ofFinite F
  have hxe0 (e : F) : (x : B) - e ≠ 0 := fun h ↦ hq <| Subtype.ext <|
    (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨show (x : B) ∈ F from sub_eq_zero.mp h ▸ e.2, x.1.2⟩
  choose height hmem hsucc using fun e ↦ exists_ulmHeight_eq_of_ne_zero (p := p) hB (hxe0 e)
  have hmem_height (e : F) (β : Ordinal.{0}) :
      (x : B) - e ∈ ulmSubgroup p β (G := B) ↔ β ≤ height e :=
    ⟨fun h ↦ not_lt.mp fun hlt ↦ hsucc e (ulmSubgroup_antitone p (Order.succ_le_of_lt hlt) h),
      fun h ↦ ulmSubgroup_antitone p h (hmem e)⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty height, fun β ↦ ?_⟩
  simp only [mem_challengeReach_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and, hmem_height]

/-- A finite challenge room has a basis with exact transfinite reaches for the
ambient filtration. -/
theorem exists_challenge_basis_compatibleWithReach
    (hB : IsReducedPGroup p B)
    {F D : AddSubgroup B} (hD : Set.Finite (D : Set B))
    (hFD : F ≤ D) :
    ∃ (s : Set (challengeRoom p F D))
      (b : Basis s (ZMod p) (challengeRoom p F D)),
      Finite s ∧ ∃ r : s → Ordinal.{0},
        HeightRado.CompatibleWithReach b r (challengeReach p F D) := by
  have := challengeRoom_finiteDimensional p (F := F) hD
  obtain ⟨s, b, hs, hb⟩ := exists_basis_spans_antitone
    (challengeReach p F D) (challengeReach_antitone p F D)
    (challengeReach_zero_eq_top p F D)
  choose r hr using fun i ↦ exists_exact_challengeReach p hB hD hFD (b i) (b.ne_zero i)
  refine ⟨s, b, hs, r, fun β ↦ ?_⟩
  obtain ⟨I, hI⟩ := hb β
  obtain rfl : I = {i | β ≤ r i} := Set.ext fun i ↦ by
    rw [Set.mem_ofPred_eq, ← hr, ← hI, b.self_mem_span_image]
  exact hI.symm

end AmbientReachBasis

section LocalHeightCell

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F D : AddSubgroup B} {E : AddSubgroup A}

/-- A compatible local basis vector belongs to the challenge reach space at
its assigned ambient reach. -/
theorem challengeBasis_mem_reach
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    b i ∈ challengeReach p F D (r i) := by
  rw [hcompat (r i)]
  exact Submodule.subset_span ⟨i, le_refl (r i), rfl⟩

/-- Include the local reach space into the ambient concrete reachable
subspace.  This is the map through which the local selector kernel embeds in
the global selector kernel. -/
noncomputable def challengeReachToAmbient (β : Ordinal.{0}) :
    challengeReach p F D β →ₗ[ZMod p] reachableSubspace p F β where
  toFun q := ⟨((q : challengeRoom p F D) : room p F 0), q.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem challengeReachToAmbient_injective (β : Ordinal.{0}) :
    Function.Injective (challengeReachToAmbient p (F := F) (D := D) β) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

/-- The ambient reachable class represented by a local basis vector at its
own reach. -/
noncomputable def challengeSourceAtReach
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    reachableSpace p F 0 (r i) :=
  (reachableEquivSubspace p F (r i)).symm
    (challengeReachToAmbient p (F := F) (D := D) (r i)
      ⟨b i, challengeBasis_mem_reach p b r hcompat i⟩)

@[simp] theorem challengeSourceAtReach_toRoom
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    reachableToRoomZeroLinearMap p F (r i)
        (challengeSourceAtReach p b r hcompat i) =
      ((b i : challengeRoom p F D) : room p F 0) :=
  (congrArg Subtype.val ((reachableEquivSubspace p F (r i)).apply_symm_apply _) :)

/-- Forced target jump residue of a local basis vector. -/
noncomputable def challengeBasisJumpTarget
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) : jumpSpace p E (r i) :=
  jumpLinearMap p φ (hfloor (Order.succ (r i))) (hfloor (r i))
    (reachableToJumpLinearMap p F (r i)
      (challengeSourceAtReach p b r hcompat i))

/-- Choose a target reachable lift of the forced local jump residue. -/
noncomputable def challengeTargetAtReach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) : reachableSpace p E 0 (r i) :=
  Classical.choose (reachableToJumpLinearMap_surjective p E (r i)
    (challengeBasisJumpTarget p φ hfloor b r hcompat i))

theorem challengeTargetAtReach_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    reachableToJumpLinearMap p E (r i)
        (challengeTargetAtReach p φ hfloor b r hcompat i) =
      challengeBasisJumpTarget p φ hfloor b r hcompat i :=
  Classical.choose_spec (reachableToJumpLinearMap_surjective p E (r i)
    (challengeBasisJumpTarget p φ hfloor b r hcompat i))

/-- Restrict the source class from its own reach to an earlier level. -/
noncomputable def challengeSourceAtLevel
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) : reachableSpace p F 0 β :=
  reachableRestriction p F hβi
    (challengeSourceAtReach p b r hcompat i)

/-- Restrict the target lift from its own reach to an earlier level. -/
noncomputable def challengeTargetAtLevel
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) : reachableSpace p E 0 β :=
  reachableRestriction p E hβi
    (challengeTargetAtReach p φ hfloor b r hcompat i)

@[simp] theorem challengeSourceAtLevel_toRoom
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) :
    reachableToRoomZeroLinearMap p F β
        (challengeSourceAtLevel p b r hcompat hβi) =
      ((b i : challengeRoom p F D) : room p F 0) := by
  rw [challengeSourceAtLevel, reachableRestriction_toRoomZero,
    challengeSourceAtReach_toRoom]

/-- The forced residue equality is natural under restriction to any earlier
height. -/
theorem challengeTargetAtLevel_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) :
    reachableToJumpLinearMap p E β
        (challengeTargetAtLevel p φ hfloor b r hcompat hβi) =
      jumpLinearMap p φ (hfloor (Order.succ β)) (hfloor β)
        (reachableToJumpLinearMap p F β
          (challengeSourceAtLevel p b r hcompat hβi)) := by
  rw [challengeTargetAtLevel, reachableToJump_restriction, challengeTargetAtReach_residue,
    challengeSourceAtLevel, reachableToJump_restriction]
  exact jumpRestriction_jumpLinearMap p φ hfloor hβi _

/-- Feasible base map on the finite challenge room. -/
noncomputable def challengeHeightCellBaseMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) :
    challengeRoom p F D →ₗ[ZMod p] room p E 0 :=
  b.constr (ZMod p) (fun i ↦
    reachableToRoomZeroLinearMap p E (r i)
      (challengeTargetAtReach p φ hfloor b r hcompat i))

@[simp] theorem challengeHeightCellBaseMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    challengeHeightCellBaseMap p φ hfloor b r hcompat (b i) =
      reachableToRoomZeroLinearMap p E (r i)
        (challengeTargetAtReach p φ hfloor b r hcompat i) :=
  b.constr_basis (ZMod p) _ i

theorem challengeHeightCellBaseMap_basis_mem_reachable
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (i : ι) :
    challengeHeightCellBaseMap p φ hfloor b r hcompat (b i) ∈
      reachableSubspace p E (r i) := by
  rw [challengeHeightCellBaseMap_basis]
  exact ⟨challengeTargetAtReach p φ hfloor b r hcompat i, rfl⟩

/-- All-vector feasibility for the local base map. -/
theorem challengeHeightCellBaseMap_mem_reachable
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0})
    (q : challengeRoom p F D) (hq : q ∈ challengeReach p F D β) :
    challengeHeightCellBaseMap p φ hfloor b r hcompat q ∈
      reachableSubspace p E β :=
  HeightRado.map_mem_of_compatible
    (challengeHeightCellBaseMap p φ hfloor b r hcompat)
    (challengeReach p F D) (reachableSubspace p E) b r hcompat
    (fun _ _ h ↦ reachableSubspace_antitone p E h)
    (challengeHeightCellBaseMap_basis_mem_reachable
      p φ hfloor b r hcompat) β q hq

/-- Restrict the local feasible map to a challenge reach space. -/
noncomputable def challengeHeightCellReachMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0}) :
    challengeReach p F D β →ₗ[ZMod p] reachableSpace p E 0 β :=
  (reachableEquivSubspace p E β).symm.toLinearMap.comp
    (((challengeHeightCellBaseMap p φ hfloor b r hcompat).domRestrict
      (challengeReach p F D β)).codRestrict
        (reachableSubspace p E β)
        (fun q ↦ challengeHeightCellBaseMap_mem_reachable
          p φ hfloor b r hcompat β
          (q : challengeRoom p F D) q.property))

/-- Jump residue of the local feasible map. -/
noncomputable def challengeHeightCellJumpMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0}) :
    challengeReach p F D β →ₗ[ZMod p] jumpSpace p E β :=
  (reachableToJumpLinearMap p E β).comp
    (challengeHeightCellReachMap p φ hfloor b r hcompat β)

/-- The ambient selector restricted to the local challenge reach space. -/
noncomputable def challengeSelectorMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (β : Ordinal.{0}) :
    challengeReach p F D β →ₗ[ZMod p] jumpSpace p E β :=
  (KernelRoom.selectorResidueMap p φ
      (hfloor (Order.succ β)) (hfloor β)).comp
    ((reachableEquivSubspace p F β).symm.toLinearMap.comp
      (challengeReachToAmbient p (F := F) (D := D) β))

/-- At an earlier level, the reachable representative of a local basis value
is the restricted target lift chosen at the vector's own reach. -/
theorem challengeHeightCellReachMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) :
    challengeHeightCellReachMap p φ hfloor b r hcompat β
        ⟨b i, challengeReach_antitone p F D hβi
          (challengeBasis_mem_reach p b r hcompat i)⟩ =
      challengeTargetAtLevel p φ hfloor b r hcompat hβi := by
  apply reachableToRoomZeroLinearMap_injective p E β
  simp [challengeHeightCellReachMap, challengeTargetAtLevel, reachableRestriction_toRoomZero]
  exact challengeHeightCellBaseMap_basis p φ hfloor b r hcompat i

/-- Transporting the concrete local basis vector back through the ambient
reachable equivalence gives its restricted source class. -/
theorem challengeSourceEquiv_symm_basis
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) :
    (reachableEquivSubspace p F β).symm
        (challengeReachToAmbient p (F := F) (D := D) β
          ⟨b i, challengeReach_antitone p F D hβi
            (challengeBasis_mem_reach p b r hcompat i)⟩) =
      challengeSourceAtLevel p b r hcompat hβi := by
  apply reachableToRoomZeroLinearMap_injective p F β
  rw [reachableEquivSubspace_symm_toRoomZero, challengeSourceAtLevel_toRoom]
  rfl

/-- The local jump map and restricted ambient selector agree on every basis
vector present at the level. -/
theorem challengeHeightCellJumpMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) {β : Ordinal.{0}} {i : ι}
    (hβi : β ≤ r i) :
    challengeHeightCellJumpMap p φ hfloor b r hcompat β
        ⟨b i, challengeReach_antitone p F D hβi
          (challengeBasis_mem_reach p b r hcompat i)⟩ =
      challengeSelectorMap p φ hfloor (D := D) β
        ⟨b i, challengeReach_antitone p F D hβi
          (challengeBasis_mem_reach p b r hcompat i)⟩ := by
  rw [challengeHeightCellJumpMap.eq_def, LinearMap.comp_apply, challengeHeightCellReachMap_basis,
    challengeSelectorMap.eq_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    challengeSourceEquiv_symm_basis]
  exact challengeTargetAtLevel_residue p φ hfloor b r hcompat hβi

/-- The local feasible map has exactly the restricted ambient selector residue
at every height. -/
theorem challengeHeightCellJumpMap_eq_selectorMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0}) :
    challengeHeightCellJumpMap p φ hfloor b r hcompat β =
      challengeSelectorMap p φ hfloor (D := D) β := by
  refine LinearMap.eqLocus_eq_top.mp
    (Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_)
  rw [Submodule.map_subtype_top]
  refine (Submodule.map_subtype_le _ _).antisymm
    ((hcompat β).trans_le (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨_, challengeHeightCellJumpMap_basis p φ hfloor b r hcompat hi, rfl⟩

/-- The kernel of the local affine residue is the kernel of the local jump
map. -/
theorem ker_challengeResidue_eq_ker_jump
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0}) :
    LinearMap.ker (HeightRado.residueMap
      (challengeHeightCellBaseMap p φ hfloor b r hcompat)
      (challengeReach p F D) (roomSubspace p E) β) =
      LinearMap.ker
        (challengeHeightCellJumpMap p φ hfloor b r hcompat β) := by
  ext q
  rw [LinearMap.mem_ker, LinearMap.mem_ker, challengeHeightCellJumpMap.eq_def,
    LinearMap.comp_apply, ← reachableToRoomZero_mem_roomSubspace_iff]
  exact (Submodule.Quotient.mk_eq_zero _).trans (by
    simp [challengeHeightCellReachMap]
    exact Iff.rfl)

/-- Send a vector in the local selector kernel to the same ambient reachable
class in the global selector kernel. -/
noncomputable def challengeKernelToGlobal
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (β : Ordinal.{0}) :
    LinearMap.ker (challengeSelectorMap p φ hfloor (D := D) β) →ₗ[ZMod p]
      LinearMap.ker (KernelRoom.selectorResidueMap p φ
        (hfloor (Order.succ β)) (hfloor β)) where
  toFun q :=
    ⟨(reachableEquivSubspace p F β).symm
      (challengeReachToAmbient p (F := F) (D := D) β
        (q : challengeReach p F D β)), q.property⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

theorem challengeKernelToGlobal_injective
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (β : Ordinal.{0}) :
    Function.Injective
      (challengeKernelToGlobal p φ hfloor (D := D) β) := fun _ _ h ↦
  Subtype.ext <| challengeReachToAmbient_injective p β <|
    (reachableEquivSubspace p F β).symm.injective (congrArg Subtype.val h)

/-- The local affine residue kernel injects into the global selector kernel.
Consequently the global `K_β` inequality pays every finite challenge without
any finiteness assumption on the ambient target. -/
theorem challengeResidueKernel_rank_le_global
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D)) (β : Ordinal.{0}) :
    Module.rank (ZMod p)
        (LinearMap.ker (HeightRado.residueMap
          (challengeHeightCellBaseMap p φ hfloor b r hcompat)
          (challengeReach p F D) (roomSubspace p E) β)) ≤
      Module.rank (ZMod p)
        (LinearMap.ker (KernelRoom.selectorResidueMap p φ
          (hfloor (Order.succ β)) (hfloor β))) := by
  rw [ker_challengeResidue_eq_ker_jump, challengeHeightCellJumpMap_eq_selectorMap]
  exact (challengeKernelToGlobal p φ hfloor (D := D) β).rank_le_of_injective
    (challengeKernelToGlobal_injective p φ hfloor (D := D) β)

/-- **Finite local height-cell selection from the ambient `K_β` budget.**
This is the quantitative seam needed by the finite embedding theorem: only the
challenge room is finite-dimensional, while target room directions may be
arbitrarily large. -/
theorem hasInjectiveChallengeHeightCellSelection_of_reach_budget
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (challengeRoom p F D)]
    (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D))
    (hbudget : ∀ i : ι,
      Survival.KernelRoomBudgetAt p φ (r i)
        (hfloor (Order.succ (r i))) (hfloor (r i))) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess
        (challengeHeightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r) := by
  apply HeightRado.hasInjectiveRealization_affineAccess_of_rank_reach_budget
    (challengeHeightCellBaseMap p φ hfloor b r hcompat)
    (challengeReach p F D) (roomSubspace p E) b r hcompat
  intro i
  rw [roomSubspace_rank]
  exact (challengeResidueKernel_rank_le_global
    p φ hfloor b r hcompat (r i)).trans
      ((Survival.KernelRoomBudgetAt.iff_selectorKernelRank_le
        p φ (r i) (hfloor (Order.succ (r i))) (hfloor (r i))).mp
          (hbudget i))

/-- The all-height budget is a convenient wrapper around the exact
finite-range interface above. -/
theorem hasInjectiveChallengeHeightCellSelection_of_budget
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (challengeRoom p F D)]
    (b : Basis ι (ZMod p) (challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (challengeReach p F D))
    (hbudget : ∀ β : Ordinal.{0},
      Survival.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess
        (challengeHeightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r) :=
  hasInjectiveChallengeHeightCellSelection_of_reach_budget p φ hfloor b r hcompat
    fun i ↦ hbudget (r i)

end LocalHeightCell

end FiniteChallenge
