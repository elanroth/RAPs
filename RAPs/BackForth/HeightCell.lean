/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.KernelRoom

/-!
# The base map for the Rado step of the odd case

In the middle case of the odd sufficiency argument, an isomorphism `φ : F → E` between
subgroups `F ≤ B` and `E ≤ A` that does not lower heights is extended to elements of order `p`
all at once, by Rado's theorem. This file constructs the linear map `Φ` that the paper uses for
that step and proves the properties of `Φ` that Rado's theorem needs.

The source is `Q = P(B) / (F ∩ P(B))`, the room `R_0(B, F)`, filtered by the reach subspaces
`X_β`: the classes `[x]` with `x + f ∈ B_β` for some `f ∈ F` (the image of the reachable space
`C_{B,F}(0, β) = (P(B) ∩ (F + B_β)) / (F ∩ P(B))`). The target is `Z = P(A) / (E ∩ P(A))`, with
the subspaces `Z_β` given by the image of `P_β(A)`. Fix a basis `(b_i)` of `Q` compatible with the
reach filtration, `b_i` of reach `r_i`. Writing `b_i = [e + z]` with `e ∈ F` and `z ∈ B_{r_i}`,
the map `π_{r_i}` sends `b_i` to the class of `p e` in the jump space `S_{r_i}(B, F)`; the jump map
`φ̄_{r_i}` carries it to `S_{r_i}(A, E)`, and since the reachable space `C_{A,E}(0, r_i)` maps onto
that jump space, it lifts to a class `w_i ∈ Z` of reach at least `r_i`. The base map `Φ` sends
`b_i` to `w_i`. The legal values for `b_i` are then the affine subspace `Φ(b_i) + Z_{r_i}`.

The main facts are that `Φ` maps `X_β` into the reachable subspace of `Z` at `β`, and that the
kernel of the residue map `X_β → Z / Z_β` induced by `Φ` has the same dimension as the kernel of
the selector map `χ_β = φ̄_β ∘ π_β : C_{B,F}(0, β) → S_β(A, E)`. By the room–kernel identity
`dim ker χ_β = dim R_β(B, F) + dim ker φ̄_β`, the room–kernel inequality of the odd condition is
then exactly the hypothesis of the height-filtered Rado theorem of `RAPs.BackForth.HeightRado`.

## Main definitions

* `HeightCell.heightCellBaseMap`: the base map `Φ : Q → Z`.
* `HeightCell.heightCellJumpMap`: the jump residue `X_β → S_β(A, E)` of `Φ`.
* `HeightCell.selectorSubspaceMap`: the selector map `χ_β`, on the subspace `X_β`.

## Main statements

* `HeightCell.heightCellBaseMap_mem_reachable`: `Φ` maps `X_β` into the reach subspace of `Z`
  at `β`, for every `β`.
* `HeightCell.heightCellJumpMap_eq_selectorSubspaceMap`: on `X_β`, the jump residue of `Φ` is
  `χ_β`.
* `HeightCell.heightCellBaseMap_residueKernel_rank`: the kernel of the residue map of `Φ` at `β`
  has the dimension of `ker χ_β`.
* `HeightCell.hasInjectiveRealization`, `HeightCell.hasInjectiveHeightCellSelection_of_budget`:
  under the room–kernel inequality, the values of the basis vectors can be chosen from their
  affine sets so that they are linearly independent.

## References

* R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford 13 (1942), 83–89.
-/

noncomputable section

open Module Ordinal

universe u v

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

namespace HeightCell

variable {F : AddSubgroup B} {E : AddSubgroup A}

/-- A basis vector compatible with the reach filtration lies in the reach subspace `X_{r_i}` at its
own reach. -/
theorem basis_mem_reachable
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : b i ∈ reachableSubspace p F (r i) := by
  rw [hcompat (r i)]
  exact Submodule.subset_span ⟨i, le_refl (r i), rfl⟩

/-- The basis vector `b_i`, as a class of the reachable space `C_{B,F}(0, r_i)`. -/
noncomputable def sourceAtReach
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : reachableSpace p F 0 (r i) :=
  (reachableEquivSubspace p F (r i)).symm
    ⟨b i, basis_mem_reachable p b r hcompat i⟩

/-- The class `sourceAtReach` is `b_i` in the room `R_0(B, F)`. -/
@[simp] theorem sourceAtReach_toRoom
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    reachableToRoomZeroLinearMap p F (r i)
        (sourceAtReach p b r hcompat i) = b i :=
  reachableEquivSubspace_symm_toRoomZero p F (r i) _

/-- The jump class `φ̄_{r_i}(π_{r_i}(b_i)) ∈ S_{r_i}(A, E)` that the value of `b_i` must
realize. -/
noncomputable def basisJumpTarget
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : jumpSpace p E (r i) :=
  jumpLinearMap p φ (hfloor (Order.succ (r i))) (hfloor (r i))
    (reachableToJumpLinearMap p F (r i) (sourceAtReach p b r hcompat i))

/-- A chosen class of the reachable space `C_{A,E}(0, r_i)` whose jump class is `basisJumpTarget`.
It exists because the reachable space maps onto the jump space. -/
noncomputable def targetAtReach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : reachableSpace p E 0 (r i) :=
  Classical.choose
    (reachableToJumpLinearMap_surjective p E (r i)
      (basisJumpTarget p φ hfloor b r hcompat i))

/-- The class `targetAtReach` has the prescribed jump class. -/
theorem targetAtReach_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    reachableToJumpLinearMap p E (r i)
        (targetAtReach p φ hfloor b r hcompat i) =
      basisJumpTarget p φ hfloor b r hcompat i :=
  Classical.choose_spec
    (reachableToJumpLinearMap_surjective p E (r i)
      (basisJumpTarget p φ hfloor b r hcompat i))

/-- The class of `b_i` in the reachable space `C_{B,F}(0, β)` at a level `β ≤ r_i`. -/
noncomputable def sourceAtLevel
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    reachableSpace p F 0 β :=
  reachableRestriction p F hβi (sourceAtReach p b r hcompat i)

/-- The class `targetAtReach` in the reachable space `C_{A,E}(0, β)` at a level `β ≤ r_i`. -/
noncomputable def targetAtLevel
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    reachableSpace p E 0 β :=
  reachableRestriction p E hβi
    (targetAtReach p φ hfloor b r hcompat i)

/-- The class `sourceAtLevel` is `b_i` in the room `R_0(B, F)`. -/
@[simp] theorem sourceAtLevel_toRoom
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    reachableToRoomZeroLinearMap p F β
        (sourceAtLevel p b r hcompat hβi) = b i := by
  rw [sourceAtLevel, reachableRestriction_toRoomZero,
    sourceAtReach_toRoom]

/-- At every level `β ≤ r_i`, the jump class of `targetAtLevel` is the image under `φ̄_β` of the
jump class of `b_i`. -/
theorem targetAtLevel_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    reachableToJumpLinearMap p E β
        (targetAtLevel p φ hfloor b r hcompat hβi) =
      jumpLinearMap p φ (hfloor (Order.succ β)) (hfloor β)
        (reachableToJumpLinearMap p F β
          (sourceAtLevel p b r hcompat hβi)) := by
  rw [targetAtLevel, reachableToJump_restriction, targetAtReach_residue, basisJumpTarget,
    jumpRestriction_jumpLinearMap p φ hfloor hβi, sourceAtLevel, reachableToJump_restriction]

/-- The base map `Φ : R_0(B, F) → R_0(A, E)`: the linear map sending `b_i` to the image of
`targetAtReach` in `R_0(A, E)`. -/
noncomputable def heightCellBaseMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F)) :
    room p F 0 →ₗ[ZMod p] room p E 0 :=
  b.constr (ZMod p) (fun i =>
    reachableToRoomZeroLinearMap p E (r i)
      (targetAtReach p φ hfloor b r hcompat i))

/-- The value of `Φ` on the basis vector `b_i`. -/
@[simp] theorem heightCellBaseMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    heightCellBaseMap p φ hfloor b r hcompat (b i) =
      reachableToRoomZeroLinearMap p E (r i)
        (targetAtReach p φ hfloor b r hcompat i) :=
  b.constr_basis (ZMod p) _ i

/-- `Φ(b_i)` lies in the reach subspace of `R_0(A, E)` at `r_i`. -/
theorem heightCellBaseMap_basis_mem_reachable
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    heightCellBaseMap p φ hfloor b r hcompat (b i) ∈
      reachableSubspace p E (r i) :=
  ⟨_, (heightCellBaseMap_basis p φ hfloor b r hcompat i).symm⟩

/-- For every `β`, the base map `Φ` sends the reach subspace `X_β` of `R_0(B, F)` into the reach
subspace of `R_0(A, E)` at `β`: every class of reach at least `β` gets a value of reach at least
`β`. -/
theorem heightCellBaseMap_mem_reachable
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) (q : room p F 0)
    (hq : q ∈ reachableSubspace p F β) :
    heightCellBaseMap p φ hfloor b r hcompat q ∈
      reachableSubspace p E β :=
  HeightRado.map_mem_of_compatible
    (heightCellBaseMap p φ hfloor b r hcompat)
    (reachableSubspace p F) (reachableSubspace p E) b r hcompat
    (fun _ _ h => reachableSubspace_antitone p E h)
    (heightCellBaseMap_basis_mem_reachable p φ hfloor b r hcompat)
    β q hq

/-- The restriction of `Φ` to `X_β`, with values in the reachable space `C_{A,E}(0, β)`. -/
noncomputable def heightCellReachMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) :
    reachableSubspace p F β →ₗ[ZMod p] reachableSpace p E 0 β :=
  (reachableEquivSubspace p E β).symm.toLinearMap.comp
    (((heightCellBaseMap p φ hfloor b r hcompat).domRestrict
      (reachableSubspace p F β)).codRestrict
        (reachableSubspace p E β)
        (fun q => heightCellBaseMap_mem_reachable p φ hfloor b r hcompat
          β (q : room p F 0) q.property))

/-- The jump residue of `Φ` at `β`: the restriction of `Φ` to `X_β` followed by the map
`C_{A,E}(0, β) → S_β(A, E)`. -/
noncomputable def heightCellJumpMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) :
    reachableSubspace p F β →ₗ[ZMod p] jumpSpace p E β :=
  (reachableToJumpLinearMap p E β).comp
    (heightCellReachMap p φ hfloor b r hcompat β)

/-- The selector map `χ_β = φ̄_β ∘ π_β`, regarded as a map on the subspace `X_β` of
`R_0(B, F)`. -/
noncomputable def selectorSubspaceMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (β : Ordinal.{0}) :
    reachableSubspace p F β →ₗ[ZMod p] jumpSpace p E β :=
  (KernelRoom.selectorResidueMap p φ
    (hfloor (Order.succ β)) (hfloor β)).comp
      (reachableEquivSubspace p F β).symm.toLinearMap

/-- For `β ≤ r_i`, the restriction of `Φ` to `X_β` sends `b_i` to `targetAtLevel`. -/
theorem heightCellReachMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    heightCellReachMap p φ hfloor b r hcompat β
        ⟨b i, reachableSubspace_antitone p F hβi
          (basis_mem_reachable p b r hcompat i)⟩ =
      targetAtLevel p φ hfloor b r hcompat hβi := by
  apply reachableToRoomZeroLinearMap_injective p E β
  simp only [heightCellReachMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    reachableEquivSubspace_symm_toRoomZero, targetAtLevel, reachableRestriction_toRoomZero]
  exact heightCellBaseMap_basis p φ hfloor b r hcompat i

/-- For `β ≤ r_i`, the class of `b_i` in `C_{B,F}(0, β)` is `sourceAtLevel`. -/
theorem sourceEquiv_symm_basis
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    (reachableEquivSubspace p F β).symm
        ⟨b i, reachableSubspace_antitone p F hβi
          (basis_mem_reachable p b r hcompat i)⟩ =
      sourceAtLevel p b r hcompat hβi := by
  apply reachableToRoomZeroLinearMap_injective p F β
  rw [reachableEquivSubspace_symm_toRoomZero, sourceAtLevel_toRoom]

/-- The jump residue of `Φ` and the selector map `χ_β` agree on every basis vector `b_i` with
`β ≤ r_i`. -/
theorem heightCellJumpMap_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    {β : Ordinal.{0}} {i : ι} (hβi : β ≤ r i) :
    heightCellJumpMap p φ hfloor b r hcompat β
        ⟨b i, reachableSubspace_antitone p F hβi
          (basis_mem_reachable p b r hcompat i)⟩ =
      selectorSubspaceMap p φ hfloor β
        ⟨b i, reachableSubspace_antitone p F hβi
          (basis_mem_reachable p b r hcompat i)⟩ := by
  rw [heightCellJumpMap, LinearMap.comp_apply, heightCellReachMap_basis,
    selectorSubspaceMap, LinearMap.comp_apply, LinearEquiv.coe_coe, sourceEquiv_symm_basis]
  exact targetAtLevel_residue p φ hfloor b r hcompat hβi

/-- On `X_β`, the jump residue of the base map `Φ` is the selector map `χ_β = φ̄_β ∘ π_β`.
Since the basis is compatible with the reach filtration, `X_β` is spanned by the `b_i` with
`r_i ≥ β`, on which the two maps agree. -/
theorem heightCellJumpMap_eq_selectorSubspaceMap
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) :
    heightCellJumpMap p φ hfloor b r hcompat β =
      selectorSubspaceMap p φ hfloor β := by
  refine LinearMap.ext fun ⟨q, hq⟩ ↦ ?_
  have mem : ∀ x ∈ Submodule.span (ZMod p) (b '' {i | β ≤ r i}),
      x ∈ reachableSubspace p F β :=
    fun x hx ↦ (hcompat β).symm ▸ hx
  have hqS := hq
  rw [hcompat β] at hqS
  induction hqS using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact heightCellJumpMap_basis p φ hfloor b r hcompat hi
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy ihx ihy =>
    convert congrArg₂ (· + ·) (ihx (mem x hx)) (ihy (mem y hy)) using 1 <;>
      exact map_add _ (⟨x, mem x hx⟩ : reachableSubspace p F β) ⟨y, mem y hy⟩
  | smul a x hx ihx =>
    convert congrArg (a • ·) (ihx (mem x hx)) using 1 <;>
      exact map_smul _ a (⟨x, mem x hx⟩ : reachableSubspace p F β)

/-- The kernel of the residue map `X_β → R_0(A, E) / Z_β` induced by `Φ` is the kernel of the
jump residue of `Φ` at `β`, since `Z_β` is the kernel of `C_{A,E}(0, β) → S_β(A, E)`. -/
theorem ker_heightCellResidue_eq_ker_heightCellJump
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) :
    LinearMap.ker (HeightRado.residueMap
      (heightCellBaseMap p φ hfloor b r hcompat)
      (reachableSubspace p F) (roomSubspace p E) β) =
      LinearMap.ker (heightCellJumpMap p φ hfloor b r hcompat β) := by
  ext q
  rw [LinearMap.mem_ker, LinearMap.mem_ker, heightCellJumpMap, LinearMap.comp_apply,
    ← reachableToRoomZero_mem_roomSubspace_iff]
  simp only [HeightRado.residueMap, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.domRestrict_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    heightCellReachMap, LinearEquiv.coe_coe, reachableEquivSubspace_symm_toRoomZero]
  exact Iff.rfl

/-- The kernel of the residue map `X_β → R_0(A, E) / Z_β` induced by `Φ` has the dimension of
`ker χ_β`. In the paper's odd middle case, this is the identification of the kernel of the
residue map with `T_β = ker Δ_β`. -/
theorem heightCellBaseMap_residueKernel_rank
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (β : Ordinal.{0}) :
    Module.rank (ZMod p)
        (LinearMap.ker (HeightRado.residueMap
          (heightCellBaseMap p φ hfloor b r hcompat)
          (reachableSubspace p F) (roomSubspace p E) β)) =
      Module.rank (ZMod p)
        (LinearMap.ker (KernelRoom.selectorResidueMap p φ
          (hfloor (Order.succ β)) (hfloor β))) := by
  rw [ker_heightCellResidue_eq_ker_heightCellJump, heightCellJumpMap_eq_selectorSubspaceMap,
    selectorSubspaceMap, KernelRoom.rank_ker_comp_of_surjective p
      (reachableEquivSubspace p F β).symm.toLinearMap _
      (reachableEquivSubspace p F β).symm.surjective,
    LinearMap.ker_eq_bot.mpr (reachableEquivSubspace p F β).symm.injective]
  simp

/-- **The Rado step of the odd middle case.** Let `R_0(B, F)` and `R_0(A, E)` be finite-dimensional
and let `(b_i)` be a finite basis compatible with the reach filtration. If
`dim ker χ_β ≤ dim R_β(A, E)` for every `β`, the values of the `b_i` can be chosen from their
affine sets `Φ(b_i) + Z_{r_i}` so that they are linearly independent. -/
theorem hasInjectiveRealization
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (room p F 0)]
    [FiniteDimensional (ZMod p) (room p E 0)]
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (hbudget : ∀ β : Ordinal.{0},
      Module.rank (ZMod p)
          (LinearMap.ker (KernelRoom.selectorResidueMap p φ
            (hfloor (Order.succ β)) (hfloor β))) ≤
        roomInvariant p E β) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess
        (heightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r) :=
  KernelRoom.hasInjectiveRealization p φ hfloor
    (heightCellBaseMap p φ hfloor b r hcompat) b r hcompat
    (heightCellBaseMap_residueKernel_rank p φ hfloor b r hcompat)
    hbudget

/-- The Rado step of the odd middle case, from the room–kernel inequality
`dim R_β(B, F) + dim ker φ̄_β ≤ dim R_β(A, E)` at every `β`. -/
theorem hasInjectiveHeightCellSelection_of_budget
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (room p F 0)]
    [FiniteDimensional (ZMod p) (room p E 0)]
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess
        (heightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r) :=
  hasInjectiveRealization p φ hfloor b r hcompat fun β ↦
    (KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le
      p φ β (hfloor (Order.succ β)) (hfloor β)).mp (hbudget β)

end HeightCell
