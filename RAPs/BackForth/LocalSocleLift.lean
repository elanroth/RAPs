/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.FiniteChallenge

/-!
# Lifting a room map to the socle of a finite challenge

This is the version of `RAPs.BackForth.SocleLift` used when answering a finite challenge. Let
`φ : F → E` be a homomorphism between subgroups `F ≤ B` and `E ≤ A` that does not lower heights,
and let `D ≤ B` be a subgroup (the challenge). Only the elements of order `p` in `D` need new
images, so the source room `R_{B,F}(0) = P(B)/(F ∩ P(B))` is replaced by the challenge room
`V`, the image of `D ∩ P(B)` in it; this is the space `V` of Step 1 of the odd middle case of the
main theorem. Heights are still those of the ambient groups `B` and `A`.

Given a linear map `L : V → R_{A,E}(0)` taking each vector `b i` of a reach-compatible
basis into its access set `Φ₀(b i) + Z_{r i}` (with `Φ₀` the base map of
`FiniteChallenge.challengeHeightCellBaseMap`), the file constructs a linear map
`Φ : D ∩ P(B) → P(A)` that agrees with `φ` on `F ∩ D ∩ P(B)`, induces `L`, satisfies every marked
height equation (`x - e ∈ B_β` with `e ∈ F` implies `Φ x - φ e ∈ A_β`), and is injective when
`φ` and `L` are. The construction is the one of `RAPs.BackForth.SocleLift`: representatives of the basis
vectors with anchors in `F` on the source side, height-valid representatives of their images on
the target side, and a correction of an arbitrary extension of `φ`.

## Main definitions

* `challengeDenominator p`: `F ∩ D ∩ P(B)`, the kernel of `D ∩ P(B) → V`.
* `challengeMarkedSocleMap p φ`: the restriction of `φ` to `F ∩ D ∩ P(B)`.
* `sourceSocleSection`, `targetSocleSection`: the source and target sections built from a
  reach-compatible basis of `V`.
* `IsChallengeMarkedHeightFloor p φ Φ`: the marked height equations for `Φ : D ∩ P(B) → P(A)`.

## Main statements

* `exists_heightCompatible_challengeSocle_lift`: the height-compatible lift of an affine
  selector.
* `challengeSocleLift_injective`: the lift is injective when `φ` and `L` are.
* `exists_injective_heightCompatible_challengeSocle_lift_of_reach_budget`: from the room–kernel
  budget at the reaches of the basis vectors, an injective selector and an injective,
  height-compatible lift.
-/

noncomputable section

open Module Ordinal

universe u v

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

namespace LocalSocleLift

variable {F D : AddSubgroup B} {E : AddSubgroup A}
variable {ι : Type v}

/-- The **challenge denominator** `F ∩ D ∩ P(B)`: the elements of order `p` of the challenge
that are already in the domain of `φ`. -/
noncomputable def challengeDenominator :
    Submodule (ZMod p) (FiniteChallenge.challengeSocle p D) :=
  (roomSubmodule p F 0).comap
    (FiniteChallenge.challengeSocle p D).subtype

/-- The inclusion of `F ∩ D ∩ P(B)` into `F ∩ P(B)`. -/
noncomputable def challengeDenominatorToMarked :
    challengeDenominator p (F := F) (D := D) →ₗ[ZMod p]
      roomSubmodule p F 0 where
  toFun x := ⟨((x : FiniteChallenge.challengeSocle p D) :
    pSocleAt p 0 (G := B)), x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction of `φ` to `F ∩ D ∩ P(B)`, as a linear map to `P(A)`. -/
noncomputable def challengeMarkedSocleMap (φ : F →+ E) :
    challengeDenominator p (F := F) (D := D) →ₗ[ZMod p]
      pSocleAt p 0 (G := A) :=
  (SocleLift.markedSocleMap p φ).comp
    (challengeDenominatorToMarked p (F := F) (D := D))

/-- A chosen representative `x_i ∈ D ∩ P(B)` of the basis vector `b i` of the challenge room. -/
noncomputable def sourceBasisSocle
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (i : ι) : FiniteChallenge.challengeSocle p D :=
  Classical.choose
    (FiniteChallenge.challengeQuotientMap_surjective p F D (b i))

@[simp] theorem sourceBasisSocle_quotient
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (i : ι) :
    FiniteChallenge.challengeQuotientMap p F D
        (sourceBasisSocle p b i) = b i :=
  Classical.choose_spec
    (FiniteChallenge.challengeQuotientMap_surjective p F D (b i))

/-- An anchor `e_i ∈ F` of `x_i` at its reach: `x_i - e_i ∈ B_{r i}`. -/
noncomputable def sourceBasisAnchor
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D)) (i : ι) : F :=
  Classical.choose
    ((FiniteChallenge.mem_challengeReach_iff p
      (sourceBasisSocle p b i) (r i)).mp (by
        rw [sourceBasisSocle_quotient]
        exact FiniteChallenge.challengeBasis_mem_reach
          p b r hcompat i))

/-- The source representative and its anchor differ by an element of `B_{r i}`. -/
theorem sourceBasisSocle_sub_anchor_mem
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D)) (i : ι) :
    (sourceBasisSocle p b i : B) -
        (sourceBasisAnchor p b r hcompat i : B) ∈
      ulmSubgroup p (r i) (G := B) :=
  Classical.choose_spec
    ((FiniteChallenge.mem_challengeReach_iff p
      (sourceBasisSocle p b i) (r i)).mp (by
        rw [sourceBasisSocle_quotient]
        exact FiniteChallenge.challengeBasis_mem_reach
          p b r hcompat i))

/-- `x_i` as an element of `P(B) ∩ (F + B_{r i})`, the numerator of the reachable space. -/
noncomputable def sourceBasisNum
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D)) (i : ι) :
    reachableNum p F 0 (r i) :=
  ⟨(sourceBasisSocle p b i : B),
    ⟨((sourceBasisSocle p b i :
      FiniteChallenge.challengeSocle p D) :
        pSocleAt p 0 (G := B)).property,
      (AddSubgroup.mem_sup).mpr
        ⟨(sourceBasisAnchor p b r hcompat i : B),
          (sourceBasisAnchor p b r hcompat i).property,
          (sourceBasisSocle p b i : B) -
            (sourceBasisAnchor p b r hcompat i : B),
          sourceBasisSocle_sub_anchor_mem p b r hcompat i, by abel⟩⟩⟩

/-- `x_i` represents the class of `b i` in the reachable space at its reach. -/
theorem sourceBasisNum_mk_eq_sourceAtReach
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D)) (i : ι) :
    (reachableDenSubmodule p F 0 (r i)).mkQ
        (sourceBasisNum p b r hcompat i) =
      FiniteChallenge.challengeSourceAtReach p b r hcompat i := by
  apply reachableToRoomZeroLinearMap_injective p F (r i)
  rw [reachableToRoomZeroLinearMap_mk,
    FiniteChallenge.challengeSourceAtReach_toRoom]
  exact congrArg Subtype.val (sourceBasisSocle_quotient p b i)

/-- `L(b i)` lies in the access set `Φ₀(b i) + Z_{r i}`; this is a chosen element of the room
`R_{A,E}(r i)` whose image in `R_{A,E}(0)` is `L(b i) - Φ₀(b i)`. -/
noncomputable def accessRoomWitness
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) : room p E (r i) :=
  Classical.choose (haccess i)

theorem accessRoomWitness_toRoomZero
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) :
    roomToRoomZeroLinearMap p E (r i)
        (accessRoomWitness p φ hfloor b r hcompat L haccess i) =
      L (b i) - FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat (b i) :=
  Classical.choose_spec (haccess i)

/-- The target class for `b i` in the reachable space at level `r i`: the lift of the forced
jump residue used by the base map `Φ₀`, corrected by the room element `accessRoomWitness`. -/
noncomputable def targetBasisReach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) : reachableSpace p E 0 (r i) :=
  FiniteChallenge.challengeTargetAtReach p φ hfloor b r hcompat i +
    roomToReachableLinearMap p E (r i)
      (accessRoomWitness p φ hfloor b r hcompat L haccess i)

/-- The target class for `b i` maps to `L(b i)` in `R_{A,E}(0)`. -/
theorem targetBasisReach_toRoomZero
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) :
    reachableToRoomZeroLinearMap p E (r i)
        (targetBasisReach p φ hfloor b r hcompat L haccess i) = L (b i) := by
  rw [targetBasisReach, map_add, ← FiniteChallenge.challengeHeightCellBaseMap_basis]
  exact (congrArg (_ + ·) (accessRoomWitness_toRoomZero p φ hfloor b r hcompat L haccess i)).trans
    (add_sub_cancel _ _)

/-- The target class for `b i` has the jump residue forced by `φ`. -/
theorem targetBasisReach_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) :
    reachableToJumpLinearMap p E (r i)
        (targetBasisReach p φ hfloor b r hcompat L haccess i) =
      jumpLinearMap p φ (hfloor (Order.succ (r i))) (hfloor (r i))
        (reachableToJumpLinearMap p F (r i)
          ((reachableDenSubmodule p F 0 (r i)).mkQ
            (sourceBasisNum p b r hcompat i))) := by
  rw [targetBasisReach, map_add, reachableToJump_roomToReachable_zero,
    add_zero, sourceBasisNum_mk_eq_sourceAtReach]
  exact FiniteChallenge.challengeTargetAtReach_residue
    p φ hfloor b r hcompat i

/-- The target representative `y_i ∈ P(A)` of `L(b i)`, chosen with `y_i - φ e_i ∈ A_{r i}`. -/
noncomputable def targetBasisSocle
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) : pSocleAt p 0 (G := A) :=
  Classical.choose (SocleLift.exists_heightValid_representative
    p φ hfloor (r i) (sourceBasisNum p b r hcompat i)
    (sourceBasisAnchor p b r hcompat i)
    (sourceBasisSocle_sub_anchor_mem p b r hcompat i)
    (targetBasisReach p φ hfloor b r hcompat L haccess i)
    (targetBasisReach_residue p φ hfloor b r hcompat L haccess i))

/-- `y_i` lies in the class `L(b i)` and satisfies `y_i - φ e_i ∈ A_{r i}`. -/
theorem targetBasisSocle_spec
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) :
    (roomSubmodule p E 0).mkQ
        (targetBasisSocle p φ hfloor b r hcompat L haccess i) = L (b i) ∧
      (targetBasisSocle p φ hfloor b r hcompat L haccess i : A) -
          (φ (sourceBasisAnchor p b r hcompat i) : A) ∈
        ulmSubgroup p (r i) :=
  (Classical.choose_spec (SocleLift.exists_heightValid_representative
      p φ hfloor (r i) (sourceBasisNum p b r hcompat i)
      (sourceBasisAnchor p b r hcompat i)
      (sourceBasisSocle_sub_anchor_mem p b r hcompat i)
      (targetBasisReach p φ hfloor b r hcompat L haccess i)
      (targetBasisReach_residue p φ hfloor b r hcompat L haccess i))).imp_left
    (·.trans (targetBasisReach_toRoomZero p φ hfloor b r hcompat L haccess i))

/-- The source section `S : V → D ∩ P(B)`, the linear map sending `b i` to `x_i`. -/
noncomputable def sourceSocleSection
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D)) :
    FiniteChallenge.challengeRoom p F D →ₗ[ZMod p]
      FiniteChallenge.challengeSocle p D :=
  b.constr (ZMod p) (sourceBasisSocle p b)

@[simp] theorem sourceSocleSection_basis
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (i : ι) :
    sourceSocleSection p b (b i) = sourceBasisSocle p b i :=
  b.constr_basis (ZMod p) _ i

/-- `S` is a section of the quotient map `D ∩ P(B) → V`. -/
theorem sourceSocleSection_rightInverse
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D)) :
    (FiniteChallenge.challengeQuotientMap p F D).comp
        (sourceSocleSection p b) = LinearMap.id :=
  b.ext fun i ↦ by simp

/-- The target section `T : V → P(A)`, the linear map sending `b i` to `y_i`. -/
noncomputable def targetSocleSection
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i) :
    FiniteChallenge.challengeRoom p F D →ₗ[ZMod p]
      pSocleAt p 0 (G := A) :=
  b.constr (ZMod p)
    (targetBasisSocle p φ hfloor b r hcompat L haccess)

@[simp] theorem targetSocleSection_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (i : ι) :
    targetSocleSection p φ hfloor b r hcompat L haccess (b i) =
      targetBasisSocle p φ hfloor b r hcompat L haccess i :=
  b.constr_basis (ZMod p) _ i

/-- Composed with the quotient map `P(A) → R_{A,E}(0)`, the target section is `L`. -/
theorem targetSocleSection_quotient
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i) :
    (roomSubmodule p E 0).mkQ.comp
        (targetSocleSection p φ hfloor b r hcompat L haccess) = L :=
  b.ext fun i ↦ by
    simpa only [LinearMap.comp_apply, targetSocleSection_basis] using
      (targetBasisSocle_spec p φ hfloor b r hcompat L haccess i).1

/-- If the challenge class `q` is reachable at `β`, there is one anchor `e ∈ F` with
`S q - e ∈ B_β` and `T q - φ e ∈ A_β`. -/
theorem exists_pairedAnchor_on_reach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i)
    (β : Ordinal.{0}) (q : FiniteChallenge.challengeRoom p F D)
    (hq : q ∈ FiniteChallenge.challengeReach p F D β) :
    ∃ e : F,
      (sourceSocleSection p b q : B) - (e : B) ∈
          ulmSubgroup p β ∧
      (targetSocleSection p φ hfloor b r hcompat L haccess q : A) -
          (φ e : A) ∈ ulmSubgroup p β := by
  rw [hcompat β] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, hi, rfl⟩ := hq
    refine ⟨sourceBasisAnchor p b r hcompat i, ?_, ?_⟩
    · rw [sourceSocleSection_basis]
      exact ulmSubgroup_antitone p hi (sourceBasisSocle_sub_anchor_mem p b r hcompat i)
    · rw [targetSocleSection_basis]
      exact ulmSubgroup_antitone p hi
        (targetBasisSocle_spec p φ hfloor b r hcompat L haccess i).2
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ex, hsx, htx⟩ := hx
    obtain ⟨ey, hsy, hty⟩ := hy
    refine ⟨ex + ey, ?_, ?_⟩
    · simpa only [map_add, Submodule.coe_add, AddSubgroup.coe_add, add_sub_add_comm] using
        (ulmSubgroup p β).add_mem hsx hsy
    · simpa only [map_add, AddSubgroup.coe_add, add_sub_add_comm] using
        (ulmSubgroup p β).add_mem htx hty
  | smul a x _ hx =>
    obtain ⟨e, hs, ht⟩ := hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨z • e, ?_, ?_⟩
    · rw [map_smul, Int.cast_smul_eq_zsmul]
      have h := (ulmSubgroup p β).zsmul_mem hs z
      rw [smul_sub] at h
      exact h
    · rw [map_smul, Int.cast_smul_eq_zsmul]
      simpa only [map_zsmul, AddSubgroup.coe_zsmul, smul_sub] using
        (ulmSubgroup p β).zsmul_mem ht z

/-- `Φ : D ∩ P(B) → P(A)` satisfies every **marked height equation** relative to `φ`: whenever
`x ∈ D ∩ P(B)`, `e ∈ F` and `x - e ∈ B_β`, also `Φ x - φ e ∈ A_β`. -/
def IsChallengeMarkedHeightFloor (φ : F →+ E)
    (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
      pSocleAt p 0 (G := A)) : Prop :=
  ∀ (β : Ordinal.{0}) (x : FiniteChallenge.challengeSocle p D) (e : F),
    (x : B) - (e : B) ∈ ulmSubgroup p β →
      (Φ x : A) - (φ e : A) ∈ ulmSubgroup p β

/-- The kernel of `D ∩ P(B) → V` is the challenge denominator `F ∩ D ∩ P(B)`. -/
theorem challengeQuotientMap_eq_zero_iff
    (x : FiniteChallenge.challengeSocle p D) :
    FiniteChallenge.challengeQuotientMap p F D x = 0 ↔
      x ∈ challengeDenominator p (F := F) (D := D) :=
  Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

/-- **Height-compatible lifting on a challenge.** Let `L : V → R_{A,E}(0)` take each basis
vector `b i` into its access set `Φ₀(b i) + Z_{r i}`. Then `L` lifts to a linear
`Φ : D ∩ P(B) → P(A)` that agrees with `φ` on `F ∩ D ∩ P(B)`, induces `L`, and satisfies every
marked height equation. -/
theorem exists_heightCompatible_challengeSocle_lift
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (FiniteChallenge.challengeHeightCellBaseMap
        p φ hfloor b r hcompat) (roomSubspace p E) b r i) :
    ∃ Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
        pSocleAt p 0 (G := A),
      Φ.comp (challengeDenominator p (F := F) (D := D)).subtype =
          challengeMarkedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
          L.comp (FiniteChallenge.challengeQuotientMap p F D) ∧
      IsChallengeMarkedHeightFloor p φ Φ := by
  obtain ⟨G, hG⟩ := (challengeMarkedSocleMap p φ).exists_extend
  let S := sourceSocleSection p b
  let T := targetSocleSection p φ hfloor b r hcompat L haccess
  let qB := FiniteChallenge.challengeQuotientMap p F D
  let Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
      pSocleAt p 0 (G := A) :=
    G + T.comp qB - G.comp (S.comp qB)
  have hd x : x - S (qB x) ∈ challengeDenominator p (F := F) (D := D) :=
    (challengeQuotientMap_eq_zero_iff p _).mp <| by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (sourceSocleSection_rightInverse p b) _).symm
  have hGd x : G (x - S (qB x)) = challengeMarkedSocleMap p φ ⟨_, hd x⟩ :=
    LinearMap.congr_fun hG ⟨_, hd x⟩
  have hΦ x : Φ x = T (qB x) + G (x - S (qB x)) := by
    simp only [Φ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    abel
  refine ⟨Φ, LinearMap.ext fun u ↦ ?_, LinearMap.ext fun x ↦ ?_, fun β x e hxe ↦ ?_⟩
  · have hq : qB u = 0 := (challengeQuotientMap_eq_zero_iff p _).mpr u.property
    simpa [Φ, hq] using LinearMap.congr_fun hG u
  · rw [LinearMap.comp_apply, hΦ, map_add, Submodule.mkQ_apply _ (G _),
      (Submodule.Quotient.mk_eq_zero _).mpr
        (hGd x ▸ SocleLift.markedSocleMap_mem_roomSubmodule p φ _), add_zero]
    exact LinearMap.congr_fun (targetSocleSection_quotient p φ hfloor b r hcompat L haccess) _
  obtain ⟨a, hSa, hTa⟩ := exists_pairedAnchor_on_reach p φ hfloor b r hcompat L haccess β
    (qB x) ((FiniteChallenge.mem_challengeReach_iff p x β).mpr ⟨e, hxe⟩)
  let de : F := ⟨_, (hd x).1⟩
  have hdea : (de : B) + (a : B) - (e : B) ∈ ulmSubgroup p β := by
    convert (ulmSubgroup p β).sub_mem hxe hSa using 1
    simp only [de, Submodule.subtype_apply, AddSubgroup.subtype_apply, Submodule.coe_sub,
      AddSubgroup.coe_sub]
    abel
  convert (ulmSubgroup p β).add_mem hTa (hfloor β (de + a - e) hdea) using 1
  rw [hΦ, hGd]
  change (T (qB x) : A) + (φ de : A) - (φ e : A) = _
  simp only [map_sub, map_add, AddSubgroup.coe_sub, AddSubgroup.coe_add]
  abel

/-- A lift `Φ : D ∩ P(B) → P(A)` that agrees with an injective `φ` on `F ∩ D ∩ P(B)` and
induces an injective map on `V` is injective. -/
theorem challengeSocleLift_injective
    (φ : F →+ E) (hφ : Function.Injective φ)
    (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L)
    (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
      pSocleAt p 0 (G := A))
    (hmark : Φ.comp
      (challengeDenominator p (F := F) (D := D)).subtype =
        challengeMarkedSocleMap p φ)
    (hquot : (roomSubmodule p E 0).mkQ.comp Φ =
      L.comp (FiniteChallenge.challengeQuotientMap p F D)) :
    Function.Injective Φ := by
  refine (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ ?_
  have hxden := (challengeQuotientMap_eq_zero_iff p x).mp
    (hL <| by simpa [hx] using (LinearMap.congr_fun hquot x).symm)
  have h0 : φ ⟨(x : B), hxden.1⟩ = 0 := Subtype.ext
    (Subtype.ext_iff.mp ((LinearMap.congr_fun hmark ⟨x, hxden⟩).symm.trans hx) :)
  exact Subtype.ext <| Subtype.ext (Subtype.ext_iff.mp (hφ (h0.trans (map_zero φ).symm)) :)

/-- **Matching the challenge socle.** Suppose `φ` is injective, does not lower heights, and
satisfies the room–kernel inequality `dim R_{B,F}(β) + dim ker ḡ_β ≤ dim R_{A,E}(β)` at the
reach `β = r i` of every basis vector of `V`. Then there are an injective selector
`L : V → R_{A,E}(0)` taking each `b i` into its access set and an injective lift
`Φ : D ∩ P(B) → P(A)` of `L` that agrees with `φ` on `F ∩ D ∩ P(B)` and satisfies every marked
height equation. The target `A` need not be finite. -/
theorem exists_injective_heightCompatible_challengeSocle_lift_of_reach_budget
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    [Fintype ι]
    [FiniteDimensional (ZMod p) (FiniteChallenge.challengeRoom p F D)]
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (hbudget : ∀ i : ι,
      KernelRoom.KernelRoomBudgetAt p φ (r i)
        (hfloor (Order.succ (r i))) (hfloor (r i))) :
    ∃ (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
      (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
        pSocleAt p 0 (G := A)),
      Function.Injective L ∧
      (∀ i, L (b i) ∈ HeightRado.affineAccess
        (FiniteChallenge.challengeHeightCellBaseMap
          p φ hfloor b r hcompat) (roomSubspace p E) b r i) ∧
      Function.Injective Φ ∧
      Φ.comp (challengeDenominator p (F := F) (D := D)).subtype =
        challengeMarkedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (FiniteChallenge.challengeQuotientMap p F D) ∧
      IsChallengeMarkedHeightFloor p φ Φ := by
  obtain ⟨L, hL, haccess⟩ :=
    FiniteChallenge.hasInjectiveChallengeHeightCellSelection_of_reach_budget
      p φ hfloor b r hcompat hbudget
  obtain ⟨Φ, hmark, hquot, hheight⟩ :=
    exists_heightCompatible_challengeSocle_lift
      p φ hfloor b r hcompat L haccess
  exact ⟨L, Φ, hL, haccess,
    challengeSocleLift_injective p φ hφ L hL Φ hmark hquot,
    hmark, hquot, hheight⟩

/-- The form of `exists_injective_heightCompatible_challengeSocle_lift_of_reach_budget` that
assumes the room–kernel inequality at every height. -/
theorem exists_injective_heightCompatible_challengeSocle_lift_of_budget
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    [Fintype ι]
    [FiniteDimensional (ZMod p) (FiniteChallenge.challengeRoom p F D)]
    (b : Basis ι (ZMod p) (FiniteChallenge.challengeRoom p F D))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (FiniteChallenge.challengeReach p F D))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ (L : FiniteChallenge.challengeRoom p F D →ₗ[ZMod p] room p E 0)
      (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
        pSocleAt p 0 (G := A)),
      Function.Injective L ∧
      (∀ i, L (b i) ∈ HeightRado.affineAccess
        (FiniteChallenge.challengeHeightCellBaseMap
          p φ hfloor b r hcompat) (roomSubspace p E) b r i) ∧
      Function.Injective Φ ∧
      Φ.comp (challengeDenominator p (F := F) (D := D)).subtype =
        challengeMarkedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (FiniteChallenge.challengeQuotientMap p F D) ∧
      IsChallengeMarkedHeightFloor p φ Φ :=
  exists_injective_heightCompatible_challengeSocle_lift_of_reach_budget p φ hφ hfloor b r hcompat
    fun i ↦ hbudget (r i)

end LocalSocleLift
