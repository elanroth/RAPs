/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Module.StablyFree.Basic
import RAPs.BackForth.HeightCell

/-!
# Lifting a room map to the socles

Let `B` and `A` be abelian `p`-groups, `F ≤ B` and `E ≤ A` subgroups, and `φ : F → E` a
homomorphism that does not lower heights. Write `P(B) = B[p]` for the socle and
`R_{B,F}(0) = P(B)/(F ∩ P(B))` for the room of `F` at level `0`. In Step 1 of the odd middle
case of the main theorem, the new elements of order `p` are matched all at once: the
Height–Rado selection (`RAPs.BackForth.HeightRado`, `RAPs.BackForth.HeightCell`) produces an
injective linear map `L : R_{B,F}(0) → R_{A,E}(0)` whose value on each basis vector `b i` lies
in an affine access set `Φ₀(b i) + Z_{r i}`. Here `r i` is the reach of `b i` (the basis is
chosen so that the classes with a representative in `F + B_β` are spanned by the `b i` with
`β ≤ r i`), `Z_β ≤ R_{A,E}(0)` is the image of the room `R_{A,E}(β)`, and `Φ₀` is the base
map of `RAPs.BackForth.HeightCell`. This file turns such an `L` into a `ℤ/p`-linear map
`Φ : P(B) → P(A)` that

* agrees with `φ` on `F ∩ P(B)`,
* induces `L` on the rooms,
* satisfies every marked height equation: `x - e ∈ B_β` with `x ∈ P(B)`, `e ∈ F` implies
  `Φ x - φ e ∈ A_β`, so that `x + e ↦ Φ x + φ e` does not lower heights on `F + P(B)`,
* is injective when `φ` and `L` are.

The construction fixes a basis of the source room compatible with the reach filtration. For
each basis vector it chooses a source representative `x_i ∈ P(B)` with an anchor `e_i ∈ F` such
that `x_i - e_i ∈ B_{r i}`, and a target representative `y_i ∈ P(A)` in the class `L(b i)` with
`y_i - φ e_i ∈ A_{r i}`. Such a `y_i` exists because the target class has the jump residue
forced by `φ` (`exists_heightValid_representative`). Extending `x_i` and `y_i` linearly gives
sections `S` and `T` of the two rooms, and `Φ = G + T ∘ q - G ∘ S ∘ q`, where `q` is the room
quotient map and `G` is any linear extension of `φ` from `F ∩ P(B)` to `P(B)`.

## Main definitions

* `markedSocleMap p φ`: the restriction of `φ` to `F ∩ P(B)`, as a linear map to `P(A)`.
* `sourceSocleSection`, `targetSocleSection`: the source and target sections built from a
  reach-compatible basis.
* `IsMarkedHeightFloor p φ Φ`: `Φ` satisfies every marked height equation relative to `φ`.

## Main statements

* `exists_compatible_quotient_lift`: a linear map on a subspace and a linear map on the
  quotients have a common lift.
* `exists_heightValid_representative`: a target class with the forced jump residue has a
  socle representative satisfying the height equation.
* `exists_heightCompatible_socle_lift`: the lift `Φ` of an affine selector `L`, satisfying all
  marked height equations.
* `socleLift_injective`: the lift is injective when `φ` and `L` are.
* `exists_injective_heightCompatible_socle_lift_of_budget`: from the room–kernel budget at
  every height, an injective selector and an injective, height-compatible lift.

## Implementation notes

`B` is the challenger's group and `A` the responder's. Socle elements are elements of
`pSocleAt p 0`, which is a `ZMod p`-module. Heights are expressed through membership in the
Ulm subgroups `B_β = p^β B`.
-/

noncomputable section

open Module Ordinal

universe u v w

namespace SocleLift

/-! ### Abstract quotient lifting -/

variable {K : Type u} {V : Type v} {W : Type w}
variable [DivisionRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- Let `U ≤ V` and `T ≤ W` be subspaces. A linear map `g : U → W` with values in `T` and a
linear map `L : V/U → W/T` have a common lift: a linear `Φ : V → W` that restricts to `g` on
`U` and induces `L` on the quotients. -/
theorem exists_compatible_quotient_lift
    (U : Submodule K V) (T : Submodule K W)
    (g : U →ₗ[K] W) (hg : ∀ u, g u ∈ T)
    (L : (V ⧸ U) →ₗ[K] (W ⧸ T)) :
    ∃ Φ : V →ₗ[K] W,
      Φ.comp U.subtype = g ∧
      T.mkQ.comp Φ = L.comp U.mkQ := by
  obtain ⟨G, hG⟩ := g.exists_extend
  let d : V →ₗ[K] W ⧸ T := L.comp U.mkQ - T.mkQ.comp G
  obtain ⟨s, hs⟩ := T.mkQ.exists_rightInverse_of_surjective T.range_mkQ
  refine ⟨G + s.comp d, LinearMap.ext fun u => ?_, LinearMap.ext fun x => ?_⟩
  · have hGu : G u = g u := LinearMap.congr_fun hG u
    have hdu : d u = 0 := by
      simp [d, hGu, (Submodule.Quotient.mk_eq_zero T).mpr (hg u),
        (Submodule.Quotient.mk_eq_zero U).mpr u.property]
    simp [hGu, hdu]
  · have hsx : T.mkQ (s (d x)) = d x := LinearMap.congr_fun hs (d x)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hsx]
    simp [d]

/-! ### The marked map on the socle denominator -/

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A}

/-- The value of `φ` at an element of `F ∩ P(B)`, as an element of the target socle `P(A)`. -/
noncomputable def markedSocleValue (φ : F →+ E)
    (x : roomSubmodule p F 0) : pSocleAt p 0 (G := A) := by
  let xf : F :=
    ⟨((x : pSocleAt p 0 (G := B)) : B), x.property.1⟩
  refine ⟨(φ xf : A), ?_⟩
  rw [mem_pSocleAt]
  constructor
  · have hx0 : p • (((x : pSocleAt p 0 (G := B)) : B)) = 0 :=
      (x : pSocleAt p 0 (G := B)).property.1
    have hxf0 : p • xf = 0 := Subtype.ext hx0
    calc
      p • (φ xf : A) = (φ (p • xf) : A) := by
        exact congrArg Subtype.val (φ.map_nsmul p xf).symm
      _ = 0 := by rw [hxf0, map_zero]; rfl
  · simp [ulmSubgroup_zero]

@[simp] theorem markedSocleValue_coe (φ : F →+ E)
    (x : roomSubmodule p F 0) :
    (markedSocleValue p φ x : A) =
      (φ ⟨((x : pSocleAt p 0 (G := B)) : B), x.property.1⟩ : A) :=
  rfl

/-- The **marked socle map**: the restriction of `φ` to `F ∩ P(B)`, as a `ℤ/p`-linear map
`F ∩ P(B) → P(A)`. -/
noncomputable def markedSocleMap (φ : F →+ E) :
    roomSubmodule p F 0 →ₗ[ZMod p] pSocleAt p 0 (G := A) :=
  ({
    toFun := markedSocleValue p φ
    map_zero' := by
      apply Subtype.ext
      rw [markedSocleValue_coe]
      have hzero :
          (⟨((0 : roomSubmodule p F 0) : pSocleAt p 0 (G := B)),
            (0 : roomSubmodule p F 0).property.1⟩ : F) = 0 :=
        Subtype.ext rfl
      rw [hzero, map_zero]
      rfl
    map_add' := by
      intro x y
      apply Subtype.ext
      change (markedSocleValue p φ (x + y) : A) =
        (markedSocleValue p φ x : A) + (markedSocleValue p φ y : A)
      rw [markedSocleValue_coe, markedSocleValue_coe,
        markedSocleValue_coe]
      have hxy :
          (⟨(((x + y : roomSubmodule p F 0) :
              pSocleAt p 0 (G := B)) : B), (x + y).property.1⟩ : F) =
            ⟨((x : pSocleAt p 0 (G := B)) : B), x.property.1⟩ +
            ⟨((y : pSocleAt p 0 (G := B)) : B), y.property.1⟩ :=
        Subtype.ext rfl
      rw [hxy, map_add]
      rfl
  } : roomSubmodule p F 0 →+ pSocleAt p 0 (G := A)).toZModLinearMap p

/-- The marked socle map takes values in `E ∩ P(A)`, the denominator of the target room. -/
theorem markedSocleMap_mem_roomSubmodule (φ : F →+ E)
    (x : roomSubmodule p F 0) :
    markedSocleMap p φ x ∈ roomSubmodule p E 0 :=
  ⟨(φ ⟨_, x.property.1⟩).property, (markedSocleMap p φ x).property⟩

/-- **Room-to-socle lifting.** Every linear map `L : R_{B,F}(0) → R_{A,E}(0)` lifts to a linear
map `Φ : P(B) → P(A)` that agrees with `φ` on `F ∩ P(B)` and induces `L` on the rooms. Heights
are not controlled here; see `exists_heightCompatible_socle_lift`. -/
theorem exists_socle_lift (φ : F →+ E)
    (L : room p F 0 →ₗ[ZMod p] room p E 0) :
    ∃ Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A),
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ :=
  exists_compatible_quotient_lift _ _ _ (markedSocleMap_mem_roomSubmodule p φ) L

/-! ### Height-valid representatives -/

/-- **Height-valid representatives.** Let `x ∈ P(B)` be reachable at `β` through the anchor
`e ∈ F`, that is, `x - e ∈ B_β`. If a target class `q`, reachable at `β`, has the jump residue
forced by `φ`, namely the image under the jump map `ḡ_β` of the residue `[p e]` of `x`, then
`q` has a representative `y ∈ P(A)` with `y - φ e ∈ A_β`.

If `u` represents `q` with anchor `e' ∈ E` (so `u - e' ∈ A_β`), the residue condition gives
`t ∈ E ∩ A_β` with `p t = p (e' - φ e)`, and `y = u - e' + φ e + t` works. -/
theorem exists_heightValid_representative
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (β : Ordinal.{0}) (x : reachableNum p F 0 β) (e : F)
    (hxe : (x : B) - (e : B) ∈ ulmSubgroup p β)
    (q : reachableSpace p E 0 β)
    (hjump : reachableToJumpLinearMap p E β q =
      jumpLinearMap p φ (hfloor (Order.succ β)) (hfloor β)
        (reachableToJumpLinearMap p F β
          ((reachableDenSubmodule p F 0 β).mkQ x))) :
    ∃ y : pSocleAt p 0 (G := A),
      (roomSubmodule p E 0).mkQ y =
        reachableToRoomZeroLinearMap p E β q ∧
      (y : A) - (φ e : A) ∈ ulmSubgroup p β := by
  refine Quotient.inductionOn q ?_ hjump
  intro u hu
  rw [reachableToJumpLinearMap_mk_of_anchor p F β x (e : B) e.property hxe] at hu
  change QuotientAddGroup.mk (reachableAnchorMultiple p E β u) =
    QuotientAddGroup.mk
      (jumpNumMap p φ (hfloor (Order.succ β))
        (reachableAnchorMultipleOf p F β x (e : B) e.property hxe)) at hu
  rw [QuotientAddGroup.eq_iff_sub_mem] at hu
  change p • reachableAnchor p E β u - (φ (p • e) : A) ∈ jumpDen p E β at hu
  rw [map_nsmul] at hu
  change p • reachableAnchor p E β u - p • (φ e : A) ∈
    jumpDen p E β at hu
  obtain ⟨t, ht, hpt⟩ := hu
  let yA : A := (u : A) - reachableAnchor p E β u + (φ e : A) + t
  have hy0 : p • yA = 0 := by
    simp only [yA, smul_add, smul_sub, hpt, ((mem_pSocleAt p 0 (u : A)).1 u.property.1).1]
    abel
  let y : pSocleAt p 0 (G := A) :=
    ⟨yA, (mem_pSocleAt p 0 yA).2 ⟨hy0, by simp [ulmSubgroup_zero]⟩⟩
  refine ⟨y, ?_, ?_⟩
  · change (roomSubmodule p E 0).mkQ y =
      (roomSubmodule p E 0).mkQ (reachableNumToSocle p E β u)
    apply (Submodule.Quotient.eq _).2
    constructor
    · change yA - (u : A) ∈ E
      convert E.add_mem
        (E.add_mem (E.neg_mem (reachableAnchor_mem p E β u)) (φ e).property)
        ht.1 using 1
      simp [yA]
      abel
    · exact (y - reachableNumToSocle p E β u).property
  · change yA - (φ e : A) ∈ ulmSubgroup p β
    convert (ulmSubgroup p β).add_mem (reachableResidual_mem p E β u) ht.2 using 1
    simp [yA]
    abel

/-! ### Coherent basis representatives -/

variable {ι : Type v}

/-- For a source basis vector `b i` of reach `r i`, a chosen element of `P(B) ∩ (F + B_{r i})`
representing `b i`. -/
noncomputable def sourceBasisNum
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : reachableNum p F 0 (r i) :=
  Classical.choose
    ((reachableDenSubmodule p F 0 (r i)).mkQ_surjective
      (HeightCell.sourceAtReach p b r hcompat i))

/-- `sourceBasisNum` represents the class of `b i` in the reachable space at its reach. -/
theorem sourceBasisNum_mk
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    (reachableDenSubmodule p F 0 (r i)).mkQ
        (sourceBasisNum p b r hcompat i) =
      HeightCell.sourceAtReach p b r hcompat i :=
  Classical.choose_spec
    ((reachableDenSubmodule p F 0 (r i)).mkQ_surjective
      (HeightCell.sourceAtReach p b r hcompat i))

/-- The representative `x_i ∈ P(B)` of the source basis vector `b i`. -/
noncomputable def sourceBasisSocle
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : pSocleAt p 0 (G := B) :=
  reachableNumToSocle p F (r i) (sourceBasisNum p b r hcompat i)

@[simp] theorem sourceBasisSocle_mkQ
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    (roomSubmodule p F 0).mkQ (sourceBasisSocle p b r hcompat i) = b i := by
  rw [sourceBasisSocle, ← reachableToRoomZeroLinearMap_mk,
    sourceBasisNum_mk, HeightCell.sourceAtReach_toRoom]

/-- An anchor `e_i ∈ F` of `x_i`, with `x_i - e_i ∈ B_{r i}`. -/
noncomputable def sourceBasisAnchor
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) : F :=
  ⟨reachableAnchor p F (r i) (sourceBasisNum p b r hcompat i),
    reachableAnchor_mem p F (r i) (sourceBasisNum p b r hcompat i)⟩

/-- The source representative and its anchor differ by an element of `B_{r i}`. -/
theorem sourceBasisSocle_sub_anchor_mem
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    (sourceBasisSocle p b r hcompat i : B) -
        (sourceBasisAnchor p b r hcompat i : B) ∈ ulmSubgroup p (r i) :=
  reachableResidual_mem p F (r i) (sourceBasisNum p b r hcompat i)

/-- `L(b i)` lies in the access set `Φ₀(b i) + Z_{r i}`; this is a chosen element of the room
`R_{A,E}(r i)` whose image in `R_{A,E}(0)` is `L(b i) - Φ₀(b i)`. -/
noncomputable def accessRoomWitness
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) : room p E (r i) :=
  Classical.choose (haccess i)

theorem accessRoomWitness_toRoomZero
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) :
    roomToRoomZeroLinearMap p E (r i)
        (accessRoomWitness p φ hfloor b r hcompat L haccess i) =
      L (b i) - HeightCell.heightCellBaseMap p φ hfloor b r hcompat (b i) :=
  Classical.choose_spec (haccess i)

/-- The target class for `b i` in the reachable space at level `r i`: the lift of the forced
jump residue used by the base map `Φ₀`, corrected by the room element `accessRoomWitness`. -/
noncomputable def targetBasisReach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) : reachableSpace p E 0 (r i) :=
  HeightCell.targetAtReach p φ hfloor b r hcompat i +
    roomToReachableLinearMap p E (r i)
      (accessRoomWitness p φ hfloor b r hcompat L haccess i)

/-- The target class for `b i` maps to `L(b i)` in `R_{A,E}(0)`. -/
theorem targetBasisReach_toRoomZero
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) :
    reachableToRoomZeroLinearMap p E (r i)
        (targetBasisReach p φ hfloor b r hcompat L haccess i) = L (b i) := by
  rw [targetBasisReach, map_add, ← HeightCell.heightCellBaseMap_basis]
  exact (congrArg (_ + ·) (accessRoomWitness_toRoomZero p φ hfloor b r hcompat L haccess i)).trans
    (add_sub_cancel _ _)

/-- The target class for `b i` has the jump residue forced by `φ`: the image under `ḡ_{r i}` of
the jump residue of the source representative. -/
theorem targetBasisReach_residue
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) :
    reachableToJumpLinearMap p E (r i)
        (targetBasisReach p φ hfloor b r hcompat L haccess i) =
      jumpLinearMap p φ (hfloor (Order.succ (r i))) (hfloor (r i))
        (reachableToJumpLinearMap p F (r i)
          ((reachableDenSubmodule p F 0 (r i)).mkQ
            (sourceBasisNum p b r hcompat i))) := by
  rw [targetBasisReach, map_add, reachableToJump_roomToReachable_zero, add_zero,
    sourceBasisNum_mk]
  exact HeightCell.targetAtReach_residue p φ hfloor b r hcompat i

/-- The target representative `y_i ∈ P(A)` of `L(b i)`, chosen with `y_i - φ e_i ∈ A_{r i}`. -/
noncomputable def targetBasisSocle
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) : pSocleAt p 0 (G := A) :=
  Classical.choose (exists_heightValid_representative p φ hfloor (r i)
    (sourceBasisNum p b r hcompat i) (sourceBasisAnchor p b r hcompat i)
    (sourceBasisSocle_sub_anchor_mem p b r hcompat i)
    (targetBasisReach p φ hfloor b r hcompat L haccess i)
    (targetBasisReach_residue p φ hfloor b r hcompat L haccess i))

/-- `y_i` lies in the class `L(b i)` and satisfies `y_i - φ e_i ∈ A_{r i}`. -/
theorem targetBasisSocle_spec
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) :
    (roomSubmodule p E 0).mkQ
        (targetBasisSocle p φ hfloor b r hcompat L haccess i) = L (b i) ∧
      (targetBasisSocle p φ hfloor b r hcompat L haccess i : A) -
          (φ (sourceBasisAnchor p b r hcompat i) : A) ∈
        ulmSubgroup p (r i) :=
  (Classical.choose_spec (exists_heightValid_representative p φ hfloor (r i) _ _
    (sourceBasisSocle_sub_anchor_mem p b r hcompat i) _
    (targetBasisReach_residue p φ hfloor b r hcompat L haccess i))).imp_left
    (·.trans (targetBasisReach_toRoomZero p φ hfloor b r hcompat L haccess i))

/-- The source section `S : R_{B,F}(0) → P(B)`, the linear map sending `b i` to `x_i`. -/
noncomputable def sourceSocleSection
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F)) :
    room p F 0 →ₗ[ZMod p] pSocleAt p 0 (G := B) :=
  b.constr (ZMod p) (sourceBasisSocle p b r hcompat)

@[simp] theorem sourceSocleSection_basis
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (i : ι) :
    sourceSocleSection p b r hcompat (b i) = sourceBasisSocle p b r hcompat i :=
  b.constr_basis (ZMod p) _ i

/-- `S` is a section of the quotient map `P(B) → R_{B,F}(0)`. -/
theorem sourceSocleSection_rightInverse
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F)) :
    (roomSubmodule p F 0).mkQ.comp (sourceSocleSection p b r hcompat) =
      LinearMap.id :=
  b.ext fun i => by simpa using sourceBasisSocle_mkQ p b r hcompat i

/-- The target section `T : R_{B,F}(0) → P(A)`, the linear map sending `b i` to `y_i`. -/
noncomputable def targetSocleSection
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i) :
    room p F 0 →ₗ[ZMod p] pSocleAt p 0 (G := A) :=
  b.constr (ZMod p) (targetBasisSocle p φ hfloor b r hcompat L haccess)

@[simp] theorem targetSocleSection_basis
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (i : ι) :
    targetSocleSection p φ hfloor b r hcompat L haccess (b i) =
      targetBasisSocle p φ hfloor b r hcompat L haccess i :=
  b.constr_basis (ZMod p) _ i

/-- Composed with the quotient map `P(A) → R_{A,E}(0)`, the target section is `L`. -/
theorem targetSocleSection_quotient
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i) :
    (roomSubmodule p E 0).mkQ.comp
        (targetSocleSection p φ hfloor b r hcompat L haccess) = L :=
  b.ext fun i => by
    simpa using (targetBasisSocle_spec p φ hfloor b r hcompat L haccess i).1

/-- If the room class `q` is reachable at `β`, there is one anchor `e ∈ F` with
`S q - e ∈ B_β` and `T q - φ e ∈ A_β`. For a basis vector this is the choice of `x_i` and
`y_i`; the general case follows by linearity, since the reach-compatible basis spans each
reachable subspace by the basis vectors of reach at least `β`. -/
theorem exists_pairedAnchor_on_reach
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i)
    (β : Ordinal.{0}) (q : room p F 0) (hq : q ∈ reachableSubspace p F β) :
    ∃ e : F,
      (sourceSocleSection p b r hcompat q : B) - (e : B) ∈ ulmSubgroup p β ∧
      (targetSocleSection p φ hfloor b r hcompat L haccess q : A) -
          (φ e : A) ∈ ulmSubgroup p β := by
  rw [hcompat β] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, hi, rfl⟩ := hq
    refine ⟨sourceBasisAnchor p b r hcompat i, ?_, ?_⟩
    · rw [sourceSocleSection_basis]
      exact ulmSubgroup_antitone p hi
        (sourceBasisSocle_sub_anchor_mem p b r hcompat i)
    · rw [targetSocleSection_basis]
      exact ulmSubgroup_antitone p hi
        (targetBasisSocle_spec p φ hfloor b r hcompat L haccess i).2
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ex, hsx, htx⟩ := hx
    obtain ⟨ey, hsy, hty⟩ := hy
    refine ⟨ex + ey, ?_, ?_⟩
    · simpa only [map_add, AddSubgroup.coe_add, add_sub_add_comm] using
        (ulmSubgroup p β).add_mem hsx hsy
    · simpa only [map_add, AddSubgroup.coe_add, add_sub_add_comm] using
        (ulmSubgroup p β).add_mem htx hty
  | smul a x _ hx =>
    obtain ⟨e, hs, ht⟩ := hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨z • e, ?_, ?_⟩
    · rw [map_smul, Int.cast_smul_eq_zsmul]
      simpa only [AddSubgroup.coe_zsmul, smul_sub] using
        (ulmSubgroup p β).zsmul_mem hs z
    · rw [map_smul, Int.cast_smul_eq_zsmul]
      simpa only [map_zsmul, AddSubgroup.coe_zsmul, smul_sub] using
        (ulmSubgroup p β).zsmul_mem ht z

/-! ### The height-compatible socle lift -/

/-- `Φ : P(B) → P(A)` satisfies every **marked height equation** relative to `φ`: whenever
`x ∈ P(B)`, `e ∈ F` and `x - e ∈ B_β`, also `Φ x - φ e ∈ A_β`. When `Φ` agrees with `φ` on
`F ∩ P(B)`, this says that `x + e ↦ Φ x + φ e` is a map on `F + P(B)` that does not lower
heights. -/
def IsMarkedHeightFloor (φ : F →+ E)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A)) : Prop :=
  ∀ (β : Ordinal.{0}) (x : pSocleAt p 0 (G := B)) (e : F),
    (x : B) - (e : B) ∈ ulmSubgroup p β →
      (Φ x : A) - (φ e : A) ∈ ulmSubgroup p β

/-- The marked height equations in additive form: `x + e ∈ B_β` implies
`Φ x + φ e ∈ A_β`. -/
theorem IsMarkedHeightFloor.add_mem
    {φ : F →+ E}
    {Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A)}
    (h : IsMarkedHeightFloor p φ Φ)
    (β : Ordinal.{0}) (x : pSocleAt p 0 (G := B)) (e : F)
    (hxe : (x : B) + (e : B) ∈ ulmSubgroup p β) :
    (Φ x : A) + (φ e : A) ∈ ulmSubgroup p β := by
  simpa using h β x (-e) (by simpa using hxe)

/-- **Height-compatible socle lifting.** Let `L : R_{B,F}(0) → R_{A,E}(0)` take each basis
vector `b i` into its access set `Φ₀(b i) + Z_{r i}`. Then `L` lifts to a linear
`Φ : P(B) → P(A)` that agrees with `φ` on `F ∩ P(B)`, induces `L`, and satisfies every marked
height equation. -/
theorem exists_heightCompatible_socle_lift
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i) :
    ∃ Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A),
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ ∧
      IsMarkedHeightFloor p φ Φ := by
  obtain ⟨G, hG⟩ := (markedSocleMap p φ).exists_extend
  let S := sourceSocleSection p b r hcompat
  let T := targetSocleSection p φ hfloor b r hcompat L haccess
  let qB := (roomSubmodule p F 0).mkQ
  let Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A) :=
    G + T.comp qB - G.comp (S.comp qB)
  -- `x - S (q x)` lies in `F ∩ P(B)`, where `G` is `φ`; so `Φ x = T (q x) + φ (x - S (q x))`.
  have hd x : x - S (qB x) ∈ roomSubmodule p F 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp <| show qB (x - S (qB x)) = 0 by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (sourceSocleSection_rightInverse p b r hcompat) _).symm
  have hGd x : G (x - S (qB x)) = markedSocleMap p φ ⟨_, hd x⟩ :=
    LinearMap.congr_fun hG ⟨_, hd x⟩
  have hΦ x : Φ x = T (qB x) + G (x - S (qB x)) := by
    simp only [Φ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    abel
  refine ⟨Φ, LinearMap.ext fun u ↦ ?_, LinearMap.ext fun x ↦ ?_, fun β x e hxe ↦ ?_⟩
  · have hq : qB u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr u.property
    simpa [Φ, hq] using LinearMap.congr_fun hG u
  · rw [LinearMap.comp_apply, hΦ, map_add, Submodule.mkQ_apply _ (G _),
      (Submodule.Quotient.mk_eq_zero _).mpr
        (hGd x ▸ markedSocleMap_mem_roomSubmodule p φ _), add_zero]
    exact LinearMap.congr_fun (targetSocleSection_quotient p φ hfloor b r hcompat L haccess) _
  -- Height equations: `x - e ∈ B_β` makes `q x` reachable at `β`; take a common anchor `a`
  -- for `S (q x)` and `T (q x)` and apply the height floor of `φ` to `(x - S (q x)) + a - e`.
  let xn : reachableNum p F 0 β :=
    ⟨(x : B), x.property, AddSubgroup.mem_sup.2 ⟨e, e.property, (x : B) - (e : B), hxe, by abel⟩⟩
  obtain ⟨a, hSa, hTa⟩ := exists_pairedAnchor_on_reach
    p φ hfloor b r hcompat L haccess β (qB x) ⟨(reachableDenSubmodule p F 0 β).mkQ xn, rfl⟩
  let de : F := ⟨_, (hd x).1⟩
  have hdea : (de : B) + (a : B) - (e : B) ∈ ulmSubgroup p β := by
    convert (ulmSubgroup p β).sub_mem hxe hSa using 1
    simp only [de, AddSubgroup.subtype_apply, AddSubgroup.coe_sub]
    abel
  convert (ulmSubgroup p β).add_mem hTa (hfloor β (de + a - e) hdea) using 1
  rw [hΦ, hGd]
  change (T (qB x) : A) + (φ de : A) - (φ e : A) = _
  simp only [map_sub, map_add, AddSubgroup.coe_sub, AddSubgroup.coe_add]
  abel

/-- If `Φ` induces an injective map `L` on the rooms and `Φ x ∈ E ∩ P(A)`, then
`x ∈ F ∩ P(B)`. -/
theorem source_mem_of_socleLift_mem
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (hquot : (roomSubmodule p E 0).mkQ.comp Φ =
      L.comp (roomSubmodule p F 0).mkQ)
    (x : pSocleAt p 0 (G := B))
    (hx : Φ x ∈ roomSubmodule p E 0) :
    x ∈ roomSubmodule p F 0 :=
  (Submodule.Quotient.mk_eq_zero _).mp <| hL <| by
    simpa using (LinearMap.congr_fun hquot x).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).mpr hx)

/-- A lift `Φ : P(B) → P(A)` that agrees with an injective `φ` on `F ∩ P(B)` and induces an
injective map on the rooms is injective. -/
theorem socleLift_injective
    (φ : F →+ E) (hφ : Function.Injective φ)
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (hmark : Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ)
    (hquot : (roomSubmodule p E 0).mkQ.comp Φ =
      L.comp (roomSubmodule p F 0).mkQ) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxU := source_mem_of_socleLift_mem p L hL Φ hquot x (hx ▸ zero_mem _)
  have h : φ ⟨((x : pSocleAt p 0 (G := B)) : B), hxU.1⟩ = 0 := Subtype.ext <|
    (congrArg Subtype.val (LinearMap.congr_fun hmark ⟨x, hxU⟩)).symm.trans (by simp [hx])
  exact Subtype.ext (congrArg Subtype.val ((injective_iff_map_eq_zero φ).1 hφ _ h) :)

/-- If `φ` and `L` are injective, `L` has an injective lift `Φ : P(B) → P(A)` agreeing with `φ`
on `F ∩ P(B)`. Heights are not controlled. -/
theorem exists_injective_socle_lift
    (φ : F →+ E) (hφ : Function.Injective φ)
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L) :
    ∃ Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A),
      Function.Injective Φ ∧
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ := by
  obtain ⟨Φ, hmark, hquot⟩ := exists_socle_lift p φ L
  exact ⟨Φ, socleLift_injective p φ hφ L hL Φ hmark hquot, hmark, hquot⟩

/-- If `φ` is injective and `L` is an injective selector from the access sets, the lift of
`exists_heightCompatible_socle_lift` is injective. -/
theorem exists_injective_heightCompatible_socle_lift
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0)) (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i) :
    ∃ Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A),
      Function.Injective Φ ∧
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ ∧
      IsMarkedHeightFloor p φ Φ := by
  obtain ⟨Φ, hmark, hquot, h⟩ :=
    exists_heightCompatible_socle_lift p φ hfloor b r hcompat L haccess
  exact ⟨Φ, socleLift_injective p φ hφ L hL Φ hmark hquot, hmark, hquot, h⟩

/-- From the room–kernel budget at every height, there are an injective selector `L` taking
each `b i` into its access set and an injective lift `Φ : P(B) → P(A)` of `L` agreeing with `φ`
on `F ∩ P(B)`. The height equations are not asserted; see
`exists_injective_heightCompatible_socle_lift_of_budget`. -/
theorem exists_injective_socle_lift_of_budget
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (room p F 0)]
    [FiniteDimensional (ZMod p) (room p E 0)]
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ (L : room p F 0 →ₗ[ZMod p] room p E 0)
      (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A)),
      Function.Injective L ∧
      (∀ i, L (b i) ∈ HeightRado.affineAccess
        (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r i) ∧
      Function.Injective Φ ∧
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ := by
  obtain ⟨L, hL, haccess⟩ :=
    HeightCell.hasInjectiveHeightCellSelection_of_budget
      p φ hfloor b r hcompat hbudget
  obtain ⟨Φ, h⟩ := exists_injective_socle_lift p φ hφ L hL
  exact ⟨L, Φ, hL, haccess, h⟩

/-- **Matching the socle under the room–kernel budget.** Suppose `φ` is injective, does not
lower heights, and satisfies the room–kernel inequality
`dim R_{B,F}(β) + dim ker ḡ_β ≤ dim R_{A,E}(β)` at every `β`. Then Height–Rado selection gives
an injective `L : R_{B,F}(0) → R_{A,E}(0)` taking each basis vector into its access set, and `L`
lifts to an injective `Φ : P(B) → P(A)` that agrees with `φ` on `F ∩ P(B)`, induces `L`, and
satisfies every marked height equation. -/
theorem exists_injective_heightCompatible_socle_lift_of_budget
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (room p F 0)]
    [FiniteDimensional (ZMod p) (room p E 0)]
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ (L : room p F 0 →ₗ[ZMod p] room p E 0)
      (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A)),
      Function.Injective L ∧
      (∀ i, L (b i) ∈ HeightRado.affineAccess
        (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r i) ∧
      Function.Injective Φ ∧
      Φ.comp (roomSubmodule p F 0).subtype = markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ ∧
      IsMarkedHeightFloor p φ Φ := by
  obtain ⟨L, hL, haccess⟩ :=
    HeightCell.hasInjectiveHeightCellSelection_of_budget
      p φ hfloor b r hcompat hbudget
  obtain ⟨Φ, h⟩ :=
    exists_injective_heightCompatible_socle_lift p φ hφ hfloor b r hcompat L hL haccess
  exact ⟨L, Φ, hL, haccess, h⟩

end SocleLift
