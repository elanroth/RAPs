/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.HeightCell

/-!
# The room–kernel budget

This file pins the linear algebra behind the room–kernel budget
`dim R_β(B, F) + dim ker ḡ_β ≤ dim R_β(A, E)`: the rank identity
`rank ker (f ∘ π) = rank ker π + rank ker f` for onto `π`; the exact sequence
`0 → R_β → (reachable space) → S_β → 0` and its embedding in the room at height `0`; the
equality of the budget with a rank bound on the selector kernel; independence of the kernel
rank from the proofs of the height floor; the budget being automatic when `p^β B ≤ F`; and
the passage from the budget to an injective selector. The test fails if one of these
identities becomes an inequality, or if the selector kernel is replaced by a space of the
same rank that is not the actual kernel.
-/

open Module Ordinal

universe u v

variable (p : ℕ) [Fact p.Prime]

noncomputable section

section Linear

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
variable [Module (ZMod p) X] [Module (ZMod p) Y]

/-- The rank identity `rank ker (f ∘ π) = rank ker π + rank ker f`, specialized to
`π = id`. -/
example (f : X →ₗ[ZMod p] Y) :
    Module.rank (ZMod p) (LinearMap.ker (f.comp LinearMap.id)) =
      Module.rank (ZMod p) (LinearMap.ker (LinearMap.id : X →ₗ[ZMod p] X)) +
        Module.rank (ZMod p) (LinearMap.ker f) :=
  KernelRoom.rank_ker_comp_of_surjective p _ _ fun x => ⟨x, rfl⟩

end Linear

section Reachable

variable {G : Type u} [AddCommGroup G]
variable (E : AddSubgroup G) (β : Ordinal.{0})

/-- The map from the reachable space to the jump space does not depend on the decomposition
`x = e + z` with `e ∈ E` and `z ∈ G_β` used to compute it. -/
example (x : reachableNum p E 0 β) (e : G) (he : e ∈ E)
    (hres : (x : G) - e ∈ ulmSubgroup p β) :
    reachableToJumpLinearMap p E β
        ((reachableDenSubmodule p E 0 β).mkQ x) =
      QuotientAddGroup.mk (reachableAnchorMultipleOf p E β x e he hres) :=
  reachableToJumpLinearMap_mk_of_anchor p E β x e he hres

/-- The map from the reachable space to the jump space is onto. -/
example : Function.Surjective (reachableToJumpLinearMap p E β) :=
  reachableToJumpLinearMap_surjective p E β

/-- Its kernel is the room, as a linear equivalence and not only an equality of ranks. -/
example : room p E β ≃ₗ[ZMod p]
    LinearMap.ker (reachableToJumpLinearMap p E β) :=
  roomEquivReachableKernel p E β

/-- Hence `dim (reachable space) = dim R_β + dim S_β`. -/
example : reachableInvariant p E 0 β =
    roomInvariant p E β + jumpInvariant p E β :=
  reachable_rank_eq_room_add_jump p E β

/-- Each reachable space embeds in the room at height `0`. -/
example : Function.Injective (reachableToRoomZeroLinearMap p E β) :=
  reachableToRoomZeroLinearMap_injective p E β

/-- The images decrease as the height increases. -/
example {γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    reachableSubspace p E γ ≤ reachableSubspace p E β :=
  reachableSubspace_antitone p E hβγ

/-- Restriction to a lower height commutes with the embeddings into the room at height `0`. -/
example {γ : Ordinal.{0}} (hβγ : β ≤ γ)
    (q : reachableSpace p E 0 γ) :
    reachableToRoomZeroLinearMap p E β (reachableRestriction p E hβγ q) =
      reachableToRoomZeroLinearMap p E γ q :=
  reachableRestriction_toRoomZero p E hβγ q

/-- Restriction commutes with the maps to the jump spaces. -/
example {γ : Ordinal.{0}} (hβγ : β ≤ γ)
    (q : reachableSpace p E 0 γ) :
    reachableToJumpLinearMap p E β (reachableRestriction p E hβγ q) =
      jumpRestriction p E hβγ (reachableToJumpLinearMap p E γ q) :=
  reachableToJump_restriction p E hβγ q

/-- The room at each height embeds in the room at height `0`. -/
example : Function.Injective (roomToRoomZeroLinearMap p E β) :=
  roomToRoomZeroLinearMap_injective p E β

/-- Its image has dimension `dim R_β`. -/
example : Module.rank (ZMod p) (roomSubspace p E β) =
    roomInvariant p E β :=
  roomSubspace_rank p E β

/-- The images decrease as the height increases. -/
example {γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    roomSubspace p E γ ≤ roomSubspace p E β :=
  roomSubspace_antitone p E hβγ

end Reachable

section Stage

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
variable {β : Ordinal.{0}}
variable (hsucc : IsHeightFloorAt p φ (Order.succ β))
variable (hβ : IsHeightFloorAt p φ β)

/-- If `p^β B ≤ F`, the room–kernel budget at `β` holds. -/
example (htail : ulmSubgroup p β (G := B) ≤ F) :
    KernelRoom.KernelRoomBudgetAt p φ β hsucc hβ :=
  KernelRoom.KernelRoomBudgetAt.of_ulmSubgroup_le p φ β hsucc hβ htail

/-- The rank of the jump kernel does not depend on the proofs of the height floor. -/
example (hsucc' : IsHeightFloorAt p φ (Order.succ β))
    (hβ' : IsHeightFloorAt p φ β) :
    jumpKernelInvariant p φ hsucc hβ =
      jumpKernelInvariant p φ hsucc' hβ' :=
  jumpKernelInvariant_proof_irrel p φ hsucc hsucc' hβ hβ'

/-- The selector kernel has rank `dim R_β(B, F) + dim ker ḡ_β`. -/
example :
    Module.rank (ZMod p)
        (LinearMap.ker (KernelRoom.selectorResidueMap p φ hsucc hβ)) =
      roomInvariant p F β + jumpKernelInvariant p φ hsucc hβ :=
  KernelRoom.rank_selectorKernel_eq_room_add_jumpKernel p φ hsucc hβ

/-- Hence the room–kernel budget says exactly that the selector kernel has rank at most
`dim R_β(A, E)`. -/
example : KernelRoom.KernelRoomBudgetAt p φ β hsucc hβ ↔
    Module.rank (ZMod p)
        (LinearMap.ker (KernelRoom.selectorResidueMap p φ hsucc hβ)) ≤
      roomInvariant p E β :=
  KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le p φ β hsucc hβ

/-- Jump maps commute with restriction to a lower height. -/
example (hfloor : IsHeightFloorOn p φ) {γ : Ordinal.{0}}
    (hβγ : β ≤ γ) (q : jumpSpace p F γ) :
    jumpRestriction p E hβγ
        (jumpLinearMap p φ (hfloor (Order.succ γ)) (hfloor γ) q) =
      jumpLinearMap p φ (hfloor (Order.succ β)) (hfloor β)
        (jumpRestriction p F hβγ q) :=
  jumpRestriction_jumpLinearMap p φ hfloor hβγ q

end Stage

section HeightSelection

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
variable (hfloor : IsHeightFloorOn p φ)
variable {ι : Type v} [Fintype ι]
variable [FiniteDimensional (ZMod p) (room p F 0)]
variable [FiniteDimensional (ZMod p) (room p E 0)]

/-- Given a base map whose residue kernels have the rank of the selector kernels, the
room–kernel budgets give an injective map into the affine access sets. -/
example (Φ₀ : room p F 0 →ₗ[ZMod p] room p E 0)
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (reachableSubspace p F))
    (hresidue : ∀ β : Ordinal.{0},
      Module.rank (ZMod p)
          (LinearMap.ker (HeightRado.residueMap Φ₀
            (reachableSubspace p F) (roomSubspace p E) β)) =
        Module.rank (ZMod p)
          (LinearMap.ker (KernelRoom.selectorResidueMap p φ
            (hfloor (Order.succ β)) (hfloor β))))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess Φ₀ (roomSubspace p E) b r) :=
  KernelRoom.hasInjectiveRealization p φ hfloor Φ₀ b r hcompat hresidue fun β =>
    (KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le
      p φ β (hfloor (Order.succ β)) (hfloor β)).mp (hbudget β)

end HeightSelection

section ConstructedHeightSelection

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
variable (hfloor : IsHeightFloorOn p φ)
variable {ι : Type v} [Fintype ι]
variable [FiniteDimensional (ZMod p) (room p F 0)]
variable [FiniteDimensional (ZMod p) (room p E 0)]

/-- With the base map `heightCellBaseMap` constructed from `φ`, the room–kernel budgets
give the selector directly. -/
example (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (reachableSubspace p F))
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess
        (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
        (roomSubspace p E) b r) :=
  HeightCell.hasInjectiveHeightCellSelection_of_budget
    p φ hfloor b r hcompat hbudget

end ConstructedHeightSelection
