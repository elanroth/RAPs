/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.SocleLift

/-!
# Lifting the selector to the socles

The selector chosen by Rado's theorem is a map of rooms
`P_0(B) / (F ∩ P_0(B)) → P_0(A) / (E ∩ P_0(A))`. This file pins the statements that lift it
to an injective linear map `P_0(B) → P_0(A)` that agrees with `φ` on `F ∩ P_0(B)`, induces
the selector on rooms, and preserves every height relation `x - e ∈ p^β B` with `e ∈ F`.
It also pins the route from the room–kernel budget to such a lift. The test fails if the
lift loses injectivity, compatibility with `φ` or with the selector, or the height
condition.
-/

noncomputable section

open Module Ordinal

universe u v

section Concrete

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A}

variable {ι : Type v} [Fintype ι]
variable [FiniteDimensional (ZMod p) (room p F 0)]
variable [FiniteDimensional (ZMod p) (room p E 0)]

/-- The height relations `x - e ∈ p^β B` are preserved also in the form `x + e`. -/
example (φ : F →+ E)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (hΦ : SocleLift.IsMarkedHeightFloor p φ Φ)
    (β : Ordinal.{0}) (x : pSocleAt p 0 (G := B)) (e : F)
    (hxe : (x : B) + (e : B) ∈ ulmSubgroup p β) :
    (Φ x : A) + (φ e : A) ∈ ulmSubgroup p β :=
  SocleLift.IsMarkedHeightFloor.add_mem p hΦ β x e hxe

/-- An injective selector with values in the access sets lifts to an injective map of
socles that preserves every height relation with `F`. -/
example (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hL : Function.Injective L)
    (haccess : ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i) :
    ∃ Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A),
      Function.Injective Φ ∧
      Φ.comp (roomSubmodule p F 0).subtype = SocleLift.markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ ∧
      SocleLift.IsMarkedHeightFloor p φ Φ :=
  SocleLift.exists_injective_heightCompatible_socle_lift
    p φ hφ hfloor b r hcompat L hL haccess

/-- The room–kernel budget gives an injective, height-compatible lift to the socles. -/
example (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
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
      Φ.comp (roomSubmodule p F 0).subtype = SocleLift.markedSocleMap p φ ∧
      (roomSubmodule p E 0).mkQ.comp Φ =
        L.comp (roomSubmodule p F 0).mkQ ∧
      SocleLift.IsMarkedHeightFloor p φ Φ :=
  SocleLift.exists_injective_heightCompatible_socle_lift_of_budget
    p φ hφ hfloor b r hcompat hbudget

end Concrete
