/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.HeightRado
import RAPs.BackForth.JumpMap
import RAPs.BackForth.Reachable

/-!
# The room–kernel inequality

Let `B` and `A` be abelian `p`-groups, `F ≤ B` and `E ≤ A` subgroups, and `g : F → E` a
height-nondecreasing homomorphism. In the odd case of the paper's characterization of the
back-and-forth relations, the condition at a height `β` of the window is the **room–kernel
inequality**

`dim R_β(B,F) + dim ker ḡ_β ≤ dim R_β(A,E)`,

where `R_β` is the room and `ḡ_β : S_β(B,F) → S_β(A,E)` the jump map. This file explains where
the left-hand side comes from and connects the inequality to Rado's theorem.

In the middle case of the odd step, the order-`p` elements to be matched are filtered by their
reach. The reachable space `C_β(B,F)` (`reachableSpace p F 0 β`) consists of the classes,
modulo `F`, of elements of order `p` that have height at least `β` after adding an element of
`F`. The map `π_β : C_β(B,F) → S_β(B,F)` sends such a class `[x]`, written `x = f + z` with
`f ∈ F` and `z ∈ B_β`, to `[p f]`; it is onto with kernel `R_β(B,F)`. Composing with the jump
map gives `Δ_β = ḡ_β ∘ π_β`, and the exact sequence `0 → R_β(B,F) → ker Δ_β → ker ḡ_β → 0` gives

`dim ker Δ_β = dim R_β(B,F) + dim ker ḡ_β`

(`rank_selectorKernel_eq_room_add_jumpKernel`). So the room–kernel inequality says exactly that
`ker Δ_β` fits into the target room, which is the kernel bound that Rado's theorem for affine
choices (`HeightRado`) needs in order to match all the elements injectively
(`hasInjectiveRealization`).

## Main definitions

* `KernelRoom.selectorResidueMap p g h₁ h₂`: the map `Δ_β = ḡ_β ∘ π_β : C_β(B,F) → S_β(A,E)`.
* `KernelRoom.KernelRoomBudgetAt p g β h₁ h₂`: the room–kernel inequality at `β`.
* `KernelRoom.InWindow α β`: `β` lies in the window `[ω·α, ω·α + ω)` on which the odd condition
  at `α` asks for the room–kernel inequality.

## Main statements

* `KernelRoom.rank_ker_comp_of_surjective`: if `π` is onto, then
  `dim ker (f ∘ π) = dim ker π + dim ker f`.
* `KernelRoom.rank_selectorKernel_eq_room_add_jumpKernel`:
  `dim ker Δ_β = dim R_β(B,F) + dim ker ḡ_β`.
* `KernelRoom.hasInjectiveRealization`: the room–kernel inequality at every level gives an
  injective choice of images from the affine sets of Rado's theorem.
* `KernelRoom.KernelRoomBudgetAt.of_ulmSubgroup_le`: the inequality at `β` holds whenever
  `B_β ≤ F`.
-/

open Module Ordinal

universe u v

variable (p : ℕ) [hp : Fact p.Prime]

namespace KernelRoom

variable {X Y Z : Type u}
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

/-- The restriction of `π : X → Y` to a map `ker (f ∘ π) → ker f`. -/
noncomputable def kerCompToKer (π : X →ₗ[ZMod p] Y) (f : Y →ₗ[ZMod p] Z) :
    LinearMap.ker (f.comp π) →ₗ[ZMod p] LinearMap.ker f where
  toFun x := ⟨π x, x.2⟩
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

/-- If `π` is onto, so is its restriction `ker (f ∘ π) → ker f`. -/
theorem kerCompToKer_surjective (π : X →ₗ[ZMod p] Y) (f : Y →ₗ[ZMod p] Z)
    (hπ : Function.Surjective π) : Function.Surjective (kerCompToKer p π f) := by
  intro y
  obtain ⟨x, hx⟩ := hπ y
  exact ⟨⟨x, by simp [hx]⟩, Subtype.ext hx⟩

/-- The inclusion of `ker π` into the kernel of `ker (f ∘ π) → ker f`. -/
noncomputable def kerToKerCompKernel (π : X →ₗ[ZMod p] Y) (f : Y →ₗ[ZMod p] Z) :
    LinearMap.ker π →ₗ[ZMod p] LinearMap.ker (kerCompToKer p π f) where
  toFun x := ⟨⟨x, by simp [LinearMap.mem_ker.mp x.2]⟩, Subtype.ext x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel of `ker (f ∘ π) → ker f` is `ker π`. -/
noncomputable def kerEquivKerCompToKer (π : X →ₗ[ZMod p] Y) (f : Y →ₗ[ZMod p] Z) :
    LinearMap.ker π ≃ₗ[ZMod p] LinearMap.ker (kerCompToKer p π f) :=
  LinearEquiv.ofBijective (kerToKerCompKernel p π f)
    ⟨fun _ _ h => Subtype.ext (congrArg (·.1.1) h),
      fun y => ⟨⟨y.1, congrArg Subtype.val y.2⟩, rfl⟩⟩

/-- If `π : X → Y` is onto, then `dim ker (f ∘ π) = dim ker π + dim ker f`, from the exact
sequence `0 → ker π → ker (f ∘ π) → ker f → 0`. -/
theorem rank_ker_comp_of_surjective (π : X →ₗ[ZMod p] Y) (f : Y →ₗ[ZMod p] Z)
    (hπ : Function.Surjective π) :
    Module.rank (ZMod p) (LinearMap.ker (f.comp π)) =
      Module.rank (ZMod p) (LinearMap.ker π) +
        Module.rank (ZMod p) (LinearMap.ker f) := by
  rw [LinearMap.rank_eq_of_surjective (kerCompToKer_surjective p π f hπ),
    ← (kerEquivKerCompToKer p π f).rank_eq, add_comm]

end KernelRoom

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

namespace KernelRoom

/-! ### The exact sequence `0 → R_β(B,F) → ker Δ_β → ker ḡ_β → 0` -/

/-- The map `Δ_β = ḡ_β ∘ π_β : C_β(B,F) → S_β(A,E)`, where `C_β(B,F)` is the reachable space
`reachableSpace p F 0 β` and `π_β : C_β(B,F) → S_β(B,F)` sends the class of `x = f + z`,
with `f ∈ F` and `z ∈ B_β`, to `[p f]`. -/
noncomputable def selectorResidueMap {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    reachableSpace p F 0 β →ₗ[ZMod p] jumpSpace p E β :=
  (jumpLinearMap p φ hsucc hβ).comp (reachableToJumpLinearMap p F β)

/-- The restriction of `π_β` to a map `ker Δ_β → ker ḡ_β`. -/
noncomputable def selectorKernelToJump {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    LinearMap.ker (selectorResidueMap p φ hsucc hβ) →ₗ[ZMod p]
      LinearMap.ker (jumpLinearMap p φ hsucc hβ) :=
  kerCompToKer p (reachableToJumpLinearMap p F β)
    (jumpLinearMap p φ hsucc hβ)

/-- The map `ker Δ_β → ker ḡ_β` is onto. -/
theorem selectorKernelToJump_surjective
    {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    Function.Surjective (selectorKernelToJump p φ hsucc hβ) :=
  kerCompToKer_surjective p (reachableToJumpLinearMap p F β)
    (jumpLinearMap p φ hsucc hβ)
    (reachableToJumpLinearMap_surjective p F β)

/-- The kernel of `ker Δ_β → ker ḡ_β` is the source room `R_β(B,F)`. Together with
`selectorKernelToJump_surjective`, this is the exact sequence
`0 → R_β(B,F) → ker Δ_β → ker ḡ_β → 0`. -/
noncomputable def roomEquivSelectorKernelKernel
    {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    room p F β ≃ₗ[ZMod p]
      LinearMap.ker (selectorKernelToJump p φ hsucc hβ) :=
  (roomEquivReachableKernel p F β).trans
    (kerEquivKerCompToKer p (reachableToJumpLinearMap p F β)
      (jumpLinearMap p φ hsucc hβ))

/-- `dim ker Δ_β = dim R_β(B,F) + dim ker ḡ_β`: the left-hand side of the room–kernel
inequality is the dimension of `ker Δ_β`. -/
theorem rank_selectorKernel_eq_room_add_jumpKernel
    {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    Module.rank (ZMod p)
        (LinearMap.ker (selectorResidueMap p φ hsucc hβ)) =
      roomInvariant p F β + jumpKernelInvariant p φ hsucc hβ := by
  unfold selectorResidueMap roomInvariant jumpKernelInvariant
  rw [rank_ker_comp_of_surjective p _ _ (reachableToJumpLinearMap_surjective p F β),
    ← (roomEquivReachableKernel p F β).rank_eq]

/-! ### Rado's theorem from the room–kernel inequality -/

/-- **The room–kernel inequality gives the Rado matching.** Inside the rooms `R_0(B,F)` and
`R_0(A,E)` take the filtrations `X β` (the image of `C_β(B,F)`) and `Z β` (the image of
`R_β(A,E)`). Let `Φ₀ : R_0(B,F) → R_0(A,E)` be linear with `dim ker Φ̂_β = dim ker Δ_β` at every
`β`, where `Φ̂_β : X β → R_0(A,E) / Z β` is induced by `Φ₀`, and let `b` be a basis with reaches
`r` compatible with `X`. If `dim ker Δ_β ≤ dim R_β(A,E)` at every `β`, then there is an
injective linear map sending each `b i` into `Φ₀ (b i) + Z (r i)`. -/
theorem hasInjectiveRealization
    {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {ι : Type v} [Fintype ι]
    [FiniteDimensional (ZMod p) (room p F 0)]
    [FiniteDimensional (ZMod p) (room p E 0)]
    (Φ₀ : room p F 0 →ₗ[ZMod p] room p E 0)
    (b : Basis ι (ZMod p) (room p F 0))
    (r : ι → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r
      (reachableSubspace p F))
    (hresidue : ∀ β : Ordinal.{0},
      Module.rank (ZMod p)
          (LinearMap.ker (HeightRado.residueMap Φ₀
            (reachableSubspace p F) (roomSubspace p E) β)) =
        Module.rank (ZMod p)
          (LinearMap.ker (selectorResidueMap p φ
            (hfloor (Order.succ β)) (hfloor β))))
    (hbudget : ∀ β : Ordinal.{0},
      Module.rank (ZMod p)
          (LinearMap.ker (selectorResidueMap p φ
            (hfloor (Order.succ β)) (hfloor β))) ≤
        roomInvariant p E β) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess Φ₀ (roomSubspace p E) b r) := by
  refine HeightRado.hasInjectiveRealization_affineAccess_of_rank_budget
    Φ₀ (reachableSubspace p F) (roomSubspace p E) b r hcompat fun β => ?_
  rw [hresidue β, roomSubspace_rank]
  exact hbudget β

/-! ### The room–kernel inequality -/

/-- `β` lies in the window `[ω·α, ω·α + ω)` on which the odd condition at `α` compares rooms
and asks for the room–kernel inequality. -/
def InWindow (α β : Ordinal.{0}) : Prop :=
  ω * α ≤ β ∧ β < ω * α + ω

/-- The **room–kernel inequality** at `β` for `φ : F → E`:
`dim R_β(B,F) + dim ker φ̄_β ≤ dim R_β(A,E)`. -/
def KernelRoomBudgetAt {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) : Prop :=
  roomInvariant p F β + jumpKernelInvariant p φ hsucc hβ ≤
    roomInvariant p E β

/-- The room–kernel inequality at `β` says exactly `dim ker Δ_β ≤ dim R_β(A,E)`. -/
theorem KernelRoomBudgetAt.iff_selectorKernelRank_le
    {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    KernelRoomBudgetAt p φ β hsucc hβ ↔
      Module.rank (ZMod p)
          (LinearMap.ker (selectorResidueMap p φ hsucc hβ)) ≤
        roomInvariant p E β := by
  rw [KernelRoomBudgetAt, rank_selectorKernel_eq_room_add_jumpKernel]

/-- If `B_β ≤ F`, the room–kernel inequality at `β` holds whatever the target: the room
`R_β(B,F)` is zero, and so is the source jump space `S_β(B,F)`, hence the kernel of the jump
map. -/
theorem KernelRoomBudgetAt.of_ulmSubgroup_le
    {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β)
    (htail : ulmSubgroup p β (G := B) ≤ F) :
    KernelRoomBudgetAt p φ β hsucc hβ := by
  have hroom : roomInvariant p F β = 0 :=
    rank_zero_iff.mpr ((room_subsingleton_iff p F β).mpr fun _ hx => htail hx.2)
  rw [KernelRoomBudgetAt, hroom, (jumpKernelInvariant_eq_zero_iff p φ hsucc hβ).mpr
    (jumpMap_injective_of_source_subsingleton p φ hsucc hβ
      (jumpSpace_subsingleton_of_ulmSubgroup_le p F β htail)), zero_add]
  exact zero_le

end KernelRoom
