/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpSpace

/-!
# The reachable space and the exact sequence room → reachable → jump

Let `E` be a subgroup of an abelian `p`-group `G`, with `G_β = p^β G` and `P_β = G[p] ∩ G_β`. The
**reachable space** at `β` is

`C_β(G, E) = (P_0 ∩ (E + G_β)) / (E ∩ P_0)`,

the elements of order dividing `p` that lie in `E` up to an error in `G_β`, modulo `E`. This file
proves that it sits in a short exact sequence of `ℤ/p`-vector spaces

`0 → R_β(G, E) → C_β(G, E) → S_β(G, E) → 0`

with the room `R_β(G, E) = P_β / (E ∩ P_β)` and the jump space
`S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`. The second map `π_β` sends the class of `u = e + z`,
with `e ∈ E` and `z ∈ G_β`, to the class of `p e = -p z`; it does not depend on the decomposition.
Hence `dim C_β(G, E) = dim R_β(G, E) + dim S_β(G, E)`.

Inside `R_0(G, E) = P_0 / (E ∩ P_0)` the images `X_β` of `C_β(G, E)` and `Z_β` of `R_β(G, E)` are
decreasing in `β`, with `Z_β ≤ X_β`, and a class of `X_β` lies in `Z_β` exactly when `π_β` kills
it. These filtrations are the input to the Rado-type selection that answers a challenge in the odd
case of the main theorem (`RAPs.BackForth.HeightRado`, `RAPs.BackForth.KernelRoom`): the composite
of `π_β` with the jump map `ḡ_β` is what the room–kernel inequality controls.

## Main definitions

* `reachableNum p E ρ σ`: the subgroup `P_ρ ∩ (E + G_σ)`; `reachableSpace p E ρ σ` is its
  quotient by `E ∩ P_ρ`, and `reachableInvariant` its dimension. The library uses `ρ = 0`.
* `reachableToJumpLinearMap p E β`: the map `π_β : C_β(G, E) → S_β(G, E)`.
* `roomToReachableLinearMap p E β`: the inclusion `R_β(G, E) → C_β(G, E)`.
* `reachableSubspace p E β`, `roomSubspace p E β`: the subspaces `X_β` and `Z_β` of `R_0(G, E)`.

## Main statements

* `reachablePreMap_eq_mk_anchorMultipleOf`: `π_β` does not depend on the decomposition `u = e + z`.
* `reachableToJumpLinearMap_surjective`: `π_β` is onto.
* `roomEquivReachableKernel`: the kernel of `π_β` is the room `R_β(G, E)`.
* `reachable_rank_eq_room_add_jump`: `dim C_β(G, E) = dim R_β(G, E) + dim S_β(G, E)`.
* `reachableToRoomZero_mem_roomSubspace_iff`: a class of `X_β` lies in `Z_β` iff `π_β` kills it.
* `reachableSubspace_antitone`, `roomSubspace_antitone`: both filtrations decrease.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G : Type u} [AddCommGroup G]

/-! ### The reachable quotient -/

/-- The reachable numerator `P_ρ(G) ∩ (E + G_σ)`. -/
noncomputable def reachableNum (E : AddSubgroup G) (ρ σ : Ordinal.{0}) :
    AddSubgroup G :=
  pSocleAt p ρ ⊓ (E ⊔ ulmSubgroup p σ)

/-- The reachable numerator lies in `G[p]`, so it is a vector space over `ℤ/p`. -/
noncomputable instance reachableNum_module (E : AddSubgroup G)
    (ρ σ : Ordinal.{0}) : Module (ZMod p) (reachableNum p E ρ σ) :=
  AddCommGroup.zmodModule (n := p) fun x ↦
    Subtype.ext ((mem_pSocleAt p ρ (x : G)).1 x.property.1).1

/-- The denominator `E ∩ P_ρ`, as a subgroup of the reachable numerator. -/
noncomputable def reachableDen (E : AddSubgroup G) (ρ σ : Ordinal.{0}) :
    AddSubgroup (reachableNum p E ρ σ) :=
  (E ⊓ pSocleAt p ρ).comap (reachableNum p E ρ σ).subtype

/-- The reachable denominator as a `ZMod p`-submodule. -/
noncomputable def reachableDenSubmodule (E : AddSubgroup G)
    (ρ σ : Ordinal.{0}) : Submodule (ZMod p) (reachableNum p E ρ σ) :=
  AddSubgroup.toZModSubmodule p (reachableDen p E ρ σ)

/-- The **reachable space** `(P_ρ ∩ (E + G_σ)) / (E ∩ P_ρ)`; for `ρ = 0` and `σ = β` this is
`C_β(G, E)`, the elements of `G[p]` that lie in `E + G_β`, modulo `E`. -/
abbrev reachableSpace (E : AddSubgroup G) (ρ σ : Ordinal.{0}) : Type u :=
  reachableNum p E ρ σ ⧸ reachableDenSubmodule p E ρ σ

/-- The dimension of the reachable space over `ℤ/p`, a cardinal. -/
noncomputable def reachableInvariant (E : AddSubgroup G)
    (ρ σ : Ordinal.{0}) : Cardinal :=
  Module.rank (ZMod p) (reachableSpace p E ρ σ)

/-! ### Restriction to an earlier reach -/

/-- For `β ≤ γ`, the inclusion `P_0 ∩ (E + G_γ) ≤ P_0 ∩ (E + G_β)`. -/
noncomputable def reachableNumRestriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    reachableNum p E 0 γ →+ reachableNum p E 0 β where
  toFun x :=
    ⟨(x : G), ⟨x.property.1,
      (sup_le_sup_left (ulmSubgroup_antitone p hβγ) E) x.property.2⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The inclusion `reachableNumRestriction` maps the denominator `E ∩ P_0` into itself. -/
lemma reachableDen_maps_restriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    reachableDenSubmodule p E 0 γ ≤
      (reachableDenSubmodule p E 0 β).comap
        ((reachableNumRestriction p E hβγ).toZModLinearMap p) :=
  fun _ => id

/-- The linear map `C_γ(G, E) → C_β(G, E)` induced by inclusion, for `β ≤ γ`. -/
noncomputable def reachableRestriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    reachableSpace p E 0 γ →ₗ[ZMod p] reachableSpace p E 0 β :=
  (reachableDenSubmodule p E 0 γ).mapQ
    (reachableDenSubmodule p E 0 β)
    ((reachableNumRestriction p E hβγ).toZModLinearMap p)
    (reachableDen_maps_restriction p E hβγ)

@[simp] theorem reachableRestriction_mk (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) (x : reachableNum p E 0 γ) :
    reachableRestriction p E hβγ
        ((reachableDenSubmodule p E 0 γ).mkQ x) =
      (reachableDenSubmodule p E 0 β).mkQ
        (reachableNumRestriction p E hβγ x) :=
  Submodule.mapQ_apply _ _ _ x

/-! ### The canonical map `C(0,β) → S_β` -/

omit hp in
/-- Every `u ∈ P_0 ∩ (E + G_β)` can be written `u = e + z` with `e ∈ E` and `z ∈ G_β`. -/
lemma exists_reachableAnchor (E : AddSubgroup G) (β : Ordinal.{0})
    (x : reachableNum p E 0 β) :
    ∃ e : G, e ∈ E ∧ (x : G) - e ∈ ulmSubgroup p β := by
  obtain ⟨e, he, z, hz, hez⟩ := AddSubgroup.mem_sup.1 x.property.2
  exact ⟨e, he, by rwa [← hez, add_sub_cancel_left]⟩

/-- A chosen `e ∈ E` with `u - e ∈ G_β`, for `u ∈ P_0 ∩ (E + G_β)`. Only the class of `p e` in
the jump space is used, and it does not depend on the choice. -/
noncomputable def reachableAnchor (E : AddSubgroup G) (β : Ordinal.{0})
    (x : reachableNum p E 0 β) : G :=
  Classical.choose (exists_reachableAnchor p E β x)

omit hp in
/-- The chosen anchor `e` lies in `E`. -/
lemma reachableAnchor_mem (E : AddSubgroup G) (β : Ordinal.{0})
    (x : reachableNum p E 0 β) : reachableAnchor p E β x ∈ E :=
  (Classical.choose_spec (exists_reachableAnchor p E β x)).1

omit hp in
/-- The residual `u - e` of the chosen anchor lies in `G_β`. -/
lemma reachableResidual_mem (E : AddSubgroup G) (β : Ordinal.{0})
    (x : reachableNum p E 0 β) :
    (x : G) - reachableAnchor p E β x ∈ ulmSubgroup p β :=
  (Classical.choose_spec (exists_reachableAnchor p E β x)).2

/-- The element `p e ∈ pE ∩ G_{β+1}` for the chosen `e`; it lies in `G_{β+1}` because
`p e = -p (u - e)` and `u - e ∈ G_β`. -/
noncomputable def reachableAnchorMultiple (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : reachableNum p E 0 β) : jumpNum p E β := by
  refine ⟨p • reachableAnchor p E β x, ?_⟩
  constructor
  · exact ⟨reachableAnchor p E β x, reachableAnchor_mem p E β x, rfl⟩
  · rw [ulmSubgroup_succ]
    refine ⟨-((x : G) - reachableAnchor p E β x),
      (ulmSubgroup p β).neg_mem (reachableResidual_mem p E β x), ?_⟩
    have hx0 : p • (x : G) = 0 :=
      (mem_pSocleAt p 0 (x : G)).1 x.property.1 |>.1
    simp [smul_sub, hx0]

/-- The element `p e ∈ pE ∩ G_{β+1}` for any `e ∈ E` with `u - e ∈ G_β`. -/
def reachableAnchorMultipleOf (E : AddSubgroup G) (β : Ordinal.{0})
    (x : reachableNum p E 0 β) (e : G) (he : e ∈ E)
    (hres : (x : G) - e ∈ ulmSubgroup p β) : jumpNum p E β := by
  refine ⟨p • e, ?_⟩
  constructor
  · exact ⟨e, he, rfl⟩
  · rw [ulmSubgroup_succ]
    refine ⟨-((x : G) - e), (ulmSubgroup p β).neg_mem hres, ?_⟩
    have hx0 : p • (x : G) = 0 :=
      (mem_pSocleAt p 0 (x : G)).1 x.property.1 |>.1
    simp [smul_sub, hx0]

/-- The additive map `P_0 ∩ (E + G_β) → S_β(G, E)`, `u ↦ [p e]`. The chosen `e` need not depend
additively on `u`, but the defect lies in `E ∩ G_β`, so it vanishes in the jump space. -/
noncomputable def reachablePreMap (E : AddSubgroup G) (β : Ordinal.{0}) :
    reachableNum p E 0 β →+ jumpSpace p E β where
  toFun x := QuotientAddGroup.mk (reachableAnchorMultiple p E β x)
  map_zero' := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    change p • reachableAnchor p E β 0 ∈ jumpDen p E β
    refine ⟨reachableAnchor p E β 0, ⟨reachableAnchor_mem p E β 0, ?_⟩, rfl⟩
    have hres := reachableResidual_mem p E β (0 : reachableNum p E 0 β)
    change (0 : G) - reachableAnchor p E β 0 ∈ ulmSubgroup p β at hres
    simpa using (ulmSubgroup p β).neg_mem hres
  map_add' x y := by
    change QuotientAddGroup.mk (reachableAnchorMultiple p E β (x + y)) =
      QuotientAddGroup.mk
        (reachableAnchorMultiple p E β x + reachableAnchorMultiple p E β y)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change p • reachableAnchor p E β (x + y) -
        (p • reachableAnchor p E β x + p • reachableAnchor p E β y) ∈
      jumpDen p E β
    let d := reachableAnchor p E β (x + y) -
      reachableAnchor p E β x - reachableAnchor p E β y
    refine ⟨d, ?_, ?_⟩
    · constructor
      · exact E.sub_mem
          (E.sub_mem (reachableAnchor_mem p E β (x + y))
            (reachableAnchor_mem p E β x))
          (reachableAnchor_mem p E β y)
      · have hxy := reachableResidual_mem p E β (x + y)
        have hx := reachableResidual_mem p E β x
        have hy := reachableResidual_mem p E β y
        have hres :
            ((x + y : reachableNum p E 0 β) : G) -
                reachableAnchor p E β (x + y) -
              ((x : G) - reachableAnchor p E β x) -
              ((y : G) - reachableAnchor p E β y) ∈
            ulmSubgroup p β :=
          (ulmSubgroup p β).sub_mem
            ((ulmSubgroup p β).sub_mem hxy hx) hy
        change d ∈ ulmSubgroup p β
        convert (ulmSubgroup p β).neg_mem hres using 1
        simp [d]
        abel
    · simp [d, smul_sub]
      abel

omit hp in
/-- **Independence of the decomposition.** Every `e ∈ E` with `u - e ∈ G_β` gives the same
class `[p e]` in the jump space as the chosen one. -/
theorem reachablePreMap_eq_mk_anchorMultipleOf (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : reachableNum p E 0 β) (e : G) (he : e ∈ E)
    (hres : (x : G) - e ∈ ulmSubgroup p β) :
    reachablePreMap p E β x =
      QuotientAddGroup.mk (reachableAnchorMultipleOf p E β x e he hres) := by
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨reachableAnchor p E β x - e,
    ⟨E.sub_mem (reachableAnchor_mem p E β x) he, ?_⟩, smul_sub ..⟩
  show reachableAnchor p E β x - e ∈ ulmSubgroup p β
  convert (ulmSubgroup p β).sub_mem hres (reachableResidual_mem p E β x) using 1
  abel

/-- The map `u ↦ [p e]` kills `E ∩ P_0`, so it descends to `C_β(G, E)`. -/
lemma reachableDen_le_preMap_ker (E : AddSubgroup G) (β : Ordinal.{0}) :
    reachableDenSubmodule p E 0 β ≤
      LinearMap.ker ((reachablePreMap p E β).toZModLinearMap p) := by
  intro x hx
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨reachableAnchor p E β x - x,
    ⟨E.sub_mem (reachableAnchor_mem p E β x) hx.1, ?_⟩, (smul_sub ..).trans
      (sub_eq_self.2 x.2.1.1)⟩
  simpa using (ulmSubgroup p β).neg_mem (reachableResidual_mem p E β x)

/-- The linear map `π_β : C_β(G, E) → S_β(G, E)`, `[e + z] ↦ [p e]` for `e ∈ E`, `z ∈ G_β`. -/
noncomputable def reachableToJumpLinearMap (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableSpace p E 0 β →ₗ[ZMod p] jumpSpace p E β :=
  (reachableDenSubmodule p E 0 β).liftQ
    ((reachablePreMap p E β).toZModLinearMap p)
    (reachableDen_le_preMap_ker p E β)

@[simp] lemma reachableToJumpLinearMap_mk (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : reachableNum p E 0 β) :
    reachableToJumpLinearMap p E β
        ((reachableDenSubmodule p E 0 β).mkQ x) =
      QuotientAddGroup.mk (reachableAnchorMultiple p E β x) :=
  rfl

/-- `π_β` may be computed from any decomposition `u = e + z` with `e ∈ E` and `z ∈ G_β`. -/
lemma reachableToJumpLinearMap_mk_of_anchor (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : reachableNum p E 0 β) (e : G) (he : e ∈ E)
    (hres : (x : G) - e ∈ ulmSubgroup p β) :
    reachableToJumpLinearMap p E β
        ((reachableDenSubmodule p E 0 β).mkQ x) =
      QuotientAddGroup.mk (reachableAnchorMultipleOf p E β x e he hres) :=
  reachablePreMap_eq_mk_anchorMultipleOf p E β x e he hres

/-- `π_β` commutes with the restriction maps `C_γ → C_β` and `S_γ → S_β` for `β ≤ γ`. -/
theorem reachableToJump_restriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ)
    (q : reachableSpace p E 0 γ) :
    reachableToJumpLinearMap p E β (reachableRestriction p E hβγ q) =
      jumpRestriction p E hβγ (reachableToJumpLinearMap p E γ q) :=
  Quotient.inductionOn q fun x => reachableToJumpLinearMap_mk_of_anchor p E β
    (reachableNumRestriction p E hβγ x) _ (reachableAnchor_mem p E γ x)
    (ulmSubgroup_antitone p hβγ (reachableResidual_mem p E γ x))

/-- `π_β` is onto: for `p e = p z` with `e ∈ E` and `z ∈ G_β`, the element `e - z` is a preimage
of `[p e]`. -/
theorem reachableToJumpLinearMap_surjective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Surjective (reachableToJumpLinearMap p E β) := by
  refine fun q => Quotient.inductionOn q fun c => ?_
  obtain ⟨e, he, hpe⟩ := c.property.1
  obtain ⟨z, hz, hpz⟩ := (ulmSubgroup_succ p β).le c.property.2
  let u : reachableNum p E 0 β :=
    ⟨e - z, (mem_pSocleAt ..).2 ⟨by simp [smul_sub, hpe, hpz], by simp [ulmSubgroup_zero]⟩,
      AddSubgroup.mem_sup.2 ⟨e, he, -z, neg_mem hz, (sub_eq_add_neg e z).symm⟩⟩
  refine ⟨(reachableDenSubmodule p E 0 β).mkQ u, QuotientAddGroup.eq_iff_sub_mem.2
    ⟨reachableAnchor p E β u - e, ⟨E.sub_mem (reachableAnchor_mem p E β u) he, ?_⟩, ?_⟩⟩
  · have : (u : G) - e ∈ ulmSubgroup p β := by simpa [u] using neg_mem hz
    simpa using (ulmSubgroup p β).sub_mem this (reachableResidual_mem p E β u)
  · rw [smul_sub, hpe]
    rfl

/-! ### The reachable filtration inside the global socle quotient -/

/-- The inclusion `P_0 ∩ (E + G_β) → P_0`. -/
noncomputable def reachableNumToSocleAdd (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableNum p E 0 β →+ pSocleAt p 0 (G := G) where
  toFun := fun x ↦ ⟨(x : G), x.property.1⟩
  map_zero' := Subtype.ext rfl
  map_add' := fun _ _ ↦ Subtype.ext rfl

/-- The inclusion `P_0 ∩ (E + G_β) → P_0` as a linear map over `ℤ/p`. -/
noncomputable def reachableNumToSocle (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableNum p E 0 β →ₗ[ZMod p] pSocleAt p 0 (G := G) :=
  (reachableNumToSocleAdd p E β).toZModLinearMap p

/-- The inclusion into `P_0` maps the denominator `E ∩ P_0` to zero in `R_0(G, E)`. -/
lemma reachableDen_le_roomZero_ker (E : AddSubgroup G) (β : Ordinal.{0}) :
    reachableDenSubmodule p E 0 β ≤ LinearMap.ker
      ((roomSubmodule p E 0).mkQ.comp (reachableNumToSocle p E β)) :=
  fun x hx => (Submodule.Quotient.mk_eq_zero _).2 ⟨hx.1, x.property.1⟩

/-- The inclusion `C_β(G, E) → R_0(G, E) = P_0 / (E ∩ P_0)`. -/
noncomputable def reachableToRoomZeroLinearMap (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableSpace p E 0 β →ₗ[ZMod p] room p E 0 :=
  (reachableDenSubmodule p E 0 β).liftQ
    ((roomSubmodule p E 0).mkQ.comp (reachableNumToSocle p E β))
    (reachableDen_le_roomZero_ker p E β)

@[simp] lemma reachableToRoomZeroLinearMap_mk (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : reachableNum p E 0 β) :
    reachableToRoomZeroLinearMap p E β
        ((reachableDenSubmodule p E 0 β).mkQ x) =
      (roomSubmodule p E 0).mkQ (reachableNumToSocle p E β x) :=
  rfl

/-- The inclusions into `R_0(G, E)` commute with the restriction maps `C_γ → C_β`. -/
theorem reachableRestriction_toRoomZero (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ)
    (q : reachableSpace p E 0 γ) :
    reachableToRoomZeroLinearMap p E β (reachableRestriction p E hβγ q) =
      reachableToRoomZeroLinearMap p E γ q :=
  Quotient.inductionOn q fun _ => rfl

/-- The inclusion `C_β(G, E) → R_0(G, E)` is injective. -/
theorem reachableToRoomZeroLinearMap_injective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Injective (reachableToRoomZeroLinearMap p E β) :=
  (injective_iff_map_eq_zero _).2 fun q => Quotient.inductionOn q fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2
      ⟨((Submodule.Quotient.mk_eq_zero _).1 hx).1, x.property.1⟩

/-- The subspace `X_β` of `R_0(G, E) = P_0 / (E ∩ P_0)`: the image of `C_β(G, E)`, the classes of
elements of `G[p] ∩ (E + G_β)`. -/
noncomputable def reachableSubspace (E : AddSubgroup G) (β : Ordinal.{0}) :
    Submodule (ZMod p) (room p E 0) :=
  LinearMap.range (reachableToRoomZeroLinearMap p E β)

/-- `C_β(G, E)` is isomorphic to its image `X_β` in `R_0(G, E)`. -/
noncomputable def reachableEquivSubspace (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableSpace p E 0 β ≃ₗ[ZMod p] reachableSubspace p E β :=
  LinearEquiv.ofInjective (reachableToRoomZeroLinearMap p E β)
    (reachableToRoomZeroLinearMap_injective p E β)

@[simp] theorem reachableEquivSubspace_symm_toRoomZero
    (E : AddSubgroup G) (β : Ordinal.{0})
    (q : reachableSubspace p E β) :
    reachableToRoomZeroLinearMap p E β
        ((reachableEquivSubspace p E β).symm q) = (q : room p E 0) :=
  congrArg Subtype.val ((reachableEquivSubspace p E β).apply_symm_apply q)

/-- `dim X_β = dim C_β(G, E)`. -/
theorem reachableSubspace_rank (E : AddSubgroup G) (β : Ordinal.{0}) :
    Module.rank (ZMod p) (reachableSubspace p E β) =
      reachableInvariant p E 0 β :=
  (reachableEquivSubspace p E β).rank_eq.symm

/-- The subspaces `X_β` decrease: `X_γ ≤ X_β` for `β ≤ γ`. -/
theorem reachableSubspace_antitone (E : AddSubgroup G) {β γ : Ordinal.{0}}
    (hβγ : β ≤ γ) : reachableSubspace p E γ ≤ reachableSubspace p E β := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := (reachableDenSubmodule p E 0 γ).mkQ_surjective x
  exact ⟨(reachableDenSubmodule p E 0 β).mkQ (reachableNumRestriction p E hβγ u), rfl⟩

/-! ### The room inside the kernel -/

/-- The inclusion `P_β → P_0 ∩ (E + G_β)`. -/
noncomputable def roomNumToReachableAdd (E : AddSubgroup G) (β : Ordinal.{0}) :
    pSocleAt p β (G := G) →+ reachableNum p E 0 β where
  toFun := fun x =>
    ⟨(x : G),
      ⟨pSocleAt_antitone p (bot_le : (0 : Ordinal) ≤ β) x.property,
        AddSubgroup.mem_sup_right x.property.2⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' := by
    intro x y
    apply Subtype.ext
    rfl

/-- The inclusion `P_β → P_0 ∩ (E + G_β)` as a linear map over `ℤ/p`. -/
noncomputable def roomNumToReachable (E : AddSubgroup G) (β : Ordinal.{0}) :
    pSocleAt p β (G := G) →ₗ[ZMod p] reachableNum p E 0 β :=
  (roomNumToReachableAdd p E β).toZModLinearMap p

/-- The inclusion maps `E ∩ P_β` into `E ∩ P_0`, so it descends to the quotients. -/
lemma roomSubmodule_le_reachable_ker (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomSubmodule p E β ≤ LinearMap.ker
      ((reachableDenSubmodule p E 0 β).mkQ.comp
        (roomNumToReachable p E β)) :=
  fun x hx => (Submodule.Quotient.mk_eq_zero _).2 ⟨hx.1, (roomNumToReachable p E β x).2.1⟩

/-- The inclusion `R_β(G, E) → C_β(G, E)` induced by `P_β ≤ P_0 ∩ (E + G_β)`. -/
noncomputable def roomToReachableLinearMap (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    room p E β →ₗ[ZMod p] reachableSpace p E 0 β :=
  (roomSubmodule p E β).liftQ
    ((reachableDenSubmodule p E 0 β).mkQ.comp
      (roomNumToReachable p E β))
    (roomSubmodule_le_reachable_ker p E β)

@[simp] lemma roomToReachableLinearMap_mk (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : pSocleAt p β (G := G)) :
    roomToReachableLinearMap p E β ((roomSubmodule p E β).mkQ x) =
      (reachableDenSubmodule p E 0 β).mkQ (roomNumToReachable p E β x) :=
  rfl

/-- The map `R_β(G, E) → C_β(G, E)` is injective. -/
theorem roomToReachableLinearMap_injective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Injective (roomToReachableLinearMap p E β) :=
  (injective_iff_map_eq_zero _).2 fun q => Quotient.inductionOn q fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2
      ⟨((Submodule.Quotient.mk_eq_zero _).1 hx).1, x.property⟩

/-! ### The target-room filtration inside the global socle quotient -/

/-- The inclusion `R_β(G, E) → R_0(G, E)`, defined as the composite
`R_β(G, E) → C_β(G, E) → R_0(G, E)`. -/
noncomputable def roomToRoomZeroLinearMap (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    room p E β →ₗ[ZMod p] room p E 0 :=
  (reachableToRoomZeroLinearMap p E β).comp
    (roomToReachableLinearMap p E β)

@[simp] lemma roomToRoomZeroLinearMap_mk (E : AddSubgroup G)
    (β : Ordinal.{0}) (x : pSocleAt p β (G := G)) :
    roomToRoomZeroLinearMap p E β ((roomSubmodule p E β).mkQ x) =
      (roomSubmodule p E 0).mkQ
        (reachableNumToSocle p E β (roomNumToReachable p E β x)) :=
  rfl

/-- The map `R_β(G, E) → R_0(G, E)` is injective. -/
theorem roomToRoomZeroLinearMap_injective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Injective (roomToRoomZeroLinearMap p E β) :=
  (reachableToRoomZeroLinearMap_injective p E β).comp
    (roomToReachableLinearMap_injective p E β)

/-- The subspace `Z_β` of `R_0(G, E)`: the image of the room `R_β(G, E)`, the classes of
elements of `P_β`. -/
noncomputable def roomSubspace (E : AddSubgroup G) (β : Ordinal.{0}) :
    Submodule (ZMod p) (room p E 0) :=
  LinearMap.range (roomToRoomZeroLinearMap p E β)

/-- `R_β(G, E)` is isomorphic to its image `Z_β` in `R_0(G, E)`. -/
noncomputable def roomEquivSubspace (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    room p E β ≃ₗ[ZMod p] roomSubspace p E β :=
  LinearEquiv.ofInjective (roomToRoomZeroLinearMap p E β)
    (roomToRoomZeroLinearMap_injective p E β)

/-- `dim Z_β = dim R_β(G, E)`. -/
theorem roomSubspace_rank (E : AddSubgroup G) (β : Ordinal.{0}) :
    Module.rank (ZMod p) (roomSubspace p E β) =
      roomInvariant p E β :=
  (roomEquivSubspace p E β).rank_eq.symm

/-- The subspaces `Z_β` decrease: `Z_γ ≤ Z_β` for `β ≤ γ`. -/
theorem roomSubspace_antitone (E : AddSubgroup G) {β γ : Ordinal.{0}}
    (hβγ : β ≤ γ) : roomSubspace p E γ ≤ roomSubspace p E β := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := (roomSubmodule p E γ).mkQ_surjective x
  exact ⟨(roomSubmodule p E β).mkQ ⟨u, pSocleAt_antitone p hβγ u.property⟩, rfl⟩

/-- `π_β` kills the class of every element of `P_β`. -/
lemma reachableToJump_roomNum_zero (E : AddSubgroup G) (β : Ordinal.{0})
    (x : pSocleAt p β (G := G)) :
    reachableToJumpLinearMap p E β
        ((reachableDenSubmodule p E 0 β).mkQ
          (roomNumToReachable p E β x)) = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨_, ⟨reachableAnchor_mem p E β _, ?_⟩, rfl⟩
  rw [← sub_sub_cancel (x : G) (reachableAnchor ..)]
  exact (ulmSubgroup p β).sub_mem x.2.2
    (reachableResidual_mem p E β (roomNumToReachable p E β x))

/-- The composite `R_β(G, E) → C_β(G, E) → S_β(G, E)` is zero. -/
theorem reachableToJump_roomToReachable_zero (E : AddSubgroup G)
    (β : Ordinal.{0}) (q : room p E β) :
    reachableToJumpLinearMap p E β (roomToReachableLinearMap p E β q) = 0 :=
  Quotient.inductionOn q (reachableToJump_roomNum_zero p E β)

/-- The map `R_β(G, E) → ker π_β`. -/
noncomputable def roomToReachableKernel (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    room p E β →ₗ[ZMod p] LinearMap.ker (reachableToJumpLinearMap p E β) :=
  (roomToReachableLinearMap p E β).codRestrict
    (LinearMap.ker (reachableToJumpLinearMap p E β))
    (reachableToJump_roomToReachable_zero p E β)

/-- The map `R_β(G, E) → ker π_β` is injective. -/
theorem roomToReachableKernel_injective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Injective (roomToReachableKernel p E β) :=
  fun _ _ h => roomToReachableLinearMap_injective p E β (congrArg Subtype.val h)

/-- The map `R_β(G, E) → ker π_β` is onto: every class in `C_β(G, E)` killed by `π_β` has a
representative in `P_β`. -/
theorem roomToReachableKernel_surjective (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    Function.Surjective (roomToReachableKernel p E β) := by
  intro q
  obtain ⟨u, hu⟩ := (reachableDenSubmodule p E 0 β).mkQ_surjective q
  have hπ : reachableToJumpLinearMap p E β ((reachableDenSubmodule p E 0 β).mkQ u) = 0 :=
    hu ▸ q.property
  obtain ⟨t, ht, hpt⟩ := (QuotientAddGroup.eq_zero_iff _).1 hπ
  replace hpt : p • t = p • reachableAnchor p E β u := hpt
  let x : pSocleAt p β (G := G) :=
    ⟨(u : G) - reachableAnchor p E β u + t,
      ⟨by simp [smul_sub, hpt, ((mem_pSocleAt ..).1 u.2.1).1],
        (ulmSubgroup p β).add_mem (reachableResidual_mem p E β u) ht.2⟩⟩
  refine ⟨(roomSubmodule p E β).mkQ x, Subtype.ext ?_⟩
  change roomToReachableLinearMap p E β ((roomSubmodule p E β).mkQ x) = _
  rw [roomToReachableLinearMap_mk, ← hu]
  refine (Submodule.Quotient.eq _).2 ⟨?_, ((reachableNum p E 0 β).sub_mem
    (roomNumToReachable p E β x).2 u.2).1⟩
  show (u : G) - _ + t - u ∈ E
  convert E.sub_mem ht.1 (reachableAnchor_mem p E β u) using 1
  abel

/-- Exactness inside `R_0(G, E)`: the image of a class `q ∈ C_β(G, E)` lies in `Z_β` iff
`π_β q = 0`. -/
theorem reachableToRoomZero_mem_roomSubspace_iff (E : AddSubgroup G)
    (β : Ordinal.{0}) (q : reachableSpace p E 0 β) :
    reachableToRoomZeroLinearMap p E β q ∈ roomSubspace p E β ↔
      reachableToJumpLinearMap p E β q = 0 :=
  ⟨fun ⟨x, hx⟩ => (reachableToRoomZeroLinearMap_injective p E β hx :
      roomToReachableLinearMap p E β x = q) ▸ reachableToJump_roomToReachable_zero p E β x,
    fun hq => let ⟨x, hx⟩ := roomToReachableKernel_surjective p E β ⟨q, hq⟩
      ⟨x, congrArg _ (congrArg Subtype.val hx)⟩⟩

/-- The kernel of `π_β : C_β(G, E) → S_β(G, E)` is isomorphic to the room `R_β(G, E)`. -/
noncomputable def roomEquivReachableKernel (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    room p E β ≃ₗ[ZMod p] LinearMap.ker (reachableToJumpLinearMap p E β) :=
  LinearEquiv.ofBijective (roomToReachableKernel p E β)
    ⟨roomToReachableKernel_injective p E β,
      roomToReachableKernel_surjective p E β⟩

/-- **The reachable exact sequence, in dimensions.**
`dim C_β(G, E) = dim R_β(G, E) + dim S_β(G, E)`, from `0 → R_β → C_β → S_β → 0`. -/
theorem reachable_rank_eq_room_add_jump (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    reachableInvariant p E 0 β =
      roomInvariant p E β + jumpInvariant p E β := by
  rw [reachableInvariant, LinearMap.rank_eq_of_surjective
    (reachableToJumpLinearMap_surjective p E β), ← (roomEquivReachableKernel p E β).rank_eq,
    add_comm]
  rfl
