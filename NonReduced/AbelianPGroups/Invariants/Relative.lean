/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Invariants.Socle

/-!
# Hill invariants, rooms, jump spaces, and the induced map

For a subgroup `E ≤ G` and an ordinal `β`, all read in the whole group `G`
([BF, Section 1], Conventions):

* Hill invariant `f_β(G, E) = P_β / ((E + G_{β+1}) ∩ P_β)` ([M]): `hillDim p E β`.
* room `R_β(G, E) = P_β / (E ∩ P_β)` ([M]): `roomDim p E β`.
* jump space `S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)` ([M]):
  numerator `jumpNum p E β`, denominator `jumpDen p E β`, type `JumpSpace p E β`, dimension
  `jumpDim p E β`.
* for `φ : F →+ E` (`F ≤ B`, `E ≤ A`) with `h(φ y) ≥ h(y)` at levels `β` and `β + 1`
  (`HtFloorAt`), the induced map `ḡ_β : S_β(B, F) → S_β(A, E)`, `[y] ↦ [φ y]`
  ([M]): `inducedMap`, a `ZMod p`-linear map.

The kernel dimension used in clause 1(d) of Theorem W is stated for tuples, without proof
arguments, in `Tuples/Basic.lean` (`tupleJumpKerDim`); the bridge to `inducedMap` is
`tupleJumpKerDim_eq_rank_ker` (`Invariants/InducedMapLemmas.lean`).

## Main results
* `hillDim_bot : hillDim p ⊥ β = ulmDim p G β`, `roomDim_bot : roomDim p ⊥ β = socleDim p G β`,
  `jumpDim_bot : jumpDim p ⊥ β = 0` (the empty-tuple specializations of [M, Cor. 5.3]).
* `jumpDen_le_jumpNum`, `mulP_jumpNum_le_jumpDen` (the jump space is an `𝔽_p`-space and
  `jumpDim` is `dim jumpNum / jumpDen`).
* `inducedMap_mk` : `ḡ_β [y] = [φ y]`.
-/

universe u

namespace AbelianPGroups

section OneGroup

variable (p : ℕ) {G : Type u} [AddCommGroup G]

/-- **Hill invariant** `dim f_β(G, E) = dim P_β / ((E + G_{β+1}) ∩ P_β)` ([M]). For
`E = 0` it is the Ulm invariant (`hillDim_bot`). -/
noncomputable def hillDim (E : AddSubgroup G) (β : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socle p G β) (E ⊔ ulmSubgroup p G (β + 1))

/-- **Room** `dim R_β(G, E) = dim P_β / (E ∩ P_β)` ([M]). For `E = 0` it is
`dim P_β` (`roomDim_bot`). -/
noncomputable def roomDim (E : AddSubgroup G) (β : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socle p G β) E

/-- Numerator of the jump space: `pE ∩ G_{β+1}`. -/
noncomputable def jumpNum (E : AddSubgroup G) (β : Ordinal.{u}) : AddSubgroup G :=
  mulP p G E ⊓ ulmSubgroup p G (β + 1)

/-- Denominator of the jump space: `p(E ∩ G_β)`. -/
noncomputable def jumpDen (E : AddSubgroup G) (β : Ordinal.{u}) : AddSubgroup G :=
  mulP p G (E ⊓ ulmSubgroup p G β)

/-- **Jump space** `S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)` ([M]), as the
`𝔽_p`-space `FpQuot p (jumpNum p E β) (jumpDen p E β)`. -/
abbrev JumpSpace (E : AddSubgroup G) (β : Ordinal.{u}) : Type u :=
  FpQuot p (jumpNum p E β) (jumpDen p E β)

/-- `dim S_β(G, E)`. -/
noncomputable def jumpDim (E : AddSubgroup G) (β : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (jumpNum p E β) (jumpDen p E β)

variable {p}

theorem jumpDim_eq_rank (E : AddSubgroup G) (β : Ordinal.{u}) :
    jumpDim p E β = Module.rank (ZMod p) (JumpSpace p E β) := rfl

theorem jumpDen_le_jumpNum (E : AddSubgroup G) (β : Ordinal.{u}) :
    jumpDen p E β ≤ jumpNum p E β := by
  rintro _ ⟨z, ⟨hzE, hzβ⟩, rfl⟩
  exact ⟨⟨z, hzE, rfl⟩, nsmul_mem_ulmSubgroup_add_one hzβ⟩

/-- `p · jumpNum ≤ jumpDen`, so `jumpDim` is `dim jumpNum / jumpDen` on the nose. -/
theorem mulP_jumpNum_le_jumpDen (E : AddSubgroup G) (β : Ordinal.{u}) :
    mulP p G (jumpNum p E β) ≤ jumpDen p E β := by
  rintro _ ⟨y, ⟨⟨e, he, rfl⟩, hyβ⟩, rfl⟩
  exact ⟨p • e, ⟨E.nsmul_mem he p, ulmSubgroup_add_one_le β hyβ⟩, rfl⟩

theorem roomDim_bot (β : Ordinal.{u}) : roomDim p (⊥ : AddSubgroup G) β = socleDim p G β := rfl

theorem socle_inf_ulmSubgroup_add_one (β : Ordinal.{u}) :
    socle p G β ⊓ ulmSubgroup p G (β + 1) = socle p G β ⊓ socle p G (β + 1) := by
  ext x
  simp only [AddSubgroup.mem_inf, mem_socle]
  tauto

/-- **Sanity lemma.** The Hill invariant relative to `0` is the Ulm invariant ([M], remark after
the definition of the Hill invariant). -/
theorem hillDim_bot (β : Ordinal.{u}) : hillDim p (⊥ : AddSubgroup G) β = ulmDim p G β := by
  rw [hillDim, ulmDim, bot_sup_eq]
  exact fpDim_congr_inf (socle_inf_ulmSubgroup_add_one β)

theorem jumpNum_bot (β : Ordinal.{u}) : jumpNum p (⊥ : AddSubgroup G) β = ⊥ := by
  rw [jumpNum, mulP_apply, AddSubgroup.map_bot, bot_inf_eq]

/-- **Sanity lemma.** The jump space of `0` is `0`. -/
theorem jumpDim_bot [Fact p.Prime] (β : Ordinal.{u}) : jumpDim p (⊥ : AddSubgroup G) β = 0 := by
  rw [jumpDim, jumpNum_bot]
  exact fpDim_of_le bot_le

/-- Jump numerators shrink as the level grows. -/
theorem jumpNum_antitone (E : AddSubgroup G) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    jumpNum p E γ ≤ jumpNum p E β :=
  inf_le_inf_left _ (ulmSubgroup_antitone (add_le_add_left h 1))

/-- Jump denominators shrink as the level grows. -/
theorem jumpDen_antitone (E : AddSubgroup G) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    jumpDen p E γ ≤ jumpDen p E β :=
  (mulP p G).monotone (inf_le_inf_left _ (ulmSubgroup_antitone h))

end OneGroup

section TwoGroups

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- `φ : F →+ E` does not lower heights at level `γ`: `y ∈ B_γ → φ y ∈ A_γ`. In the height
language: `min (h y) γ ≤ min (h (φ y)) γ` is `HtFloorAt` at every level `≤ γ`
(the proposition of [M] on the equivalent forms of height preservation). -/
def HtFloorAt (p : ℕ) {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (γ : Ordinal.{u}) :
    Prop :=
  ∀ y : F, (y : B) ∈ ulmSubgroup p B γ → (φ y : A) ∈ ulmSubgroup p A γ

theorem coe_apply_of_nsmul_eq {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) {z w : B}
    (hz : z ∈ F) (hw : w ∈ F) (h : p • z = w) : (φ ⟨w, hw⟩ : A) = p • (φ ⟨z, hz⟩ : A) := by
  subst h
  exact congrArg Subtype.val (map_nsmul φ p ⟨z, hz⟩)

theorem jumpNum_le_self (F : AddSubgroup B) (β : Ordinal.{u}) : jumpNum p F β ≤ F :=
  fun _ hx => mulP_le_self F hx.1

/-- The map of numerators `pF ∩ B_{β+1} → pE ∩ A_{β+1}`, `y ↦ φ y`. -/
noncomputable def jumpNumMap {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    {β : Ordinal.{u}} (h1 : HtFloorAt p φ (β + 1)) : jumpNum p F β →+ jumpNum p E β :=
  AddMonoidHom.codRestrict
    ((E.subtype.comp φ).comp ((AddSubgroup.inclusion (jumpNum_le_self F β))))
    (jumpNum p E β) (by
      rintro ⟨y, ⟨⟨z, hzF, hzy⟩, hyβ⟩⟩
      refine ⟨⟨φ ⟨z, hzF⟩, (φ ⟨z, hzF⟩).2, ?_⟩, ?_⟩
      · exact (coe_apply_of_nsmul_eq φ hzF _ hzy).symm
      · exact h1 _ hyβ)

theorem jumpNumMap_coe {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) {β : Ordinal.{u}}
    (h1 : HtFloorAt p φ (β + 1)) (y : jumpNum p F β) :
    (jumpNumMap φ h1 y : A) = φ ⟨y, jumpNum_le_self F β y.2⟩ := rfl

/-- **The induced map** `ḡ_β : S_β(B, F) → S_β(A, E)`, `[y] ↦ [φ y]` ([M]), for
`φ : F →+ E` not lowering heights at levels `β` and `β + 1`. It is `ZMod p`-linear and need not be
injective; its kernel enters clause 1(d) of Theorem W. -/
noncomputable def inducedMap {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    {β : Ordinal.{u}} (h1 : HtFloorAt p φ (β + 1)) (h0 : HtFloorAt p φ β) :
    JumpSpace p F β →ₗ[ZMod p] JumpSpace p E β :=
  AddMonoidHom.toZModLinearMap p <|
    QuotientAddGroup.map (fpDen p (jumpNum p F β) (jumpDen p F β))
      (fpDen p (jumpNum p E β) (jumpDen p E β)) (jumpNumMap φ h1) (by
        intro y hy
        rw [AddSubgroup.mem_comap, mem_fpDen_of_mulP_le (mulP_jumpNum_le_jumpDen E β)]
        rw [mem_fpDen_of_mulP_le (mulP_jumpNum_le_jumpDen F β)] at hy
        obtain ⟨z, ⟨hzF, hzβ⟩, hzy⟩ := hy
        refine ⟨φ ⟨z, hzF⟩, ⟨(φ ⟨z, hzF⟩).2, h0 _ hzβ⟩, ?_⟩
        rw [jumpNumMap_coe]
        exact (coe_apply_of_nsmul_eq φ hzF _ hzy).symm)

theorem inducedMap_mk {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) {β : Ordinal.{u}}
    (h1 : HtFloorAt p φ (β + 1)) (h0 : HtFloorAt p φ β) (y : jumpNum p F β) :
    inducedMap φ h1 h0 (FpQuot.mk p _ _ y) = FpQuot.mk p _ _ (jumpNumMap φ h1 y) := rfl

end TwoGroups

end AbelianPGroups
