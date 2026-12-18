/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.LowerBound.GammaZeroChain

/-!
# Elementary subgroups at odd levels, and socle absorption

`H ≤ G` are `p`-groups; challenges are in `G`, answers in `H`, as in
`Substructure.SigmaElementary` (smaller structure on the left).

* **Odd level, sufficiency.** For countable `G` and `α < ω₁`, put `θ = ω * α`. If
  (I) `H`-heights and `G`-heights agree on `H` at every `β ≤ θ + ω`,
  (II) `dim P^H_β = dim P^G_β` for `β < θ + ω`, and
  (III) `u_H(β) = u_G(β)` for `β < θ`,
  then `(H, ā) ≤_{2α+1} (G, ā)` for every tuple `ā` of `H`, so `H ⪯_{Σ_{2α+1}} G`. This is
  `RowFour.bfRel_T` with the particular chain abstracted away; the proof is Theorem W part 1
  (`TheoremW.oddSufficiency`), whose clauses (d) and (e) come from (I) and (II).
* **Socle absorption.** If `H ∩ G_{β+1} ⊆ H_{β+1}` and `P^G_β ⊆ H`, then `G_β ⊆ H`. Pure
  algebra (induction on the order of the element), no Theorem W.

## Main results
* `bfRel_odd_of_isotype`, `sigmaElementary_odd_of_isotype` (odd sufficiency).
* `ulmSubgroup_le_of_socle_le`, `ulmSubgroup_le_of_isotype_of_finite` (socle absorption).
-/

universe u

open Ordinal Cardinal
open FirstOrder FirstOrder.Language

namespace AbelianPGroups.Applications.T07

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] [IsPPrimary p G]

/-! ### Socle absorption -/

omit [Fact p.Prime] in
/-- **Socle absorption.** Let `H ≤ G` with `G` a `p`-group. If every element of `H`
lying in `G_{β+1}` already lies in `H_{β+1}` (heights read in `H` do not drop at `β + 1`), and the
socle `P^G_β = G_β[p]` is contained in `H`, then all of `G_β` is contained in `H`.

This is slightly more general than `ulmSubgroup_le_of_isotype_of_finite`: only
the direction `G_{β+1} → H_{β+1}` of the agreement at `β + 1` is used, and no agreement at `β`. -/
theorem ulmSubgroup_le_of_socle_le (H : AddSubgroup G) {β : Ordinal.{u}}
    (hβ1 : ∀ x : H, (x : G) ∈ ulmSubgroup p G (β + 1) → x ∈ ulmSubgroup p H (β + 1))
    (hsoc : socle p G β ≤ H) : ulmSubgroup p G β ≤ H := by
  intro x hx
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := p) x
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_nsmul] at hk
    exact hk ▸ H.zero_mem
  | succ k ih =>
    have hpx : p • x ∈ ulmSubgroup p G (β + 1) := mem_ulmSubgroup_add_one.2 ⟨x, hx, rfl⟩
    have hpxH : p • x ∈ H := ih (ulmSubgroup_add_one_le β hpx) (by
      rw [smul_smul, ← pow_succ]
      exact hk)
    obtain ⟨y, hyβ, hyx⟩ := mem_ulmSubgroup_add_one.1 (hβ1 ⟨p • x, hpxH⟩ hpx)
    have hyG : (y : G) ∈ ulmSubgroup p G β := map_ulmSubgroup_le H.subtype β ⟨y, hyβ, rfl⟩
    have hpy : p • (y : G) = p • x := congrArg Subtype.val hyx
    have hd : x - y ∈ socle p G β :=
      mem_socle.2 ⟨sub_mem hx hyG, by rw [smul_sub, hpy, _root_.sub_self]⟩
    exact sub_add_cancel x (y : G) ▸ H.add_mem (hsoc hd) y.2

omit [Fact p.Prime] in
/-- **Socle absorption, symmetric form.** If membership in `H_β` and `G_β` agree on
`H`, and likewise at `β + 1`, and `P^G_β ≤ H`, then `G_β ≤ H`. (The hypothesis at `β` is not
used; see `ulmSubgroup_le_of_socle_le`.) -/
theorem ulmSubgroup_le_of_isotype_of_finite (H : AddSubgroup G) {β : Ordinal.{u}}
    (_hβ : ∀ x : H, x ∈ ulmSubgroup p H β ↔ (x : G) ∈ ulmSubgroup p G β)
    (hβ1 : ∀ x : H, x ∈ ulmSubgroup p H (β + 1) ↔ (x : G) ∈ ulmSubgroup p G (β + 1))
    (hsoc : socle p G β ≤ H) : ulmSubgroup p G β ≤ H :=
  ulmSubgroup_le_of_socle_le H (fun x hx => (hβ1 x).2 hx) hsoc

/-! ### Odd-level sufficiency for subgroups -/

section Odd

variable [Countable G]

omit [Fact p.Prime] [IsPPrimary p G] [Countable G] in
/-- Under agreement of membership up to `L`, the height in `H` is at least `min (h_G x) L`. -/
theorem min_ulmHeight_le_of_agree (H : AddSubgroup G) {L : Ordinal.{u}}
    (hI : ∀ β ≤ L, ∀ x : H, x ∈ ulmSubgroup p H β ↔ (x : G) ∈ ulmSubgroup p G β) (x : H) :
    min (ulmHeight p G (x : G)) (L : WithTop Ordinal.{u}) ≤ ulmHeight p H x := by
  refine le_ulmHeight_iff.2 fun β hβ => ?_
  have hβL : β ≤ L := WithTop.coe_le_coe.1 (hβ.trans (min_le_right _ _))
  exact (hI β hβL x).2 (coe_le_ulmHeight_iff.1 (hβ.trans (min_le_left _ _)))

/-- **Odd-level sufficiency for a subgroup.** Let
`H ≤ G` with `G` a countable `p`-group, `α < ω₁` and `θ = ω * α`. Suppose
(I) for every `β ≤ θ + ω`, an element of `H` lies in `H_β` iff it lies in `G_β`;
(II) `dim P^H_β = dim P^G_β` for every `β < θ + ω`;
(III) `u_H(β) = u_G(β)` for every `β < θ`.
Then for every tuple `ā` of `H`, `(H, ā) ≤_{2α+1} (G, ā)`. -/
theorem bfRel_odd_of_isotype (H : AddSubgroup G) {α : Ordinal.{u}} (hα : α < ω₁)
    (hI : ∀ β ≤ ω * α + ω, ∀ x : H, x ∈ ulmSubgroup p H β ↔ (x : G) ∈ ulmSubgroup p G β)
    (hII : ∀ β < ω * α + ω, socleDim p H β = socleDim p G β)
    (hIII : ∀ β < ω * α, ulmDim p H β = ulmDim p G β) {n : ℕ} (a : Fin n → H) :
    BFRel (2 * α + 1) a (H.subtype ∘ a) := by
  set b : Fin n → G := H.subtype ∘ a
  have hqf : QFEquiv a b := qfEquiv_map_of_injective a H.subtype H.subtype_injective
  have hcomb : ∀ c, tupleComb b c = ((tupleComb a c : H) : G) := fun c =>
    tupleComb_map H.subtype a c
  have hθ : ω * α ≤ ω * α + ω := le_self_add
  refine TheoremW.oddSufficiency p α hα a b
    { a_iso := hqf
      c_ulm := fun β hβ => (hIII β hβ).symm
      d_room := fun β _ hβ => ?_
      e_height := fun c => ?_
      bstar_socle := fun β hβ => hII β (hβ.trans_le hθ) }
  · have hmem : ∀ c, tupleComb b c ∈ ulmSubgroup p G β ↔ tupleComb a c ∈ ulmSubgroup p H β :=
      fun c => by rw [hcomb]; exact (hI β hβ.le _).symm
    have hker : tupleJumpKerDim p a b β = 0 :=
      tupleJumpKerDim_eq_zero_of_reflect hqf fun c h => (hmem c).2 h
    rw [hker, add_zero]
    exact (roomDim_eq_of_socleDim_eq hqf hmem (hII β hβ)).le
  · rw [hcomb]
    set x : H := tupleComb a c
    have hmin := min_ulmHeight_le_of_agree H hI x
    have hle : ulmHeight p H x ≤ ulmHeight p G (x : G) := ulmHeight_le_ulmHeight_coe x
    rcases lt_or_ge (ulmHeight p G (x : G)) ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})
      with h | h
    · refine Or.inl ⟨le_antisymm ?_ hle, h⟩
      have hL : ulmHeight p G (x : G) ≤ ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) :=
        h.le.trans (WithTop.coe_le_coe.2 hθ)
      rwa [min_eq_left hL] at hmin
    · exact Or.inr ⟨h, hmin⟩

/-- **`H ⪯_{Σ_{2α+1}} G`** under the hypotheses of `bfRel_odd_of_isotype`, stated for `H` as an
`addGroup`-substructure of `G` (the whole group is the top substructure). -/
theorem sigmaElementary_odd_of_isotype (H : AddSubgroup G) {α : Ordinal.{u}} (hα : α < ω₁)
    (hI : ∀ β ≤ ω * α + ω, ∀ x : H, x ∈ ulmSubgroup p H β ↔ (x : G) ∈ ulmSubgroup p G β)
    (hII : ∀ β < ω * α + ω, socleDim p H β = socleDim p G β)
    (hIII : ∀ β < ω * α, ulmDim p H β = ulmDim p G β) :
    Substructure.SigmaElementary (2 * α + 1)
      (le_top : H.toAddGroupSubstructure ≤ (⊤ : AddSubgroup G).toAddGroupSubstructure) := by
  refine sigmaElementary_of_bfRel (le_top : H ≤ ⊤) (fun n a => ?_) _
  exact (bfRel_odd_of_isotype H hα hI hII hIII a).trans
    (bfRel_of_addEquiv _ AddSubgroup.topEquiv.symm fun _ => rfl)

end Odd

end AbelianPGroups.Applications.T07
