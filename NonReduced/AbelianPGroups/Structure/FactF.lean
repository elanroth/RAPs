/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Invariants.Relative
import AbelianPGroups.Targets.Structure
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Fact (F), Fact T, and countable stabilization

References: [Sc, Section 2.2] (Lemma 2.2 = Fact (F)); [BF, Section 6] ("Two facts",
Fact T).

* **Fact (F).** For a complement `R` of `D = D_G`: `G_β = D ⊕ R_β` and `h(u + r) = h_R(r)` are in
  `Filtration/Lemmas.lean` (`ulmSubgroup_eq_sup_of_isCompl`, `ulmHeight_add_of_isCompl`). Here:
  the socle splits, `P^G_β = D[p] ⊕ P^R_β` (`socle_eq_sup_of_isCompl`), so
  `dim P^G_β = d_G + dim P^R_β` and `u_G(β) = u_R(β)` (both through
  `fpDim_sup_sup_of_disjoint`; dimensions are added, never subtracted).
* **Fact T.** For `β ≥ λ_G`: `G_β = D`, so `h(x) ≥ β ↔ h(x) = ⊤`, and the room and the jump
  space at `β` are those at `λ_G` (they only see `G_β = G_{β+1} = D`).
* **Countable stabilization.** Below `λ_G` the filtration strictly decreases, so choosing
  `x_β ∈ G_β \ G_{β+1}` gives an injection `Iio λ_G → G`; for countable `G`, `λ_G < ω₁`.

## Main results
* `socle_eq_sup_of_isCompl` (with `socle_map_subtype` and `mulP_inf_torsionBy_le`, in
  `Invariants/Socle.lean`), `socleDim_eq_add_of_isCompl`,
  `ulmDim_eq_of_isCompl`.
* `ulmSubgroup_add_one_eq_divisiblePart_of_le`, `coe_le_ulmHeight_iff_eq_top_of_le`,
  `roomDim_eq_of_reducedLength_le`, `jumpDim_eq_of_reducedLength_le`,
  `Sufficiency.E2.hillDim_eq_zero_of_reducedLength_le` (Hill invariants vanish beyond `λ_G`).
* `card_reducedLength_le`, `reducedLength_lt_omega_one`, `card_reducedLength_le_aleph0`,
  `reducedLength_le_of_ulmSubgroup_add_one_eq`.
* Targets: `factF : Targets.FactF p`, `factT : Targets.FactT p`,
  `countableStabilization : Targets.CountableStabilization p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-! ### Fact (F): socles and Ulm invariants -/

section FactF

/-- **Fact (F), socle form.** For a complement `R` of `D`:
`P^G_β = D[p] ⊕ P^R_β` (with `P^R_β` carried into `G`). -/
theorem socle_eq_sup_of_isCompl {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R)
    (β : Ordinal.{u}) :
    socle p G β = (divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ)) ⊔
      (socle p R β).map R.subtype := by
  rw [socle_map_subtype, socle, ulmSubgroup_eq_sup_of_isCompl h β]
  refine le_antisymm (fun x hx => ?_)
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨hxs, hxp⟩ := AddSubgroup.mem_inf.1 hx
  obtain ⟨u, hu, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 hxs
  rw [AddSubgroup.torsionBy.nsmul_iff (n := p), nsmul_add] at hxp
  have hrR : r ∈ R := AddSubgroup.map_subtype_le _ hr
  have hpu : p • u = 0 := by
    have h2 : p • u ∈ R := eq_neg_of_add_eq_zero_left hxp ▸ R.neg_mem (R.nsmul_mem hrR p)
    exact AddSubgroup.disjoint_def.1 h.disjoint ((divisiblePart p G).nsmul_mem hu p) h2
  have hpr : p • r = 0 := by rwa [hpu, zero_add] at hxp
  exact AddSubgroup.mem_sup.2 ⟨u, ⟨hu, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 hpu⟩, r,
    ⟨hr, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 hpr⟩, rfl⟩

theorem socle_map_subtype_le (R : AddSubgroup G) (β : Ordinal.{u}) :
    (socle p R β).map R.subtype ≤ R :=
  AddSubgroup.map_subtype_le _

/-- **Fact (F), dimension form.** `dim P^G_β = d_G + dim P^R_β`. -/
theorem socleDim_eq_add_of_isCompl [Fact p.Prime] {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) (β : Ordinal.{u}) :
    socleDim p G β = divisibleRank p G + socleDim p R β := by
  have hd : Disjoint (divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ))
      ((socle p R β).map R.subtype) := h.disjoint.mono inf_le_left (socle_map_subtype_le R β)
  have hpS : mulP p G ((socle p R β).map R.subtype) ≤ ⊥ := by
    rw [← map_mulP, mulP_socle, AddSubgroup.map_bot]
  rw [socleDim, socle_eq_sup_of_isCompl h β, ← bot_sup_eq (⊥ : AddSubgroup G),
    fpDim_sup_sup_of_disjoint hd bot_le bot_le (mulP_inf_torsionBy_le _ _) hpS,
    divisibleRank, socleDim, ← fpDim_map_of_injective (f := R.subtype) Subtype.val_injective,
    AddSubgroup.map_bot]

/-- **Fact (F), Ulm invariants.** `u_G(β) = u_R(β)`. -/
theorem ulmDim_eq_of_isCompl [Fact p.Prime] {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) (β : Ordinal.{u}) :
    ulmDim p G β = ulmDim p R β := by
  have hd : Disjoint (divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ))
      ((socle p R β).map R.subtype) := h.disjoint.mono inf_le_left (socle_map_subtype_le R β)
  have hle : (socle p R (β + 1)).map R.subtype ≤ (socle p R β).map R.subtype :=
    AddSubgroup.map_mono (socle_antitone le_self_add)
  have hpS : mulP p G ((socle p R β).map R.subtype) ≤ (socle p R (β + 1)).map R.subtype := by
    rw [← map_mulP, mulP_socle, AddSubgroup.map_bot]
    exact bot_le
  rw [ulmDim, socle_eq_sup_of_isCompl h β, socle_eq_sup_of_isCompl h (β + 1),
    fpDim_sup_sup_of_disjoint hd le_rfl hle (mulP_inf_torsionBy_le _ _) hpS,
    fpDim_of_le le_rfl, zero_add, fpDim_map_of_injective Subtype.val_injective, ulmDim]

/-- **Target `FactF`** ([Sc, Lemma 2.2]). -/
theorem factF (p : ℕ) [Fact p.Prime] : Targets.FactF.{u} p := by
  intro G _ _ R h β
  exact ⟨ulmSubgroup_eq_sup_of_isCompl h β, fun u hu r => ulmHeight_add_of_isCompl h hu r,
    socleDim_eq_add_of_isCompl h β, ulmDim_eq_of_isCompl h β⟩

end FactF

/-! ### Fact T -/

section FactT

theorem ulmSubgroup_add_one_eq_divisiblePart_of_le {β : Ordinal.{u}}
    (hβ : reducedLength p G ≤ β) : ulmSubgroup p G (β + 1) = divisiblePart p G :=
  ulmSubgroup_eq_divisiblePart_of_le (hβ.trans le_self_add)

/-- Beyond `λ_G`, a height `≥ β` is `⊤`. -/
theorem coe_le_ulmHeight_iff_eq_top_of_le {β : Ordinal.{u}} (hβ : reducedLength p G ≤ β)
    (x : G) : (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x ↔ ulmHeight p G x = ⊤ := by
  rw [coe_le_ulmHeight_iff, ulmSubgroup_eq_divisiblePart_of_le hβ, ulmHeight_eq_top_iff]

/-- Beyond `λ_G`, rooms do not depend on the level. -/
theorem roomDim_eq_of_reducedLength_le {β : Ordinal.{u}} (hβ : reducedLength p G ≤ β)
    (E : AddSubgroup G) : roomDim p E β = roomDim p E (reducedLength p G) := by
  rw [roomDim, roomDim, socle_of_reducedLength_le hβ, socle_of_reducedLength_le le_rfl]

/-- Beyond `λ_G`, jump spaces do not depend on the level. -/
theorem jumpDim_eq_of_reducedLength_le {β : Ordinal.{u}} (hβ : reducedLength p G ≤ β)
    (E : AddSubgroup G) : jumpDim p E β = jumpDim p E (reducedLength p G) := by
  rw [jumpDim, jumpDim, jumpNum, jumpNum, jumpDen, jumpDen,
    ulmSubgroup_add_one_eq_divisiblePart_of_le hβ,
    ulmSubgroup_add_one_eq_divisiblePart_of_le (le_refl (reducedLength p G)),
    ulmSubgroup_eq_divisiblePart_of_le hβ, ulmSubgroup_eq_divisiblePart_of_le le_rfl]

/-- Beyond `λ_G` the Hill invariant of any subgroup vanishes: `P_β = D[p] ≤ G_{β+1}`. -/
theorem Sufficiency.E2.hillDim_eq_zero_of_reducedLength_le [Fact p.Prime] {β : Ordinal.{u}}
    (hβ : reducedLength p G ≤ β) (E : AddSubgroup G) : hillDim p E β = 0 := by
  refine fpDim_of_le ?_
  rw [socle_of_reducedLength_le hβ]
  exact le_sup_of_le_right (inf_le_left.trans (divisiblePart_le_ulmSubgroup _))

/-- **Target `FactT`** ([BF, Section 6]). -/
theorem factT (p : ℕ) [Fact p.Prime] : Targets.FactT.{u} p := by
  intro G _ _ β hβ
  exact ⟨coe_le_ulmHeight_iff_eq_top_of_le hβ, fun E =>
    ⟨roomDim_eq_of_reducedLength_le hβ E, jumpDim_eq_of_reducedLength_le hβ E⟩⟩

end FactT

/-! ### Countable stabilization -/

section Countable

/-- `card λ_G ≤ #G`: below `λ_G` each level `G_β \ G_{β+1}` is nonempty, and elements chosen
there are distinct. -/
theorem card_reducedLength_le : (reducedLength p G).card ≤ #G := by
  have hne : ∀ β : Set.Iio (reducedLength p G),
      ∃ x : G, x ∈ ulmSubgroup p G β ∧ x ∉ ulmSubgroup p G ((β : Ordinal.{u}) + 1) := fun β =>
    IsConcreteLE.exists_of_lt
      (ulmSubgroup_lt_ulmSubgroup_of_lt (p := p) (G := G) (Order.lt_add_one_iff.2 le_rfl) β.2)
  choose f hf1 hf2 using hne
  have hinj : Function.Injective f := by
    intro β γ hfg
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hlt | hlt
    · exact hf2 β (hfg ▸ ulmSubgroup_le_of_le (Order.add_one_le_iff.2 hlt) (hf1 γ))
    · exact hf2 γ (hfg.symm ▸ ulmSubgroup_le_of_le (Order.add_one_le_iff.2 hlt) (hf1 β))
  have h := lift_mk_le_lift_mk_of_injective hinj
  rwa [mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_le] at h

/-- For countable `G`, `λ_G < ω₁`. -/
theorem reducedLength_lt_omega_one [Countable G] : reducedLength p G < ω₁ := by
  rw [lt_omega_iff_card_lt, lt_aleph_one_iff]
  exact card_reducedLength_le.trans mk_le_aleph0

/-- A countable group has countable reduced length (corollary of `card_reducedLength_le`,
the proof of `countableStabilization`). -/
theorem card_reducedLength_le_aleph0 [Countable G] : (reducedLength p G).card ≤ ℵ₀ :=
  card_reducedLength_le.trans Cardinal.mk_le_aleph0

/-- `λ_G ≤ β` as soon as `G_{β+1} = G_β`. -/
theorem reducedLength_le_of_ulmSubgroup_add_one_eq {β : Ordinal.{u}}
    (h : ulmSubgroup p G (β + 1) = ulmSubgroup p G β) : reducedLength p G ≤ β :=
  csInf_le' h.symm

/-- **Target `CountableStabilization`**. -/
theorem countableStabilization (p : ℕ) : Targets.CountableStabilization.{u} p :=
  fun _ _ _ => reducedLength_lt_omega_one

end Countable

end AbelianPGroups
