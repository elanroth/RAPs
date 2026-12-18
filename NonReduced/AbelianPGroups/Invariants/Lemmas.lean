/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Invariants.Relative
import AbelianPGroups.Filtration.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card

/-!
# Lemmas on the socle dimensions and Ulm invariants

Everything is in the `+ 1` normal form (`β + 1`, never `Order.succ β`); `β + 2` is
`β + 1 + 1` (`add_two_eq`).

## Main results
* `socleDim_eq_ulmDim_add_socleDim_add_one` : `dim P_β = u_G(β) + dim P_{β+1}`; hence
  `socleDim_antitone` (`dim P` is antitone in the level) and `ulmDim_le_socleDim`
  (`u_G(β) ≤ dim P_β`).
* `infinite_socle_of_aleph0_le` : an infinite-dimensional socle is an infinite set.
* Binary products: `socle_prod` (`P_β(G × K) = P_β(G) × P_β(K)`), `socleDim_prod_eq`,
  `ulmDim_prod_eq` (dimensions add).
* `socleDim_eq_sum_add` : `dim P_β = ∑_{i<n} u_G(β+i) + dim P_{β+n}`.
* `aleph0_le_socleDim_of_infinite` : infinitely many nonzero `u_G(β+n)` force `dim P_β ≥ ℵ₀`.
* Isomorphism invariance: `torsionBy_map_equiv`, `divisibleRank_map_equiv`, `hillDim_map_equiv`,
  `roomDim_map_equiv`, `jumpNum_map_equiv`, `jumpDen_map_equiv`, `jumpDim_map_equiv`.
* Zero criteria and comparisons: `roomDim_eq_zero_iff`, `hillDim_eq_zero_iff`,
  `jumpDim_eq_zero_iff`, `roomDim_le_socleDim`, `hillDim_le_roomDim`, `roomDim_anti`,
  `hillDim_anti`, `jumpDim_lt_aleph0` (finite `E`), `hillDim_le_ulmDim`.
* The correction lemma of [M]: `ulmDim_eq_hillDim_add`,
  `u_G(β) = dim f_β(G, E) + dim (p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})
  + dim (E ∩ P_β)/(E ∩ P_{β+1})`,
  for every `E` and every `β`, no reducedness. Intermediate steps:
  `hillDim_add_fpDim_correction` (`u = f + dim ((E + G_{β+1}) ∩ P_β)/P_{β+1}`),
  `sup_ulmSubgroup_add_one_eq` and `fpDim_correctionDomain`.
* Transport of subquotients along an isomorphism `g : F ≃+ E` of subgroups of two groups:
  `fpDim_eq_fpDim_of_addEquiv`, `mem_mulP_inf_iff_of_addEquiv`.
* The Ulm-Hill transfer lemma of [M]: `hillDim_le_hillDim_iff_ulmDim_le_ulmDim`. For finite
  `E`, `g : F ≃+ E` height preserving below `β + 2` (stated as membership equivalence at every
  `γ ≤ β + 2`, by the proposition of [M] on the equivalent forms of height preservation):
  `f_β(B, F) ≤ f_β(A, E) ↔ u_B(β) ≤ u_A(β)`. The paper
  assumes `A`, `B` countable; it is not needed (finite cancellation holds for all cardinals).
  Also the equality form `hillDim_eq_hillDim_iff_ulmDim_eq_ulmDim`.
* At every level: `mem_ulmSubgroup_iff_of_ulmHeight_eq` (a
  height-preserving `g` matches membership in `B_γ` and `A_γ`), `ulmDim_le_of_hillDim_le`,
  `hillDim_le_of_ulmDim_le` (for finite `F`, Hill domination at every `β` is Ulm domination).
* Level subspaces (in namespace `Sufficiency.O2`): `levelSub p S T β`, the classes of `FpQuot p S T`
  with a representative of height `≥ β`, a `ZMod p`-subspace; `mem_levelSub`, `levelSub_antitone`;
  the class map `incl : FpQuot p S' T → FpQuot p S T` (`S' ≤ S`), `incl_mk`, `incl_injective`;
  `fpDim_le_rank_levelSub` (supply) and `rank_le_fpDim_of_le_range` (demand).
-/

universe u

open Cardinal

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

section SocleChain

variable [Fact p.Prime]

/-- `dim P_β = u_G(β) + dim P_{β+1}` (the chain `P_{β+1} ≤ P_β` with `pP_β = 0`). -/
theorem socleDim_eq_ulmDim_add_socleDim_add_one (β : Ordinal.{u}) :
    socleDim p G β = ulmDim p G β + socleDim p G (β + 1) :=
  (fpDim_add_fpDim bot_le (socle_antitone (le_self_add : β ≤ β + 1)) (mulP_socle_le β ⊥)).symm

/-- `dim P` is antitone in the level. -/
theorem socleDim_antitone {β β' : Ordinal.{u}} (h : β ≤ β') :
    socleDim p G β' ≤ socleDim p G β :=
  fpDim_mono_left ⊥ (socle_antitone h) (mulP_socle_le β ⊥)

/-- `u_G(β) ≤ dim P_β`. -/
theorem ulmDim_le_socleDim (β : Ordinal.{u}) : ulmDim p G β ≤ socleDim p G β := by
  rw [socleDim_eq_ulmDim_add_socleDim_add_one β]
  exact le_self_add

/-- Iterated form: `dim P_β = ∑_{i<n} u_G(β+i) + dim P_{β+n}`. -/
theorem socleDim_eq_sum_add (β : Ordinal.{u}) (n : ℕ) :
    socleDim p G β = (∑ i ∈ Finset.range n, ulmDim p G (β + i)) + socleDim p G (β + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, Nat.cast_succ, ← add_assoc β,
      ← socleDim_eq_ulmDim_add_socleDim_add_one]

/-- If infinitely many of the Ulm invariants `u_G(β + n)` (`n : ℕ`) are nonzero, then
`dim P_β ≥ ℵ₀`. -/
theorem aleph0_le_socleDim_of_infinite {β : Ordinal.{u}}
    (h : {n : ℕ | ulmDim p G (β + n) ≠ 0}.Infinite) : ℵ₀ ≤ socleDim p G β := by
  rw [aleph0_le]
  intro N
  obtain ⟨T, hTS, hTc⟩ := h.exists_subset_card_eq N
  set m := T.sup id + 1
  have hTm : T ⊆ Finset.range m := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc (N : Cardinal) = ∑ _i ∈ T, (1 : Cardinal) := by simp [hTc]
    _ ≤ ∑ i ∈ T, ulmDim p G (β + i) :=
        Finset.sum_le_sum fun i hi => Cardinal.one_le_iff_ne_zero.2 (hTS hi)
    _ ≤ ∑ i ∈ Finset.range m, ulmDim p G (β + i) := Finset.sum_le_sum_of_subset hTm
    _ ≤ _ := le_self_add
    _ = socleDim p G β := (socleDim_eq_sum_add β m).symm

end SocleChain

section SocleFinite

variable {H : Type u} [AddCommGroup H]

/-- An infinite-dimensional socle is an infinite set. -/
theorem infinite_socle_of_aleph0_le {β : Ordinal.{u}} (h : ℵ₀ ≤ socleDim p H β) :
    Infinite (socle p H β) :=
  not_finite_iff_infinite.1 fun _ => (fpDim_lt_aleph0_of_finite _ _).not_ge h

end SocleFinite

/-! ### Binary products -/

section Prod

variable {K : Type u} [AddCommGroup K]

/-- `P_β(G × K) = P_β(G) × P_β(K)`. -/
theorem socle_prod (β : Ordinal.{u}) :
    socle p (G × K) β = (socle p G β).prod (socle p K β) := by
  ext ⟨x, y⟩
  simp only [AddSubgroup.mem_prod, mem_socle, ulmSubgroup_prod, Prod.smul_mk, Prod.mk_eq_zero]
  tauto

variable [Fact p.Prime]

/-- `dim P_β(G × K) = dim P_β(G) + dim P_β(K)`. -/
theorem socleDim_prod_eq (β : Ordinal.{u}) :
    socleDim p (G × K) β = socleDim p G β + socleDim p K β := by
  rw [socleDim, socle_prod, ← AddSubgroup.bot_prod_bot, fpDim_prod]
  rfl

/-- `u_{G × K}(β) = u_G(β) + u_K(β)`. -/
theorem ulmDim_prod_eq (β : Ordinal.{u}) :
    ulmDim p (G × K) β = ulmDim p G β + ulmDim p K β := by
  rw [ulmDim, socle_prod, socle_prod, fpDim_prod]
  rfl

end Prod

/-! ### Isomorphism invariance -/

section Maps

variable {H : Type u} [AddCommGroup H]

/-- An additive isomorphism carries `G[p]` onto `H[p]`. -/
theorem torsionBy_map_equiv (e : G ≃+ H) :
    (AddSubgroup.torsionBy G (p : ℤ)).map e.toAddMonoidHom = AddSubgroup.torsionBy H (p : ℤ) := by
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.torsionBy.nsmul_iff (n := p)]
  exact ⟨fun ⟨x, hx, hxy⟩ => by simp [← hxy, ← map_nsmul, hx],
    fun hy => ⟨e.symm y, by simp [← map_nsmul, hy], by simp⟩⟩

/-- The divisible rank `d_G` is an isomorphism invariant. -/
theorem divisibleRank_map_equiv (e : G ≃+ H) : divisibleRank p G = divisibleRank p H := by
  rw [divisibleRank, divisibleRank, ← divisiblePart_map_equiv (p := p) e,
    ← torsionBy_map_equiv (p := p) e, ← AddSubgroup.map_inf_eq _ _ _ e.injective,
    ← AddSubgroup.map_bot e.toAddMonoidHom, fpDim_map_equiv]

/-- The Hill invariant is invariant under isomorphisms carrying `E` to `e(E)`. -/
theorem hillDim_map_equiv (e : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{u}) :
    hillDim p (E.map e.toAddMonoidHom) β = hillDim p E β := by
  rw [hillDim, hillDim, ← socle_map_equiv e, ← ulmSubgroup_map_equiv e, ← AddSubgroup.map_sup,
    fpDim_map_equiv]

/-- The room is invariant under isomorphisms carrying `E` to `e(E)`. -/
theorem roomDim_map_equiv (e : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{u}) :
    roomDim p (E.map e.toAddMonoidHom) β = roomDim p E β := by
  rw [roomDim, roomDim, ← socle_map_equiv e, fpDim_map_equiv]

theorem jumpNum_map_equiv (e : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{u}) :
    (jumpNum p E β).map e.toAddMonoidHom = jumpNum p (E.map e.toAddMonoidHom) β := by
  rw [jumpNum, jumpNum, AddSubgroup.map_inf_eq _ _ _ e.injective, map_mulP,
    ulmSubgroup_map_equiv]

theorem jumpDen_map_equiv (e : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{u}) :
    (jumpDen p E β).map e.toAddMonoidHom = jumpDen p (E.map e.toAddMonoidHom) β := by
  rw [jumpDen, jumpDen, map_mulP, AddSubgroup.map_inf_eq _ _ _ e.injective,
    ulmSubgroup_map_equiv]

/-- The dimension of the jump space is invariant under isomorphisms carrying `E` to `e(E)`. -/
theorem jumpDim_map_equiv (e : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{u}) :
    jumpDim p (E.map e.toAddMonoidHom) β = jumpDim p E β := by
  rw [jumpDim, jumpDim, ← jumpNum_map_equiv, ← jumpDen_map_equiv, fpDim_map_equiv]

end Maps

/-! ### Zero criteria and comparisons of the relative invariants -/

section Compare

variable [Fact p.Prime]

/-- `R_β(G, E) = 0 ↔ P_β ≤ E` ([M], remark after the definition of the room). -/
theorem roomDim_eq_zero_iff {E : AddSubgroup G} {β : Ordinal.{u}} :
    roomDim p E β = 0 ↔ socle p G β ≤ E :=
  fpDim_eq_zero_iff (mulP_socle_le β E)

/-- `f_β(G, E) = 0 ↔ P_β ≤ E + G_{β+1}`. -/
theorem hillDim_eq_zero_iff {E : AddSubgroup G} {β : Ordinal.{u}} :
    hillDim p E β = 0 ↔ socle p G β ≤ E ⊔ ulmSubgroup p G (β + 1) :=
  fpDim_eq_zero_iff (mulP_socle_le β _)

/-- `S_β(G, E) = 0 ↔ pE ∩ G_{β+1} ≤ p(E ∩ G_β)`. -/
theorem jumpDim_eq_zero_iff {E : AddSubgroup G} {β : Ordinal.{u}} :
    jumpDim p E β = 0 ↔ jumpNum p E β ≤ jumpDen p E β :=
  fpDim_eq_zero_iff (mulP_jumpNum_le_jumpDen E β)

/-- `dim R_β(G, E) ≤ dim P_β`. -/
theorem roomDim_le_socleDim (E : AddSubgroup G) (β : Ordinal.{u}) :
    roomDim p E β ≤ socleDim p G β :=
  fpDim_anti_right _ bot_le

/-- `dim f_β(G, E) ≤ dim R_β(G, E)` (a Hill direction is a room direction). -/
theorem hillDim_le_roomDim (E : AddSubgroup G) (β : Ordinal.{u}) :
    hillDim p E β ≤ roomDim p E β :=
  fpDim_anti_right _ le_sup_left

/-- The room is antitone in the subgroup: `E ≤ E' → dim R_β(G, E') ≤ dim R_β(G, E)`. -/
theorem roomDim_anti {E E' : AddSubgroup G} (h : E ≤ E') (β : Ordinal.{u}) :
    roomDim p E' β ≤ roomDim p E β :=
  fpDim_anti_right _ h

/-- The Hill invariant is antitone in the subgroup. -/
theorem hillDim_anti {E E' : AddSubgroup G} (h : E ≤ E') (β : Ordinal.{u}) :
    hillDim p E' β ≤ hillDim p E β :=
  fpDim_anti_right _ (sup_le_sup_right h _)

omit [Fact p.Prime] in
/-- The jump space of a finite subgroup is finite-dimensional. -/
theorem jumpDim_lt_aleph0 (E : AddSubgroup G) [Finite E] (β : Ordinal.{u}) :
    jumpDim p E β < ℵ₀ := by
  have h : jumpNum p E β ≤ E := fun _ hx => mulP_le_self E hx.1
  have : Finite (jumpNum p E β) :=
    Finite.of_injective (AddSubgroup.inclusion h) (AddSubgroup.inclusion_injective h)
  exact fpDim_lt_aleph0_of_finite _ _

end Compare

/-! ### The correction lemma of [M]: Ulm invariant = Hill invariant + two correction terms -/

section Correction

/-- The group `E'_β = {e ∈ E ∩ G_β : p e ∈ G_{β+2}}` of the proof of the correction lemma.
It contains `E ∩ G_{β+1}`. -/
noncomputable def correctionDomain (p : ℕ) (E : AddSubgroup G) (β : Ordinal.{u}) :
    AddSubgroup G :=
  (E ⊓ ulmSubgroup p G β) ⊓ (ulmSubgroup p G (β + 2)).comap (nsmulAddMonoidHom p)

theorem mem_correctionDomain {E : AddSubgroup G} {β : Ordinal.{u}} {x : G} :
    x ∈ correctionDomain p E β ↔
      x ∈ E ∧ x ∈ ulmSubgroup p G β ∧ p • x ∈ ulmSubgroup p G (β + 2) := by
  simp [correctionDomain, and_assoc]

theorem inf_ulmSubgroup_add_one_le_correctionDomain (E : AddSubgroup G) (β : Ordinal.{u}) :
    E ⊓ ulmSubgroup p G (β + 1) ≤ correctionDomain p E β := fun x hx =>
  mem_correctionDomain.2 ⟨hx.1, ulmSubgroup_add_one_le β hx.2, by
    rw [add_two_eq]; exact nsmul_mem_ulmSubgroup_add_one hx.2⟩

theorem mulP_correctionDomain_le (E : AddSubgroup G) (β : Ordinal.{u}) :
    mulP p G (correctionDomain p E β) ≤ E ⊓ ulmSubgroup p G (β + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxE, hxβ, -⟩ := mem_correctionDomain.1 hx
  exact ⟨E.nsmul_mem hxE p, nsmul_mem_ulmSubgroup_add_one hxβ⟩

/-- Step 1 of the correction lemma: since `P_{β+1} ≤ (E + G_{β+1}) ∩ P_β ≤ P_β`,
`u_G(β) = dim f_β(G, E) + dim ((E + G_{β+1}) ∩ P_β)/P_{β+1}`. -/
theorem hillDim_add_fpDim_correction [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    hillDim p E β +
        fpDim p ((E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β) (socle p G (β + 1)) =
      ulmDim p G β := by
  have hCB : socle p G (β + 1) ≤ (E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β :=
    le_inf ((socle_le_ulmSubgroup _).trans le_sup_right) (socle_antitone le_self_add)
  rw [ulmDim, ← fpDim_add_fpDim hCB inf_le_right (mulP_socle_le β _), hillDim]
  congr 1
  exact fpDim_congr_inf (by rw [inf_comm _ (socle p G β), ← inf_assoc, inf_idem])

/-- The key identity of step 2: `((E + G_{β+1}) ∩ P_β) + G_{β+1} = E'_β + G_{β+1}`. -/
theorem sup_ulmSubgroup_add_one_eq (E : AddSubgroup G) (β : Ordinal.{u}) :
    ((E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β) ⊔ ulmSubgroup p G (β + 1) =
      correctionDomain p E β ⊔ ulmSubgroup p G (β + 1) := by
  apply le_antisymm
  · refine sup_le (fun u hu => ?_) le_sup_right
    obtain ⟨huβ, hup⟩ := mem_socle.1 hu.2
    obtain ⟨e, he, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 hu.1
    have heβ : e ∈ ulmSubgroup p G β := by
      simpa using (ulmSubgroup p G β).sub_mem huβ (ulmSubgroup_add_one_le β ht)
    have hpt : p • t ∈ ulmSubgroup p G (β + 2) :=
      add_two_eq β ▸ nsmul_mem_ulmSubgroup_add_one ht
    refine AddSubgroup.add_mem_sup (mem_correctionDomain.2 ⟨he, heβ, ?_⟩) ht
    rw [eq_neg_of_add_eq_zero_left (show p • e + p • t = 0 by rwa [smul_add] at hup)]
    exact neg_mem hpt
  · refine sup_le (fun e he => ?_) le_sup_right
    obtain ⟨heE, heβ, hpe⟩ := mem_correctionDomain.1 he
    obtain ⟨s, hs, hps⟩ := mem_mulP.1 ((ulmSubgroup_add_two β).le hpe)
    have hmem : e - s ∈ (E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β :=
      AddSubgroup.mem_inf.2
        ⟨sub_mem (AddSubgroup.mem_sup_left heE) (AddSubgroup.mem_sup_right hs),
          mem_socle.2 ⟨sub_mem heβ (ulmSubgroup_add_one_le β hs), by rw [smul_sub, hps, sub_self]⟩⟩
    simpa using AddSubgroup.add_mem_sup hmem hs

/-- Step 2 of the correction lemma:
`dim ((E + G_{β+1}) ∩ P_β)/P_{β+1} = dim E'_β/(E ∩ G_{β+1})`. -/
theorem fpDim_correction_eq_fpDim_correctionDomain [Fact p.Prime] (E : AddSubgroup G)
    (β : Ordinal.{u}) :
    fpDim p ((E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β) (socle p G (β + 1)) =
      fpDim p (correctionDomain p E β) (E ⊓ ulmSubgroup p G (β + 1)) := by
  set M := (E ⊔ ulmSubgroup p G (β + 1)) ⊓ socle p G β
  set G1 := ulmSubgroup p G (β + 1)
  have hpM : mulP p G M ≤ G1 := ((mulP p G).monotone inf_le_right).trans (mulP_socle_le β _)
  have hpE' : mulP p G (correctionDomain p E β) ≤ G1 :=
    (mulP_correctionDomain_le E β).trans inf_le_right
  have h1 : fpDim p M (socle p G (β + 1)) = fpDim p M G1 :=
    fpDim_congr_inf (by ext x; simp only [AddSubgroup.mem_inf, M, G1, mem_socle]; tauto)
  have h2 : fpDim p (correctionDomain p E β) (E ⊓ G1) = fpDim p (correctionDomain p E β) G1 :=
    fpDim_congr_inf (by ext x; simp only [AddSubgroup.mem_inf, mem_correctionDomain]; tauto)
  rw [h1, h2, ← fpDim_sup_left le_rfl hpM, ← fpDim_sup_left le_rfl hpE',
    sup_ulmSubgroup_add_one_eq]

theorem inf_socle_le_correctionDomain (E : AddSubgroup G) (β : Ordinal.{u}) :
    E ⊓ socle p G β ≤ correctionDomain p E β := fun _ hx =>
  mem_correctionDomain.2 ⟨hx.1, (mem_socle.1 hx.2).1, (mem_socle.1 hx.2).2 ▸ zero_mem _⟩

/-- Step 3a: `dim ((E ∩ P_β) + (E ∩ G_{β+1}))/(E ∩ G_{β+1}) = dim (E ∩ P_β)/(E ∩ P_{β+1})`. -/
theorem fpDim_correction_socle_part [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    fpDim p ((E ⊓ socle p G β) ⊔ (E ⊓ ulmSubgroup p G (β + 1))) (E ⊓ ulmSubgroup p G (β + 1)) =
      fpDim p (E ⊓ socle p G β) (socle p G (β + 1)) := by
  have hpQ : mulP p G (E ⊓ socle p G β) ≤ E ⊓ ulmSubgroup p G (β + 1) :=
    ((mulP p G).monotone inf_le_right).trans (mulP_socle_le β _)
  rw [fpDim_sup_left le_rfl hpQ]
  exact fpDim_congr_inf (by ext x; simp only [AddSubgroup.mem_inf, mem_socle]; tauto)

/-- `p (p(E ∩ G_β) ∩ G_{β+2}) ≤ p(E ∩ G_{β+1})`: the jump correction term is an `𝔽_p`-space. -/
private theorem mulP_correction_le (E : AddSubgroup G) (β : Ordinal.{u}) :
    mulP p G (mulP p G (E ⊓ ulmSubgroup p G β) ⊓ ulmSubgroup p G (β + 2)) ≤
      mulP p G (E ⊓ ulmSubgroup p G (β + 1)) := by
  rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, -⟩, rfl⟩
  exact ⟨p • z, ⟨E.nsmul_mem hz.1 p, nsmul_mem_ulmSubgroup_add_one hz.2⟩, rfl⟩

/-- Step 3b: multiplication by `p` gives
`E'_β/((E ∩ P_β) + (E ∩ G_{β+1})) ≅ (p(E ∩ G_β) ∩ G_{β+2})/p(E ∩ G_{β+1})`. -/
theorem fpDim_correction_jump_part [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    fpDim p (correctionDomain p E β) ((E ⊓ socle p G β) ⊔ (E ⊓ ulmSubgroup p G (β + 1))) =
      fpDim p (mulP p G (E ⊓ ulmSubgroup p G β) ⊓ ulmSubgroup p G (β + 2))
        (mulP p G (E ⊓ ulmSubgroup p G (β + 1))) := by
  refine fpDim_eq_of_bijective (nsmulAddMonoidHom p) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxE, hxβ, hpx⟩ := mem_correctionDomain.1 hx
    exact ⟨⟨x, ⟨hxE, hxβ⟩, rfl⟩, hpx⟩
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    obtain ⟨q, hq, d, hd, rfl⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨d, hd, ?_⟩
    simp [smul_add, (mem_socle.1 hq.2).2]
  · exact (mulP_correctionDomain_le E β).trans le_sup_right
  · exact mulP_correction_le E β
  · intro x hx hpx
    obtain ⟨hxE, hxβ, -⟩ := mem_correctionDomain.1 hx
    obtain ⟨d, hd, hpd⟩ := mem_mulP.1 hpx
    have hq : x - d ∈ E ⊓ socle p G β := AddSubgroup.mem_inf.2 ⟨sub_mem hxE hd.1, mem_socle.2
      ⟨sub_mem hxβ (ulmSubgroup_add_one_le β hd.2), by rw [smul_sub, hpd]; simp⟩⟩
    simpa using AddSubgroup.add_mem_sup hq hd
  · rintro y ⟨hy1, hy2⟩
    obtain ⟨z, ⟨hzE, hzβ⟩, rfl⟩ := mem_mulP.1 hy1
    exact ⟨z, mem_correctionDomain.2 ⟨hzE, hzβ, hy2⟩, by simp⟩

/-- Step 3 of the correction lemma: `dim E'_β/(E ∩ G_{β+1}) =
dim (p(E ∩ G_β) ∩ G_{β+2})/p(E ∩ G_{β+1}) + dim (E ∩ P_β)/(E ∩ P_{β+1})`. -/
theorem fpDim_correctionDomain [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    fpDim p (correctionDomain p E β) (E ⊓ ulmSubgroup p G (β + 1)) =
      fpDim p (mulP p G (E ⊓ ulmSubgroup p G β) ⊓ ulmSubgroup p G (β + 2))
          (mulP p G (E ⊓ ulmSubgroup p G (β + 1))) +
        fpDim p (E ⊓ socle p G β) (socle p G (β + 1)) := by
  have hZ : (E ⊓ socle p G β) ⊔ (E ⊓ ulmSubgroup p G (β + 1)) ≤ correctionDomain p E β :=
    sup_le (inf_socle_le_correctionDomain E β) (inf_ulmSubgroup_add_one_le_correctionDomain E β)
  rw [← fpDim_add_fpDim le_sup_right hZ (mulP_correctionDomain_le E β),
    fpDim_correction_socle_part, fpDim_correction_jump_part]

/-- **The correction lemma of [M]** (no reducedness). For every subgroup `E ≤ G` and every `β`,
`u_G(β) = dim f_β(G, E) + dim (p(E ∩ G_β) ∩ G_{β+2})/p(E ∩ G_{β+1})
  + dim (E ∩ P_β)/(E ∩ P_{β+1})`. -/
theorem ulmDim_eq_hillDim_add [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    ulmDim p G β = hillDim p E β +
      (fpDim p (mulP p G (E ⊓ ulmSubgroup p G β) ⊓ ulmSubgroup p G (β + 2))
          (mulP p G (E ⊓ ulmSubgroup p G (β + 1))) +
        fpDim p (E ⊓ socle p G β) (socle p G (β + 1))) := by
  rw [← hillDim_add_fpDim_correction E β, fpDim_correction_eq_fpDim_correctionDomain,
    fpDim_correctionDomain]

/-- `dim f_β(G, E) ≤ u_G(β)` (from the correction lemma). -/
theorem hillDim_le_ulmDim [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    hillDim p E β ≤ ulmDim p G β := by
  rw [ulmDim_eq_hillDim_add E β]
  exact le_self_add

/-- **Sanity check of the correction lemma** at `E = 0`: both correction terms vanish. -/
theorem ulmDim_eq_hillDim_add_bot [Fact p.Prime] (β : Ordinal.{u}) :
    fpDim p (mulP p G ((⊥ : AddSubgroup G) ⊓ ulmSubgroup p G β) ⊓ ulmSubgroup p G (β + 2))
        (mulP p G ((⊥ : AddSubgroup G) ⊓ ulmSubgroup p G (β + 1))) +
      fpDim p ((⊥ : AddSubgroup G) ⊓ socle p G β) (socle p G (β + 1)) = 0 := by
  simp only [bot_inf_eq, mulP_apply, AddSubgroup.map_bot]
  rw [fpDim_of_le bot_le, fpDim_of_le bot_le, add_zero]

end Correction

/-! ### Transport of subquotients along an isomorphism of subgroups -/

section Transport

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Transport along `g : F ≃+ E`.** For `X, X' ≤ B`, `Y, Y' ≤ A` with `X ≤ F`, `Y ≤ E`,
`pX ≤ X'`, `pY ≤ Y'`, if `g` carries `X` onto `Y` and, on `X`, `X'` onto `Y'`, then
`dim X/X' = dim Y/Y'`. This is how `g : ⟨b̄⟩ → ⟨ā⟩` moves invariants. -/
theorem fpDim_eq_fpDim_of_addEquiv {E : AddSubgroup A} {F : AddSubgroup B} (g : F ≃+ E)
    {X X' : AddSubgroup B} {Y Y' : AddSubgroup A} (hX : X ≤ F) (hY : Y ≤ E)
    (hpX : mulP p B X ≤ X') (hpY : mulP p A Y ≤ Y')
    (hXY : ∀ y : F, (y : B) ∈ X ↔ (g y : A) ∈ Y)
    (hX'Y' : ∀ y : F, (y : B) ∈ X → ((y : B) ∈ X' ↔ (g y : A) ∈ Y')) :
    fpDim p X X' = fpDim p Y Y' := by
  let φ : X →+ Y := AddMonoidHom.codRestrict
    ((E.subtype.comp g.toAddMonoidHom).comp (AddSubgroup.inclusion hX)) Y
    (fun x => (hXY (AddSubgroup.inclusion hX x)).1 x.2)
  refine fpDim_eq_of_bijective_hom φ hpX hpY
    (fun x hx => (hX'Y' (AddSubgroup.inclusion hX x) x.2).1 hx)
    (fun x hx => (hX'Y' (AddSubgroup.inclusion hX x) x.2).2 hx) fun y => ?_
  set z : F := g.symm ⟨y, hY y.2⟩
  have hz : (g z : A) = y := by simp [z]
  refine ⟨⟨z, (hXY z).2 (hz ▸ y.2)⟩, ?_⟩
  change (y : A) - (g z : A) ∈ Y'
  simp [hz]

/-- If `g : F ≃+ E` matches membership in `B_γ` and `A_γ`, it matches membership in
`p(F ∩ B_γ)` and `p(E ∩ A_γ)`. -/
theorem mem_mulP_inf_iff_of_addEquiv {E : AddSubgroup A} {F : AddSubgroup B} (g : F ≃+ E)
    {γ : Ordinal.{u}}
    (hg : ∀ y : F, (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ) (y : F) :
    (y : B) ∈ mulP p B (F ⊓ ulmSubgroup p B γ) ↔
      (g y : A) ∈ mulP p A (E ⊓ ulmSubgroup p A γ) := by
  constructor
  · intro hy
    obtain ⟨z, ⟨hzF, hzγ⟩, hzy⟩ := mem_mulP.1 hy
    obtain rfl : p • (⟨z, hzF⟩ : F) = y := Subtype.ext hzy
    exact mem_mulP.2 ⟨g ⟨z, hzF⟩, ⟨(g _).2, (hg _).1 hzγ⟩, by rw [map_nsmul, AddSubgroup.coe_nsmul]⟩
  · intro hy
    obtain ⟨w, ⟨hwE, hwγ⟩, hwy⟩ := mem_mulP.1 hy
    set z : F := g.symm ⟨w, hwE⟩
    have hz : (g z : A) = w := by simp [z]
    have hzy : p • z = y :=
      g.injective (Subtype.ext (by rw [map_nsmul, AddSubgroup.coe_nsmul, hz, hwy]))
    exact mem_mulP.2 ⟨z, ⟨z.2, (hg z).2 (hz ▸ hwγ)⟩, congrArg Subtype.val hzy⟩

/-- If `g : F ≃+ E` matches membership in `B_γ` and `A_γ`, it matches membership in the socles
`P^B_γ` and `P^A_γ`. -/
theorem mem_socle_iff_of_addEquiv {E : AddSubgroup A} {F : AddSubgroup B} (g : F ≃+ E)
    {γ : Ordinal.{u}}
    (hg : ∀ y : F, (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ) (y : F) :
    (y : B) ∈ socle p B γ ↔ (g y : A) ∈ socle p A γ := by
  rw [mem_socle, mem_socle, hg y]
  have : p • (g y : A) = (g (p • y) : A) := by rw [map_nsmul, AddSubgroup.coe_nsmul]
  rw [this, ← AddSubgroup.coe_nsmul, ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero,
    AddEquivClass.map_eq_zero_iff]

end Transport

/-! ### The Ulm-Hill transfer lemma of [M] -/

section HillTransfer

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- A subgroup of a finite subgroup is finite. -/
theorem finite_addSubgroup_of_le {E Y : AddSubgroup A} [Finite E] (h : Y ≤ E) : Finite Y :=
  Finite.of_injective (AddSubgroup.inclusion h) (AddSubgroup.inclusion_injective h)

/-- The two correction terms of the correction lemma agree along `g : F ≃+ E` when `g` matches
membership at the levels `β`, `β + 1`, `β + 2`. -/
theorem correction_eq_of_addEquiv {E : AddSubgroup A} {F : AddSubgroup B} (g : F ≃+ E)
    {β : Ordinal.{u}}
    (hg : ∀ γ ≤ β + 2, ∀ y : F, (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ) :
    fpDim p (mulP p B (F ⊓ ulmSubgroup p B β) ⊓ ulmSubgroup p B (β + 2))
          (mulP p B (F ⊓ ulmSubgroup p B (β + 1))) +
        fpDim p (F ⊓ socle p B β) (socle p B (β + 1)) =
      fpDim p (mulP p A (E ⊓ ulmSubgroup p A β) ⊓ ulmSubgroup p A (β + 2))
          (mulP p A (E ⊓ ulmSubgroup p A (β + 1))) +
        fpDim p (E ⊓ socle p A β) (socle p A (β + 1)) := by
  have hβ2 : β + 1 ≤ β + 2 := by rw [add_two_eq]; exact le_self_add
  have g0 := hg β (le_self_add.trans hβ2)
  have g1 := hg (β + 1) hβ2
  have hps : ∀ {G : Type u} [AddCommGroup G] (H : AddSubgroup G),
      mulP p G (H ⊓ socle p G β) ≤ socle p G (β + 1) := fun H =>
    ((mulP p _).monotone inf_le_right).trans (mulP_socle_le β _)
  congr 1
  · refine fpDim_eq_fpDim_of_addEquiv g (inf_le_left.trans ((mulP_le_self _).trans inf_le_left))
      (inf_le_left.trans ((mulP_le_self _).trans inf_le_left)) (mulP_correction_le F β)
      (mulP_correction_le E β) (fun y => ?_) (fun y _ => mem_mulP_inf_iff_of_addEquiv g g1 y)
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, mem_mulP_inf_iff_of_addEquiv g g0 y,
      hg (β + 2) le_rfl y]
  · refine fpDim_eq_fpDim_of_addEquiv g inf_le_left inf_le_left (hps F) (hps E)
      (fun y => ?_) (fun y _ => mem_socle_iff_of_addEquiv g g1 y)
    simp only [AddSubgroup.mem_inf, SetLike.coe_mem, true_and]
    exact mem_socle_iff_of_addEquiv g g0 y

/-- For finite `E`, the two correction terms of the correction lemma are finite. -/
private theorem correction_lt_aleph0 (E : AddSubgroup A) [Finite E] (β : Ordinal.{u}) :
    fpDim p (mulP p A (E ⊓ ulmSubgroup p A β) ⊓ ulmSubgroup p A (β + 2))
        (mulP p A (E ⊓ ulmSubgroup p A (β + 1))) +
      fpDim p (E ⊓ socle p A β) (socle p A (β + 1)) < ℵ₀ := by
  have := finite_addSubgroup_of_le (E := E)
    (Y := mulP p A (E ⊓ ulmSubgroup p A β) ⊓ ulmSubgroup p A (β + 2))
    (inf_le_left.trans ((mulP_le_self _).trans inf_le_left))
  have := finite_addSubgroup_of_le (E := E) (Y := E ⊓ socle p A β) inf_le_left
  exact add_lt_aleph0 (fpDim_lt_aleph0_of_finite _ _) (fpDim_lt_aleph0_of_finite _ _)

/-- **The Ulm-Hill transfer lemma of [M].** Let `E ≤ A`, `F ≤ B` with `E` finite, and let
`g : F ≃+ E` be height preserving below `β + 2`, in the algebraic form of the proposition on
height forms: `y ∈ B_γ ↔ g y ∈ A_γ` for every `γ ≤ β + 2`. Then
`dim f_β(B, F) ≤ dim f_β(A, E) ↔ u_B(β) ≤ u_A(β)`. (The paper assumes `A` and `B` countable;
that is not needed, since finite cancellation `m + c ≤ n + c ↔ m ≤ n` holds for all cardinals.) -/
theorem hillDim_le_hillDim_iff_ulmDim_le_ulmDim [Fact p.Prime] {E : AddSubgroup A}
    {F : AddSubgroup B} [Finite E] (g : F ≃+ E) {β : Ordinal.{u}}
    (hg : ∀ γ ≤ β + 2, ∀ y : F, (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ) :
    hillDim p F β ≤ hillDim p E β ↔ ulmDim p B β ≤ ulmDim p A β := by
  rw [ulmDim_eq_hillDim_add F β, ulmDim_eq_hillDim_add E β, correction_eq_of_addEquiv g hg]
  exact (add_le_add_iff_of_lt_aleph0 (correction_lt_aleph0 E β)).symm

/-- Equality form of `hillDim_le_hillDim_iff_ulmDim_le_ulmDim`. -/
theorem hillDim_eq_hillDim_iff_ulmDim_eq_ulmDim [Fact p.Prime] {E : AddSubgroup A}
    {F : AddSubgroup B} [Finite E] (g : F ≃+ E) {β : Ordinal.{u}}
    (hg : ∀ γ ≤ β + 2, ∀ y : F, (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ) :
    hillDim p F β = hillDim p E β ↔ ulmDim p B β = ulmDim p A β := by
  rw [ulmDim_eq_hillDim_add F β, ulmDim_eq_hillDim_add E β, correction_eq_of_addEquiv g hg]
  exact (add_right_inj_of_lt_aleph0 (correction_lt_aleph0 E β)).symm

end HillTransfer

/-! ### Height-preserving maps and the Ulm-Hill transfer at every level -/

section HillTransferAll

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- A height-preserving `g : F ≃+ E` matches membership in `B_γ` and `A_γ` at every `γ` (the
algebraic form of the proposition on height forms used by the Hill transfer). -/
theorem mem_ulmSubgroup_iff_of_ulmHeight_eq {F : AddSubgroup B} {E : AddSubgroup A} (g : F ≃+ E)
    (hg : ∀ x : F, ulmHeight p A (g x) = ulmHeight p B x) (γ : Ordinal.{u}) (y : F) :
    (y : B) ∈ ulmSubgroup p B γ ↔ (g y : A) ∈ ulmSubgroup p A γ := by
  rw [← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff, hg]

variable [Fact p.Prime]

/-- **Hill domination is Ulm domination** (direction used for the target). For finite `F` and a
height-preserving `g : F ≃+ E`, `f_β(B, F) ≤ f_β(A, E)` at every `β` gives `u_B(β) ≤ u_A(β)` at
every `β` (the Ulm-Hill transfer lemma). -/
theorem ulmDim_le_of_hillDim_le {F : AddSubgroup B} {E : AddSubgroup A} [Finite F] (g : F ≃+ E)
    (hg : ∀ x : F, ulmHeight p A (g x) = ulmHeight p B x)
    (hH : ∀ β : Ordinal.{u}, hillDim p F β ≤ hillDim p E β) (β : Ordinal.{u}) :
    ulmDim p B β ≤ ulmDim p A β :=
  haveI : Finite E := Finite.of_equiv F g.toEquiv
  (hillDim_le_hillDim_iff_ulmDim_le_ulmDim g
    (fun γ _ y => mem_ulmSubgroup_iff_of_ulmHeight_eq g hg γ y)).1 (hH β)

/-- **Ulm domination gives Hill domination** for every finite height-preserving `g`. -/
theorem hillDim_le_of_ulmDim_le {F : AddSubgroup B} {E : AddSubgroup A} [Finite F] (g : F ≃+ E)
    (hg : ∀ x : F, ulmHeight p A (g x) = ulmHeight p B x)
    (hU : ∀ β : Ordinal.{u}, ulmDim p B β ≤ ulmDim p A β) (β : Ordinal.{u}) :
    hillDim p F β ≤ hillDim p E β :=
  haveI : Finite E := Finite.of_equiv F g.toEquiv
  (hillDim_le_hillDim_iff_ulmDim_le_ulmDim g
    (fun γ _ y => mem_ulmSubgroup_iff_of_ulmHeight_eq g hg γ y)).2 (hU β)

end HillTransferAll

/-! ### Level subspaces of a subquotient (used by Theorem O2)

In namespace `AbelianPGroups.Sufficiency.O2`. -/

section LevelSub

namespace Sufficiency.O2

variable (p) in
/-- **Level subspaces of a subquotient.** For `β : WithTop Ordinal`, the classes in
`FpQuot p S T` having a representative `z ∈ S` with `β ≤ h(z)` (height read in `G`). A
`ZMod p`-subspace (the height is an ultrametric). -/
noncomputable def levelSub [Fact p.Prime] (S T : AddSubgroup G) (β : WithTop Ordinal.{u}) :
    Submodule (ZMod p) (FpQuot p S T) where
  carrier := {q | ∃ z : S, FpQuot.mk p S T z = q ∧ β ≤ ulmHeight p G z}
  zero_mem' := ⟨0, map_zero _, by simp [ulmHeight_zero]⟩
  add_mem' := by
    rintro _ _ ⟨z₁, rfl, h₁⟩ ⟨z₂, rfl, h₂⟩
    refine ⟨z₁ + z₂, map_add _ _ _, ?_⟩
    rw [AddSubgroup.coe_add]
    exact (le_min h₁ h₂).trans (min_ulmHeight_le_ulmHeight_add _ _)
  smul_mem' := by
    rintro k _ ⟨z, rfl, h⟩
    refine ⟨k.val • z, (FpQuot.smul_mk p k z).symm, ?_⟩
    rw [AddSubgroup.coe_nsmul]
    exact h.trans (ulmHeight_le_ulmHeight_nsmul _ _)

theorem mem_levelSub [Fact p.Prime] {S T : AddSubgroup G} {β : WithTop Ordinal.{u}}
    {q : FpQuot p S T} :
    q ∈ levelSub p S T β ↔ ∃ z : S, FpQuot.mk p S T z = q ∧ β ≤ ulmHeight p G z :=
  Iff.rfl

theorem levelSub_antitone [Fact p.Prime] (S T : AddSubgroup G) :
    Antitone (levelSub p S T) := by
  rintro β γ hβγ q ⟨z, rfl, h⟩
  exact ⟨z, rfl, hβγ.trans h⟩

private theorem incl_hA {S' S : AddSubgroup G} (h : S' ≤ S) :
    S'.map (AddMonoidHom.id G) ≤ S :=
  (AddSubgroup.map_id S').trans_le h

private theorem incl_hB {S' : AddSubgroup G} (T : AddSubgroup G) :
    (S' ⊓ T).map (AddMonoidHom.id G) ≤ T :=
  (AddSubgroup.map_id _).trans_le inf_le_right

/-- The class map `FpQuot p S' T → FpQuot p S T` for `S' ≤ S`, as a linear map. -/
noncomputable def incl [Fact p.Prime] {S' S : AddSubgroup G} (T : AddSubgroup G) (h : S' ≤ S) :
    FpQuot p S' T →ₗ[ZMod p] FpQuot p S T :=
  (FpQuot.map (p := p) (AddMonoidHom.id G) (A := S') (B := T) (A' := S) (B' := T)
    (incl_hA h) (incl_hB T)).toZModLinearMap p

theorem incl_mk [Fact p.Prime] {S' S : AddSubgroup G} (T : AddSubgroup G) (h : S' ≤ S) (z : S') :
    incl T h (FpQuot.mk p S' T z) = FpQuot.mk p S T ⟨z, h z.2⟩ := rfl

theorem incl_injective [Fact p.Prime] {S' S : AddSubgroup G} {T : AddSubgroup G} (h : S' ≤ S)
    (hp : mulP p G S ≤ T) : Function.Injective (incl (p := p) T h) :=
  FpQuot.map_injective _ (incl_hA h) (incl_hB T) (((mulP p G).monotone h).trans hp) hp
    fun _ _ hx => hx

/-- **Supply.** If every element of `S' ≤ S` has height `≥ β`, then `dim S'/T ≤ rank` of the
level `β` subspace of `FpQuot p S T`. -/
theorem fpDim_le_rank_levelSub [Fact p.Prime] {S' S T : AddSubgroup G} (h : S' ≤ S)
    (hp : mulP p G S ≤ T) {β : WithTop Ordinal.{u}} (hβ : ∀ z ∈ S', β ≤ ulmHeight p G z) :
    fpDim p S' T ≤ Module.rank (ZMod p) (levelSub p S T β) := by
  have hle : LinearMap.range (incl (p := p) T h) ≤ levelSub p S T β := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, rfl⟩ := FpQuot.mk_surjective S' T q
    exact ⟨⟨z, h z.2⟩, rfl, hβ z z.2⟩
  rw [fpDim, ← rank_range_of_injective _ (incl_injective h hp)]
  exact Submodule.rank_mono hle

/-- **Demand.** If every class in a subspace `K` of `FpQuot p S T` has a representative in
`S' ≤ S`, then `rank K ≤ dim S'/T`. -/
theorem rank_le_fpDim_of_le_range [Fact p.Prime] {S' S T : AddSubgroup G} (h : S' ≤ S)
    (K : Submodule (ZMod p) (FpQuot p S T))
    (hK : ∀ q ∈ K, ∃ z : S', FpQuot.mk p S T ⟨z, h z.2⟩ = q) :
    Module.rank (ZMod p) K ≤ fpDim p S' T := by
  have hle : K ≤ LinearMap.range (incl (p := p) T h) := by
    intro q hq
    obtain ⟨z, rfl⟩ := hK q hq
    exact ⟨FpQuot.mk p S' T z, rfl⟩
  exact (Submodule.rank_mono hle).trans (rank_range_le _)

end Sufficiency.O2

end LevelSub

end AbelianPGroups
