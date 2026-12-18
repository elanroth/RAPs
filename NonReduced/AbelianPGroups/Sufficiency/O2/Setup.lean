/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.O2.Basic

/-!
# Theorem O2, Step 1: the spaces and the demand-supply inequality

[M], the odd middle case, Step 1; [BF, Theorem 6.2], case (O2). Notation: `F_b = ⟨b̄⟩ ≤ B`,
`E = ⟨ā⟩ ≤ A`, `F ≥ F_b` a finite subgroup of `B` (the demand space `⟨b̄d̄⟩`), `θ = ω * α`.

* `dHi p b F θ = F_b + (F ∩ B_θ)`, the paper's `D_hi`.
* `sB p b F θ = {z ∈ D_hi | p z ∈ p F_b}`. Its quotient `FpQuot p (sB …) F_b` is the paper's
  `V = (D_hi ∩ P) / (F_b ∩ P)`: every class has an order-`p` representative (`sB = F_b + D_hi[p]`).
  Working with `sB` instead of `D_hi[p]` makes the paper's witnesses `x + b` the representatives
  themselves, so the reach is a plain maximum of heights over a coset.
* `reach`: the paper's reach `r(x) = max_{b ∈ F_b} h(x + b)`, untruncated, in `WithTop Ordinal`;
  `le_reach_iff`: `β ≤ r(q)` iff `q ∈ levelSub p (sB …) F_b β` (the paper's `W_β`).
* `stSub p a b F θ β`: the elements `z` of `sB ∩ B_β` with `p z` in the kernel term
  `tupleJumpKer p a b β`; its classes are the paper's `T_β = ker Δ_β`.
* `fpDim_stSub_le`: `dim T_β ≤ dim R_β(B, F_b) + dim ker ḡ_β` ([M] items "demand" and "kroom"),
  so 1(d) gives `dim T_β ≤ dim R_β(A, E)` ([M] item "supply").
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency.O2

variable (p : ℕ) {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- The paper's `D_hi = F_b + (F ∩ B_θ)`. -/
noncomputable def dHi (b : Fin n → B) (F : AddSubgroup B) (θ : Ordinal.{u}) : AddSubgroup B :=
  tupleSpan b ⊔ (F ⊓ ulmSubgroup p B θ)

/-- `{z ∈ D_hi | p z ∈ p F_b}`; its quotient by `F_b` is the paper's space `V`. -/
noncomputable def sB (b : Fin n → B) (F : AddSubgroup B) (θ : Ordinal.{u}) : AddSubgroup B :=
  dHi p b F θ ⊓ (mulP p B (tupleSpan b)).comap (nsmulAddMonoidHom p)

variable {p}

theorem mem_sB {b : Fin n → B} {F : AddSubgroup B} {θ : Ordinal.{u}} {z : B} :
    z ∈ sB p b F θ ↔ z ∈ dHi p b F θ ∧ p • z ∈ mulP p B (tupleSpan b) := by
  rw [sB, AddSubgroup.mem_inf, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply]

theorem tupleSpan_le_sB (b : Fin n → B) (F : AddSubgroup B) (θ : Ordinal.{u}) :
    tupleSpan b ≤ sB p b F θ := fun z hz =>
  mem_sB.2 ⟨AddSubgroup.mem_sup_left hz, mem_mulP.2 ⟨z, hz, rfl⟩⟩

theorem mulP_sB_le (b : Fin n → B) (F : AddSubgroup B) (θ : Ordinal.{u}) :
    mulP p B (sB p b F θ) ≤ tupleSpan b := by
  rintro _ ⟨z, hz, rfl⟩
  exact mulP_le_self _ (mem_sB.1 hz).2

theorem sB_le {b : Fin n → B} {F : AddSubgroup B} (hbF : tupleSpan b ≤ F) (θ : Ordinal.{u}) :
    sB p b F θ ≤ F :=
  fun _ hz => sup_le hbF inf_le_left (mem_sB.1 hz).1

theorem mem_sB_of_mem {b : Fin n → B} {F : AddSubgroup B} {θ : Ordinal.{u}} {y : B} (hyF : y ∈ F)
    (hyθ : y ∈ ulmSubgroup p B θ) (hy : p • y = 0) : y ∈ sB p b F θ :=
  mem_sB.2 ⟨AddSubgroup.mem_sup_right ⟨hyF, hyθ⟩, hy ▸ AddSubgroup.zero_mem _⟩

/-- Every class of `sB / F_b` has a representative of height `≥ θ`: a nonzero class has reach
`≥ θ` ([M], Step 1, after the definition of the reach). -/
theorem mem_levelSub_theta [Fact p.Prime] (b : Fin n → B) (F : AddSubgroup B) (θ : Ordinal.{u})
    (q : FpQuot p (sB p b F θ) (tupleSpan b)) :
    q ∈ levelSub p (sB p b F θ) (tupleSpan b) (θ : WithTop Ordinal.{u}) := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := FpQuot.mk_surjective _ _ q
  obtain ⟨hzD, hzp⟩ := mem_sB.1 hz
  obtain ⟨t, ht, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hzD
  have hyS : y ∈ sB p b F θ := by
    refine mem_sB.2 ⟨AddSubgroup.mem_sup_right hy, ?_⟩
    rw [show p • y = p • (t + y) - p • t by rw [smul_add, add_sub_cancel_left]]
    exact AddSubgroup.sub_mem _ hzp (mem_mulP.2 ⟨t, ht, rfl⟩)
  refine ⟨⟨y, hyS⟩, ?_, coe_le_ulmHeight_iff.2 hy.2⟩
  rw [FpQuot.mk_eq_mk_iff, mem_den_iff_of_mulP_le (mulP_sB_le b F θ)
    (AddSubgroup.sub_mem _ hyS hz), sub_add_cancel_right]
  exact AddSubgroup.neg_mem _ ht

/-! ### The reach -/

/-- **The reach** of a class `q` of `sB / F_b`: the largest height of a representative
([M], Step 1: `r(x) = max_{b ∈ F_b} h(x + b)`). Not truncated: it may be `⊤`. -/
noncomputable def reach (S T : AddSubgroup B) (q : FpQuot p S T) : WithTop Ordinal.{u} :=
  ⨆ z : {z : S // FpQuot.mk p S T z = q}, ulmHeight p B (z.1 : B)

/-- `β ≤ r(q)` iff `q` has a representative of height `≥ β` (the maximum is attained, `S` being
finite). -/
theorem le_reach_iff [Fact p.Prime] {S T : AddSubgroup B} [Finite S] {q : FpQuot p S T}
    {β : WithTop Ordinal.{u}} : β ≤ reach S T q ↔ q ∈ levelSub p S T β := by
  constructor
  · intro h
    obtain ⟨z₀, rfl⟩ := FpQuot.mk_surjective S T q
    have : Nonempty {z : S // FpQuot.mk p S T z = FpQuot.mk p S T z₀} := ⟨⟨z₀, rfl⟩⟩
    obtain ⟨zm, hzm⟩ := Finite.exists_max
      (fun z : {z : S // FpQuot.mk p S T z = FpQuot.mk p S T z₀} => ulmHeight p B (z.1 : B))
    exact ⟨zm.1, zm.2, h.trans (iSup_le hzm)⟩
  · rintro ⟨z, hz, hβ⟩
    exact hβ.trans (le_iSup (fun z : {z : S // FpQuot.mk p S T z = q} => ulmHeight p B (z.1 : B))
      ⟨z, hz⟩)

/-! ### The demand subgroup and the inequality -/

variable (p) in
/-- `z ∈ sB ∩ B_β` with `p z` in the kernel term of 1(d): the representatives of the paper's
`T_β = ker (ḡ_β ∘ π_β)`. -/
noncomputable def stSub (a : Fin n → A) (b : Fin n → B) (F : AddSubgroup B) (θ β : Ordinal.{u}) :
    AddSubgroup B :=
  sB p b F θ ⊓ ulmSubgroup p B β ⊓ (tupleJumpKer p a b β).comap (nsmulAddMonoidHom p)

theorem mem_stSub {a : Fin n → A} {b : Fin n → B} {F : AddSubgroup B} {θ β : Ordinal.{u}}
    {z : B} : z ∈ stSub p a b F θ β ↔
      z ∈ sB p b F θ ∧ z ∈ ulmSubgroup p B β ∧ p • z ∈ tupleJumpKer p a b β := by
  rw [stSub, AddSubgroup.mem_inf, AddSubgroup.mem_inf, AddSubgroup.mem_comap,
    nsmulAddMonoidHom_apply, and_assoc]

theorem stSub_le_sB (a : Fin n → A) (b : Fin n → B) (F : AddSubgroup B) (θ β : Ordinal.{u}) :
    stSub p a b F θ β ≤ sB p b F θ :=
  fun _ hz => (mem_stSub.1 hz).1

/-- **Demand at level `β`** ([M] items "demand" and "kroom"):
`dim T_β ≤ dim R_β(B, F_b) + dim ker ḡ_β`. No cardinal is subtracted. -/
theorem fpDim_stSub_le [Fact p.Prime] (a : Fin n → A) (b : Fin n → B) (F : AddSubgroup B)
    (θ β : Ordinal.{u}) :
    fpDim p (stSub p a b F θ β) (tupleSpan b) ≤
      roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β := by
  set Fb := tupleSpan b
  set ST := stSub p a b F θ β
  set C := ST ⊓ Fb
  set SK := ST ⊓ (jumpDen p Fb β).comap (nsmulAddMonoidHom p)
  have hSK : ∀ {z : B}, z ∈ SK ↔ z ∈ ST ∧ p • z ∈ jumpDen p Fb β := fun {_} => by
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply]
  have hCSK : C ≤ SK := by
    intro z hz
    obtain ⟨hzST, hzF⟩ := AddSubgroup.mem_inf.1 hz
    exact hSK.2 ⟨hzST, mem_mulP.2 ⟨z, AddSubgroup.mem_inf.2 ⟨hzF, (mem_stSub.1 hzST).2.1⟩, rfl⟩⟩
  have hSKST : SK ≤ ST := inf_le_left
  have hpC : mulP p B ST ≤ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact AddSubgroup.mem_inf.2 ⟨ST.nsmul_mem hz p, mulP_le_self _ (mem_sB.1 (mem_stSub.1 hz).1).2⟩
  have e1 : fpDim p ST Fb = fpDim p ST C :=
    fpDim_congr_inf (by rw [← inf_assoc, inf_idem])
  have hadd := fpDim_add_fpDim hCSK hSKST hpC
  -- `T_β / K_β` embeds in the kernel term
  have h1 : fpDim p ST SK ≤ tupleJumpKerDim p a b β := by
    refine fpDim_le_of_injective (nsmulAddMonoidHom p) (A' := tupleJumpKer p a b β)
      (B' := jumpDen p Fb β) ?_ ?_ (hpC.trans hCSK) (mulP_tupleJumpKer_le a b β) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (mem_stSub.1 hz).2.2
    · rintro _ ⟨z, hz, rfl⟩
      exact (hSK.1 (AddSubgroup.mem_inf.1 hz).2).2
    · exact fun z hz h => hSK.2 ⟨hz, h⟩
  -- `K_β` embeds in the room
  have h2 : fpDim p SK C ≤ roomDim p Fb β := by
    have e2 : fpDim p SK C = fpDim p SK Fb := fpDim_congr_inf (by
      rw [← inf_assoc, inf_eq_left.2 hSKST])
    have hle : SK ≤ socle p B β ⊔ Fb := by
      intro z hz
      obtain ⟨hzST, hzJ⟩ := hSK.1 hz
      obtain ⟨t, ⟨htF, htβ⟩, hpt⟩ := mem_mulP.1 hzJ
      have hsoc : z - t ∈ socle p B β := mem_socle.2
        ⟨sub_mem (mem_stSub.1 hzST).2.1 htβ, by rw [smul_sub, hpt, _root_.sub_self]⟩
      simpa using AddSubgroup.add_mem_sup hsoc htF
    have hpS : mulP p B (socle p B β ⊔ Fb) ≤ Fb := by
      rw [mulP_sup, mulP_socle, bot_sup_eq]
      exact mulP_le_self _
    rw [e2, roomDim]
    refine (fpDim_mono_left Fb hle hpS).trans ?_
    refine fpDim_le_of_surjective (AddMonoidHom.id B) (A := socle p B β) (B := Fb)
      (by rw [AddSubgroup.map_id]; exact le_sup_left)
      (by rw [AddSubgroup.map_id]; exact inf_le_right) fun y hy => ?_
    obtain ⟨x, hx, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 hy
    exact ⟨x, hx, by simpa using ht⟩
  rw [e1, ← hadd, add_comm]
  exact add_le_add h2 h1

end AbelianPGroups.Sufficiency.O2
