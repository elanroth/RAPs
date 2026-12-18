/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Dimension.FpDim
import AbelianPGroups.Filtration.Divisible
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Socles, Ulm invariants, divisible rank

* `socle p G β = P_β = G_β[p] = G_β ∩ G[p]` ([M, Section 2]; read in the whole group).
* `socleDim p G β = dim P_β` (the quantity of clause (b*) of Theorem W).
* `ulmDim p G β = dim f_β(G) = dim P_β / P_{β+1}`, the `β`-th Ulm invariant `u_G(β)`.
* `divisibleRank p G = d_G = dim D_G[p]`.

`G[p]` is Mathlib's `AddSubgroup.torsionBy G p`. All values are cardinals (`fpDim`).

## Main results
* `mem_socle`, `socle_antitone`, `mulP_socle`.
* `socleDim_eq_zero_iff`, `ulmDim_eq_zero_iff`.
* Fact T (first clauses): `socle_eq_of_le_reducedLength'`, `socleDim_of_reducedLength_le`
  (`dim P_β = d_G` for `β ≥ λ_G`), `ulmDim_of_reducedLength_le` (`u_G(β) = 0` for `β ≥ λ_G`).
* `divisibleRank_eq_zero_of_isReduced` : a reduced group has `d_G = 0`.
* `infinite_of_divisibleRank_ne_zero` : a `p`-group with `d_G ≥ 1` is infinite.
* `mulP_inf_torsionBy_le` (`p (X ∩ G[p]) = 0`), `socle_map_subtype` (the socle of a subgroup,
  carried into `G`).
* Isomorphism invariance: `socle_map_equiv`, `socleDim_map_equiv`, `ulmDim_map_equiv`.
* `TheoremAChain.map_socle_le` : homomorphisms map socles into socles.
-/

universe u

namespace AbelianPGroups

variable (p : ℕ) (G : Type u) [AddCommGroup G]

/-- **The socle** `P_β = P^G_β = G_β[p] = {x ∈ G_β | p • x = 0}` ([M, Section 2]),
read in the whole group `G`. For `G` not reduced it contains `D_G[p]` at every level. -/
noncomputable def socle (β : Ordinal.{u}) : AddSubgroup G :=
  ulmSubgroup p G β ⊓ AddSubgroup.torsionBy G (p : ℤ)

/-- **`dim P_β`** ([BF], clause (b*) of Theorem W). A cardinal; `ℵ₀` or finite for
countable `G`. -/
noncomputable def socleDim (β : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socle p G β) ⊥

/-- **The `β`-th Ulm invariant** `u_G(β) = dim f_β(G) = dim P_β / P_{β+1}` ([M,
Section 2]), read in the whole group. For a non-reduced group it equals the Ulm invariant of the
reduced part (fact (F)). -/
noncomputable def ulmDim (β : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socle p G β) (socle p G (β + 1))

/-- **Divisible rank** `d_G = dim D_G[p]` ([BF, Section 1]). -/
noncomputable def divisibleRank : Cardinal.{u} :=
  fpDim p (divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ)) ⊥

variable {p G}

theorem mem_socle {β : Ordinal.{u}} {x : G} :
    x ∈ socle p G β ↔ x ∈ ulmSubgroup p G β ∧ p • x = 0 := by
  rw [socle, AddSubgroup.mem_inf, AddSubgroup.torsionBy.nsmul_iff]

theorem socle_antitone : Antitone (socle p G) :=
  fun _ _ h => inf_le_inf_right _ (ulmSubgroup_antitone h)

theorem socle_le_ulmSubgroup (β : Ordinal.{u}) : socle p G β ≤ ulmSubgroup p G β := inf_le_left

/-- `p P_β = 0`. -/
theorem mulP_socle (β : Ordinal.{u}) : mulP p G (socle p G β) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_socle.1 hx).2

theorem mulP_socle_le (β : Ordinal.{u}) (B : AddSubgroup G) : mulP p G (socle p G β) ≤ B :=
  (mulP_socle β).trans_le bot_le

/-- `p (X ∩ G[p]) = 0`. -/
theorem mulP_inf_torsionBy_le (X B : AddSubgroup G) :
    mulP p G (X ⊓ AddSubgroup.torsionBy G (p : ℤ)) ≤ B := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_mulP.1 hx
  exact (AddSubgroup.torsionBy.nsmul_iff (n := p)).1 hy.2 ▸ B.zero_mem

/-- The socle of a subgroup `F`, carried into `G`, is `F_β ∩ G[p]` (with `F_β` read in `F`). -/
theorem socle_map_subtype (F : AddSubgroup G) (β : Ordinal.{u}) :
    (socle p F β).map F.subtype =
      (ulmSubgroup p F β).map F.subtype ⊓ AddSubgroup.torsionBy G (p : ℤ) := by
  ext x
  simp [mem_socle, AddSubgroup.torsionBy.nsmul_iff (n := p)]

/-- `dim P_β = 0 ↔ P_β = 0`. -/
theorem socleDim_eq_zero_iff [Fact p.Prime] {β : Ordinal.{u}} :
    socleDim p G β = 0 ↔ socle p G β = ⊥ := by
  rw [socleDim, fpDim_eq_zero_iff (mulP_socle_le β ⊥), le_bot_iff]

/-- `u_G(β) = 0 ↔ P_β ≤ P_{β+1}`. -/
theorem ulmDim_eq_zero_iff [Fact p.Prime] {β : Ordinal.{u}} :
    ulmDim p G β = 0 ↔ socle p G β ≤ socle p G (β + 1) :=
  fpDim_eq_zero_iff (mulP_socle_le β _)

/-- For `β ≥ λ_G`, `P_β = D_G[p]`. -/
theorem socle_of_reducedLength_le {β : Ordinal.{u}} (h : reducedLength p G ≤ β) :
    socle p G β = divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ) := by
  rw [socle, ulmSubgroup_eq_divisiblePart_of_le h]

/-- Fact T: `dim P_β = d_G` for `β ≥ λ_G`. -/
theorem socleDim_of_reducedLength_le {β : Ordinal.{u}} (h : reducedLength p G ≤ β) :
    socleDim p G β = divisibleRank p G := by
  rw [socleDim, socle_of_reducedLength_le h, divisibleRank]

/-- A reduced group has divisible rank `0`. -/
theorem divisibleRank_eq_zero_of_isReduced [Fact p.Prime] (h : IsReduced p G) :
    divisibleRank p G = 0 := by
  unfold IsReduced at h
  rw [divisibleRank, h, bot_inf_eq]
  exact fpDim_of_le le_rfl

/-- **`d ≥ 1` makes the group infinite.** -/
theorem infinite_of_divisibleRank_ne_zero [Fact p.Prime] [IsPPrimary p G]
    (h : divisibleRank p G ≠ 0) : Infinite G :=
  not_finite_iff_infinite.1 fun _ =>
    h (divisibleRank_eq_zero_of_isReduced divisiblePart_eq_bot_of_finite)

/-- Fact T: `u_G(β) = 0` for `β ≥ λ_G`. -/
theorem ulmDim_of_reducedLength_le [Fact p.Prime] {β : Ordinal.{u}} (h : reducedLength p G ≤ β) :
    ulmDim p G β = 0 := by
  rw [ulmDim_eq_zero_iff, socle_of_reducedLength_le h,
    socle_of_reducedLength_le (h.trans le_self_add)]

section Maps

variable {H : Type u} [AddCommGroup H]

/-- An additive isomorphism carries `P^G_β` onto `P^H_β`. -/
theorem socle_map_equiv (e : G ≃+ H) (β : Ordinal.{u}) :
    (socle p G β).map e.toAddMonoidHom = socle p H β := by
  rw [socle, AddSubgroup.map_inf_eq _ _ _ e.injective, ulmSubgroup_map_equiv, socle]
  congr 1
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.torsionBy.nsmul_iff (n := p)]
  exact ⟨fun ⟨x, hx, hxy⟩ => by simp [← hxy, ← map_nsmul, hx],
    fun hy => ⟨e.symm y, by simp [← map_nsmul, hy], by simp⟩⟩

/-- `dim P_β` is an isomorphism invariant. -/
theorem socleDim_map_equiv (e : G ≃+ H) (β : Ordinal.{u}) : socleDim p G β = socleDim p H β := by
  rw [socleDim, socleDim, ← socle_map_equiv e, ← fpDim_map_equiv e, AddSubgroup.map_bot]

/-- The Ulm invariants are isomorphism invariants. -/
theorem ulmDim_map_equiv (e : G ≃+ H) (β : Ordinal.{u}) : ulmDim p G β = ulmDim p H β := by
  rw [ulmDim, ulmDim, ← socle_map_equiv e, ← socle_map_equiv e, fpDim_map_equiv]

end Maps

namespace TheoremAChain

/-- Homomorphisms map socles into socles. -/
theorem map_socle_le {G K : Type u} [AddCommGroup G] [AddCommGroup K] {p : ℕ} (f : G →+ K)
    (β : Ordinal.{u}) : (socle p G β).map f ≤ socle p K β := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_socle.2 ⟨map_ulmSubgroup_le f β ⟨x, (mem_socle.1 hx).1, rfl⟩,
    by rw [← map_nsmul, (mem_socle.1 hx).2, map_zero]⟩

end TheoremAChain

end AbelianPGroups
