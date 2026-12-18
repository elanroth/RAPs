/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.TopBlockAmalgam
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.ForMathlib.Divisible
import AbelianPGroups.Invariants.Lemmas

/-!
# Zippin's existence theorem: quotients by a high subgroup, cyclic tops

General facts used by the construction of the top blocks (`BlockAmalg.lean`, `BlockInduction.lean`).

## Main results
* `ulmSubgroup_eq_map_of_ker_le` : for a surjection `π : A → G` with `ker π ≤ A_μ`,
  `G_ε = π(A_ε)` for every `ε ≤ μ`.
* `ulmDim_eq_of_ker_le` : **a quotient by a subgroup of `A_{γ+2}` keeps `u(γ)`**: if
  `ker π ≤ A_{γ+2}` then `u_G(γ) = u_A(γ)`. (The socle of `G_γ` lifts: `p z ∈ ker π ≤ p A_{γ+1}`
  gives `z - w ∈ P_γ(A)` with `w ∈ A_{γ+1}`.) This is how the invariants of the amalgam below its
  top are computed: the amalgam modulo its top is a direct sum.
* `mulP_zmultiples`, `ulmSubgroup_add_one_of_zmultiples` : `p⟨s⟩ = ⟨p s⟩`.
* `ulmDim_eq_zero_of_zmultiples` : if `G_β = ⟨s⟩` with `s` of order `p^(m+2)`, then `u_G(β) = 0`.
* `quotTop` : if `G_δ = ⟨s⟩` with `s` of order `p^(m+2)`, then `Q = G / ⟨p s⟩` has the invariants
  of `G` below `δ`, `u_Q(δ) = 1`, and is reduced of length `δ + 1`.
* (The invariants of a binary product, `socle_prod` and `ulmDim_prod_eq`, are in
  `Invariants/Lemmas.lean`.)
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

/-! ### Quotients by a subgroup high in the filtration -/

section Quot

variable {p : ℕ} {A G : Type u} [AddCommGroup A] [AddCommGroup G]

/-- **Heights in a quotient by a high subgroup.** If `ker π ≤ A_μ`, then `G_ε = π(A_ε)` for every
`ε ≤ μ`. -/
theorem ulmSubgroup_eq_map_of_ker_le {π : A →+ G} (hπ : Function.Surjective π)
    {μ γ : Ordinal.{u}} (hker : π.ker ≤ ulmSubgroup p A μ) (hγ : γ ≤ μ) :
    ulmSubgroup p G γ = (ulmSubgroup p A γ).map π := by
  refine ulmSubgroup_eq_map_of_surjective hπ γ fun δ hδ hlim a ha => ?_
  refine AddSubgroup.mem_sup_left ((mem_ulmSubgroup_of_isSuccLimit hlim).2 fun ε hε => ?_)
  have h := ha ε hε
  rwa [sup_eq_left.2 (hker.trans (ulmSubgroup_le_of_le (hε.le.trans (hδ.trans hγ))))] at h

/-- **A quotient by a subgroup of `A_{γ+2}` has the same `γ`-th Ulm invariant.** -/
theorem ulmDim_eq_of_ker_le [Fact p.Prime] {π : A →+ G} (hπ : Function.Surjective π)
    {γ : Ordinal.{u}} (hker : π.ker ≤ ulmSubgroup p A (γ + 1 + 1)) :
    ulmDim p G γ = ulmDim p A γ := by
  have hQ0 := ulmSubgroup_eq_map_of_ker_le hπ hker
    ((le_self_add : γ ≤ γ + 1).trans le_self_add)
  have hQ1 := ulmSubgroup_eq_map_of_ker_le hπ hker (le_self_add : γ + 1 ≤ γ + 1 + 1)
  symm
  refine fpDim_eq_of_bijective π ?_ ?_ (mulP_socle_le _ _) (mulP_socle_le _ _) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact TheoremAChain.map_socle_le π _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact TheoremAChain.map_socle_le π _ ⟨x, (AddSubgroup.mem_inf.1 hx).2, rfl⟩
  · intro x hx hxB
    rw [mem_socle] at hx hxB ⊢
    rw [hQ1] at hxB
    obtain ⟨⟨z, hz, hzx⟩, -⟩ := hxB
    refine ⟨?_, hx.2⟩
    have hk : x - z ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hzx, _root_.sub_self]
    have h2 := add_mem hz (ulmSubgroup_le_of_le le_self_add (hker hk))
    rwa [_root_.add_sub_cancel] at h2
  · intro y hy
    rw [mem_socle, hQ0] at hy
    obtain ⟨⟨z, hz, rfl⟩, hy2⟩ := hy
    have h3 := hker (show p • z ∈ π.ker by rw [AddMonoidHom.mem_ker, map_nsmul, hy2])
    rw [ulmSubgroup_add_one, mem_mulP] at h3
    obtain ⟨w, hw, hwz⟩ := h3
    refine ⟨z - w, mem_socle.2 ⟨sub_mem hz (ulmSubgroup_le_of_le le_self_add hw), by
      rw [smul_sub, hwz, _root_.sub_self]⟩, ?_⟩
    rw [map_sub, sub_sub_cancel]
    refine mem_socle.2 ⟨map_ulmSubgroup_le (p := p) π _ ⟨w, hw, rfl⟩, ?_⟩
    rw [← map_nsmul, hwz, map_nsmul, hy2]

end Quot

/-! ### Cyclic tops -/

section Cyclic

variable {p : ℕ} {G : Type u} [AddCommGroup G]

theorem mulP_zmultiples (s : G) :
    mulP p G (AddSubgroup.zmultiples s) = AddSubgroup.zmultiples (p • s) := by
  rw [mulP_apply, AddMonoidHom.map_zmultiples]
  rfl

theorem ulmSubgroup_add_one_of_zmultiples {β : Ordinal.{u}} {s : G}
    (h : ulmSubgroup p G β = AddSubgroup.zmultiples s) :
    ulmSubgroup p G (β + 1) = AddSubgroup.zmultiples (p • s) := by
  rw [ulmSubgroup_add_one, h, mulP_zmultiples]

variable [hp : Fact p.Prime]

theorem addOrderOf_eq_of_pow {s : G} {m : ℕ} (h1 : p ^ (m + 1) • s = 0) (h0 : p ^ m • s ≠ 0) :
    addOrderOf s = p ^ (m + 1) :=
  addOrderOf_eq_prime_pow h0 h1

/-- `p s` has order `p^(m+1)` when `s` has order `p^(m+2)`. -/
theorem zsmul_nsmul_eq_zero_iff {s : G} {m : ℕ} (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) (z : ℤ) : z • (p • s) = 0 ↔ (p : ℤ) ^ (m + 1) ∣ z := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← natCast_zsmul, smul_smul, zsmul_eq_zero_iff_of_pow h1 h0, pow_succ]
  exact mul_dvd_mul_iff_right hp0

/-- In `⟨s⟩` with `s` of order `p^(m+2)`, every element killed by `p` is a multiple of `p s`. -/
theorem mem_zmultiples_nsmul_of_nsmul_eq_zero {s x : G} {m : ℕ} (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) (hx : x ∈ AddSubgroup.zmultiples s) (hpx : p • x = 0) :
    x ∈ AddSubgroup.zmultiples (p • s) := by
  obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  have hpc : ((p : ℤ) * c) • s = 0 := by rw [mul_smul, natCast_zsmul, hpx]
  rw [zsmul_eq_zero_iff_of_pow h1 h0, pow_succ, mul_comm (p : ℤ) c] at hpc
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : (p : ℤ) ^ (m + 1) ∣ c := (mul_dvd_mul_iff_right hp0).1 hpc
  obtain ⟨d, rfl⟩ := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)).trans hc
  refine ⟨d, ?_⟩
  change d • (p • s) = _
  rw [← natCast_zsmul, smul_smul, mul_comm]

/-- **A cyclic top of order at least `p^2` carries no invariant.** -/
theorem ulmDim_eq_zero_of_zmultiples {β : Ordinal.{u}} {s : G} {m : ℕ}
    (h : ulmSubgroup p G β = AddSubgroup.zmultiples s) (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) : ulmDim p G β = 0 := by
  refine fpDim_of_le fun x hx => ?_
  rw [mem_socle] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [ulmSubgroup_add_one_of_zmultiples h]
  rw [h] at hx
  exact mem_zmultiples_nsmul_of_nsmul_eq_zero h1 h0 hx.1 hx.2

/-- `s ∉ ⟨p s⟩` for `s ≠ 0` of order a power of `p`. -/
theorem not_mem_zmultiples_nsmul {s : G} {m : ℕ} (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) : s ∉ AddSubgroup.zmultiples (p • s) := by
  rintro ⟨c, hc⟩
  change c • (p • s) = s at hc
  have h2 : ((1 : ℤ) - c * p) • s = 0 := by
    rw [sub_smul, one_smul, mul_smul, natCast_zsmul, hc, _root_.sub_self]
  rw [zsmul_eq_zero_iff_of_pow h1 h0] at h2
  have h3 : (p : ℤ) ∣ 1 - c * p := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero _)).trans h2
  have h4 : (p : ℤ) ∣ 1 := (dvd_sub_left (dvd_mul_left (p : ℤ) c)).1 h3
  exact hp.out.not_dvd_one (by exact_mod_cast h4)

/-- **Cutting a cyclic top.** If `G_δ = ⟨s⟩` with `s` of order `p^(m+2)`, then
`Q = G / ⟨p s⟩` has `u_Q(γ) = u_G(γ)` for `γ < δ`, and is reduced of length `δ + 1` with
`u_Q(δ) = 1`. -/
theorem quotTop {δ : Ordinal.{u}} {s : G} {m : ℕ}
    (h : ulmSubgroup p G δ = AddSubgroup.zmultiples s) (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) :
    (∀ γ < δ, ulmDim p (G ⧸ AddSubgroup.zmultiples (p • s)) γ = ulmDim p G γ) ∧
      IsReduced p (G ⧸ AddSubgroup.zmultiples (p • s)) ∧
      reducedLength p (G ⧸ AddSubgroup.zmultiples (p • s)) = δ + 1 ∧
      ulmDim p (G ⧸ AddSubgroup.zmultiples (p • s)) δ = 1 := by
  set N := AddSubgroup.zmultiples (p • s)
  let π : G →+ G ⧸ N := QuotientAddGroup.mk' N
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective N
  have hker : π.ker = ulmSubgroup p G (δ + 1) := by
    rw [QuotientAddGroup.ker_mk', ulmSubgroup_add_one_of_zmultiples h]
  have htop : ulmSubgroup p (G ⧸ N) δ = AddSubgroup.zmultiples (π s) := by
    rw [ulmSubgroup_eq_map_of_ker_le hπ hker.le le_self_add, h, AddMonoidHom.map_zmultiples]
  have hps : p • π s = 0 := by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples _
  have hs0 : π s ≠ 0 := by
    rw [QuotientAddGroup.mk'_apply, Ne, QuotientAddGroup.eq_zero_iff]
    exact not_mem_zmultiples_nsmul h1 h0
  refine ⟨fun γ hγ => ulmDim_eq_of_ker_le hπ (hker.le.trans (ulmSubgroup_le_of_le ?_)),
    top_of_zmultiples htop hps hs0⟩
  exact add_le_add_left (Order.add_one_le_of_lt hγ) 1

end Cyclic

/-! ### Binary products -/

section Prod

variable {p : ℕ} {G K : Type u} [AddCommGroup G] [AddCommGroup K]

/-- A cyclic top times a group that vanishes there is a cyclic top. -/
theorem ulmSubgroup_prod_of_zmultiples {β : Ordinal.{u}} {s : G}
    (hG : ulmSubgroup p G β = AddSubgroup.zmultiples s) (hK : ulmSubgroup p K β = ⊥) :
    ulmSubgroup p (G × K) β = AddSubgroup.zmultiples ((s, 0) : G × K) := by
  ext ⟨x, y⟩
  rw [ulmSubgroup_prod, hG, hK, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq] at hk
    exact ⟨⟨k, hk.1⟩, hk.2.symm⟩

end Prod

end AbelianPGroups.ZippinA
