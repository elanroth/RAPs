/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Dimension.Lemmas
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-!
# Ulm invariants of a direct sum of cyclic `p`-groups

For `k : ι → ℕ` let `D = ⨁ i, ZMod (p ^ (k i + 1))`. We compute the filtration and the Ulm
invariants of `D` (the computation that `Targets.PruferBounded` leaves to its callers):

* `mem_ulmSubgroup_natCast_iff` : `x ∈ p^m D ↔ ∀ i, x i ∈ p^m ZMod (p ^ (k i + 1))`.
* `mem_socle_natCast_iff` : `x ∈ P_m ↔ ∀ i, p x_i = 0 ∧ (m ≤ k i ∨ x_i = 0)`.
* `ulmSubgroup_omega0_eq_bot` : `D_ω = 0`; hence `isReduced` (`D` is reduced) and
  `reducedLength_le_omega0`.
* `ulmSubgroup_natCast_eq_bot`, `reducedLength_le_natCast` : if every `k i + 1 ≤ n` then
  `D_n = 0` and `λ_D ≤ n`.
* `ulmDim_natCast` : `u_D(j) = #{i | k i = j}` for `j : ℕ`.
* `ulmDim_of_omega0_le` : `u_D(β) = 0` for `β ≥ ω`.
* `ulmDim_natCast_of_addEquiv`, `ulmDim_of_omega0_le_of_addEquiv` : the same for any group
  isomorphic to `D` (the form produced by `Classical.pruferBounded`).

The `j`-th invariant is computed by an explicit `𝔽_p`-isomorphism: `⨁_{i : k i = j} ZMod p → P_j`,
`e_i ↦ p^j • 1_i`, is bijective modulo `P_{j+1}` (`fpDim_eq_of_bijective`), and the source has
rank `#{i | k i = j}` (`rank_directSum`). The general fact `fpDim p ⊤ ⊥ = rank` for a
`ZMod p`-module is `fpDim_top_bot_eq_rank` (`Dimension/Lemmas.lean`).
-/

universe u

open DirectSum
open scoped Cardinal Ordinal

namespace AbelianPGroups

namespace CyclicSum

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Cyclic groups `ZMod (p ^ (K + 1))` -/

omit hp in
/-- `p ^ m` kills `ZMod (p ^ (K + 1))` when `K + 1 ≤ m`. -/
theorem pow_nsmul_eq_zero_of_le {K m : ℕ} (h : K + 1 ≤ m) (a : ZMod (p ^ (K + 1))) :
    p ^ m • a = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p h), zero_mul]

/-- An element of `ZMod (p ^ (K + 1))` killed by `p` is a multiple of `p ^ K`. -/
theorem dvd_val_of_nsmul_eq_zero {K : ℕ} {a : ZMod (p ^ (K + 1))} (ha : p • a = 0) :
    p ^ K ∣ a.val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : ((p * a.val : ℕ) : ZMod (p ^ (K + 1))) = 0 := by
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos
    (by rw [← pow_succ']; exact (ZMod.natCast_eq_zero_iff _ _).1 h1)

/-- The socle of `ZMod (p ^ (K + 1))` lies in `p ^ m ZMod (p ^ (K + 1))` for `m ≤ K`. -/
theorem exists_pow_nsmul_eq {K m : ℕ} (hm : m ≤ K) {a : ZMod (p ^ (K + 1))} (ha : p • a = 0) :
    ∃ y, p ^ m • y = a := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨c, hc⟩ := dvd_val_of_nsmul_eq_zero ha
  refine ⟨((p ^ (K - m) * c : ℕ) : ZMod _), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm, ← hc,
    ZMod.natCast_zmod_val]

/-! ### The filtration of `⨁ i, ZMod (p ^ (k i + 1))` -/

variable {ι : Type u} (k : ι → ℕ)

omit hp in
/-- `x ∈ p^m D` iff every component lies in `p^m` of its summand. -/
theorem mem_ulmSubgroup_natCast_iff (m : ℕ) (x : ⨁ i, ZMod (p ^ (k i + 1))) :
    x ∈ ulmSubgroup p (⨁ i, ZMod (p ^ (k i + 1))) (m : Ordinal.{u}) ↔
      ∀ i, ∃ y, p ^ m • y = x i := by
  classical
  rw [ulmSubgroup_natCast, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, (DFinsupp.nsmul_apply _ _ _).symm⟩
  · intro h
    choose y hy using h
    refine ⟨∑ i ∈ x.support, DirectSum.of _ i (y i), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_of x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmulAddMonoidHom_apply, ← map_nsmul, hy]

/-- `x ∈ P_m` iff every component is killed by `p` and is `0` unless `m ≤ k i`. -/
theorem mem_socle_natCast_iff (m : ℕ) (x : ⨁ i, ZMod (p ^ (k i + 1))) :
    x ∈ socle p (⨁ i, ZMod (p ^ (k i + 1))) (m : Ordinal.{u}) ↔
      ∀ i, p • x i = 0 ∧ (m ≤ k i ∨ x i = 0) := by
  rw [mem_socle, mem_ulmSubgroup_natCast_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine ⟨by rw [← DFinsupp.nsmul_apply, h2, DirectSum.zero_apply],
      or_iff_not_imp_left.2 fun hm => ?_⟩
    obtain ⟨y, hy⟩ := h1 i
    rw [← hy]
    exact pow_nsmul_eq_zero_of_le (by omega) y
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · rcases (h i).2 with hm | h0
      · exact exists_pow_nsmul_eq hm (h i).1
      · exact ⟨0, by simp [h0]⟩
    · ext i
      rw [DFinsupp.nsmul_apply, (h i).1, DirectSum.zero_apply]

omit hp in
/-- `D_ω = 0`: an element of `D_ω` lies in `p^N D` with `N` above every exponent of its support. -/
theorem ulmSubgroup_omega0_eq_bot :
    ulmSubgroup p (⨁ i, ZMod (p ^ (k i + 1))) ω = ⊥ := by
  classical
  refine eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 ?_
  have hN : x ∈ ulmSubgroup p (⨁ i, ZMod (p ^ (k i + 1)))
      ((x.support.sup k + 1 : ℕ) : Ordinal.{u}) :=
    ulmSubgroup_le_of_le (Ordinal.natCast_lt_omega0 _).le hx
  rw [mem_ulmSubgroup_natCast_iff] at hN
  ext i
  rw [DirectSum.zero_apply]
  by_cases hi : i ∈ x.support
  · obtain ⟨y, hy⟩ := hN i
    rw [← hy]
    exact pow_nsmul_eq_zero_of_le (by have := Finset.le_sup (f := k) hi; omega) y
  · exact DFinsupp.notMem_support_iff.1 hi

omit hp in
/-- If every `k i + 1 ≤ n`, then `D_n = p^n D = 0`. -/
theorem ulmSubgroup_natCast_eq_bot {n : ℕ} (hk : ∀ i, k i + 1 ≤ n) :
    ulmSubgroup p (⨁ i, ZMod (p ^ (k i + 1))) (n : Ordinal.{u}) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 ?_
  ext i
  obtain ⟨y, hy⟩ := (mem_ulmSubgroup_natCast_iff k n x).1 hx i
  rw [DirectSum.zero_apply, ← hy]
  exact pow_nsmul_eq_zero_of_le (hk i) y

omit hp in
/-- `⨁ i, ZMod (p ^ (k i + 1))` is reduced. -/
theorem isReduced : IsReduced p (⨁ i, ZMod (p ^ (k i + 1))) :=
  isReduced_iff_exists_ulmSubgroup_eq_bot.2 ⟨ω, ulmSubgroup_omega0_eq_bot k⟩

omit hp in
theorem reducedLength_le_of_ulmSubgroup_eq_bot {β : Ordinal.{u}}
    (h : ulmSubgroup p (⨁ i, ZMod (p ^ (k i + 1))) β = ⊥) :
    reducedLength p (⨁ i, ZMod (p ^ (k i + 1))) ≤ β := by
  rw [← ulmSubgroup_eq_divisiblePart_iff, h]
  exact (isReduced k).symm

omit hp in
/-- The length of `⨁ i, ZMod (p ^ (k i + 1))` is at most `ω`. -/
theorem reducedLength_le_omega0 : reducedLength p (⨁ i, ZMod (p ^ (k i + 1))) ≤ ω :=
  reducedLength_le_of_ulmSubgroup_eq_bot k (ulmSubgroup_omega0_eq_bot k)

omit hp in
/-- If every `k i + 1 ≤ n`, the length of `⨁ i, ZMod (p ^ (k i + 1))` is at most `n`. -/
theorem reducedLength_le_natCast {n : ℕ} (hk : ∀ i, k i + 1 ≤ n) :
    reducedLength p (⨁ i, ZMod (p ^ (k i + 1))) ≤ (n : Ordinal.{u}) :=
  reducedLength_le_of_ulmSubgroup_eq_bot k (ulmSubgroup_natCast_eq_bot k hk)

/-- `u_D(β) = 0` for `β ≥ ω`. -/
theorem ulmDim_of_omega0_le {β : Ordinal.{u}} (hβ : ω ≤ β) :
    ulmDim p (⨁ i, ZMod (p ^ (k i + 1))) β = 0 :=
  ulmDim_of_reducedLength_le ((reducedLength_le_omega0 k).trans hβ)

/-! ### The finite Ulm invariants -/

/-- An element `a` of `ZMod (p ^ (K + 1))` with `p a = 0` is `n • p ^ K • 1`, where `n` is
`a.val / p ^ K` read in `ZMod p`. The exponent appears twice, `K` in the type and `J = K` in the
scalar, so that a caller with `k i = j` need not rewrite the type. -/
private theorem val_div_nsmul_pow_nsmul_one {K J : ℕ} (hKJ : K = J) {a : ZMod (p ^ (K + 1))}
    (ha : p • a = 0) :
    ((a.val / p ^ J : ℕ) : ZMod p).val • p ^ J • (1 : ZMod (p ^ (K + 1))) = a := by
  subst hKJ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨q, hq⟩ := dvd_val_of_nsmul_eq_zero ha
  have hlt := ZMod.val_lt a
  rw [hq, pow_succ] at hlt
  rw [smul_smul, nsmul_one, ZMod.val_natCast, hq, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos K),
    Nat.mod_eq_of_lt (Nat.lt_of_mul_lt_mul_left hlt), mul_comm, ← hq, ZMod.natCast_zmod_val]

/-- For `n : ZMod p`, `n • p ^ K • 1 = 0` in `ZMod (p ^ (K + 1))` forces `n = 0`. -/
private theorem eq_zero_of_val_nsmul_pow_nsmul_one {K J : ℕ} (hKJ : K = J) {b : ZMod p}
    (h : b.val • p ^ J • (1 : ZMod (p ^ (K + 1))) = 0) : b = 0 := by
  subst hKJ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [smul_smul, nsmul_one, ZMod.natCast_eq_zero_iff, pow_succ, mul_comm (p ^ K) p] at h
  rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos K) h

/-- **`u_D(j) = #{i | k i = j}`** for `j : ℕ`. The map `θ : ⨁_{k i = j} ZMod p → P_j`,
`e_i ↦ p ^ j • 1_i`, is a bijection modulo `P_{j+1}` (`fpDim_eq_of_bijective`). -/
theorem ulmDim_natCast (j : ℕ) :
    ulmDim p (⨁ i, ZMod (p ^ (k i + 1))) (j : Ordinal.{u}) = #{i // k i = j} := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set D := ⨁ i, ZMod (p ^ (k i + 1))
  have hg : ∀ i : {i // k i = j}, (zmultiplesHom D (p ^ j • of _ i.1 1)) (p : ℤ) = 0 := fun i => by
    rw [zmultiplesHom_apply, natCast_zsmul, smul_smul, ← pow_succ', ← map_nsmul,
      pow_nsmul_eq_zero_of_le (by rw [i.2]) (1 : ZMod (p ^ (k i.1 + 1))), map_zero]
  let θ : (⨁ _ : {i // k i = j}, ZMod p) →+ D :=
    toAddMonoid fun i => ZMod.lift p ⟨zmultiplesHom D (p ^ j • of _ i.1 1), hg i⟩
  have hθ : ∀ c, θ c = ∑ i ∈ c.support, (c i).val • p ^ j • of _ i.1 1 := by
    intro c
    conv_lhs => rw [← sum_support_of c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key := ZMod.lift_coe p ⟨zmultiplesHom D (p ^ j • of _ i.1 1), hg i⟩ ((c i).val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at key
    simp only [θ, toAddMonoid_of]
    rw [key]
    exact natCast_zsmul _ _
  -- the components of `θ c`
  have hoff : ∀ (c : ⨁ _ : {i // k i = j}, ZMod p) (b : {i // k i = j}) i, i ≠ b.1 →
      ((c b).val • p ^ j • of (fun i => ZMod (p ^ (k i + 1))) b.1 1) i = 0 := by
    intro c b i h
    rw [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply, of_eq_of_ne _ _ _ h, smul_zero, smul_zero]
  have hθI : ∀ c i (hi : k i = j),
      θ c i = (c ⟨i, hi⟩).val • p ^ j • (1 : ZMod (p ^ (k i + 1))) := by
    intro c i hi
    rw [hθ, DirectSum.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
    · rw [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply, of_eq_same]
    · exact fun b _ hb => hoff c b i fun h => hb (Subtype.ext h.symm)
    · intro hn
      rw [DFinsupp.notMem_support_iff.1 hn, ZMod.val_zero, zero_smul, DirectSum.zero_apply]
  have hθO : ∀ c i, k i ≠ j → θ c i = 0 := fun c i hi => by
    rw [hθ, DirectSum.sum_apply]
    exact Finset.sum_eq_zero fun b _ => hoff c b i fun h => hi (h ▸ b.2)
  have hθmem : ∀ c, θ c ∈ socle p D (j : Ordinal.{u}) := fun c => by
    rw [mem_socle_natCast_iff]
    intro i
    by_cases hi : k i = j
    · rw [hθI c i hi]
      refine ⟨?_, Or.inl hi.ge⟩
      rw [smul_comm, smul_smul p (p ^ j), ← pow_succ',
        pow_nsmul_eq_zero_of_le (by rw [hi]) (1 : ZMod (p ^ (k i + 1))), smul_zero]
    · simp [hθO c i hi]
  have hsucc : ((j + 1 : ℕ) : Ordinal.{u}) = (j : Ordinal.{u}) + 1 := Nat.cast_succ j
  -- `θ` is injective modulo `P_{j+1}`
  have hinj : ∀ c ∈ (⊤ : AddSubgroup (⨁ _ : {i // k i = j}, ZMod p)),
      θ c ∈ socle p D ((j : Ordinal.{u}) + 1) → c ∈ (⊥ : AddSubgroup _) := by
    intro c _ hc
    rw [← hsucc, mem_socle_natCast_iff] at hc
    rw [AddSubgroup.mem_bot]
    ext i
    have h0 := (hc i.1).2.resolve_left (by rw [i.2]; omega)
    rw [hθI c i.1 i.2] at h0
    rw [DirectSum.zero_apply]
    exact eq_zero_of_val_nsmul_pow_nsmul_one i.2 h0
  -- `θ` is onto modulo `P_{j+1}`: `y ∈ P_j` has components `y_i = n_i • p ^ j • 1` for `k i = j`
  have hsurj : ∀ y ∈ socle p D (j : Ordinal.{u}),
      ∃ c ∈ (⊤ : AddSubgroup (⨁ _ : {i // k i = j}, ZMod p)),
        y - θ c ∈ socle p D ((j : Ordinal.{u}) + 1) := by
    intro y hy
    rw [mem_socle_natCast_iff] at hy
    let c : ⨁ _ : {i // k i = j}, ZMod p :=
      DFinsupp.mapRange (fun i a => (((a.val / p ^ j : ℕ)) : ZMod p))
        (fun i => by simp) (DFinsupp.subtypeDomain (fun i => k i = j) y)
    have hc : ∀ i : {i // k i = j}, c i = (((y i.1).val / p ^ j : ℕ) : ZMod p) := fun i => by
      simp only [c, DFinsupp.mapRange_apply, DFinsupp.subtypeDomain_apply]
    refine ⟨c, AddSubgroup.mem_top c, ?_⟩
    rw [← hsucc, mem_socle_natCast_iff]
    intro i
    rw [DirectSum.sub_apply]
    by_cases hi : k i = j
    · suffices h : y i - θ c i = 0 by simp [h]
      rw [sub_eq_zero, hθI c i hi, hc]
      exact (val_div_nsmul_pow_nsmul_one hi (hy i).1).symm
    · rw [hθO c i hi, sub_zero]
      exact ⟨(hy i).1, (hy i).2.imp_left fun h => by omega⟩
  rw [ulmDim, ← fpDim_eq_of_bijective θ (by rintro _ ⟨c, -, rfl⟩; exact hθmem c)
    (by rw [inf_bot_eq, AddSubgroup.map_bot]; exact bot_le) mulP_top_le_bot_of_module
    (mulP_socle_le _ _) hinj hsurj, fpDim_top_bot_eq_rank, rank_directSum]
  simp

/-! ### Transport along an isomorphism -/

variable {G : Type u} [AddCommGroup G]

/-- For `G ≃+ ⨁ i, ZMod (p ^ (k i + 1))`: `u_G(j) = #{i | k i = j}`. -/
theorem ulmDim_natCast_of_addEquiv (e : G ≃+ ⨁ i, ZMod (p ^ (k i + 1))) (j : ℕ) :
    ulmDim p G (j : Ordinal.{u}) = #{i // k i = j} := by
  rw [ulmDim_map_equiv e, ulmDim_natCast]

/-- For `G ≃+ ⨁ i, ZMod (p ^ (k i + 1))`: `u_G(β) = 0` for `β ≥ ω`. -/
theorem ulmDim_of_omega0_le_of_addEquiv (e : G ≃+ ⨁ i, ZMod (p ^ (k i + 1)))
    {β : Ordinal.{u}} (hβ : ω ≤ β) : ulmDim p G β = 0 := by
  rw [ulmDim_map_equiv e, ulmDim_of_omega0_le k hβ]

end CyclicSum

end AbelianPGroups
