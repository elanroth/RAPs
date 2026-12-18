/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Examples.Basic
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Targets.Trap
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The Prüfer group `ℤ(p^∞)` and the cyclic groups `ZMod (p ^ k)`: computations

Regression computations for the definitions of the filtration, the divisible part,
heights and `fpDim` on the two simplest families of `p`-groups.

## The Prüfer group (`Prufer p`, generators `c_k = pruferGen p k`)
* Arithmetic of the generators: `pruferGen_zero` (`c_0 = 0`), `nsmul_pruferGen_add_one`
  (`p c_{k+1} = c_k`), `zsmul_pruferGen_eq_zero_iff` (`n c_k = 0 ↔ p^k ∣ n`, so `c_k` has order
  exactly `p^k`), `pruferGen_ne_zero` (`c_k ≠ 0` for `k ≥ 1`).
* Every element killed by `p^k` is a multiple of `c_k`
  (`exists_zsmul_pruferGen_of_pow_nsmul_eq_zero`);
  in particular the socle `ℤ(p^∞)[p]` is `⟨c_1⟩` (`exists_zsmul_pruferGen_one_of_nsmul_eq_zero`).
* `divisiblePart_prufer : divisiblePart p (Prufer p) = ⊤`; hence `ulmSubgroup_prufer` (`G_β = G`),
  `ulmHeight_prufer` (every element has height `⊤`), `reducedLength_prufer` (`λ = 0`).
* `divisibleRank_prufer : d = 1`, `socleDim_prufer : dim P_β = 1` for every `β`;
  **`pruferSocle : Targets.PruferSocle p`**.

## Cyclic groups `ZMod (p ^ k)`
* `isReduced_zmod_pow`; `ulmHeight_zmod_pow_eq_top_iff` (height `⊤` only at `0`);
  `ulmSubgroup_zmod_pow_eq_bot` (`G_k = 0`).
* `ulmHeight_zmod_pow_natCast_pow` : for `j < k`, the height of `p^j` in `ZMod (p^k)` is `j`;
  `ulmHeight_zmod_pow_one` (the generator has height `0`).

The general lemma `fpDim_eq_one_of_generator` used here lives in `Dimension/Lemmas.lean`.
-/

namespace AbelianPGroups

/-! ### The Prüfer group -/

section Prufer

variable (p : ℕ) [hp : Fact p.Prime]

theorem coe_pruferGen (k : ℕ) :
    ((pruferGen p k : Prufer p) : RatModInt) = QuotientAddGroup.mk ((1 : ℚ) / (p : ℚ) ^ k) :=
  rfl

theorem coe_zsmul_pruferGen (n : ℤ) (k : ℕ) :
    ((n • pruferGen p k : Prufer p) : RatModInt) =
      QuotientAddGroup.mk ((n : ℚ) / (p : ℚ) ^ k) := by
  rw [AddSubgroup.coe_zsmul, coe_pruferGen, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
    mul_one_div]

theorem mk_eq_zero_iff_exists_int {q : ℚ} :
    (QuotientAddGroup.mk q : RatModInt) = 0 ↔ ∃ m : ℤ, (m : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

/-- `n c_k = 0 ↔ p^k ∣ n`: the generator `c_k` has order exactly `p^k`. -/
theorem zsmul_pruferGen_eq_zero_iff (n : ℤ) (k : ℕ) :
    n • pruferGen p k = 0 ↔ (p : ℤ) ^ k ∣ n := by
  have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
  rw [← Subtype.coe_inj, coe_zsmul_pruferGen, AddSubgroup.coe_zero, mk_eq_zero_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [eq_div_iff hpk] at hm
    exact_mod_cast (by rw [← hm]; ring : (n : ℚ) = (p : ℚ) ^ k * m)
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp

theorem pruferGen_zero : pruferGen p 0 = 0 := by
  simpa using (zsmul_pruferGen_eq_zero_iff p 1 0).2 (by simp)

/-- `c_k ≠ 0` for `k ≥ 1`. -/
theorem pruferGen_ne_zero {k : ℕ} (hk : k ≠ 0) : pruferGen p k ≠ 0 := by
  intro h
  have h1 := Int.eq_one_of_dvd_one (by positivity)
    ((zsmul_pruferGen_eq_zero_iff p 1 k).1 (by rw [one_zsmul, h]))
  exact (one_lt_pow₀ (by exact_mod_cast hp.out.one_lt : (1 : ℤ) < p) hk).ne' h1

/-- `p c_{k+1} = c_k`. -/
theorem nsmul_pruferGen_add_one (k : ℕ) : p • pruferGen p (k + 1) = pruferGen p k := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, coe_pruferGen, coe_pruferGen, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul]
  congr 1
  field_simp
  ring

/-- `p^j c_{k+j} = c_k`. -/
theorem pow_nsmul_pruferGen_add (k j : ℕ) : p ^ j • pruferGen p (k + j) = pruferGen p k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_nsmul, ← add_assoc, nsmul_pruferGen_add_one, ih]

/-- Every element killed by `p^k` is an integer multiple of `c_k`. -/
theorem exists_zsmul_pruferGen_of_pow_nsmul_eq_zero {k : ℕ} {x : Prufer p}
    (hx : p ^ k • x = 0) : ∃ n : ℤ, n • pruferGen p k = x := by
  have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨x, hxmem⟩ := x
  induction x using QuotientAddGroup.induction_on with
  | H q =>
  have hx' := congrArg Subtype.val hx
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← QuotientAddGroup.mk_nsmul,
    mk_eq_zero_iff_exists_int, nsmul_eq_mul] at hx'
  obtain ⟨m, hm⟩ := hx'
  refine ⟨m, Subtype.ext ?_⟩
  rw [coe_zsmul_pruferGen]
  congr 1
  rw [hm]
  push_cast
  field_simp

/-- The socle of `ℤ(p^∞)` is `⟨c_1⟩`. -/
theorem exists_zsmul_pruferGen_one_of_nsmul_eq_zero {x : Prufer p} (hx : p • x = 0) :
    ∃ n : ℤ, n • pruferGen p 1 = x :=
  exists_zsmul_pruferGen_of_pow_nsmul_eq_zero p (k := 1) (by rwa [pow_one])

/-- Every element of `ℤ(p^∞)` is a multiple of some `c_k`. -/
theorem exists_zsmul_pruferGen (x : Prufer p) : ∃ (k : ℕ) (n : ℤ), n • pruferGen p k = x := by
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  exact ⟨k, exists_zsmul_pruferGen_of_pow_nsmul_eq_zero p hk⟩

/-- `ℤ(p^∞)` is divisible: `pG = G`. -/
theorem divisiblePart_prufer : divisiblePart p (Prufer p) = ⊤ := by
  refine divisiblePart_eq_top_iff.2 fun x => ?_
  obtain ⟨k, n, rfl⟩ := exists_zsmul_pruferGen p x
  exact ⟨n • pruferGen p (k + 1), by rw [smul_comm, nsmul_pruferGen_add_one]⟩

theorem ulmSubgroup_prufer (β : Ordinal.{0}) : ulmSubgroup p (Prufer p) β = ⊤ :=
  eq_top_iff.2 ((divisiblePart_prufer p).symm.le.trans (divisiblePart_le_ulmSubgroup β))

/-- Every element of `ℤ(p^∞)` has height `⊤` (including `0`). -/
theorem ulmHeight_prufer (x : Prufer p) : ulmHeight p (Prufer p) x = ⊤ := by
  rw [ulmHeight_eq_top_iff, divisiblePart_prufer]
  exact AddSubgroup.mem_top x

theorem reducedLength_prufer : reducedLength p (Prufer p) = 0 :=
  reducedLength_eq_zero_iff.2 (divisiblePart_prufer p)

/-- `ℤ(p^∞)[p] = ⟨c_1⟩` has dimension `1`. -/
theorem fpDim_torsionBy_prufer :
    fpDim p (AddSubgroup.torsionBy (Prufer p) (p : ℤ)) ⊥ = 1 := by
  refine fpDim_eq_one_of_generator (v := pruferGen p 1) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (AddSubgroup.torsionBy.nsmul_iff (n := p)).1 hx
  · rw [AddSubgroup.torsionBy.nsmul_iff (n := p)]
    exact (nsmul_pruferGen_add_one p 0).trans (pruferGen_zero p)
  · rw [AddSubgroup.mem_bot]
    exact pruferGen_ne_zero p one_ne_zero
  · intro w hw
    obtain ⟨n, rfl⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p
      ((AddSubgroup.torsionBy.nsmul_iff (n := p)).1 hw)
    exact ⟨n, by simp⟩

/-- `d_{ℤ(p^∞)} = 1`. -/
theorem divisibleRank_prufer : divisibleRank p (Prufer p) = 1 := by
  rw [divisibleRank, divisiblePart_prufer, top_inf_eq]
  exact fpDim_torsionBy_prufer p

/-- `dim P_β(ℤ(p^∞)) = 1` for every `β`. -/
theorem socleDim_prufer (β : Ordinal.{0}) : socleDim p (Prufer p) β = 1 := by
  rw [socleDim, socle, ulmSubgroup_prufer, top_inf_eq]
  exact fpDim_torsionBy_prufer p

/-- **Target `PruferSocle`.** `ℤ(p^∞)` is divisible, `d = 1`, and `dim P_β = 1` for all `β`. -/
theorem pruferSocle : Targets.PruferSocle p :=
  ⟨divisiblePart_prufer p, divisibleRank_prufer p, socleDim_prufer p⟩

end Prufer

/-! ### Cyclic groups `ZMod (p ^ k)` -/

section ZModPow

variable (p : ℕ)

theorem pow_nsmul_zmod_pow (k : ℕ) (x : ZMod (p ^ k)) : p ^ k • x = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- `ZMod (p ^ k)` is reduced. -/
theorem isReduced_zmod_pow (k : ℕ) : IsReduced p (ZMod (p ^ k)) :=
  isReduced_of_pow_nsmul_eq_zero k (pow_nsmul_zmod_pow p k)

/-- In `ZMod (p ^ k)` only `0` has height `⊤` (the group is reduced). -/
theorem ulmHeight_zmod_pow_eq_top_iff (k : ℕ) (x : ZMod (p ^ k)) :
    ulmHeight p (ZMod (p ^ k)) x = ⊤ ↔ x = 0 := by
  rw [ulmHeight_eq_top_iff, isReduced_zmod_pow p k, AddSubgroup.mem_bot]

/-- In `ZMod (p ^ k)`, `G_k = 0`. -/
theorem ulmSubgroup_zmod_pow_eq_bot (k : ℕ) : ulmSubgroup p (ZMod (p ^ k)) k = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := mem_ulmSubgroup_natCast.1 hx
  exact pow_nsmul_zmod_pow p k y

/-- **Heights in `ZMod (p ^ k)`.** For `j < k` the element `p^j` has height exactly `j`. -/
theorem ulmHeight_zmod_pow_natCast_pow [hp : Fact p.Prime] {j k : ℕ} (hjk : j < k) :
    ulmHeight p (ZMod (p ^ k)) ((p ^ j : ℕ) : ZMod (p ^ k)) = (j : Ordinal.{0}) := by
  rw [ulmHeight_eq_coe_iff]
  refine ⟨mem_ulmSubgroup_natCast.2 ⟨1, by rw [nsmul_eq_mul, mul_one]⟩, ?_⟩
  rw [← Nat.cast_succ, mem_ulmSubgroup_natCast]
  rintro ⟨y, hy⟩
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_natCast (R := ZMod (p ^ k)) (p ^ j),
    ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hy
  push_cast at hy
  -- `p^k ∣ p^j - p^{j+1} y` and `j + 1 ≤ k`, so `p^{j+1} ∣ p^j`, which is false.
  have h : (p : ℤ) ^ (j + 1) ∣ (p : ℤ) ^ j := by
    have := (pow_dvd_pow (p : ℤ) hjk).trans hy
    rwa [dvd_sub_left (dvd_mul_right _ _)] at this
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 (by exact_mod_cast h)
  omega

/-- The generator `1` of `ZMod (p ^ k)` (`k ≥ 1`) has height `0`. -/
theorem ulmHeight_zmod_pow_one [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ulmHeight p (ZMod (p ^ k)) 1 = (0 : Ordinal.{0}) := by
  simpa using ulmHeight_zmod_pow_natCast_pow p (j := 0) (Nat.pos_of_ne_zero hk)

end ZModPow

end AbelianPGroups
