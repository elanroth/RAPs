/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.NoteExamples
import AbelianPGroups.Examples.Tests
import AbelianPGroups.LemmaM.Main
import AbelianPGroups.Necessity.Odd
import AbelianPGroups.ForMathlib.Divisible

/-!
# Example 2.2 of [BF] (an element of height `∞` matched at height `≥ θ + ω`)

`A = C ⊕ H_{ω+1} ⊕ S`, `B = C ⊕ S`, `ā = a` (the root of `H_{ω+1}`), `b̄ = c_1`.
Notation: `C = Prufer p`, `c_k = pruferGen p k`, `S = SumCyclic p`, `H = HOmegaPlusOne p`,
`a = hOmegaRoot p`, `x_{n+1} = hOmegaGen p n`.

## General tools, from other files
* The `Countable` instances for `ZMod n` and direct sums are in `ForMathlib/Cardinal.lean`;
  those for `ℚ/ℤ`, `Prufer p`, `HOmegaPlusOne p` are in `Examples/Basic.lean`.
* `socle_prod`, `socleDim_prod_eq`, `ulmDim_prod_eq` (invariants of a binary product) are in
  `Invariants/Lemmas.lean`.
* (`zsmul_eq_zero_iff_of_pow`, the order of an element `g` with `p^M g ≠ 0 = p^{M+1} g`, is in
  `ForMathlib/Divisible.lean`.)
* (`ulmSubgroup_omega0_directSum_eq_bot`, a direct sum of bounded groups has `G_ω = 0`, is in
  `Filtration/Lemmas.lean`; `qfEquiv_zsmul_of_iff`, tuples of multiples of two elements with the
  same annihilator have the same quantifier-free type, is in `Tuples/Iso.lean`.)

## The groups
* `S`: `ulmSubgroup_omega0_sumCyclic` (`S_ω = 0`), `aleph0_le_ulmDim_sumCyclic` (`u_S(n) ≥ ℵ₀`),
  `aleph0_le_socleDim_sumCyclic`.
* `H_{ω+1}`: `hOmegaRoot_ne_zero` (through a map to `ℤ(p^∞)`), `hOmegaRoot_mem_omega0`,
  `ulmSubgroup_omega0_hOmega_le` (`H_ω ≤ ⟨a⟩`, through the map onto `⊕ ℤ/p^{n+1}` with kernel in
  `⟨a⟩`), `ulmSubgroup_omega0_add_one_hOmega` (`H_{ω+1} = 0`), `ulmHeight_hOmegaRoot` (`h(a) = ω`),
  `socleDim_hOmega_omega0` (`= 1`), `socleDim_hOmega_of_lt` (`= 0` above `ω`).

## The conjuncts of `Targets.Example22` (one lemma each) and the target
`not_bfRel_three_ex22`, `qfEquiv_ex22`, `socleDim_ex22_of_lt`, `ulmDim_ex22_of_lt`,
`room_ex22`, `not_heightClauseOdd_ex22`, `bfRel_two_ex22`, `divisibleRank_ex22A`,
`reducedLength_ex22A`, `socleDim_ex22A_omega0`, `socleDim_ex22A_omega0_add`,
`ulmHeight_hOmegaRoot`, `bfRel_one_hOmega_prufer`; **`example22 : Targets.Example22 p`**.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### The group `S = ⊕_{n ≥ 1} (ℤ/p^n)^{(ℵ₀)}` -/

section SumCyclic

variable (p : ℕ)

/-- `S_ω = 0`. -/
theorem ulmSubgroup_omega0_sumCyclic : ulmSubgroup p (SumCyclic p) ω = ⊥ :=
  ulmSubgroup_omega0_directSum_eq_bot (fun i => i.1 + 1) fun _ x => pow_nsmul_zmod_pow p _ x

theorem ulmSubgroup_sumCyclic_of_le {β : Ordinal} (hβ : ω ≤ β) :
    ulmSubgroup p (SumCyclic p) β = ⊥ :=
  eq_bot_iff.2 ((ulmSubgroup_le_of_le hβ).trans (ulmSubgroup_omega0_sumCyclic p).le)

/-- The `(m, j)`-th coordinate of a combination of basis elements of `S` taken in the block `m`. -/
theorem sum_zsmul_of_apply {m N : ℕ} (c : Fin N → ℤ) (v : ZMod (p ^ (m + 1))) (j : Fin N) :
    (∑ i, c i • DirectSum.of (fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) (m, (i : ℕ)) v) (m, (j : ℕ))
      = c j • v := by
  change DFinsupp.evalAddMonoidHom (β := fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) (m, (j : ℕ))
    (∑ i, c i • DirectSum.of (fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) (m, (i : ℕ)) v) = c j • v
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [map_zsmul]
    exact congrArg _ (DirectSum.of_eq_same _ _)
  · intro i _ hij
    rw [map_zsmul]
    refine (congrArg _ (DirectSum.of_eq_of_ne _ _ _ ?_)).trans (smul_zero _)
    intro h
    exact hij (Fin.ext (congrArg Prod.snd h).symm)

/-- Evaluation of `p^k • y` at a coordinate of `S`. -/
theorem sumCyclic_nsmul_apply (k : ℕ) (y : SumCyclic p) (i : ℕ × ℕ) :
    (k • y) i = k • y i :=
  map_nsmul (DFinsupp.evalAddMonoidHom (β := fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) i) k y

variable [hp : Fact p.Prime]

/-- `u_S(n) ≥ ℵ₀`: the elements `p^n e_{(n, j)}` are independent modulo `P_{n+1}`. -/
theorem aleph0_le_ulmDim_sumCyclic (n : ℕ) : ℵ₀ ≤ ulmDim p (SumCyclic p) n := by
  rw [ulmDim, aleph0_le_fpDim_iff_of_mulP_le (mulP_socle_le _ _)]
  intro N
  refine ⟨fun j => DirectSum.of (fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) (n, (j : ℕ))
    ((p ^ n : ℕ) : ZMod (p ^ (n + 1))), fun j => ?_, fun c hc j => ?_⟩
  · rw [mem_socle, mem_ulmSubgroup_natCast]
    refine ⟨⟨DirectSum.of (fun i : ℕ × ℕ => ZMod (p ^ (i.1 + 1))) (n, (j : ℕ)) 1, ?_⟩, ?_⟩
    · show p ^ n • DirectSum.of _ _ 1 = DirectSum.of _ _ _
      rw [← map_nsmul, nsmul_one]
    · show p • DirectSum.of _ _ _ = 0
      rw [← map_nsmul, nsmul_eq_mul', ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self, map_zero]
  · obtain ⟨y, hy⟩ := mem_ulmSubgroup_natCast.1 (by exact_mod_cast (mem_socle.1 hc).1 :
      _ ∈ ulmSubgroup p (SumCyclic p) ((n + 1 : ℕ) : Ordinal))
    have h2 := congrArg (fun z : SumCyclic p => z (n, (j : ℕ))) hy
    simp only at h2
    rw [sum_zsmul_of_apply, sumCyclic_nsmul_apply, pow_nsmul_zmod_pow, eq_comm, zsmul_eq_mul,
      ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    push_cast at h2
    rw [pow_succ, mul_comm (c j)] at h2
    exact (mul_dvd_mul_iff_left (pow_ne_zero n (by exact_mod_cast hp.out.ne_zero))).1 h2

theorem aleph0_le_socleDim_sumCyclic (n : ℕ) : ℵ₀ ≤ socleDim p (SumCyclic p) n := by
  rw [socleDim_eq_ulmDim_add_socleDim_add_one]
  exact (aleph0_le_ulmDim_sumCyclic p n).trans le_self_add

theorem socleDim_sumCyclic_of_le {β : Ordinal} (hβ : ω ≤ β) : socleDim p (SumCyclic p) β = 0 := by
  rw [socleDim_eq_zero_iff, eq_bot_iff]
  exact (socle_le_ulmSubgroup β).trans (ulmSubgroup_sumCyclic_of_le p hβ).le

end SumCyclic

/-! ### The group `H_{ω+1}` -/

section HOmega

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℤ/p^k → ℤ(p^∞)`, `1 ↦ c_k`. -/
noncomputable def zmodToPrufer (k : ℕ) : ZMod (p ^ k) →+ Prufer p :=
  ZMod.lift (p ^ k) ⟨zmultiplesHom (Prufer p) (pruferGen p k), by
    rw [zmultiplesHom_apply, zsmul_pruferGen_eq_zero_iff]
    exact ⟨1, by push_cast; ring⟩⟩

theorem zmodToPrufer_one (k : ℕ) : zmodToPrufer p k 1 = pruferGen p k := by
  rw [zmodToPrufer, ← Int.cast_one (R := ZMod (p ^ k)), ZMod.lift_coe]
  simp

/-- The map `H_{ω+1} → ℤ(p^∞)`, `x_{n+1} ↦ c_{n+2}` (so `a ↦ c_1`). -/
noncomputable def hOmegaToPrufer : HOmegaPlusOne p →+ Prufer p :=
  QuotientAddGroup.lift (hOmegaRel p)
    (DirectSum.toAddMonoid fun n => zmodToPrufer p (n + 2))
    (by
      rw [hOmegaRel, AddSubgroup.closure_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_nsmul, map_nsmul,
        DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, zmodToPrufer_one, zmodToPrufer_one,
        nsmul_pruferGen_add_one p 1]
      have := pow_nsmul_pruferGen_add p 1 (n + 1)
      rw [show 1 + (n + 1) = n + 2 by ring] at this
      rw [this]
      exact sub_self _)

theorem hOmegaToPrufer_gen (n : ℕ) : hOmegaToPrufer p (hOmegaGen p n) = pruferGen p (n + 2) := by
  rw [hOmegaToPrufer, hOmegaGen, QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of,
    zmodToPrufer_one]

/-- `a ≠ 0` in `H_{ω+1}`: it maps to `c_1`. -/
theorem hOmegaRoot_ne_zero : hOmegaRoot p ≠ 0 := by
  intro h
  have := congrArg (hOmegaToPrufer p) h
  rw [hOmegaRoot, map_nsmul, hOmegaToPrufer_gen, map_zero, nsmul_pruferGen_add_one p 1] at this
  exact pruferGen_one_ne_zero p this

omit hp in
/-- `a ∈ H_ω` (`p^n x_n = a`). -/
theorem hOmegaRoot_mem_omega0 : hOmegaRoot p ∈ ulmSubgroup p (HOmegaPlusOne p) ω := by
  rw [mem_ulmSubgroup_omega0]
  rintro (_ | n)
  · exact ⟨hOmegaRoot p, by rw [pow_zero, one_smul]⟩
  · exact ⟨hOmegaGen p n, pow_nsmul_hOmegaGen p n⟩

/-- The target `⊕_{n ≥ 0} ℤ/p^{n+1}` of the map `H_{ω+1} → H_{ω+1}/⟨a⟩`. -/
abbrev HOmegaQuot (p : ℕ) : Type := DirectSum ℕ fun n => ZMod (p ^ (n + 1))

/-- The coordinate maps `ℤ/p^{n+2} → ℤ/p^{n+1}`. -/
noncomputable def hOmegaCast (n : ℕ) : ZMod (p ^ (n + 2)) →+ ZMod (p ^ (n + 1)) :=
  (ZMod.castHom (pow_dvd_pow p (by omega : n + 1 ≤ n + 2)) (ZMod (p ^ (n + 1)))).toAddMonoidHom

omit hp in
theorem hOmegaCast_apply (n : ℕ) (r : ZMod (p ^ (n + 2))) :
    hOmegaCast p n r = ZMod.castHom (pow_dvd_pow p (by omega : n + 1 ≤ n + 2))
      (ZMod (p ^ (n + 1))) r := rfl

omit hp in
theorem hOmegaCast_one (n : ℕ) : hOmegaCast p n 1 = 1 := by
  rw [hOmegaCast_apply, map_one]

/-- The map `H_{ω+1} → ⊕ ℤ/p^{n+1}`, `x_{n+1} ↦ e_n`; its kernel is `⟨a⟩`. -/
noncomputable def hOmegaToQuot : HOmegaPlusOne p →+ HOmegaQuot p :=
  QuotientAddGroup.lift (hOmegaRel p)
    (DirectSum.toAddMonoid fun n =>
      (DirectSum.of (fun n => ZMod (p ^ (n + 1))) n).comp (hOmegaCast p n))
    (by
      rw [hOmegaRel, AddSubgroup.closure_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_nsmul, map_nsmul,
        DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, hOmegaCast_one, hOmegaCast_one, ← map_nsmul, ← map_nsmul,
        nsmul_one, nsmul_one, ZMod.natCast_self]
      have h0 : ((p : ℕ) : ZMod (p ^ (0 + 1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, zero_add, pow_one]
      rw [h0, map_zero, map_zero]
      exact sub_self _)

omit hp in
theorem hOmegaToQuot_mk_apply (f : HOmegaFree p) (n : ℕ) :
    hOmegaToQuot p (QuotientAddGroup.mk f) n = hOmegaCast p n (f n) := by
  rw [hOmegaToQuot, QuotientAddGroup.lift_mk]
  induction f using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    by_cases h : i = n
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add x y hx hy =>
    rw [map_add, DFinsupp.add_apply, hx, hy, DFinsupp.add_apply, map_add]

/-- A summand `r x_{n+1}` with `r ≡ 0 (mod p^{n+1})` is a multiple of `a`. -/
theorem mk_of_mem_zmultiples {n : ℕ} {r : ZMod (p ^ (n + 2))} (hr : hOmegaCast p n r = 0) :
    (QuotientAddGroup.mk (DirectSum.of (fun n => ZMod (p ^ (n + 2))) n r) : HOmegaPlusOne p) ∈
      AddSubgroup.zmultiples (hOmegaRoot p) := by
  rw [← ZMod.natCast_zmod_val r] at hr ⊢
  rw [hOmegaCast_apply, map_natCast, ZMod.natCast_eq_zero_iff] at hr
  obtain ⟨k, hk⟩ := hr
  rw [hk, ← nsmul_one, map_nsmul, QuotientAddGroup.mk_nsmul, mul_comm, mul_nsmul]
  rw [show (QuotientAddGroup.mk (DirectSum.of (fun n => ZMod (p ^ (n + 2))) n 1) :
    HOmegaPlusOne p) = hOmegaGen p n from rfl, smul_comm, pow_nsmul_hOmegaGen]
  exact ⟨k, natCast_zsmul _ _⟩

/-- The kernel of `H_{ω+1} → ⊕ ℤ/p^{n+1}` lies in `⟨a⟩`. -/
theorem mem_zmultiples_of_hOmegaToQuot_eq_zero {x : HOmegaPlusOne p} (hx : hOmegaToQuot p x = 0) :
    x ∈ AddSubgroup.zmultiples (hOmegaRoot p) := by
  classical
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← DirectSum.sum_support_of f, QuotientAddGroup.mk_sum]
  exact AddSubgroup.sum_mem _ fun n _ => mk_of_mem_zmultiples p
    ((hOmegaToQuot_mk_apply p f n).symm.trans (DFunLike.congr_fun hx n))

/-- `H_ω ≤ ⟨a⟩`. -/
theorem ulmSubgroup_omega0_hOmega_le :
    ulmSubgroup p (HOmegaPlusOne p) ω ≤ AddSubgroup.zmultiples (hOmegaRoot p) := by
  intro x hx
  refine mem_zmultiples_of_hOmegaToQuot_eq_zero p ?_
  have h := map_ulmSubgroup_le (p := p) (hOmegaToQuot p) ω ⟨x, hx, rfl⟩
  rwa [ulmSubgroup_omega0_directSum_eq_bot (fun n => n + 1) (fun n y => pow_nsmul_zmod_pow p _ y),
    AddSubgroup.mem_bot] at h

/-- `H_{ω+1} = 0`. -/
theorem ulmSubgroup_omega0_add_one_hOmega :
    ulmSubgroup p (HOmegaPlusOne p) (ω + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_ulmSubgroup_add_one.1 hx
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (ulmSubgroup_omega0_hOmega_le p hy)
  rw [AddSubgroup.mem_bot, smul_comm, nsmul_hOmegaRoot, smul_zero]

theorem ulmSubgroup_hOmega_of_lt {β : Ordinal} (hβ : ω < β) :
    ulmSubgroup p (HOmegaPlusOne p) β = ⊥ :=
  eq_bot_iff.2 ((ulmSubgroup_le_of_le (Order.add_one_le_iff.2 hβ)).trans
    (ulmSubgroup_omega0_add_one_hOmega p).le)

/-- **`h(a) = ω`** in `H_{ω+1}`. -/
theorem ulmHeight_hOmegaRoot : ulmHeight p (HOmegaPlusOne p) (hOmegaRoot p) = ω := by
  rw [ulmHeight_eq_coe_iff, ulmSubgroup_omega0_add_one_hOmega, AddSubgroup.mem_bot]
  exact ⟨hOmegaRoot_mem_omega0 p, hOmegaRoot_ne_zero p⟩

/-- `dim P_ω(H_{ω+1}) = 1` (`P_ω = ⟨a⟩`). -/
theorem socleDim_hOmega_omega0 : socleDim p (HOmegaPlusOne p) ω = 1 := by
  refine fpDim_eq_one_of_generator (v := hOmegaRoot p) (mulP_socle_le _ _)
    (mem_socle.2 ⟨hOmegaRoot_mem_omega0 p, nsmul_hOmegaRoot p⟩)
    (by rw [AddSubgroup.mem_bot]; exact hOmegaRoot_ne_zero p) fun w hw => ?_
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
    (ulmSubgroup_omega0_hOmega_le p (mem_socle.1 hw).1)
  exact ⟨k, by simp⟩

theorem socleDim_hOmega_of_lt {β : Ordinal} (hβ : ω < β) :
    socleDim p (HOmegaPlusOne p) β = 0 := by
  rw [socleDim_eq_zero_iff, eq_bot_iff]
  exact (socle_le_ulmSubgroup β).trans (ulmSubgroup_hOmega_of_lt p hβ).le

/-- `a` has order `p`: `z a = 0 ↔ p ∣ z`. -/
theorem zsmul_hOmegaRoot_eq_zero_iff (z : ℤ) : z • hOmegaRoot p = 0 ↔ (p : ℤ) ∣ z := by
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero,
    addOrderOf_eq_prime (nsmul_hOmegaRoot p) (hOmegaRoot_ne_zero p)]

end HOmega

/-! ### Example 2.2: the conjuncts -/

section Example22

open Targets

variable (p : ℕ) [hp : Fact p.Prime]

theorem ulmSubgroup_ex22A (β : Ordinal) : ulmSubgroup p (Ex22A p) β =
    (⊤ : AddSubgroup (Prufer p)).prod
      ((ulmSubgroup p (HOmegaPlusOne p) β).prod (ulmSubgroup p (SumCyclic p) β)) := by
  rw [ulmSubgroup_prod, ulmSubgroup_prod, ulmSubgroup_prufer]

/-- `h((0, a, 0)) = ω` in `A`. -/
theorem ulmHeight_ex22A_root :
    ulmHeight p (Ex22A p) ((0, hOmegaRoot p, 0) : Ex22A p) = ω := by
  rw [ulmHeight_prod, ulmHeight_prod, ulmHeight_zero, ulmHeight_zero, ulmHeight_hOmegaRoot]
  simp

/-- Every multiple of `(c_1, 0)` has height `∞` in `B`. -/
theorem ulmHeight_ex22B (k : ℤ) :
    ulmHeight p (Ex22B p) (k • ((pruferGen p 1, 0) : Ex22B p)) = ⊤ := by
  rw [Prod.smul_mk, smul_zero, ulmHeight_prod, ulmHeight_prufer, ulmHeight_zero]
  simp

omit hp in
theorem tupleComb_ex22A (k : Fin 1 → ℤ) :
    tupleComb (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p) k =
      k 0 • ((0, hOmegaRoot p, 0) : Ex22A p) := by
  rw [tupleComb_fin_one]
  rfl

theorem tupleComb_ex22B (k : Fin 1 → ℤ) :
    tupleComb (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) k =
      k 0 • ((pruferGen p 1, 0) : Ex22B p) := by
  rw [tupleComb_fin_one]
  rfl

/-- **(a)**: `a` and `c_1` both have order `p`. -/
theorem qfEquiv_ex22 :
    QFEquiv (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) := by
  intro k
  rw [tupleComb_ex22A, tupleComb_ex22B]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_eq_zero, true_and, and_true]
  rw [zsmul_hOmegaRoot_eq_zero_iff, zsmul_pruferGen_eq_zero_iff, pow_one]

/-- `dim P^A_n = ℵ₀` for `n < ω`. -/
theorem socleDim_ex22A_natCast (n : ℕ) : socleDim p (Ex22A p) n = ℵ₀ := by
  refine le_antisymm (fpDim_le_aleph0 _ _) ?_
  rw [socleDim_prod_eq, socleDim_prod_eq]
  exact (aleph0_le_socleDim_sumCyclic p n).trans (le_add_self.trans le_add_self)

/-- `dim P^B_n = ℵ₀` for `n < ω`. -/
theorem socleDim_ex22B_natCast (n : ℕ) : socleDim p (Ex22B p) n = ℵ₀ := by
  refine le_antisymm (fpDim_le_aleph0 _ _) ?_
  rw [socleDim_prod_eq]
  exact (aleph0_le_socleDim_sumCyclic p n).trans le_add_self

theorem room_ex22A : Room p (Ex22A p) ω := fun β hβ => by
  obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
  exact socleDim_ex22A_natCast p n

theorem room_ex22B : Room p (Ex22B p) ω := fun β hβ => by
  obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
  exact socleDim_ex22B_natCast p n

/-- **(b*)** at `α = 1`: `dim P^A_β = dim P^B_β = ℵ₀` for `β < ω`. -/
theorem socleDim_ex22_of_lt :
    ∀ β < ω * 1, socleDim p (Ex22A p) β = socleDim p (Ex22B p) β := by
  intro β hβ
  rw [mul_one] at hβ
  rw [room_ex22A p β hβ, room_ex22B p β hβ]

/-- **(c)** at `α = 1`: `u_B(n) = u_C(n) + u_S(n) = u_C(n) + u_H(n) + u_S(n) = u_A(n)`, since
`u_S(n) ≥ ℵ₀` absorbs the countable `u_H(n)`. -/
theorem ulmDim_ex22_of_lt :
    ∀ β < ω * 1, ulmDim p (Ex22B p) β = ulmDim p (Ex22A p) β := by
  intro β hβ
  rw [mul_one] at hβ
  obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
  rw [ulmDim_prod_eq, ulmDim_prod_eq, ulmDim_prod_eq]
  congr 1
  exact (Cardinal.add_eq_right (aleph0_le_ulmDim_sumCyclic p n)
    ((fpDim_le_aleph0 _ _).trans (aleph0_le_ulmDim_sumCyclic p n))).symm

/-- In the window the room of `⟨c_1⟩` in `B` is `0`: `P^B_β = ⟨c_1⟩ ⊕ 0` for `β ≥ ω`. -/
theorem roomDim_ex22B {β : Ordinal} (hβ : ω ≤ β) :
    roomDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p)) β = 0 := by
  rw [roomDim_eq_zero_iff]
  rintro ⟨z, s⟩ hx
  rw [socle_prod, AddSubgroup.mem_prod] at hx
  obtain rfl : s = 0 := by
    simpa [ulmSubgroup_sumCyclic_of_le p hβ] using socle_le_ulmSubgroup β hx.2
  obtain ⟨m, rfl⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (mem_socle.1 hx.1).2
  simpa using AddSubgroup.zsmul_mem _
    (mem_tupleSpan_self (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) 0) m

/-- The kernel term vanishes: `p⟨c_1⟩ = 0`. -/
theorem tupleJumpKerDim_ex22 (β : Ordinal) :
    tupleJumpKerDim p (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) β = 0 := by
  refine fpDim_of_le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_mulP.1 (tupleJumpKer_le_jumpNum _ _ β hx).1
  obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hy
  have h0 : p • ((pruferGen p 1, 0) : Ex22B p) = 0 := by
    rw [Prod.smul_mk, nsmul_pruferGen_one, smul_zero, Prod.mk_zero_zero]
  rw [tupleComb_ex22B, smul_comm, h0, smul_zero]
  exact AddSubgroup.zero_mem _

/-- **(d)** at `α = 1`: in the window `[ω, ω·2)` the left side is `0 + 0`. -/
theorem room_ex22 : ∀ β, ω * 1 ≤ β → β < ω * 1 + ω →
    roomDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p)) β +
        tupleJumpKerDim p (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
          (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) β ≤
      roomDim p (tupleSpan (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)) β := by
  intro β hβ _
  rw [mul_one] at hβ
  rw [roomDim_ex22B p hβ, tupleJumpKerDim_ex22, add_zero]
  exact zero_le

/-- **(e) fails** at `α = 1`: `h(c_1) = ∞` asks `h(a) ≥ ω·2`, but `h(a) = ω`. -/
theorem not_heightClauseOdd_ex22 :
    ¬ HeightClauseOdd p 1 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) := by
  intro h
  have hb := ulmHeight_ex22B p 1
  rw [one_smul] at hb
  have h1 := h ![1]
  rw [tupleComb_ex22B, tupleComb_ex22A] at h1
  simp only [Matrix.cons_val_fin_one, one_smul] at h1
  rw [hb, ulmHeight_ex22A_root] at h1
  rcases h1 with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact WithTop.top_ne_coe h1
  · rw [min_eq_right le_top, WithTop.coe_le_coe, mul_one] at h2
    exact absurd h2 (not_le.2 (lt_add_of_pos_right _ omega0_pos))

/-- **`(A, a) ≤_3 (B, c_1)` is false**, by necessity (Theorem W part 1 at `α = 1`, clause (e)). -/
theorem not_bfRel_three_ex22 :
    ¬ BFRel 3 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) := by
  intro h
  exact not_heightClauseOdd_ex22 p (BFRel.oddClauses (α := 1) p (by norm_num; exact h)).e_height

/-- **`(A, a) ≤_2 (B, c_1)` is true**, by (M2) of Lemma M at `γ = 0`. -/
theorem bfRel_two_ex22 :
    BFRel 2 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) := by
  have hM := (LemmaM.m1At_and_m2At_and_m3At (p := p) (0 : Ordinal.{0})).2.1
  have h := hM (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
    (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) (qfEquiv_ex22 p)
    (fun β hβ => absurd hβ (by simp))
    (fun β _ hβ => (ulmDim_ex22_of_lt p β (by simpa using hβ)).le)
    (by simpa using room_ex22A p) (by simpa using room_ex22B p)
    (fun c => by
      rw [tupleComb_ex22A, tupleComb_ex22B, ulmHeight_ex22B, min_eq_right le_top, mul_zero,
        zero_add]
      exact (min_eq_right ((ulmHeight_ex22A_root p).symm.le.trans
        (ulmHeight_le_ulmHeight_zsmul _ _))).symm)
  simpa using h

/-- **`λ_A = ω + 1`**: `A_{ω+1} = C ⊕ 0 ⊕ 0 = A_{ω+2}`, while `(0, a, 0) ∈ A_ω \ A_{ω+1}`. -/
theorem reducedLength_ex22A : reducedLength p (Ex22A p) = ω + 1 := by
  have hlt1 : ω < ω + 1 := Order.lt_add_one_iff.2 le_rfl
  have hle1 : ω ≤ ω + 1 := hlt1.le
  refine le_antisymm (csInf_le' ?_) ?_
  · show ulmSubgroup p (Ex22A p) (ω + 1) = ulmSubgroup p (Ex22A p) (ω + 1 + 1)
    rw [ulmSubgroup_ex22A, ulmSubgroup_ex22A, ulmSubgroup_hOmega_of_lt p hlt1,
      ulmSubgroup_hOmega_of_lt p (hlt1.trans_le le_self_add), ulmSubgroup_sumCyclic_of_le p hle1,
      ulmSubgroup_sumCyclic_of_le p (hle1.trans le_self_add)]
  · by_contra hlt
    have hle : reducedLength p (Ex22A p) ≤ ω := Order.lt_add_one_iff.1 (not_le.1 hlt)
    have hmem : ((0, hOmegaRoot p, 0) : Ex22A p) ∈ ulmSubgroup p (Ex22A p) ω := by
      rw [ulmSubgroup_ex22A]
      exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_top _, AddSubgroup.mem_prod.2
        ⟨hOmegaRoot_mem_omega0 p, AddSubgroup.zero_mem _⟩⟩
    rw [ulmSubgroup_eq_divisiblePart_of_le hle,
      ← ulmSubgroup_eq_divisiblePart_of_le (hle.trans hle1), ulmSubgroup_ex22A,
      ulmSubgroup_omega0_add_one_hOmega] at hmem
    exact hOmegaRoot_ne_zero p ((AddSubgroup.mem_prod.1 (AddSubgroup.mem_prod.1 hmem).2).1)

/-- **`dim P^A_ω = 2`** (`P_ω = ⟨c_1⟩ ⊕ ⟨a⟩ ⊕ 0`). -/
theorem socleDim_ex22A_omega0 : socleDim p (Ex22A p) ω = 2 := by
  rw [socleDim_prod_eq, socleDim_prod_eq, socleDim_prufer, socleDim_hOmega_omega0,
    socleDim_sumCyclic_of_le p le_rfl, add_zero, one_add_one_eq_two]

/-- **`dim P^A_{ω+i} = 1`** for `i ≥ 1` (`P_{ω+i} = ⟨c_1⟩ ⊕ 0 ⊕ 0`). -/
theorem socleDim_ex22A_omega0_add : ∀ i : ℕ, 1 ≤ i → socleDim p (Ex22A p) (ω + i) = 1 := by
  intro i hi
  have hlt : ω < ω + i := lt_add_of_pos_right _ (by exact_mod_cast hi)
  rw [socleDim_prod_eq, socleDim_prod_eq, socleDim_prufer, socleDim_hOmega_of_lt p hlt,
    socleDim_sumCyclic_of_le p hlt.le, add_zero, add_zero]

/-- **`d_A = 1`**: `d_A = dim P^A_β` for `β ≥ λ_A = ω + 1`. -/
theorem divisibleRank_ex22A : divisibleRank p (Ex22A p) = 1 := by
  rw [← socleDim_of_reducedLength_le (reducedLength_ex22A p).le]
  exact_mod_cast socleDim_ex22A_omega0_add p 1 le_rfl

/-- `(q g, n_1 g, …, n_m g) = (q, n_1, …, n_m) • g`: a tuple of multiples of one element. -/
private theorem fin_append_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} (q : ℤ) (n : Fin m → ℤ)
    (g : G) :
    Fin.append ![q • g] (fun i => n i • g) = fun i => Fin.append ![q] n i • g := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left, Fin.fin_one_eq_zero i]
    rfl
  · rw [Fin.append_right, Fin.append_right]

/-- **Sharpness of 1(e) at `α = 0`**: `(H_{ω+1}, a) ≤_1 (ℤ(p^∞), c_1)`. A challenge `d̄` in
`ℤ(p^∞)` lies in `⟨c_{K+2}⟩`, `d_i = n_i c_{K+2}`; it is answered by `n_i x_{K+1}`. Both
`c_{K+2}` and `x_{K+1}` have order `p^{K+2}`, and `p^{K+1}` times them is `c_1`, resp. `a`. -/
theorem bfRel_one_hOmega_prufer : BFRel 1 ![hOmegaRoot p] ![pruferGen p 1] := by
  rw [← zero_add (1 : Ordinal), bfRel_add_one_iff]
  intro m d
  choose k hk using fun i => IsPPrimary.exists_pow (p := p) (d i)
  set K := ∑ i, k i
  have hd : ∀ i, p ^ (K + 2) • d i = 0 := fun i =>
    addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_of_nsmul_eq_zero (hk i)).trans
      (pow_dvd_pow p ((Finset.single_le_sum (fun j _ => Nat.zero_le (k j))
        (Finset.mem_univ i)).trans (by omega))))
  choose n hn using fun i => exists_zsmul_pruferGen_of_pow_nsmul_eq_zero p (hd i)
  refine ⟨fun i => n i • hOmegaGen p K, ?_⟩
  -- `c_1 = p^{K+1} c_{K+2}` and `a = p^{K+1} x_{K+1}`: each tuple is made of multiples of one
  -- element, with the same coefficients
  have hpow : ((p : ℤ) ^ (K + 1)) = ((p ^ (K + 1) : ℕ) : ℤ) := by push_cast; rfl
  have hC : pruferGen p 1 = ((p : ℤ) ^ (K + 1)) • pruferGen p (K + 2) := by
    rw [hpow, natCast_zsmul, ← pow_nsmul_pruferGen_add p 1 (K + 1),
      show 1 + (K + 1) = K + 2 by ring]
  have hH : hOmegaRoot p = ((p : ℤ) ^ (K + 1)) • hOmegaGen p K := by
    rw [hpow, natCast_zsmul, pow_nsmul_hOmegaGen]
  rw [bfRel_zero_iff, hH, hC, show d = fun i => n i • pruferGen p (K + 2) from
    funext fun i => (hn i).symm, fin_append_zsmul, fin_append_zsmul]
  refine qfEquiv_zsmul_of_iff (fun z => ?_) _
  have hM : p ^ (K + 1) • hOmegaGen p K ≠ 0 := by
    rw [pow_nsmul_hOmegaGen]
    exact hOmegaRoot_ne_zero p
  have hM1 : p ^ (K + 1 + 1) • hOmegaGen p K = 0 := by
    rw [pow_succ, mul_nsmul', smul_comm, pow_nsmul_hOmegaGen, nsmul_hOmegaRoot]
  rw [zsmul_pruferGen_eq_zero_iff, zsmul_eq_zero_iff_of_pow hM1 hM]

/-- **Target `Example22`** ([BF, Example 2.2]). -/
theorem example22 : Targets.Example22 p :=
  ⟨not_bfRel_three_ex22 p, qfEquiv_ex22 p, socleDim_ex22_of_lt p, ulmDim_ex22_of_lt p,
    room_ex22 p, not_heightClauseOdd_ex22 p, bfRel_two_ex22 p, divisibleRank_ex22A p,
    reducedLength_ex22A p, socleDim_ex22A_omega0 p, socleDim_ex22A_omega0_add p,
    ulmHeight_hOmegaRoot p, bfRel_one_hOmega_prufer p⟩

end Example22

end AbelianPGroups
