/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Order.KonigLemma
import Ulm.PGroups.UlmInvariants

/-!
# Reduced `p`-groups with finite socle

This file proves the classical fact that a reduced abelian `p`-group `G` whose socle
`G[p] = {x | p x = 0}` is finite is itself finite, and draws the consequence used for long
tails in the characterization of the back-and-forth relations: if `β + ω ≤ λ_G`, where `λ_G`
is the length of `G`, then `P_β = G[p] ∩ p^β G` is infinite. So a finite subgroup can never
use up the room at such a `β`.

The proof is a compactness argument. If `G[p]` is finite, each layer `G[p^n]` is finite, by
induction on `n`. If `G` were infinite, then for every `n` some nonzero socle element would have
an `n`-fold `p`-th root, and since the socle is finite one socle element `c` would have roots of
every depth. The roots of depth `n` of `c` form finite nonempty sets, and König's lemma gives a
coherent chain `c = f 0`, `p f (n + 1) = f n`. By transfinite induction this chain lies in
every Ulm subgroup `p^α G`, so `c ≠ 0` lies in `p^α G = 0` for the `α` where `G` stops,
a contradiction.

## Main definitions

* `pPowerTorsion p n`: the subgroup `G[p^n] = {x | p^n x = 0}`.
* `pRoot p c n`: the set of `n`-fold `p`-th roots `{x | p^n x = c}` of `c`.

## Main statements

* `finite_of_finite_pSocle`: a reduced `p`-group with finite socle is finite.
* `finite_ulmSubgroup_of_finite_pSocleAt`: if `P_β` is finite, so is `p^β G`.
* `exists_ulmSubgroup_add_nat_eq_bot_of_finite_pSocleAt`: if `P_β` is finite, then
  `p^(β + n) G = 0` for some `n < ω`.
* `infinite_pSocleAt_of_add_omega_le_ulmLength`: if `β + ω ≤ λ_G`, then `P_β` is infinite.
-/

open Ordinal

universe u

variable (p : ℕ)
variable {G : Type u} [AddCommGroup G]

/-- The subgroup `G[p^n] = {x | p^n x = 0}` of elements killed by `p^n`. -/
def pPowerTorsion (n : ℕ) : AddSubgroup G where
  carrier := {x | p ^ n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change p ^ n • (x + y) = 0
    change p ^ n • x = 0 at hx
    change p ^ n • y = 0 at hy
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simpa [smul_neg, hx]

@[simp] theorem mem_pPowerTorsion (n : ℕ) (x : G) :
    x ∈ pPowerTorsion p n ↔ p ^ n • x = 0 :=
  Iff.rfl

/-- Multiplication by `p` as a homomorphism `G[p^(n+1)] → G[p^n]`. -/
def pPowerTorsionStep (n : ℕ) :
    pPowerTorsion p (n + 1) (G := G) →+
      pPowerTorsion p n (G := G) where
  toFun x := ⟨p • (x : G), by
    change p ^ n • (p • (x : G)) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩
  map_zero' := Subtype.ext (smul_zero p)
  map_add' x y := Subtype.ext (smul_add p (x : G) (y : G))

/-- The kernel of `p : G[p^(n+1)] → G[p^n]` lies in the socle `G[p]`. -/
def pPowerTorsionStepKerToSocle (n : ℕ) :
    (pPowerTorsionStep p n (G := G)).ker → pSocle p (G := G) :=
  fun x => ⟨(x : pPowerTorsion p (n + 1) (G := G)), by
    have hx := x.property
    exact congrArg (fun y : pPowerTorsion p n (G := G) => (y : G)) hx⟩

/-- The inclusion of the kernel of `p : G[p^(n+1)] → G[p^n]` into `G[p]` is injective. -/
theorem pPowerTorsionStepKerToSocle_injective (n : ℕ) :
    Function.Injective (pPowerTorsionStepKerToSocle p n (G := G)) :=
  fun _ _ h => Subtype.ext <| Subtype.ext (congrArg Subtype.val h :)

/-- If the socle `G[p]` is finite, then every `G[p^n]` is finite. -/
theorem finite_pPowerTorsion
    (hP : Set.Finite (pSocle p (G := G) : Set G)) :
    ∀ n : ℕ, Finite (pPowerTorsion p n (G := G)) := by
  intro n
  induction n with
  | zero =>
      have : pPowerTorsion p 0 (G := G) = ⊥ := by ext; simp
      rw [this]
      infer_instance
  | succ n ih =>
      have : Finite (pSocle p (G := G)) := Set.finite_coe_iff.mp hP
      have := Finite.of_injective _ (pPowerTorsionStepKerToSocle_injective p n (G := G))
      have := Fintype.ofFinite (pPowerTorsion p n (G := G))
      have := Fintype.ofFinite (pPowerTorsionStep p n (G := G)).ker
      exact @Finite.of_fintype _ (AddGroup.fintypeOfKerOfCodom (pPowerTorsionStep p n))

/-- Once a power of `p` kills an element, every larger power does too. -/
theorem pPow_nsmul_eq_zero_mono {m n : ℕ} {x : G} (hmn : m ≤ n)
    (hx : p ^ m • x = 0) :
    p ^ n • x = 0 := by
  rw [← Nat.sub_add_cancel hmn, pow_add, mul_smul, hx, smul_zero]

/-- In an infinite `p`-group with finite socle, for every `n` some nonzero socle element has
an `n`-fold `p`-th root. -/
theorem exists_nonzero_pSocle_with_root
    [Infinite G]
    (hprimary : IsPrimaryPGroup p G)
    (hP : Set.Finite (pSocle p (G := G) : Set G))
    (n : ℕ) :
    ∃ c : pSocle p (G := G), (c : G) ≠ 0 ∧
      ∃ x : G, p ^ n • x = (c : G) := by
  classical
  obtain ⟨x, hx⟩ := (Set.finite_coe_iff.mp (finite_pPowerTorsion p hP (n + 1))).exists_notMem
  let m := Nat.find (hprimary x)
  have hm : p ^ m • x = 0 := Nat.find_spec (hprimary x)
  have hmn : n + 1 < m := lt_of_not_ge fun h => hx (pPow_nsmul_eq_zero_mono p h hm)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨⟨p ^ k • x, ?_⟩, Nat.find_min (hprimary x) (by omega), p ^ (k - n) • x, ?_⟩
  · rw [mem_pSocle, ← mul_smul, ← pow_succ', ← hk, hm]
  · rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (by omega)]

/-- In an infinite `p`-group with finite socle, some nonzero socle element has `n`-fold
`p`-th roots for every `n`. -/
theorem exists_nonzero_pSocle_with_all_roots
    [Infinite G]
    (hprimary : IsPrimaryPGroup p G)
    (hP : Set.Finite (pSocle p (G := G) : Set G)) :
    ∃ c : pSocle p (G := G), (c : G) ≠ 0 ∧
      ∀ n : ℕ, ∃ x : G, p ^ n • x = (c : G) := by
  have : Finite (pSocle p (G := G)) := Set.finite_coe_iff.mp hP
  choose c hc0 hroot using exists_nonzero_pSocle_with_root p hprimary hP
  obtain ⟨c₀, hc₀⟩ := Finite.exists_infinite_fiber c
  have hfib := Set.infinite_coe_iff.mp hc₀
  obtain ⟨m₀, rfl : c m₀ = c₀⟩ := hfib.nonempty
  refine ⟨c m₀, hc0 m₀, fun n => ?_⟩
  obtain ⟨m, hm : c m = c m₀, hnm⟩ := hfib.exists_gt n
  obtain ⟨y, hy⟩ := hroot m
  exact ⟨p ^ (m - n) • y, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hnm.le, hy, hm]⟩

/-! ### König's lemma -/

/-- The `n`-fold `p`-th roots of `c`: the elements `x` with `p^n x = c`. -/
def pRoot (c : G) (n : ℕ) :=
  {x : G // p ^ n • x = c}

/-- An `n`-fold root of a socle element lies in `G[p^(n+1)]`. -/
def pRootToPowerTorsion (c : pSocle p (G := G)) (n : ℕ) :
    pRoot p (c : G) n → pPowerTorsion p (n + 1) (G := G) :=
  fun x => ⟨x.1, by
    calc
      p ^ (n + 1) • x.1 = p • (p ^ n • x.1) := by
        rw [pow_succ, mul_smul, smul_comm]
      _ = p • (c : G) := congrArg (fun y : G => p • y) x.property
      _ = 0 := c.property⟩

/-- The inclusion of the `n`-fold roots of a socle element into `G[p^(n+1)]` is injective. -/
theorem pRootToPowerTorsion_injective (c : pSocle p (G := G)) (n : ℕ) :
    Function.Injective (pRootToPowerTorsion p c n) :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- If the socle is finite, each socle element has finitely many `n`-fold roots. -/
theorem finite_pRoot
    (hP : Set.Finite (pSocle p (G := G) : Set G))
    (c : pSocle p (G := G)) (n : ℕ) :
    Finite (pRoot p (c : G) n) := by
  have := finite_pPowerTorsion p hP (n + 1)
  exact Finite.of_injective _ (pRootToPowerTorsion_injective p c n)

/-- For `i ≤ j`, the map from `j`-fold roots to `i`-fold roots, `x ↦ p^(j-i) x`. -/
def pRootProjection (c : G) {i j : ℕ} (hij : i ≤ j) :
    pRoot p c j → pRoot p c i :=
  fun x => ⟨p ^ (j - i) • x.1, by
    calc
      p ^ i • (p ^ (j - i) • x.1) = p ^ j • x.1 := by
        simp only [← mul_smul, ← pow_add]
        rw [Nat.add_sub_of_le hij]
      _ = c := x.property⟩

@[simp] theorem pRootProjection_refl (c : G) (i : ℕ)
    (x : pRoot p c i) :
    pRootProjection p c (le_refl i) x = x :=
  Subtype.ext <| by simp [pRootProjection]

/-- The projections between root sets compose. -/
theorem pRootProjection_trans (c : G) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (x : pRoot p c k) :
    pRootProjection p c hij (pRootProjection p c hjk x) =
      pRootProjection p c (hij.trans hjk) x := by
  apply Subtype.ext
  simp only [pRootProjection, ← mul_smul, ← pow_add]
  rw [add_comm, Nat.sub_add_sub_cancel hjk hij]

/-- If the socle is finite and the socle element `c` has `n`-fold roots for every `n`, then
there is a chain `f : ℕ → G` with `f 0 = c` and `p f (n + 1) = f n` (König's lemma). -/
theorem exists_coherent_root_chain
    (hP : Set.Finite (pSocle p (G := G) : Set G))
    (c : pSocle p (G := G))
    (hroots : ∀ n : ℕ, ∃ x : G, p ^ n • x = (c : G)) :
    ∃ f : ℕ → G, f 0 = (c : G) ∧
      ∀ n : ℕ, p • f (n + 1) = f n := by
  have := finite_pRoot p hP c
  have (n : ℕ) : Nonempty (pRoot p (c : G) n) := let ⟨x, hx⟩ := hroots n; ⟨⟨x, hx⟩⟩
  obtain ⟨r, hr⟩ := exists_seq_forall_proj_of_forall_finite
    (pRootProjection p (c : G)) (pRootProjection_refl p _) (@pRootProjection_trans p G _ _)
    fun _ _ => Set.toFinite _
  refine ⟨fun n => (r n).1, by simpa using (r 0).2, fun n => ?_⟩
  simpa [pRootProjection] using congrArg Subtype.val (hr (Nat.le_succ n))

/-- A chain with `p f (n + 1) = f n` lies in every Ulm subgroup `p^α G`, by transfinite
induction on `α`. -/
theorem coherent_root_chain_mem_ulmSubgroup
    (f : ℕ → G) (hstep : ∀ n : ℕ, p • f (n + 1) = f n) :
    ∀ (α : Ordinal.{0}) (n : ℕ), f n ∈ ulmSubgroup p α (G := G) := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih => exact fun n => (mem_ulmSubgroup_succ_iff p α _).2 ⟨_, ih (n + 1), hstep n⟩
  | limit o ho IH => exact fun n => (mem_ulmSubgroup_limit_iff p ho _).2 fun β hβ => IH β hβ n

/-- **A reduced `p`-group with finite socle is finite.** If `G` is a reduced abelian `p`-group
and `G[p]` is finite, then `G` is finite. -/
theorem finite_of_finite_pSocle
    (hred : IsReducedPGroup p G)
    (hP : Set.Finite (pSocle p (G := G) : Set G)) :
    Finite G := by
  refine not_infinite_iff_finite.mp fun _ => ?_
  obtain ⟨c, hcne, hroots⟩ := exists_nonzero_pSocle_with_all_roots p hred.primary hP
  obtain ⟨f, hf0, hf⟩ := exists_coherent_root_chain p hP c hroots
  obtain ⟨α, hα⟩ := hred.reduced
  exact hcne (by simpa [hf0, hα] using coherent_root_chain_mem_ulmSubgroup p f hf α 0)

/-! ### Tails `p^β G` with finite socle -/

/-- Every Ulm subgroup `p^β G` of a reduced `p`-group is a reduced `p`-group. -/
theorem ulmSubgroup_isReducedPGroup
    (hG : IsReducedPGroup p G) (β : Ordinal.{0}) :
    IsReducedPGroup p (ulmSubgroup p β (G := G)) := by
  obtain ⟨α, hα⟩ := hG.reduced
  refine ⟨fun x => (hG.primary x).imp fun _ => Subtype.ext, α, le_bot_iff.mp fun x hx => ?_⟩
  simpa [hα] using map_ulmSubgroup_le p (ulmSubgroup p β (G := G)).subtype α ⟨x, hx, rfl⟩

/-- The socle of the group `p^β G` is `P_β = G[p] ∩ p^β G`; this is the inclusion of the
former into the latter. -/
def pSocleUlmToFilteredSocle (β : Ordinal.{0}) :
    pSocle p (G := ulmSubgroup p β (G := G)) →
      pSocleAt p β (G := G) :=
  fun x => ⟨((x : ulmSubgroup p β (G := G)) : G), by
    constructor
    · exact congrArg
        (fun y : ulmSubgroup p β (G := G) => (y : G)) x.property
    · exact (x : ulmSubgroup p β (G := G)).property⟩

/-- The inclusion of the socle of `p^β G` into `P_β` is injective. -/
theorem pSocleUlmToFilteredSocle_injective (β : Ordinal.{0}) :
    Function.Injective (pSocleUlmToFilteredSocle p (G := G) β) :=
  fun _ _ h => Subtype.ext <| Subtype.ext (congrArg Subtype.val h :)

/-- In a reduced `p`-group, if `P_β` is finite then `p^β G` is finite. -/
theorem finite_ulmSubgroup_of_finite_pSocleAt
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hP : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    Finite (ulmSubgroup p β (G := G)) := by
  have := Set.finite_coe_iff.mpr hP
  have := Finite.of_injective _ (pSocleUlmToFilteredSocle_injective p (G := G) β)
  exact finite_of_finite_pSocle p (ulmSubgroup_isReducedPGroup p hG β) (Set.toFinite _)

/-- A finite `p`-group is killed by some power `p^n`. -/
theorem finite_primary_bounded_exponent
    {K : Type u} [AddCommGroup K] [Finite K]
    (hK : IsPrimaryPGroup p K) :
    ∃ n : ℕ, ∀ x : K, p ^ n • x = 0 := by
  have := Fintype.ofFinite K
  choose e he using hK
  exact ⟨Finset.univ.sup e, fun x =>
    pPow_nsmul_eq_zero_mono p (Finset.le_sup (Finset.mem_univ x)) (he x)⟩

/-- In a reduced `p`-group, if `P_β` is finite then `p^(β + n) G = 0` for some `n < ω`. -/
theorem exists_ulmSubgroup_add_nat_eq_bot_of_finite_pSocleAt
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hP : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    ∃ n : ℕ, ulmSubgroup p (β + n) (G := G) = ⊥ := by
  have := finite_ulmSubgroup_of_finite_pSocleAt p hG β hP
  obtain ⟨n, hn⟩ :=
    finite_primary_bounded_exponent p (ulmSubgroup_isReducedPGroup p hG β).primary
  refine ⟨n, le_bot_iff.mp fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_ulmSubgroup_add_nat_iff p β n x).mp hx
  exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val (hn ⟨y, hy⟩))

/-- In a reduced `p`-group, if `P_β` is finite then the length satisfies `λ_G < β + ω`. -/
theorem ulmLength_lt_add_omega_of_finite_pSocleAt
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hP : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    (ulmLength p (G := G) hG : Ordinal.{0}) < β + ω := by
  obtain ⟨n, hn⟩ := exists_ulmSubgroup_add_nat_eq_bot_of_finite_pSocleAt p hG β hP
  exact lt_of_le_of_lt (csInf_le' hn) ((add_lt_add_iff_left β).2 (natCast_lt_omega0 n))

/-- **Long tails have infinite socle.** In a reduced `p`-group, if `β + ω ≤ λ_G`, then
`P_β = G[p] ∩ p^β G` is infinite. -/
theorem infinite_pSocleAt_of_add_omega_le_ulmLength
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hlong : β + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0})) :
    Set.Infinite (pSocleAt p β (G := G) : Set G) :=
  fun h => (ulmLength_lt_add_omega_of_finite_pSocleAt p hG β h).not_ge hlong
