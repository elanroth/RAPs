import Ulm.PGroups.Heights
import Ulm.PGroups.Socle
import Ulm.PGroups.UlmInvariants
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Order.KonigLemma

/-!
# Finite socles in reduced primary groups

This file formalizes the classical compactness argument used in the long
branch of the ACM room comparison.  A finite `p`-socle makes every bounded
exponent layer finite.  If the primary group were infinite, finite
pigeonhole plus Koenig's lemma would produce a coherent infinite root chain.
Transfinite induction puts that chain in every Ulm subgroup, contradicting
reducedness.
-/

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G : Type u} [AddCommGroup G]

set_option linter.unusedSectionVars false

/-- Elements killed by `p^n`. -/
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

/-- Multiplication by `p` lowers the exponent bound by one. -/
def pPowerTorsionStep (n : ℕ) :
    pPowerTorsion p (n + 1) (G := G) →+
      pPowerTorsion p n (G := G) where
  toFun x := ⟨p • (x : G), by
    change p ^ n • (p • (x : G)) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩
  map_zero' := Subtype.ext (smul_zero p)
  map_add' x y := Subtype.ext (smul_add p (x : G) (y : G))

/-- The kernel of one exponent-lowering step embeds in the `p`-socle. -/
def pPowerTorsionStepKerToSocle (n : ℕ) :
    (pPowerTorsionStep p n (G := G)).ker → pSocle p (G := G) :=
  fun x => ⟨(x : pPowerTorsion p (n + 1) (G := G)), by
    have hx := x.property
    exact congrArg (fun y : pPowerTorsion p n (G := G) => (y : G)) hx⟩

theorem pPowerTorsionStepKerToSocle_injective (n : ℕ) :
    Function.Injective (pPowerTorsionStepKerToSocle p n (G := G)) :=
  fun _ _ h => Subtype.ext <| Subtype.ext (congrArg Subtype.val h :)

/-- A finite socle makes every bounded-exponent layer finite. -/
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

/-- In an infinite primary group with finite socle, arbitrarily deep roots of
some nonzero socle element exist (the element may still depend on the depth). -/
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

/-- Finite pigeonhole makes the nonzero socle element independent of the
requested root depth. -/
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

/-! ### Koenig compactness -/

/-- The type of `n`-fold roots of a fixed element. -/
def pRoot (c : G) (n : ℕ) :=
  {x : G // p ^ n • x = c}

/-- A root of a socle element is killed by the next power of `p`. -/
def pRootToPowerTorsion (c : pSocle p (G := G)) (n : ℕ) :
    pRoot p (c : G) n → pPowerTorsion p (n + 1) (G := G) :=
  fun x => ⟨x.1, by
    calc
      p ^ (n + 1) • x.1 = p • (p ^ n • x.1) := by
        rw [pow_succ, mul_smul, smul_comm]
      _ = p • (c : G) := congrArg (fun y : G => p • y) x.property
      _ = 0 := c.property⟩

theorem pRootToPowerTorsion_injective (c : pSocle p (G := G)) (n : ℕ) :
    Function.Injective (pRootToPowerTorsion p c n) :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- Root sets of a socle element are finite when the whole socle is finite. -/
theorem finite_pRoot
    (hP : Set.Finite (pSocle p (G := G) : Set G))
    (c : pSocle p (G := G)) (n : ℕ) :
    Finite (pRoot p (c : G) n) := by
  have := finite_pPowerTorsion p hP (n + 1)
  exact Finite.of_injective _ (pRootToPowerTorsion_injective p c n)

/-- Projection from deeper roots to shallower roots. -/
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

theorem pRootProjection_trans (c : G) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (x : pRoot p c k) :
    pRootProjection p c hij (pRootProjection p c hjk x) =
      pRootProjection p c (hij.trans hjk) x := by
  apply Subtype.ext
  simp only [pRootProjection, ← mul_smul, ← pow_add]
  rw [add_comm, Nat.sub_add_sub_cancel hjk hij]

/-- Nonempty finite root sets admit a coherent infinite root chain. -/
theorem exists_coherent_root_chain
    (hP : Set.Finite (pSocle p (G := G) : Set G))
    (c : pSocle p (G := G))
    (hroots : ∀ n : ℕ, ∃ x : G, p ^ n • x = (c : G)) :
    ∃ f : ℕ → G, f 0 = (c : G) ∧
      ∀ n : ℕ, p • f (n + 1) = f n := by
  have := finite_pRoot p hP c
  have (n : ℕ) : Nonempty (pRoot p (c : G) n) := let ⟨x, hx⟩ := hroots n; ⟨⟨x, hx⟩⟩
  obtain ⟨r, hr⟩ := exists_seq_forall_proj_of_forall_finite
    (pRootProjection p (c : G)) (pRootProjection_refl p _) (@pRootProjection_trans p _ G _ _)
    fun _ _ => Set.toFinite _
  refine ⟨fun n => (r n).1, by simpa using (r 0).2, fun n => ?_⟩
  simpa [pRootProjection] using congrArg Subtype.val (hr (Nat.le_succ n))

/-- A coherent root chain lies in every transfinite Ulm subgroup. -/
theorem coherent_root_chain_mem_ulmSubgroup
    (f : ℕ → G) (hstep : ∀ n : ℕ, p • f (n + 1) = f n) :
    ∀ (α : Ordinal.{0}) (n : ℕ), f n ∈ ulmSubgroup p α (G := G) := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih => exact fun n => (mem_ulmSubgroup_succ_iff p α _).2 ⟨_, ih (n + 1), hstep n⟩
  | limit o ho IH => exact fun n => (mem_ulmSubgroup_limit_iff p ho _).2 fun β hβ => IH β hβ n

/-- **Finite socle theorem.** A reduced primary abelian `p`-group with finite
`p`-socle is finite. -/
theorem finite_of_finite_pSocle
    (hred : IsReducedPGroup p G)
    (hP : Set.Finite (pSocle p (G := G) : Set G)) :
    Finite G := by
  refine not_infinite_iff_finite.mp fun _ => ?_
  obtain ⟨c, hcne, hroots⟩ := exists_nonzero_pSocle_with_all_roots p hred.primary hP
  obtain ⟨f, hf0, hf⟩ := exists_coherent_root_chain p hP c hroots
  obtain ⟨α, hα⟩ := hred.reduced
  exact hcne (by simpa [hf0, hα] using coherent_root_chain_mem_ulmSubgroup p f hf α 0)

/-! ### Ulm tails -/

/-- Every Ulm subgroup of a reduced primary group is itself reduced primary. -/
theorem ulmSubgroup_isReducedPGroup
    (hG : IsReducedPGroup p G) (β : Ordinal.{0}) :
    IsReducedPGroup p (ulmSubgroup p β (G := G)) := by
  obtain ⟨α, hα⟩ := hG.reduced
  refine ⟨fun x => (hG.primary x).imp fun _ => Subtype.ext, α, le_bot_iff.mp fun x hx => ?_⟩
  simpa [hα] using map_ulmSubgroup_le p (ulmSubgroup p β (G := G)).subtype α ⟨x, hx, rfl⟩

/-- The socle of an Ulm subgroup embeds into the corresponding filtered
ambient socle. -/
def pSocleUlmToFilteredSocle (β : Ordinal.{0}) :
    pSocle p (G := ulmSubgroup p β (G := G)) →
      pSocleAt p β (G := G) :=
  fun x => ⟨((x : ulmSubgroup p β (G := G)) : G), by
    constructor
    · exact congrArg
        (fun y : ulmSubgroup p β (G := G) => (y : G)) x.property
    · exact (x : ulmSubgroup p β (G := G)).property⟩

theorem pSocleUlmToFilteredSocle_injective (β : Ordinal.{0}) :
    Function.Injective (pSocleUlmToFilteredSocle p (G := G) β) :=
  fun _ _ h => Subtype.ext <| Subtype.ext (congrArg Subtype.val h :)

/-- A finite filtered socle makes the whole corresponding Ulm tail finite. -/
theorem finite_ulmSubgroup_of_finite_pSocleAt
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hP : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    Finite (ulmSubgroup p β (G := G)) := by
  have := Set.finite_coe_iff.mpr hP
  have := Finite.of_injective _ (pSocleUlmToFilteredSocle_injective p (G := G) β)
  exact finite_of_finite_pSocle p (ulmSubgroup_isReducedPGroup p hG β) (Set.toFinite _)

/-- A finite primary group has a uniform `p`-power exponent. -/
theorem finite_primary_bounded_exponent
    {K : Type u} [AddCommGroup K] [Finite K]
    (hK : IsPrimaryPGroup p K) :
    ∃ n : ℕ, ∀ x : K, p ^ n • x = 0 := by
  have := Fintype.ofFinite K
  choose e he using hK
  exact ⟨Finset.univ.sup e, fun x =>
    pPow_nsmul_eq_zero_mono p (Finset.le_sup (Finset.mem_univ x)) (he x)⟩

/-- A finite filtered socle forces its Ulm tail to vanish after finitely many
successor steps. -/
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

/-- Finite filtered socle implies that the global Ulm length is strictly below
the next omega boundary. -/
theorem ulmLength_lt_add_omega_of_finite_pSocleAt
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hP : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    (ulmLength p (G := G) hG : Ordinal.{0}) < β + ω := by
  obtain ⟨n, hn⟩ := exists_ulmSubgroup_add_nat_eq_bot_of_finite_pSocleAt p hG β hP
  exact lt_of_le_of_lt (csInf_le' hn) ((add_lt_add_iff_left β).2 (natCast_lt_omega0 n))

/-- **Kaplansky long-socle consequence.** If the Ulm length reaches the omega
boundary above `β`, then the filtered socle at `β` is infinite. -/
theorem infinite_pSocleAt_of_add_omega_le_ulmLength
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hlong : β + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0})) :
    Set.Infinite (pSocleAt p β (G := G) : Set G) :=
  fun h => (ulmLength_lt_add_omega_of_finite_pSocleAt p hG β h).not_ge hlong
