/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.BlockAmalg
import AbelianPGroups.Classical.ZippinA.TopBlockFinite

/-!
# Zippin's existence theorem: blocks with a cyclic top

The induction behind `TopBlockExistence` carries a stronger statement: for every countable `β`,
every top block `S` below `β` and every `m`, there is a countable `p`-group `K` with
`K_β = ⟨s⟩` cyclic of order `p^(m+1)` and `u_K(γ) = 1_S(γ)` for `γ < β` (`BlockReal p β m S`).
The order of the top is the freedom that makes the successor and limit steps work: cutting a top
`⟨s⟩` of order `p^(m+2)` at `⟨p s⟩` creates exactly one new invariant, at the level of `s`
(`quotTop`).

## Main definitions and results
* `BlockReal p β m S` : the statement above (a `Prop`).
* `blockReal_zero` : `β = 0`, the group `ZMod (p^(m+1))`.
* `topBlock_of_blockReal` : `BlockReal p β 0 S` gives the group asked for by
  `TopBlockExistence` at `(β, S)`.
* `ulmDim_quot_of_blockReal` : the cut `K / ⟨p s⟩` of a block with top of order `p^(m+2)` has
  invariants `1_{insert β S}`.
* `directSum_topBlocks` : a direct sum of top-block groups of length `≤ μ` vanishes at `μ` and
  has invariants `#{i | γ ∈ insert (t i) (S i)}`.
* The cardinal bookkeeping `mk_subtype_eq_add`, `mk_range_eq`, `mk_singleton_subtype` is in
  `ForMathlib/Cardinal.lean`.
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ}

open scoped Classical in
/-- **A block with a cyclic top.** There is a countable `p`-group `K` and `s ∈ K` with
`K_β = ⟨s⟩`, `s` of order exactly `p^(m+1)`, and `u_K(γ) = 1` for `γ ∈ S`, `0` for the other
`γ < β`. (Above `β` the invariants are forced: `u_K(β + j) = [j = m]`.) This is the induction
statement of the construction of Zippin's groups; `BlockReal p β 0 S` gives
`TopBlockExistence` at `(β, S)` (`topBlock_of_blockReal`). -/
@[nolint unusedArguments]
def BlockReal (p : ℕ) [Fact p.Prime] (β : Ordinal.{u}) (m : ℕ) (S : Set Ordinal.{u}) : Prop :=
  ∃ (K : Type u) (_ : AddCommGroup K) (_ : IsPPrimary p K) (_ : Countable K) (s : K),
    ulmSubgroup p K β = AddSubgroup.zmultiples s ∧ p ^ (m + 1) • s = 0 ∧ p ^ m • s ≠ 0 ∧
      ∀ γ < β, ulmDim p K γ = if γ ∈ S then 1 else 0

variable [hp : Fact p.Prime]

/-- **The base case**: `ZMod (p^(m+1))` with `s = 1`. -/
theorem blockReal_zero (m : ℕ) (S : Set Ordinal.{u}) : BlockReal p 0 m S := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hP : IsPPrimary p (ULift.{u} (ZMod (p ^ (m + 1)))) :=
    ⟨fun x => ⟨m + 1, by
      ext
      change p ^ (m + 1) • x.down = 0
      rw [_root_.nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩⟩
  have hC : Countable (ULift.{u} (ZMod (p ^ (m + 1)))) := Countable.of_equiv _ Equiv.ulift.symm
  refine ⟨ULift.{u} (ZMod (p ^ (m + 1))), inferInstance, hP, hC, ⟨1⟩, ?_, ?_, ?_,
    fun γ hγ => absurd hγ (by simp)⟩
  · rw [ulmSubgroup_zero, eq_comm, eq_top_iff]
    rintro ⟨x⟩ -
    refine ⟨(x.val : ℤ), ?_⟩
    ext
    change ((x.val : ℤ) • (1 : ZMod (p ^ (m + 1)))) = x
    rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  · ext
    change p ^ (m + 1) • (1 : ZMod (p ^ (m + 1))) = 0
    rw [_root_.nsmul_eq_mul, mul_one, ZMod.natCast_self]
  · intro h
    have h' : p ^ m • (1 : ZMod (p ^ (m + 1))) = 0 := congrArg ULift.down h
    rw [_root_.nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h'
    omega

open scoped Classical in
/-- A group of length `δ + 1` with `u(δ) = 1` and invariants `1_S` below `δ` (`S ⊆ [0, δ)`) has
invariants `1_{insert δ S}`. -/
private theorem ulmDim_eq_ite_insert {H : Type u} [AddCommGroup H] {δ : Ordinal.{u}}
    {S : Set Ordinal.{u}} (hS : S ⊆ Set.Iio δ) (hlen : reducedLength p H = δ + 1)
    (htop : ulmDim p H δ = 1) (hu : ∀ γ < δ, ulmDim p H γ = if γ ∈ S then 1 else 0)
    (γ : Ordinal.{u}) : ulmDim p H γ = if γ ∈ insert δ S then 1 else 0 := by
  rcases lt_trichotomy γ δ with hγ | rfl | hγ
  · rw [hu γ hγ]
    simp only [Set.mem_insert_iff, hγ.ne, false_or]
  · simp [htop]
  · rw [ulmDim_of_reducedLength_le (hlen ▸ Order.add_one_le_of_lt hγ)]
    have : γ ∉ insert δ S := by
      rintro (h | h)
      exacts [hγ.ne' h, (hS h).not_gt hγ]
    simp [this]

open scoped Classical in
/-- **A block with a top of order `p` is a top block.** -/
theorem topBlock_of_blockReal {β : Ordinal.{u}} {S : Set Ordinal.{u}} (h : BlockReal p β 0 S)
    (hS : S ⊆ Set.Iio β) :
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : IsPPrimary p H) (_ : Countable H),
      IsReduced p H ∧ reducedLength p H = β + 1 ∧
        ∀ γ, ulmDim p H γ = if γ ∈ insert β S then 1 else 0 := by
  obtain ⟨K, iK, iP, iC, s, hs, h1, h0, hu⟩ := h
  have hps : p • s = 0 := by simpa using h1
  have hs0 : s ≠ 0 := by simpa using h0
  obtain ⟨hR, hlen, htop⟩ := top_of_zmultiples hs hps hs0
  exact ⟨K, iK, iP, iC, hR, hlen, ulmDim_eq_ite_insert hS hlen htop hu⟩

open scoped Classical in
/-- **The cut of a block.** If `K_δ = ⟨s⟩` with `s` of order `p^(m+2)` and `u_K = 1_S` below `δ`
(`S ⊆ [0, δ)`), then `Q = K / ⟨p s⟩` has `u_Q = 1_{insert δ S}` everywhere. -/
theorem ulmDim_quot_of_blockReal {K : Type u} [AddCommGroup K] {δ : Ordinal.{u}} {s : K}
    {m : ℕ} {S : Set Ordinal.{u}} (hS : S ⊆ Set.Iio δ)
    (hs : ulmSubgroup p K δ = AddSubgroup.zmultiples s) (h1 : p ^ (m + 1 + 1) • s = 0)
    (h0 : p ^ (m + 1) • s ≠ 0) (hu : ∀ γ < δ, ulmDim p K γ = if γ ∈ S then 1 else 0)
    (γ : Ordinal.{u}) :
    ulmDim p (K ⧸ AddSubgroup.zmultiples (p • s)) γ = if γ ∈ insert δ S then 1 else 0 := by
  obtain ⟨hbelow, -, hlen, htop⟩ := quotTop hs h1 h0
  exact ulmDim_eq_ite_insert hS hlen htop (fun γ hγ => (hbelow γ hγ).trans (hu γ hγ)) γ

open scoped Classical in
/-- **A direct sum of top blocks**, all of length `≤ μ`: it vanishes at `μ` and its invariants
count the blocks. -/
theorem directSum_topBlocks {ι : Type u} (H : ι → Type u) [∀ i, AddCommGroup (H i)]
    (t : ι → Ordinal.{u}) (S : ι → Set Ordinal.{u}) {μ : Ordinal.{u}}
    (hR : ∀ i, IsReduced p (H i)) (hlen : ∀ i, reducedLength p (H i) = t i + 1)
    (hu : ∀ i γ, ulmDim p (H i) γ = if γ ∈ insert (t i) (S i) then 1 else 0)
    (hμ : ∀ i, t i + 1 ≤ μ) :
    ulmSubgroup p (⨁ i, H i) μ = ⊥ ∧
      ∀ γ, ulmDim p (⨁ i, H i) γ = #{i // γ ∈ insert (t i) (S i)} := by
  refine ⟨ulmSubgroup_directSum_eq_bot_iff.2 fun i => ?_, fun γ => ?_⟩
  · rw [ulmSubgroup_eq_divisiblePart_iff.2 ((hlen i).le.trans (hμ i))]
    exact hR i
  · rw [ulmDim_directSum]
    simp only [hu]
    exact sum_ite_eq_mk _

end AbelianPGroups.ZippinA
