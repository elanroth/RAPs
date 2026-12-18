/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.ForMathlib.Ordinal
import AbelianPGroups.ForMathlib.Cardinal
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Zippin's existence theorem, stage 1a: splitting an admissible sequence into top blocks

This file is pure ordinal and cardinal combinatorics (no groups). It shows that every
admissible pair `(l, f)` (the hypotheses of `Targets.ZippinA`) is a countable sum of indicator
functions of **top blocks**: sets `insert β S` with `S ⊆ [0, β)` meeting every full `ω`-block below
`β` in infinitely many points (`IsTopBlock β S`), with `sup (β + 1) = l`.

A top block is exactly the support of an admissible `0/1` sequence of successor length `β + 1`
(`isTopBlock_iff_admissible` in `Reduction.lean`). So if one can realize each top block by a group
(`TopBlockExistence`) and Ulm invariants and lengths add over direct sums (`DirectSumUlm`), the
direct sum of the block groups realizes `(l, f)` (`Reduction.lean`).

## The construction (`exists_topBlock_decomposition`)

A *point* (`Pt f`) is a triple `(α, n, k)` with `k < f (ω·α + n)`: the `k`-th copy at level
`ω·α + n`. There are `f γ` points at each level `γ` and countably many in all. A point is a
*filler* (`IsFiller`) if `k = 0`, the block `[ω·α, ω·α + ω)` is full (`ω·α + ω ≤ l`), some
level at or above `ω·α + ω` carries a nonzero value, and `n` is not the least element of
`L α = {n | f (ω·α + n) ≠ 0}`. The other points are *tops*. The fillers of block `α` are listed as
`nth (L α) (m + 1)`, `m ∈ ℕ`; writing `m = pair a b`, the filler goes to the `a`-th top above the
block (a surjection `ℕ → {tops above block α}`, which is nonempty). Each top `t` gets
`S t = {levels of the fillers sent to t}`. Every top above block `α` receives a filler at
infinitely many levels of block `α` (all `b`), so `S t` meets every full block below `t` in an
infinite set; at most one filler sits at each level and it goes to a top strictly above, so the
level `γ` lies in exactly `f γ` of the sets `insert t (S t)`.

## Main definitions
* `ZippinA.Admissible l f` : the five hypotheses of `Targets.ZippinA`.
* `ZippinA.IsTopBlock β S` : `S ⊆ Iio β` and `S` meets every `ω`-block below `β` infinitely.

## Main results
* `ZippinA.exists_topBlock_decomposition`.
* Sanity: `isTopBlock_of_lt_omega0`, `not_isTopBlock_omega0_empty`.
* (`ZippinA.mk_eq_of_equiv_nat`, a type in bijection with `{k : ℕ // k < c}` has cardinality `c`,
  is in `ForMathlib/Cardinal.lean`; `ZippinA.omega0_mul_add_natCast_inj`,
  `ZippinA.omega0_mul_add_natCast_add_omega0` are in `ForMathlib/Ordinal.lean`.)
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.ZippinA

/-- The hypotheses of `Targets.ZippinA` on a length `l` and a sequence of Ulm invariants `f`. -/
structure Admissible (l : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}) : Prop where
  lt_omega_one : l < ω₁
  le_aleph0 : ∀ β, f β ≤ ℵ₀
  eq_zero : ∀ β, l ≤ β → f β = 0
  infinite : ∀ β, β + ω ≤ l → {j : ℕ | f (β + j) ≠ 0}.Infinite
  ne_zero : ∀ δ, l = δ + 1 → f δ ≠ 0

/-- **A top block** with top `β`: a set `S` of levels below `β` such that for every `γ` with
`γ + ω ≤ β`, infinitely many `j < ω` have `γ + j ∈ S`. The indicator of `insert β S` with length
`β + 1` is exactly an admissible `0/1` sequence of successor length (see `Reduction.lean`). -/
def IsTopBlock (β : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  S ⊆ Set.Iio β ∧ ∀ γ, γ + ω ≤ β → {j : ℕ | γ + j ∈ S}.Infinite

/-- Sanity: below `ω` the block condition is vacuous, so every `S ⊆ [0, β)` is a top block. -/
theorem isTopBlock_of_lt_omega0 {β : Ordinal.{u}} {S : Set Ordinal.{u}} (hβ : β < ω)
    (hS : S ⊆ Set.Iio β) : IsTopBlock β S :=
  ⟨hS, fun _ hγ => absurd (le_add_self.trans hγ) (not_le.2 hβ)⟩

/-- Sanity: `ω` with nothing below is not a top block (the block `[0, ω)` must be met). -/
theorem not_isTopBlock_omega0_empty : ¬ IsTopBlock (ω : Ordinal.{u}) ∅ := by
  rintro ⟨-, h⟩
  exact (h 0 (by rw [zero_add])).nonempty.elim fun _ hj => hj

/-! ### Points, fillers, tops -/

variable {l : Ordinal.{u}} {f : Ordinal.{u} → Cardinal.{u}}

/-- A point: the `copy`-th unit of `f` at level `ω·blk + off`. -/
@[ext]
structure Pt (f : Ordinal.{u} → Cardinal.{u}) where
  blk : Ordinal.{u}
  off : ℕ
  copy : ℕ
  lt : (copy : Cardinal.{u}) < f (ω * blk + off)

/-- The level `ω·α + n` of a point. -/
def Pt.lev (x : Pt f) : Ordinal.{u} := ω * x.blk + x.off

theorem Pt.ne_zero (x : Pt f) : f x.lev ≠ 0 :=
  (zero_le.trans_lt x.lt).ne'

theorem Pt.lev_lt (h : Admissible l f) (x : Pt f) : x.lev < l :=
  lt_of_not_ge fun hle => x.ne_zero (h.eq_zero _ hle)

theorem Pt.blk_lt (h : Admissible l f) (x : Pt f) : x.blk < l :=
  ((le_mul_right x.blk omega0_pos).trans le_self_add).trans_lt (x.lev_lt h)

theorem Pt.eq_of_lev_eq {x y : Pt f} (hl : x.lev = y.lev) (hc : x.copy = y.copy) : x = y := by
  obtain ⟨h1, h2⟩ := omega0_mul_add_natCast_inj hl
  exact Pt.ext h1 h2 hc

/-- A point at a level where `f` is nonzero. -/
theorem exists_pt_of_ne_zero {γ : Ordinal.{u}} (hγ : f γ ≠ 0) : ∃ x : Pt f, x.lev = γ := by
  obtain ⟨n, hn⟩ := exists_natCast_eq_omega0_mul_div_add γ
  refine ⟨⟨γ / ω, n, 0, ?_⟩, hn.symm⟩
  rw [← hn, Nat.cast_zero]
  exact pos_iff_ne_zero.2 hγ

theorem countable_pt (h : Admissible l f) : Countable (Pt f) := by
  have hI := h.lt_omega_one
  rw [lt_omega_iff_card_lt, lt_aleph_one_iff, ← countable_Iio_iff] at hI
  have := hI.to_subtype
  exact Function.Injective.countable
    (f := fun x : Pt f => ((⟨x.blk, x.blk_lt h⟩ : Set.Iio l), x.off, x.copy)) fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Pt.ext (Subtype.mk.inj hxy.1) hxy.2.1 hxy.2.2

/-- The offsets of block `α` that carry a nonzero value. -/
def L (f : Ordinal.{u} → Cardinal.{u}) (α : Ordinal.{u}) (n : ℕ) : Prop := f (ω * α + n) ≠ 0

theorem infinite_L (h : Admissible l f) {α : Ordinal.{u}} (hα : ω * α + ω ≤ l) :
    (Set.ofPred (L f α)).Infinite :=
  h.infinite _ hα

open scoped Classical in
/-- A filler: copy `0`, in a full block with something above it, not at the first nonzero
offset of the block. -/
def IsFiller (l : Ordinal.{u}) (x : Pt f) : Prop :=
  x.copy = 0 ∧ ω * x.blk + ω ≤ l ∧ (∃ γ, ω * x.blk + ω ≤ γ ∧ f γ ≠ 0) ∧
    Nat.count (L f x.blk) x.off ≠ 0

variable (l f) in
/-- The tops: points that are not fillers. -/
abbrev Top : Type (u + 1) := {x : Pt f // ¬ IsFiller l x}

variable (l) in
/-- The tops above block `α`. -/
abbrev TopAbove (α : Ordinal.{u}) : Type (u + 1) := {t : Top l f // ω * α + ω ≤ t.1.lev}

theorem countable_topAbove (h : Admissible l f) (α : Ordinal.{u}) :
    Countable (TopAbove l (f := f) α) :=
  haveI := countable_pt h
  inferInstance

theorem nonempty_topAbove (h : Admissible l f) {α : Ordinal.{u}}
    (hα : ∃ γ, ω * α + ω ≤ γ ∧ f γ ≠ 0) : Nonempty (TopAbove l (f := f) α) := by
  classical
  obtain ⟨γ, hγ, hfγ⟩ := hα
  obtain ⟨x, rfl⟩ := exists_pt_of_ne_zero hfγ
  by_cases hx : IsFiller l x
  · -- the first nonzero offset of the block of `x` is a top
    have hinf := infinite_L h hx.2.1
    let y : Pt f := ⟨x.blk, Nat.nth (L f x.blk) 0, 0, by
      rw [Nat.cast_zero]; exact pos_iff_ne_zero.2 (Nat.nth_mem_of_infinite hinf 0)⟩
    have hy : ¬ IsFiller l y := by
      rintro ⟨-, -, -, hc⟩
      exact hc (Nat.count_nth_of_infinite hinf 0)
    refine ⟨⟨⟨y, hy⟩, ?_⟩⟩
    -- `ω·α + ω ≤ ω·blk + off < ω·(blk + 1)`, so `α + 1 ≤ blk`
    have h1 : ω * (α + 1) < ω * (x.blk + 1) := by
      rw [mul_add_one, mul_add_one]
      exact hγ.trans_lt (omega0_mul_add_natCast_lt _ _)
    have h2 : α + 1 ≤ x.blk :=
      Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ omega0_pos).1 h1)
    calc ω * α + ω = ω * (α + 1) := (mul_add_one _ _).symm
      _ ≤ ω * x.blk := mul_le_mul_right h2 ω
      _ ≤ y.lev := le_self_add
  · exact ⟨⟨⟨x, hx⟩, hγ⟩⟩

/-- A surjection `ℕ → TopAbove α`. -/
noncomputable def surjTop (h : Admissible l f) (α : Ordinal.{u})
    (hα : ∃ γ, ω * α + ω ≤ γ ∧ f γ ≠ 0) : ℕ → TopAbove l (f := f) α :=
  haveI := countable_topAbove h α
  haveI := nonempty_topAbove h hα
  (exists_surjective_nat (TopAbove l (f := f) α)).choose

theorem surjective_surjTop (h : Admissible l f) (α : Ordinal.{u})
    (hα : ∃ γ, ω * α + ω ≤ γ ∧ f γ ≠ 0) : Function.Surjective (surjTop h α hα) :=
  haveI := countable_topAbove h α
  haveI := nonempty_topAbove h hα
  (exists_surjective_nat (TopAbove l (f := f) α)).choose_spec

open scoped Classical in
/-- The top a point belongs to: itself if it is a top, else the top chosen for the filler. -/
noncomputable def owner (h : Admissible l f) (x : Pt f) : Top l f :=
  if hx : IsFiller l x then
    (surjTop h x.blk hx.2.2.1 (Nat.count (L f x.blk) x.off - 1).unpair.1).1
  else ⟨x, hx⟩

theorem owner_of_not_isFiller (h : Admissible l f) {x : Pt f} (hx : ¬ IsFiller l x) :
    owner h x = ⟨x, hx⟩ := by
  simp only [owner, hx, dite_false]

open scoped Classical in
theorem owner_of_isFiller (h : Admissible l f) {x : Pt f} (hx : IsFiller l x) :
    owner h x = (surjTop h x.blk hx.2.2.1 (Nat.count (L f x.blk) x.off - 1).unpair.1).1 := by
  simp only [owner, hx, dite_true]

theorem lev_lt_owner (h : Admissible l f) {x : Pt f} (hx : IsFiller l x) :
    x.lev < (owner h x).1.lev := by
  rw [owner_of_isFiller h hx]
  exact (omega0_mul_add_natCast_lt _ _).trans_le (surjTop h x.blk hx.2.2.1 _).2

theorem lev_le_owner (h : Admissible l f) (x : Pt f) : x.lev ≤ (owner h x).1.lev := by
  by_cases hx : IsFiller l x
  · exact (lev_lt_owner h hx).le
  · rw [owner_of_not_isFiller h hx]

/-- The filler levels of a top. -/
def fillers (h : Admissible l f) (t : Top l f) : Set Ordinal.{u} :=
  {γ | ∃ x : Pt f, IsFiller l x ∧ x.lev = γ ∧ owner h x = t}

theorem fillers_subset (h : Admissible l f) (t : Top l f) : fillers h t ⊆ Set.Iio t.1.lev := by
  rintro _ ⟨x, hx, rfl, rfl⟩
  exact lev_lt_owner h hx

theorem isTopBlock_fillers (h : Admissible l f) (t : Top l f) :
    IsTopBlock t.1.lev (fillers h t) := by
  classical
  refine ⟨fillers_subset h t, fun γ hγ => ?_⟩
  obtain ⟨n, hn⟩ := exists_natCast_eq_omega0_mul_div_add γ
  set α := γ / ω with hαdef
  have hblk : ω * α + ω ≤ t.1.lev := by rwa [hn, omega0_mul_add_natCast_add_omega0] at hγ
  have hfull : ω * α + ω ≤ l := hblk.trans (t.1.lev_lt h).le
  have habove : ∃ γ, ω * α + ω ≤ γ ∧ f γ ≠ 0 := ⟨t.1.lev, hblk, t.1.ne_zero⟩
  have hinf := infinite_L h hfull
  obtain ⟨a, ha⟩ := surjective_surjTop h α habove ⟨t, hblk⟩
  -- the filler with rank `pair a b + 1`
  have key : ∀ b : ℕ, ∃ x : Pt f, IsFiller l x ∧ x.blk = α ∧
      x.off = Nat.nth (L f α) (Nat.pair a b + 1) ∧ owner h x = t := by
    intro b
    let x : Pt f := ⟨α, Nat.nth (L f α) (Nat.pair a b + 1), 0, by
      rw [Nat.cast_zero]; exact pos_iff_ne_zero.2 (Nat.nth_mem_of_infinite hinf _)⟩
    have hc : Nat.count (L f α) x.off = Nat.pair a b + 1 := Nat.count_nth_of_infinite hinf _
    have hx : IsFiller l x := ⟨rfl, hfull, habove, by rw [hc]; exact Nat.succ_ne_zero _⟩
    refine ⟨x, hx, rfl, rfl, ?_⟩
    rw [owner_of_isFiller h hx]
    have : (Nat.count (L f x.blk) x.off - 1).unpair.1 = a := by
      change (Nat.count (L f α) x.off - 1).unpair.1 = a
      rw [hc, Nat.add_sub_cancel, Nat.unpair_pair]
    rw [this]
    exact congrArg Subtype.val ha
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨x, hx, hb, ho, hown⟩ := key (M + n)
  have hle : M + n < x.off := by
    rw [ho]
    exact (Nat.lt_succ_of_le (Nat.right_le_pair a (M + n))).trans_le
      ((Nat.nth_strictMono hinf).id_le _)
  refine ⟨x.off - n, ⟨x, hx, ?_, hown⟩, by omega⟩
  rw [Pt.lev, hb, hn, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]

/-! ### Counting -/

/-- The points at level `γ` map bijectively onto the tops whose block contains `γ`. -/
theorem bijective_owner_fiber (h : Admissible l f) (γ : Ordinal.{u}) :
    Function.Bijective (fun x : {x : Pt f // x.lev = γ} =>
      (⟨owner h x.1, by
        by_cases hx : IsFiller l x.1
        · exact Set.mem_insert_of_mem _ ⟨x.1, hx, x.2, rfl⟩
        · rw [owner_of_not_isFiller h hx]; exact x.2.symm ▸ Set.mem_insert _ _⟩ :
        {t : Top l f // γ ∈ insert t.1.lev (fillers h t)})) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Subtype.mk.injEq] at hxy
    have hlev : x.lev = y.lev := hx.trans hy.symm
    by_cases hfx : IsFiller l x <;> by_cases hfy : IsFiller l y
    · exact Subtype.ext (Pt.eq_of_lev_eq hlev (hfx.1.trans hfy.1.symm))
    · have := lev_lt_owner h hfx
      rw [hxy, owner_of_not_isFiller h hfy] at this
      exact absurd hlev this.ne
    · have := lev_lt_owner h hfy
      rw [← hxy, owner_of_not_isFiller h hfx] at this
      exact absurd hlev.symm this.ne
    · rw [owner_of_not_isFiller h hfx, owner_of_not_isFiller h hfy] at hxy
      exact Subtype.ext (Subtype.mk.inj hxy)
  · rintro ⟨t, ht⟩
    rcases ht with ht | ⟨x, hx, hxγ, hxt⟩
    · exact ⟨⟨t.1, ht.symm⟩, Subtype.ext (owner_of_not_isFiller h t.2)⟩
    · exact ⟨⟨x, hxγ⟩, Subtype.ext hxt⟩

/-- The points at level `γ` are the copies `k < f γ`. -/
theorem bijective_copy_fiber (γ : Ordinal.{u}) :
    Function.Bijective (fun x : {x : Pt f // x.lev = γ} =>
      (⟨x.1.copy, by
        have h1 := x.1.lt; have h2 := x.2; rw [Pt.lev] at h2; rwa [h2] at h1⟩ :
        {k : ℕ // (k : Cardinal.{u}) < f γ})) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Subtype.mk.injEq] at hxy
    exact Subtype.ext (Pt.eq_of_lev_eq (hx.trans hy.symm) hxy)
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := exists_natCast_eq_omega0_mul_div_add γ
    exact ⟨⟨⟨γ / ω, n, k, hn ▸ hk⟩, hn.symm⟩, rfl⟩

/-- A point at or above any level below `l`. -/
theorem exists_pt_ge (h : Admissible l f) {γ : Ordinal.{u}} (hγ : γ < l) :
    ∃ x : Pt f, γ ≤ x.lev := by
  by_cases hω : γ + ω ≤ l
  · obtain ⟨j, hj⟩ := (h.infinite γ hω).nonempty
    obtain ⟨x, hx⟩ := exists_pt_of_ne_zero hj
    exact ⟨x, hx ▸ le_self_add⟩
  · have hlt : l - γ < ω := sub_lt_of_lt_add (lt_of_not_ge hω) omega0_pos
    obtain ⟨n, hn⟩ := lt_omega0.1 hlt
    have hl : l = γ + n := by rw [← hn, Ordinal.add_sub_cancel_of_le hγ.le]
    cases n with
    | zero => exact absurd (hl ▸ hγ) (by simp)
    | succ m =>
      have hl' : l = (γ + m) + 1 := by rw [hl, Nat.cast_succ, add_assoc]
      obtain ⟨x, hx⟩ := exists_pt_of_ne_zero (h.ne_zero _ hl')
      exact ⟨x, hx ▸ le_self_add⟩

/-! ### The decomposition -/

/-- **Every admissible `(l, f)` is a countable sum of top blocks.** There are a countable index
type `ι : Type u`, tops `t i < l` and sets `S i` with `IsTopBlock (t i) (S i)` such that every
level `γ` lies in exactly `f γ` of the sets `insert (t i) (S i)`, and `sup_i (t i + 1) = l`. -/
theorem exists_topBlock_decomposition {l : Ordinal.{u}} {f : Ordinal.{u} → Cardinal.{u}}
    (h : Admissible l f) :
    ∃ (ι : Type u) (_ : Countable ι) (t : ι → Ordinal.{u}) (S : ι → Set Ordinal.{u}),
      (∀ i, t i < l) ∧ (∀ i, IsTopBlock (t i) (S i)) ∧
      (∀ γ, #{i : ι // γ ∈ insert (t i) (S i)} = f γ) ∧ (⨆ i, (t i + 1)) = l := by
  have := countable_pt h
  let e := equivShrink.{u} (Top l f)
  have : Countable (Shrink.{u} (Top l f)) := Countable.of_equiv _ e
  refine ⟨Shrink.{u} (Top l f), inferInstance, fun i => (e.symm i).1.lev,
    fun i => fillers h (e.symm i), fun i => (e.symm i).1.lev_lt h,
    fun i => isTopBlock_fillers h _, fun γ => ?_, ?_⟩
  · refine mk_eq_of_equiv_nat (h.le_aleph0 γ) ?_
    refine (Equiv.subtypeEquiv (q := fun t : Top l f => γ ∈ insert t.1.lev (fillers h t)) e.symm
      fun i => Iff.rfl).trans ?_
    refine (Equiv.ofBijective _ (bijective_owner_fiber h γ)).symm.trans ?_
    exact Equiv.ofBijective _ (bijective_copy_fiber γ)
  · have hbdd : BddAbove (Set.range fun i => (e.symm i).1.lev + 1) :=
      ⟨l, by rintro _ ⟨i, rfl⟩; exact Order.add_one_le_of_lt ((e.symm i).1.lev_lt h)⟩
    refine le_antisymm (ciSup_le' fun i => Order.add_one_le_of_lt ((e.symm i).1.lev_lt h)) ?_
    refine le_of_forall_lt fun γ hγ => ?_
    obtain ⟨x, hx⟩ := exists_pt_ge h hγ
    have hle : γ ≤ (e.symm (e (owner h x))).1.lev := by
      rw [Equiv.symm_apply_apply]; exact hx.trans (lev_le_owner h x)
    exact (Order.lt_add_one_iff.2 hle).trans_le (le_ciSup hbdd (e (owner h x)))

end AbelianPGroups.ZippinA
