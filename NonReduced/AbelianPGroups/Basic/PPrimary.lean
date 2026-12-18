/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.ULift

/-!
# Abelian `p`-groups: the standing hypothesis

The whole library is about abelian groups in which every element is killed by a power of a fixed
prime `p`. Mathlib states this in three equivalent ways and has no additive `IsPGroup`:

* `∀ x : G, ∃ k : ℕ, p ^ k • x = 0`;
* `AddCommGroup.primaryComponent G p = ⊤` (membership is definitionally the line above);
* `IsPGroup p (Multiplicative G)`.

We wrap the first in a small `Prop`-valued class, `IsPPrimary p G`, because the hypothesis appears
in almost every lemma and has to pass to subgroups, quotients and products by instance search. The
bridge lemmas to the two Mathlib forms are proved here.

The prime is a separate `[Fact p.Prime]` argument, as in Mathlib; the class itself does not need it.

Reference: [BF, Section 1, Conventions] ("All groups are countable Abelian `p`-groups, not
assumed reduced"); [M, Section 2].

## Main definitions
* `AbelianPGroups.IsPPrimary p G`

## Main results
* `isPPrimary_iff_primaryComponent_eq_top`, `isPPrimary_iff_isPGroup_multiplicative`
* instances for `AddSubgroup`s, quotients, binary products, `ULift`, finite `Pi` types,
  `DirectSum`, `ZMod (p ^ k)`, `ZMod p` and `PUnit`; transfer along `≃+` (`IsPPrimary.of_addEquiv`);
  `IsPPrimary.isAddTorsion`, and its `[Fact p.Prime]` form `isAddTorsion_of_isPPrimary`
-/

universe u v

namespace AbelianPGroups

/-- `G` is an abelian `p`-group (a `p`-primary abelian group): every element is killed by some
power of `p`. No reducedness, no countability, no finiteness is assumed. Degenerate cases: the
trivial group is `p`-primary for every `p`; for `p = 1` only the trivial group is; for `p = 0`
**every** group is (take `k = 1`, since `0 ^ 1 • x = 0`). So `IsPPrimary p G` alone says nothing
for `p = 0`: every statement of the library also takes `[Fact p.Prime]`, and so must yours. -/
class IsPPrimary (p : ℕ) (G : Type u) [AddCommGroup G] : Prop where
  /-- Every element is killed by a power of `p`. -/
  exists_pow_nsmul_eq_zero : ∀ x : G, ∃ k : ℕ, p ^ k • x = 0

variable {p : ℕ} {G : Type u} [AddCommGroup G]

theorem isPPrimary_iff : IsPPrimary p G ↔ ∀ x : G, ∃ k : ℕ, p ^ k • x = 0 :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

/-- Bridge to Mathlib's primary component. -/
theorem isPPrimary_iff_primaryComponent_eq_top :
    IsPPrimary p G ↔ AddCommGroup.primaryComponent G p = ⊤ := by
  rw [isPPrimary_iff, eq_top_iff]
  exact ⟨fun h x _ => h x, fun h x => h (AddSubgroup.mem_top x)⟩

/-- Bridge to Mathlib's (multiplicative) `IsPGroup`. -/
theorem isPPrimary_iff_isPGroup_multiplicative :
    IsPPrimary p G ↔ IsPGroup p (Multiplicative G) := by
  rw [isPPrimary_iff]
  refine ⟨fun h g => (h g.toAdd).imp fun k hk => ?_, fun h x => (h (.ofAdd x)).imp fun k hk => ?_⟩
  · rw [← ofAdd_toAdd g, ← ofAdd_nsmul, hk, ofAdd_zero]
  · simpa only [toAdd_pow, toAdd_ofAdd, toAdd_one] using congrArg Multiplicative.toAdd hk

/-- `p`-primary elements are closed under addition (used for the `DirectSum` instance); no
hypothesis on `G`. -/
theorem pow_add_nsmul_add_eq_zero {x y : G} {k l : ℕ} (hx : p ^ k • x = 0)
    (hy : p ^ l • y = 0) : p ^ (k + l) • (x + y) = 0 := by
  rw [nsmul_add, pow_add, mul_nsmul, hx, nsmul_zero, zero_add, mul_comm, mul_nsmul, hy,
    nsmul_zero]

namespace IsPPrimary

variable [IsPPrimary p G]

theorem exists_pow (x : G) : ∃ k : ℕ, p ^ k • x = 0 := exists_pow_nsmul_eq_zero x

/-- A `p`-primary group is torsion (when `p ≠ 0`). -/
theorem isAddTorsion (hp : p ≠ 0) : IsAddTorsion G := by
  intro x
  obtain ⟨k, hk⟩ := exists_pow (p := p) x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ k, by positivity, hk⟩

/-- Subgroups of a `p`-primary group are `p`-primary. -/
instance addSubgroup (H : AddSubgroup G) : IsPPrimary p H where
  exists_pow_nsmul_eq_zero x := by
    obtain ⟨k, hk⟩ := exists_pow (p := p) (x : G)
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-- Products of two `p`-primary groups are `p`-primary. -/
instance prod {H : Type v} [AddCommGroup H] [IsPPrimary p H] : IsPPrimary p (G × H) where
  exists_pow_nsmul_eq_zero x := by
    obtain ⟨k, hk⟩ := exists_pow (p := p) x.1
    obtain ⟨l, hl⟩ := exists_pow (p := p) x.2
    refine ⟨k + l, Prod.ext ?_ ?_⟩
    · simp [pow_add, mul_nsmul, hk]
    · simp [add_comm k l, pow_add, mul_nsmul, hl]

/-- Quotients of a `p`-primary group are `p`-primary. -/
instance quotient (H : AddSubgroup G) : IsPPrimary p (G ⧸ H) where
  exists_pow_nsmul_eq_zero x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := exists_pow (p := p) x
      exact ⟨k, by rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]⟩

end IsPPrimary

/-- A `p`-group is torsion (the `[Fact p.Prime]` form of `IsPPrimary.isAddTorsion`). -/
theorem isAddTorsion_of_isPPrimary [Fact p.Prime] [IsPPrimary p G] : IsAddTorsion G :=
  IsPPrimary.isAddTorsion (Fact.out : p.Prime).ne_zero

/-- `ZMod (p ^ k)` is `p`-primary. -/
instance isPPrimary_zmod_pow (p k : ℕ) : IsPPrimary p (ZMod (p ^ k)) where
  exists_pow_nsmul_eq_zero x := ⟨k, by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

/-- `ZMod p` is `p`-primary (`ZMod p` does not unify with `ZMod (p ^ ?k)`, so
`isPPrimary_zmod_pow` does not cover it). -/
instance isPPrimary_zmod (p : ℕ) : IsPPrimary p (ZMod p) where
  exists_pow_nsmul_eq_zero x := ⟨1, by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

/-- The trivial group is `p`-primary (stated with a `[Fact p.Prime]` argument). -/
instance [Fact p.Prime] : IsPPrimary p (PUnit.{u + 1}) where
  exists_pow_nsmul_eq_zero _ := ⟨0, Subsingleton.elim _ _⟩

/-- Transfer along an additive isomorphism (not an instance: `H` is not determined by `G`). -/
theorem IsPPrimary.of_addEquiv {H : Type v} [AddCommGroup H] [IsPPrimary p G] (e : G ≃+ H) :
    IsPPrimary p H where
  exists_pow_nsmul_eq_zero y := by
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) (e.symm y)
    exact ⟨k, by simpa using congrArg e hk⟩

theorem isPPrimary_congr {H : Type v} [AddCommGroup H] (e : G ≃+ H) :
    IsPPrimary p G ↔ IsPPrimary p H :=
  ⟨fun _ => IsPPrimary.of_addEquiv e, fun _ => IsPPrimary.of_addEquiv e.symm⟩

/-- `ULift` of a `p`-primary group is `p`-primary (for moving a group to a higher universe). -/
instance IsPPrimary.ulift [IsPPrimary p G] : IsPPrimary p (ULift.{v} G) :=
  IsPPrimary.of_addEquiv AddEquiv.ulift.symm

/-- Finite products of `p`-primary groups are `p`-primary. -/
instance IsPPrimary.pi {ι : Type v} [Finite ι] {H : ι → Type u} [∀ i, AddCommGroup (H i)]
    [∀ i, IsPPrimary p (H i)] : IsPPrimary p (∀ i, H i) where
  exists_pow_nsmul_eq_zero x := by
    classical
    have := Fintype.ofFinite ι
    choose k hk using fun i => IsPPrimary.exists_pow (p := p) (x i)
    refine ⟨Finset.univ.sup k, funext fun i => ?_⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ i))
    simp only [Pi.smul_apply, Pi.zero_apply, hj, pow_add, mul_nsmul, hk i, smul_zero]

/-- Direct sums (of any family) of `p`-primary groups are `p`-primary. -/
instance IsPPrimary.directSum {ι : Type v} {H : ι → Type u} [∀ i, AddCommGroup (H i)]
    [∀ i, IsPPrimary p (H i)] : IsPPrimary p (DirectSum ι H) where
  exists_pow_nsmul_eq_zero x := by
    classical
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, nsmul_zero _⟩
    | of i y =>
      obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) y
      exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, pow_add_nsmul_add_eq_zero hk hl⟩

end AbelianPGroups
