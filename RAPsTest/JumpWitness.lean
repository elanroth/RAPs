/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpMap

/-!
# A jump map that is never injective

This file computes jump spaces in a concrete pair of finite groups where every map of the
marked subgroups satisfying the height floor, including an isomorphism, has a non-injective
jump map (`every_jumpMap_not_injective`). It guards against a construction of `jumpMap` (or
of `jumpSpace`) that makes the jump map injective automatically, for instance by building it
as an equivalence; then the injectivity demanded by the odd condition would be vacuous.

Take `p = 2` and `β = 1`, with

* `B = ZMod 2 × ZMod 8` and `F = ⟨(1, 2)⟩`;
* `A = ZMod 8` and `E = ⟨2⟩`.

The generator `(1, 2)` of `F` has height `0`, while `2 • (1, 2) = (0, 4)` has height `2`.
This jump in height makes `S_1(B, F)` nonzero. On the other side `E ≤ 2 • A = p^1 A`, so
`S_1(A, E)` is zero by `jumpSpace_subsingleton_of_le`, and no map from the first to the
second is injective.
-/

open Ordinal

namespace JumpWitness

abbrev B := ZMod 2 × ZMod 8
abbrev A := ZMod 8

/-- The jumping generator of the source marked subgroup. -/
def f : B := (1, 2)

/-- The source marked subgroup `F = ⟨(1,2)⟩`. -/
def F : AddSubgroup B := AddSubgroup.zmultiples f

/-- The target marked subgroup `E = ⟨2⟩ ≤ ZMod 8`. -/
def E : AddSubgroup A := AddSubgroup.zmultiples (2 : ZMod 8)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### The target jump space collapses -/

/-- `E = ⟨2⟩` lies inside `p^1 A = 2 • (ZMod 8)`. -/
lemma E_le : E ≤ ulmSubgroup 2 (1 : Ordinal) (G := A) := by
  rintro _ ⟨k, rfl⟩
  rw [show ((1 : Ordinal)) = ((1 : ℕ) : Ordinal) by simp, ulmSubgroup_nat]
  exact ⟨k • 1, by rw [smul_comm]; simp⟩

/-- Hence `S_1(A, E) = 0`. -/
theorem target_subsingleton : Subsingleton (jumpSpace 2 E (1 : Ordinal)) :=
  jumpSpace_subsingleton_of_le 2 E 1 E_le

/-! ### The source jump space does not -/

/-- `(0,4)` is in the numerator: it is `2 • (1,2)` with `(1,2) ∈ F`, and it has
height at least `2` because `(0,4) = 4 • (0,1)`. -/
lemma mem_num : ((0, 4) : B) ∈ jumpNum 2 F (1 : Ordinal) := by
  refine ⟨⟨f, AddSubgroup.mem_zmultiples f, by decide⟩, ?_⟩
  rw [show Order.succ (1 : Ordinal) = ((2 : ℕ) : Ordinal) by norm_num [Order.succ_eq_add_one],
    ulmSubgroup_nat]
  exact ⟨(0, 1), by decide⟩

/-- `(0,4)` is **not** in the denominator.

Any `y ∈ F ∩ p^1 B` has first coordinate `0`, because `p^1 B = 2 • B` kills the
`ZMod 2` factor; writing `y = k • (1,2)` this forces `k` even, and then
`2 • y = (0, 4k) = 0`. So the denominator is trivial while the numerator is not. -/
lemma not_mem_den : ((0, 4) : B) ∉ jumpDen 2 F (1 : Ordinal) := by
  rintro ⟨_, ⟨⟨k, rfl⟩, hz⟩, hy⟩
  rw [show ((1 : Ordinal)) = ((1 : ℕ) : Ordinal) by simp, ulmSubgroup_nat] at hz
  obtain ⟨z, hz⟩ := hz
  -- Write `y = k • (1,2)` through `t = (k : ZMod 8)`; then check all `t` and `z`.
  have key : ∀ t : ZMod 8, ∀ z : B, (2 ^ 1 : ℕ) • z = (t.cast, 2 * t) →
      (2 : ℕ) • ((t.cast, 2 * t) : B) ≠ (0, 4) := by decide
  have e : k • f = (((k : ZMod 8).cast : ZMod 2), 2 * (k : ZMod 8)) := by
    simp [f, ZMod.cast_intCast (show 2 ∣ 8 by norm_num), mul_comm]
  exact key _ z (hz.trans e) (by rwa [← e])

/-- Therefore `S_1(B, F)` is not zero. -/
theorem source_not_subsingleton :
    ¬ Subsingleton (jumpSpace 2 F (1 : Ordinal)) := fun _ =>
  not_mem_den <| (QuotientAddGroup.eq_zero_iff (N := jumpDenIn 2 F 1) ⟨_, mem_num⟩).mp <|
    Subsingleton.elim _ _

/-! ### The conclusion -/

/-- Every map `F → E` satisfying the height floor induces a non-injective jump map at
`β = 1`, including the isomorphism `(1,2) ↦ 2`. So injectivity of the jump map is a
condition on the configuration, not a property of the construction. -/
theorem every_jumpMap_not_injective
    (φ : F →+ E)
    (hsucc : IsHeightFloorAt 2 φ (Order.succ (1 : Ordinal)))
    (hβ : IsHeightFloorAt 2 φ (1 : Ordinal)) :
    ¬ Function.Injective (jumpMap 2 φ hsucc hβ) :=
  jumpMap_not_injective_of_target_subsingleton 2 φ hsucc hβ
    target_subsingleton source_not_subsingleton

end JumpWitness
