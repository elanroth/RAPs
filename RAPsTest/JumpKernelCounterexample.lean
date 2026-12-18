/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpMap

/-!
# A jump map with nonzero kernel between jump spaces of equal dimension

This file guards the odd condition against being weakened to a comparison of dimensions.
Take `p = 2`, `β = 2` and

* `A = ZMod 4 × ZMod 32` with `ā = (2, 4)` and `E = ⟨ā⟩`;
* `B = ZMod 4 × ZMod 16` with `b̄ = (1, 2)` and `F = ⟨b̄⟩`.

Both marked subgroups are cyclic of order 8. The room `R_2(A, E)` is zero
(`targetRoom_subsingleton`), and both jump spaces `S_2(B, F)` and `S_2(A, E)` have dimension
one, yet every homomorphism `φ : F → E` with `φ b̄ = ā` satisfying the height floor induces a
jump map `ḡ_2` that kills the class of `(0, 8)` (`jumpMap_not_injective`). So the room–kernel budget
`dim R_2(B, F) + dim ker ḡ_2 ≤ dim R_2(A, E)` fails, while the comparisons
`dim R_2(B, F) ≤ dim R_2(A, E)` (both are zero) and `dim S_2(B, F) ≤ dim S_2(A, E)` hold. The
test fails if the jump map or the jump spaces are changed so that this kernel disappears.

No isomorphism `F → E` has to be constructed: `(0, 8) = 4 • b̄`, so additivity alone forces
its image to be `4 • ā = (0, 16)`, which lies in the denominator of `S_2(A, E)`.
-/

open Ordinal

namespace JumpKernelCounterexample

abbrev B := ZMod 4 × ZMod 16
abbrev A := ZMod 4 × ZMod 32

/-- The marked element of `B`. -/
def bbar : B := (1, 2)
/-- The marked element of `A`. -/
def abar : A := (2, 4)

/-- `⟨b̄⟩ ≤ B`, cyclic of order 8. -/
def Fb : AddSubgroup B := AddSubgroup.zmultiples bbar
/-- `⟨ā⟩ ≤ A`, cyclic of order 8. -/
def Ea : AddSubgroup A := AddSubgroup.zmultiples abar

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma two_eq : ((2 : Ordinal)) = ((2 : ℕ) : Ordinal) := by simp

/-! ### The target room vanishes: `R_2(A, ⟨ā⟩) = 0` -/

/-- `P_2(A) = {(0,0), (0,16)}` lies inside `⟨ā⟩`, so the room `R_2(A, ⟨ā⟩)` vanishes and
the room–kernel budget at `β = 2` demands an injective jump map. -/
theorem targetRoom_subsingleton : Subsingleton (room 2 Ea (2 : Ordinal)) := by
  rw [room_subsingleton_iff]
  rintro _ ⟨hx2, hxU⟩
  rw [two_eq, ulmSubgroup_nat] at hxU
  obtain ⟨y, rfl⟩ := hxU
  have key : ∀ w : A, (2 : ℕ) • (2 ^ 2 : ℕ) • w = 0 →
      (2 ^ 2 : ℕ) • w = 0 ∨ (2 ^ 2 : ℕ) • w = (0, 16) := by decide +kernel
  rcases key y hx2 with h | h
  · exact h ▸ Ea.zero_mem
  · exact ⟨4, by rw [h]; decide⟩

/-! ### The source class is nonzero -/

/-- `(0,8) = 2 • (2,4)` with `(2,4) = 2 • b̄ ∈ ⟨b̄⟩`, and `(0,8) = 8 • (0,1)` has height at
least `3`. -/
lemma mem_num : ((0, 8) : B) ∈ jumpNum 2 Fb (2 : Ordinal) := by
  refine ⟨⟨(2, 4), ⟨2, by decide⟩, by decide⟩, ?_⟩
  rw [show Order.succ (2 : Ordinal) = ((3 : ℕ) : Ordinal) by norm_num [Order.succ_eq_add_one],
    ulmSubgroup_nat]
  exact ⟨(0, 1), by decide⟩

/-- `(0,8)` is not `2 • y` for any `y ∈ ⟨b̄⟩ ∩ p^2 B`. -/
lemma not_mem_den : ((0, 8) : B) ∉ jumpDen 2 Fb (2 : Ordinal) := by
  rintro ⟨_, ⟨⟨k, rfl⟩, hz⟩, hy⟩
  rw [two_eq, ulmSubgroup_nat] at hz
  obtain ⟨z, hz⟩ := hz
  -- Write `y = k • b̄` through `t = (k : ZMod 16)`; then check all `t` and `z`.
  have key : ∀ t : ZMod 16, ∀ z : B, (2 ^ 2 : ℕ) • z = (t.cast, 2 * t) →
      (2 : ℕ) • ((t.cast, 2 * t) : B) ≠ (0, 8) := by decide
  have e : k • bbar = (((k : ZMod 16).cast : ZMod 4), 2 * (k : ZMod 16)) := by
    simp [bbar, ZMod.cast_intCast (show 4 ∣ 16 by norm_num), mul_comm]
  exact key _ z (hz.trans e) (by rwa [← e])

/-! ### The conclusion -/

/-- For every homomorphism `φ : ⟨b̄⟩ → ⟨ā⟩` sending `b̄` to `ā` and satisfying the height
floor at `2` and `3`, the jump map `ḡ_2 : S_2(B, ⟨b̄⟩) → S_2(A, ⟨ā⟩)` is not injective: the
class of `(0,8)` is nonzero, while its image `φ(0,8) = 4 • ā = (0,16)` lies in the target
denominator. With `R_2(A, ⟨ā⟩) = 0` (`targetRoom_subsingleton`) this violates the room–kernel
budget. -/
theorem jumpMap_not_injective
    (φ : Fb →+ Ea)
    (hφb : (φ ⟨bbar, AddSubgroup.mem_zmultiples bbar⟩ : A) = abar)
    (hsucc : IsHeightFloorAt 2 φ (Order.succ (2 : Ordinal)))
    (hβ : IsHeightFloorAt 2 φ (2 : Ordinal)) :
    ¬ Function.Injective (jumpMap 2 φ hsucc hβ) := by
  rw [jumpMap_injective_iff]
  refine fun h => not_mem_den (h ⟨(0, 8), mem_num⟩ ?_)
  -- `(0,8) = 4 • b̄`, so additivity pins the image at `4 • ā = (0,16)`
  have h4 : (⟨(0, 8), jumpNum_le_self 2 Fb 2 mem_num⟩ : Fb) =
      (4 : ℕ) • ⟨bbar, AddSubgroup.mem_zmultiples bbar⟩ := Subtype.ext (by decide)
  rw [h4, map_nsmul, AddSubgroup.coe_nsmul, hφb]
  -- `(0,16) = 2 • (0,8)` with `(0,8) ∈ ⟨ā⟩ ∩ p^2 A`
  refine ⟨(0, 8), ⟨⟨2, by decide⟩, ?_⟩, by decide⟩
  rw [two_eq, ulmSubgroup_nat]
  exact ⟨(0, 2), by decide⟩

end JumpKernelCounterexample
