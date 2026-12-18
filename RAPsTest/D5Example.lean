import RAPs.BackForth.JumpMap

/-!
# The D-5 Example, machine-checked

`AUTHORITATIVE.md` D-5 records the configuration that forces the injectivity half
of odd clause (d) to exist at all:

* `A = ZMod 4 × ZMod 32` with `ā = (2,4)`;
* `B = ZMod 4 × ZMod 16` with `b̄ = (1,2)`;
* the exhausted level `β = 2`.

There every earlier clause holds, the guard `R_{A,⟨ā⟩}(2) = 0` is active, and yet
`ḡ_2` kills the class of the anchor `c = (0,8)`.  This file checks the two facts
that make the example decisive, so that a formalization of clause (d) which does
*not* fail here would be caught.

Both marked subgroups are cyclic of order 8.  Note that the argument never needs
the isomorphism `⟨b̄⟩ → ⟨ā⟩` to be constructed: `(0,8) = 4·b̄`, so **additivity
alone** forces its image to be `4·ā = (0,16)`, which is already in the target
denominator.
-/

open Ordinal

namespace D5Example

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

/-! ### The guard is active: `R_{A,⟨ā⟩}(2) = 0` -/

set_option maxRecDepth 8000 in
/-- `P^A_2 = {(0,0), (0,16)}` lies inside `⟨ā⟩`, so the room vanishes and clause
(d)'s injectivity demand is switched on at `β = 2`. -/
theorem guard_active : Subsingleton (room 2 Ea (2 : Ordinal)) := by
  rw [room_subsingleton_iff]
  rintro _ ⟨hx2, hxU⟩
  rw [two_eq, ulmSubgroup_nat] at hxU
  obtain ⟨y, rfl⟩ := hxU
  have key : ∀ w : A, (2 : ℕ) • (2 ^ 2 : ℕ) • w = 0 →
      (2 ^ 2 : ℕ) • w = 0 ∨ (2 ^ 2 : ℕ) • w = (0, 16) := by decide
  rcases key y hx2 with h | h
  · exact h ▸ Ea.zero_mem
  · exact ⟨4, by rw [h]; decide⟩

/-! ### The source class is nonzero -/

lemma mem_num : ((0, 8) : B) ∈ jumpNum 2 Fb (2 : Ordinal) := by
  refine ⟨⟨(2, 4), ⟨2, by decide⟩, by decide⟩, ?_⟩
  rw [show Order.succ (2 : Ordinal) = ((3 : ℕ) : Ordinal) by norm_num [Order.succ_eq_add_one],
    ulmSubgroup_nat]
  exact ⟨(0, 1), by decide⟩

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

/-- **The D-5 Example, machine-checked.**  For every additive `φ : Fb →+ Ea`
sending `b̄` to `ā` and respecting the height floor, the jump map on jump
spaces at `β = 2` is **not** injective.

The class of `(0,8)` is nonzero in `S_{B,⟨b̄⟩}(2)` while its image
`φ(0,8) = 4·ā = (0,16)` lies in the target denominator.  Since the guard
`R_{A,⟨ā⟩}(2) = 0` is active (`guard_active`), this is exactly the configuration
clause (d) rules out — and exactly what a dimension comparison cannot see, since
both jump spaces here are one-dimensional. -/
theorem jumpMap_not_injective
    (φ : Fb →+ Ea)
    (hφb : (φ ⟨bbar, AddSubgroup.mem_zmultiples bbar⟩ : A) = abar)
    (hsucc : IsHeightFloorAt 2 φ (Order.succ (2 : Ordinal)))
    (hβ : IsHeightFloorAt 2 φ (2 : Ordinal)) :
    ¬ Function.Injective (jumpMap 2 φ hsucc hβ) := by
  rw [jumpMap_injective_iff]
  refine fun h => not_mem_den (h ⟨(0, 8), mem_num⟩ ?_)
  -- `(0,8) = 4·b̄`, so additivity pins the image at `4·ā = (0,16)`
  have h4 : (⟨(0, 8), jumpNum_le_self 2 Fb 2 mem_num⟩ : Fb) =
      (4 : ℕ) • ⟨bbar, AddSubgroup.mem_zmultiples bbar⟩ := Subtype.ext (by decide)
  rw [h4, map_nsmul, AddSubgroup.coe_nsmul, hφb]
  -- `(0,16) = 2·(0,8)` with `(0,8) ∈ ⟨ā⟩ ∩ G^A_2`
  refine ⟨(0, 8), ⟨⟨2, by decide⟩, ?_⟩, by decide⟩
  rw [two_eq, ulmSubgroup_nat]
  exact ⟨(0, 2), by decide⟩

end D5Example
