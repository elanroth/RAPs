/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Characterization

/-!
# Non-vacuity of the main theorems

The characterization theorems are stated for abstract countable reduced abelian `p`-groups.
This file guards against two ways they could hold for trivial reasons: the hypothesis
`IsReducedPGroup` could be unsatisfiable, or `BFRel` could hold of every pair of tuples. It
discharges `IsReducedPGroup 2` for two finite groups and refutes `BFRel` at one pair of tuples.
If a change to `IsReducedPGroup` or to the base relation `BFBase` makes either fact false,
this file fails.

`RAPsTest/JumpKernelCounterexample.lean` and `RAPsTest/JumpWitness.lean` show that the jump
map can have a nonzero kernel, so the room–kernel budget of the odd condition is not
implied by its other clauses.
-/

namespace NonVacuityRegression

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A group of exponent dividing `2 ^ n` is a reduced `2`-group. -/
private lemma reduced_of {G : Type*} [AddCommGroup G] (n : ℕ) (h : ∀ x : G, 2 ^ n • x = 0) :
    IsReducedPGroup 2 G :=
  ⟨fun x => ⟨n, h x⟩, n, (ulmSubgroup_nat 2 n).trans <| eq_bot_iff.2 fun _ ⟨y, hy⟩ => hy ▸ h y⟩

/-- The hypothesis `IsReducedPGroup` is satisfiable by a nontrivial group. -/
example : IsReducedPGroup 2 (ZMod 4) := reduced_of 2 (by decide)

/-- The group `B` of `RAPsTest/JumpKernelCounterexample.lean` is reduced, so that example
lies within the hypotheses of the main theorems. -/
example : IsReducedPGroup 2 (ZMod 4 × ZMod 16) := reduced_of 4 (by decide)

/-- `BFRel` does not hold of every pair of tuples: `1 : ZMod 2` generates a group of order
two and `1 : ZMod 4` one of order four, so no isomorphism matches the generators. -/
example : ¬ BFRel 0 1 ![(1 : ZMod 2)] ![(1 : ZMod 4)] := by
  rw [bfRel_zero]
  rintro ⟨φ, hφ⟩
  have h := congrArg Subtype.val <| (map_nsmul φ 2 _).trans (congrArg (2 • ·) (hφ 0))
  rw [show (2 : ℕ) • (⟨_, AddSubgroup.subset_closure ⟨0, rfl⟩⟩ :
    AddSubgroup.closure (Set.range ![(1 : ZMod 2)])) = 0 from Subtype.ext (by decide),
    map_zero] at h
  revert h
  decide

end NonVacuityRegression
