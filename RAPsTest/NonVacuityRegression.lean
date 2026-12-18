import RAPs.BackForth.Characterization

/-!
# Non-vacuity witnesses

The three public biconditionals are stated for an abstract countable reduced
abelian `p`-group. Until this file, **every** occurrence of `IsReducedPGroup` in
`Lib/` and `Test/` was a bound hypothesis and none was ever discharged, and
nothing anywhere proved `BFRel` either holds or fails at a concrete
configuration. Both sides were only ever related to each other.

That leaves two ways the theorems could have been true but empty, neither of
which grep or a green build can rule out:

* the hypothesis set could be unsatisfiable, so the theorems apply to nothing;
* `BFRel` could be identically `True`, so the left side carries no information.

These witnesses close both. They are deliberately small — the point is that they
are concrete, not that they are interesting.

`D5Example.lean` and `JumpWitness.lean` supply the complementary fact that the
jump kernel can be nonzero, which is what stops odd clause (d) collapsing to
plain room domination.
-/

namespace NonVacuityRegression

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma reduced_of {G : Type*} [AddCommGroup G] (n : ℕ) (h : ∀ x : G, 2 ^ n • x = 0) :
    IsReducedPGroup 2 G :=
  ⟨fun x => ⟨n, h x⟩, n, (ulmSubgroup_nat 2 n).trans <| eq_bot_iff.2 fun _ ⟨y, hy⟩ => hy ▸ h y⟩

/-- The ambient hypotheses are satisfiable at a nontrivial group. -/
example : IsReducedPGroup 2 (ZMod 4) := reduced_of 2 (by decide)

/-- And at one of the two groups the D-5 example is built on, so that example is
known to live inside the theorems' hypothesis class. -/
example : IsReducedPGroup 2 (ZMod 4 × ZMod 16) := reduced_of 4 (by decide)

/-- `BFRel` is not identically `True`.  `1 : ZMod 2` generates a group of order
two and `1 : ZMod 4` one of order four, so no `AddEquiv` matches the generators
and the two tuples cannot share a quantifier-free type. -/
example : ¬ BFRel 2 0 1 ![(1 : ZMod 2)] ![(1 : ZMod 4)] := by
  rw [BFRel_zero]
  rintro ⟨φ, hφ⟩
  have h := congrArg Subtype.val <| (map_nsmul φ 2 _).trans (congrArg (2 • ·) (hφ 0))
  rw [show (2 : ℕ) • (⟨_, AddSubgroup.subset_closure ⟨0, rfl⟩⟩ :
    AddSubgroup.closure (Set.range ![(1 : ZMod 2)])) = 0 from Subtype.ext (by decide),
    map_zero] at h
  revert h
  decide

end NonVacuityRegression
