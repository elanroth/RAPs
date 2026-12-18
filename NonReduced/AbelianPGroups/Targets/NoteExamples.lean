/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.Extension
import AbelianPGroups.Examples.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Targets: Examples 2.2 and 2.3 of [BF]

Each truth value below is decided in [BF] from the definition or a separating formula, without
Theorem W, and then compared with Theorem W's clauses. As Lean targets they pin the orientation of
`BFRel`, the height clauses, and the room clauses on groups that meet the divisible part. They are
proved in `AbelianPGroups/Examples/` (the positive `BFRel` claims need Lemma M or explicit
strategies). Groups and elements: `Examples/Basic.lean`; `C = Prufer p`,
`c_k = pruferGen p k`, `S = SumCyclic p`, `H_{ω+1} = HOmegaPlusOne p`, `a = hOmegaRoot p`.

Not stated: the second half of "sharpness of 1(e)" in Example 2.2 (for `α ≥ 1`, a reduced `R` of
length `θ + ω + 1` with an element of order `p` and height `θ + ω`): it is about an unspecified
group, and a statement for all such `R` is not what the example claims; and the rows quoted at
the end of Examples 2.1 and 2.3 (groups `Y_1`, `K`, `K'` described only by invariants).
-/

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- The group `A = C ⊕ H_{ω+1} ⊕ S` of Example 2.2. -/
abbrev Ex22A (p : ℕ) : Type := Prufer p × (HOmegaPlusOne p × SumCyclic p)

/-- The group `B = C ⊕ S` of Example 2.2. -/
abbrev Ex22B (p : ℕ) : Type := Prufer p × SumCyclic p

/-- **Example 2.2** of [BF] (an element of height `∞` must be matched at height `≥ θ + ω`).
`ā = a ∈ H_{ω+1} ≤ A`, `b̄ = c_1 ∈ C ≤ B`, `α = 1`.
* `(A, ā) ≤_3 (B, b̄)` is false; (a), (b*), (c), (d) of part 1 hold and (e) fails.
* At level 2 the relation is true.
* `A` is in case (O): `d_A = 1`, `λ_A = ω + 1`, `dim P^A_{ω+i}` is `2, 1, 1, …`.
* `h(a) = ω` in `H_{ω+1}`, and (sharpness of 1(e) at `α = 0`) `(H_{ω+1}, a) ≤_1 (C, c_1)`.
Proved as `example22` in `Examples/Example22.lean`. -/
def Example22 (p : ℕ) [Fact p.Prime] : Prop :=
  let a : Fin 1 → Ex22A p := ![(0, hOmegaRoot p, 0)]
  let b : Fin 1 → Ex22B p := ![(pruferGen p 1, 0)]
  ¬ BFRel 3 a b ∧ QFEquiv a b ∧
    (∀ β < ω * 1, socleDim p (Ex22A p) β = socleDim p (Ex22B p) β) ∧
    (∀ β < ω * 1, ulmDim p (Ex22B p) β = ulmDim p (Ex22A p) β) ∧
    (∀ β, ω * 1 ≤ β → β < ω * 1 + ω →
      roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β) ∧
    ¬ HeightClauseOdd p 1 a b ∧
    BFRel 2 a b ∧
    divisibleRank p (Ex22A p) = 1 ∧ reducedLength p (Ex22A p) = ω + 1 ∧
    socleDim p (Ex22A p) ω = 2 ∧ (∀ i : ℕ, 1 ≤ i → socleDim p (Ex22A p) (ω + i) = 1) ∧
    ulmHeight p (HOmegaPlusOne p) (hOmegaRoot p) = ω ∧
    BFRel 1 ![hOmegaRoot p] ![pruferGen p 1]

/-- The group `A = C ⊕ ℤ_p^{(ℵ₀)} ⊕ ℤ_{p^2}^{(ℵ₀)}` of Example 2.3. -/
abbrev Ex23A (p : ℕ) : Type :=
  Prufer p × (DirectSum ℕ (fun _ => ZMod p) × DirectSum ℕ (fun _ => ZMod (p ^ 2)))

/-- The group `B = C ⊕ ℤ_{p^2}^{(ℵ₀)}` of Example 2.3. -/
abbrev Ex23B (p : ℕ) : Type := Prufer p × DirectSum ℕ (fun _ => ZMod (p ^ 2))

/-- **Example 2.3** of [BF] (a non-isomorphic pair at an even level).
`ā = b̄ = c_1`, level `2 = 2 · 0 + 2`: the relation is true, the clauses of part 2 hold (at
`α = 0`), and `A ≇ B`.
Proved as `example23` in `Examples/Example23.lean`. -/
def Example23 (p : ℕ) [Fact p.Prime] : Prop :=
  let a : Fin 1 → Ex23A p := ![(pruferGen p 1, 0)]
  let b : Fin 1 → Ex23B p := ![(pruferGen p 1, 0)]
  BFRel 2 a b ∧ EvenClauses p 0 a b ∧ IsEmpty (Ex23A p ≃+ Ex23B p)

end AbelianPGroups.Targets
