/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Examples.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Targets: concrete test statements (the trap, the orientation test, the kernel example)

These are true statements about concrete groups that a wrong definition would make false or
unprovable. All four are proved, in `AbelianPGroups/Examples/Prufer.lean` and
`AbelianPGroups/Examples/Tests.lean`.

* `Trap` ([Sc, Section 8]; [BF, Section 1]): `ℤ(p^∞)² ≤_3 ℤ(p^∞)`
  is **false**. Proof: `≤_3` gives `(ℤ(p^∞), ∅) ≤_2 (ℤ(p^∞)², ∅)` (empty challenge), and then the
  challenge "two independent elements of order `p`" in `ℤ(p^∞)²` has no answer in `ℤ(p^∞)`, whose
  socle has `p` elements. Needed: `bfRel_iff_of_ne_zero` (twice, or `bfRel_add_one_iff`),
  then `BFRel.qfEquiv` (or `BFRel.mono`) to pass from `(ℤ(p^∞)², d̄) ≤_1 (ℤ(p^∞), c̄)` to `≤_0`,
  and `bfRel_zero_iff`.
* `TrapOrientation`: `ℤ(p^∞)² ≤_1 ℤ(p^∞)` is **true** and
  `ℤ(p^∞) ≤_1 ℤ(p^∞)²` is **false**. This is the test that pins the orientation of `BFRel`:
  `Trap` and the `¬ BFRel` conjunct of `KernelExample` are false in both orientations, so a `BFRel`
  with its sides swapped would still prove them, but it would not prove `TrapOrientation`.
* `PruferSocle` : `dim P_β(ℤ(p^∞)) = 1` for every `β`, and `ℤ(p^∞)` is divisible.
* `KernelExample` ([BF, Example 2.1]): `A = B = ℤ(p^∞) ⊕ ℤ/p`, `ā = (c₂, 0)`,
  `b̄ = (c₂, 1)` (i.e. `e + c₂`), level 1. The relation is false, and clause 1(d) of Theorem W fails
  at `β = 1` through the kernel term alone: both rooms are `0` and `dim ker ḡ_1 = 1`. This pins the
  orientation and the meaning of `tupleJumpKerDim` (not of `BFRel`: the relation is false in both
  orientations; see `TrapOrientation`).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- **The trap**: `ℤ(p^∞)² ≤_3 ℤ(p^∞)` is false. Proved as `trap` in `Examples/Tests.lean`. -/
@[nolint unusedArguments]
def Trap (p : ℕ) [Fact p.Prime] : Prop :=
  ¬ BFRel 3 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p)

/-- **Orientation test for `BFRel`**. `BFRel γ a b` is `(A, ā) ≤_γ (B, b̄)`:
challenges are tuples in the right-hand group `B`, answers in the left-hand group `A`.

* `BFRel 1 (∅ : ℤ(p^∞)²) (∅ : ℤ(p^∞))` holds: a challenge `d̄` in `ℤ(p^∞)` is answered by
  `(dᵢ, 0)` in `ℤ(p^∞)²`, which has the same quantifier-free type.
* `BFRel 1 (∅ : ℤ(p^∞)) (∅ : ℤ(p^∞)²)` fails: the challenge `(c_1, 0), (0, c_1)` in `ℤ(p^∞)²`
  (two independent elements of order `p`) has no answer in `ℤ(p^∞)`, whose socle is cyclic.

A `BFRel` with its two sides swapped makes both conjuncts false, so this target pins the
orientation. (`Trap` does not: it is false in both orientations.)
Proved as `trapOrientation` in `Examples/Tests.lean`. -/
@[nolint unusedArguments]
def TrapOrientation (p : ℕ) [Fact p.Prime] : Prop :=
  BFRel 1 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) ∧
    ¬ BFRel 1 (Fin.elim0 : Fin 0 → Prufer p) (Fin.elim0 : Fin 0 → Prufer p × Prufer p)

/-- `ℤ(p^∞)` is divisible, with `dim P_β = 1` at every level.
Proved as `pruferSocle` in `Examples/Prufer.lean`. -/
@[nolint unusedArguments]
def PruferSocle (p : ℕ) [Fact p.Prime] : Prop :=
  divisiblePart p (Prufer p) = ⊤ ∧ divisibleRank p (Prufer p) = 1 ∧
    ∀ β : Ordinal.{0}, socleDim p (Prufer p) β = 1

/-- **Example 2.1** of [BF] (false only through the kernel term).
Proved as `kernelExample` in `Examples/Tests.lean`. -/
def KernelExample (p : ℕ) [Fact p.Prime] : Prop :=
  let a : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 0)]
  let b : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 1)]
  ¬ BFRel 1 a b ∧ QFEquiv a b ∧
    roomDim p (tupleSpan b) 1 = 0 ∧ roomDim p (tupleSpan a) 1 = 0 ∧
    tupleJumpKerDim p a b 1 = 1

end AbelianPGroups.Targets
