/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Characterization
import Ulm.Theorem

/-!
# Axioms of the main theorems

This file pins the axioms that the main theorems depend on. For each of the three
characterization theorems, the rank-indexed packages `algBFCharacterizationAtRank`,
`algBFNecessityAtRank`, `algBFSufficiencyAtRank`, and Ulm's theorem with its two directions,
`#print axioms` must report exactly Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`. A `sorry` anywhere in the transitive proof (which
appears as `sorryAx`), a new `axiom`, or a use of `native_decide` (which adds an axiom
trusting the compiler) makes this file fail to compile. Searching the source text cannot see a
gap hidden in a dependency; the kernel's axiom list can.
-/

/-- info: 'bf_odd_iff_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bf_odd_iff_algebraic

/-- info: 'bf_even_iff_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bf_even_iff_algebraic

/-- info: 'bf_limit_iff_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bf_limit_iff_algebraic

/-- info: 'algBFCharacterizationAtRank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms algBFCharacterizationAtRank

/-- info: 'algBFNecessityAtRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms algBFNecessityAtRank

/-- info: 'algBFSufficiencyAtRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms algBFSufficiencyAtRank

/-! ### Ulm's theorem

The characterization rests on Ulm's theorem, so it is checked the same way. Both directions
are checked separately as well as the biconditional. -/

/-- info: 'ulm_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ulm_theorem

/-- info: 'ulm_invariants_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ulm_invariants_of_iso

/-- info: 'iso_of_ulm_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iso_of_ulm_invariants
