/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.All

/-!
# Axioms of the main theorems

This file pins the axioms that the main theorems of the library depend on. For each of them
`#print axioms` must report exactly Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`. A `sorry` anywhere in the transitive proof (which
appears as `sorryAx`), a new `axiom`, or a use of `native_decide` makes this file fail to compile.
-/

/-- info: 'AbelianPGroups.theoremW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.theoremW

/-- info: 'AbelianPGroups.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.theoremC

/-- info: 'AbelianPGroups.classification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.classification

/-- info: 'AbelianPGroups.reducedClassification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.reducedClassification

/-- info: 'AbelianPGroups.theoremA_unconditional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.theoremA_unconditional

/-- info: 'AbelianPGroups.noSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.noSigma

/-- info: 'AbelianPGroups.successorClasses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.successorClasses

/-- info: 'AbelianPGroups.realizability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianPGroups.realizability
