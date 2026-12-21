/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPsTest.AxiomGate
import RAPsTest.CharacterizationRegression
import RAPsTest.EvenExtensionRegression
import RAPsTest.EvenWindowRegression
import RAPsTest.FiniteEmbeddingRegression
import RAPsTest.FiniteRadoRegression
import RAPsTest.FiniteSocleRegression
import RAPsTest.JumpKernelCounterexample
import RAPsTest.JumpMapRegression
import RAPsTest.JumpSpaceRegression
import RAPsTest.JumpWitness
import RAPsTest.KernelRoomRegression
import RAPsTest.LocalFiniteEmbeddingRegression
import RAPsTest.NonVacuityRegression
import RAPsTest.PaperClaims
import RAPsTest.SocleLiftRegression
import RAPsTest.UlmRegression

/-!
# Tests for RAPs

The library `RAPsTest` is rooted at this file, so a test module that is not imported here is
not compiled by `lake build` and cannot fail. Every module under `RAPsTest/` must appear
above. Each test module states in its docstring which definition or theorem it pins.

`RAPsTest.AxiomGate` checks that the main theorems use only the standard axioms;
`RAPsTest.PaperClaims` checks the same for every declaration tagged with a claim of the paper;
`RAPsTest.NonVacuityRegression`, `RAPsTest.JumpWitness` and
`RAPsTest.JumpKernelCounterexample` check on concrete finite groups that the hypotheses
and conditions of the main theorems are not vacuous; the other modules pin the statements
the proof is built from.
-/
