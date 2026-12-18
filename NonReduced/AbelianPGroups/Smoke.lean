/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.GroupTheory.Torsion
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Smoke test for the toolchain and the Mathlib cache. Not part of the library. -/

example (G : Type*) [AddCommGroup G] (x : G) : (2 : ℕ) • x = x + x := two_nsmul x
#check @Ordinal.omega0
