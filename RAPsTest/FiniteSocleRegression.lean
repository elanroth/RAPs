/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.PGroups.FiniteSocle

/-!
# Finite socles

This file pins the hypotheses of the two facts about finite socles used in the even case:
a reduced `p`-group with finite socle is finite, and consequently `P_β` is infinite whenever
`β + ω ≤ λ_G`. Neither needs countability. The test fails if either statement acquires a
hypothesis (countability, finiteness of the group) or changes its conclusion.
-/

open Ordinal

universe u

/-- A reduced `p`-group with finite socle is finite; countability is not assumed. -/
example {p : ℕ} [Fact p.Prime]
    {G : Type u} [AddCommGroup G]
    (hG : IsReducedPGroup p G)
    (hP : Set.Finite (pSocle p (G := G) : Set G)) :
    Finite G :=
  finite_of_finite_pSocle p hG hP

/-- If `β + ω ≤ λ_G` then `P_β` is infinite: otherwise `p^β G` would be finite and the
length would end before `β + ω`. -/
example {p : ℕ} [Fact p.Prime]
    {G : Type u} [AddCommGroup G]
    (hG : IsReducedPGroup p G) (β : Ordinal.{0})
    (hlong : β + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0})) :
    Set.Infinite (pSocleAt p β (G := G) : Set G) :=
  infinite_pSocleAt_of_add_omega_le_ulmLength p hG β hlong
