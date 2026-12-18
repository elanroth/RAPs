/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpSpace

/-!
# Room, jump space and the relative root lemma

This file pins distinctions in the definitions of `RAPs.BackForth.JumpSpace` that are easy
to collapse by mistake:

* the room, the marked-graded quotient and the Hill quotient are three different quotients
  of `P_β`, with denominators ordered
  `E ∩ P_β ≤ P_{β+1} + (E ∩ P_β) ≤ (E + G_{β+1}) ∩ P_β`;
* the jump space is a vector space over `ZMod p` although its numerator `pE ∩ G_{β+1}` need
  not consist of elements of order `p`;
* the room of `E` vanishes iff `P_β ≤ E`, while the Hill quotient vanishes iff
  `P_β ≤ E + G_{β+1}`; the exact relative root lemma reads off the second.

The test fails if two of these quotients are identified or if the statements are changed.
-/

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- The room denominator `E ∩ P_β` is contained in the marked-graded denominator
`P_{β+1} + (E ∩ P_β)`. With `markedGradedSubmodule_le_hillSubmodule` this orders all three
denominators. -/
example (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomSubmodule p E β ≤ markedGradedSubmodule p E β :=
  fun _ hx => AddSubgroup.mem_sup_right hx

/-- The room denominator is contained in the Hill denominator `(E + G_{β+1}) ∩ P_β`. -/
example (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomSubmodule p E β ≤ hillSubmodule p E β :=
  fun _ hx => markedGradedSubmodule_le_hillSubmodule p E β (AddSubgroup.mem_sup_right hx)

/-- Multiplication by `p` carries the jump-space numerator into its denominator. This is
what makes `jumpSpace` a vector space over `ZMod p`, and it is the step that fails if the
numerator is mistaken for a subgroup of the socle. -/
example (E : AddSubgroup G) (β : Ordinal.{0}) {c : G}
    (hc : c ∈ pImage p E) (hc' : c ∈ ulmSubgroup p (Order.succ β)) :
    p • c ∈ pImage p (E ⊓ ulmSubgroup p β) :=
  smul_mem_jumpDen p E β ⟨hc, hc'⟩

/-- The room of `E` is zero iff `P_β ≤ E`; the Hill quotient is zero iff
`P_β ≤ E + G_{β+1}`. Pinning both keeps the two from being conflated. -/
example (E : AddSubgroup G) (β : Ordinal.{0}) :
    (roomSubmodule p E β = ⊤ ↔ pSocleAt p β (G := G) ≤ E) ∧
      (hillSubmodule p E β = ⊤ ↔
        pSocleAt p β (G := G) ≤ E ⊔ ulmSubgroup p (Order.succ β)) :=
  ⟨roomSubmodule_eq_top_iff p E β, hillSubmodule_eq_top_iff p E β⟩

/-- An element `w` of height exactly `β` (`w ∈ G_β`, `w ∉ G_{β+1}`) is proper with
respect to `E` iff `w ∉ E + G_{β+1}`. The hypothesis `w ∉ G_{β+1}` is needed: it turns
"height at least `β`" into "height exactly `β`". -/
example (E : AddSubgroup G) (w : G) (β : Ordinal.{0})
    (hw : w ∈ ulmSubgroup p β (G := G))
    (hws : w ∉ ulmSubgroup p (Order.succ β) (G := G))
    (hprop : IsProper p E w) :
    w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := G) :=
  (isProper_iff_notMem_sup p E w β hw hws).mp hprop
