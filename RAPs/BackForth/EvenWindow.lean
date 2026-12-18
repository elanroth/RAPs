/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpSpace

/-!
# The window clause of the even case

In the even case `γ = 2α + 2` of the main theorem, one clause compares invariants of the two
marked groups at every `β` in the window `[ω·α, ω·α + ω)`. This file defines two such
comparisons on a half-open interval `[base, cap)`, for groups `G` (left side of the relation,
marked by `E`) and `H` (right side, marked by `F`).

* `EvenWindowHillRoom`: the Hill invariants satisfy `f_β(H, F) ≤ f_β(G, E)` and the rooms
  satisfy `dim R_β(G, E) ≤ dim R_β(H, F)`. This is the window of the even condition
  `AlgBFEvenCond`, which is equivalent to the even relation (`bf_even_iff_algebraic`).
* `EvenWindowCrossed`: the Ulm invariants satisfy `f_β(H) ≤ f_β(G)`, and the marked-graded
  invariant `dim (P_β / (P_{β+1} + (E ∩ P_β)))` of `(G, E)` is at most that of `(H, F)`.
  This is the window of the strengthening
  `AlgBFEvenStrongCond`, which is sufficient for the even relation but not necessary
  (`bf_even_of_strong_algebraic`).

The two comparisons in each structure run in opposite directions, and each is stored as a
separately named field.

## Main definitions

* `EvenWindowHillRoom p base cap E F`: Hill domination and reverse room domination on
  `[base, cap)`.
* `EvenWindowCrossed p base cap E F`: Ulm domination and reverse marked-graded domination on
  `[base, cap)`.

## Main statements

* `EvenWindowHillRoom.of_eq`, `EvenWindowCrossed.of_eq`: equality of the two families of
  invariants on the interval gives the window.
-/
open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]

/-- The window of the strengthened even condition on `[base, cap)`: for every `β` in the
interval, `f_β(H) ≤ f_β(G)` for the Ulm invariants, and
`dim (P_β(G) / (P_{β+1}(G) + (E ∩ P_β))) ≤ dim (P_β(H) / (P_{β+1}(H) + (F ∩ P_β)))` for the
marked-graded invariants. Here `G`, marked by `E`, is the left side of the relation and `H`,
marked by `F`, the right side. -/
structure EvenWindowCrossed
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (base cap : Ordinal.{0}) (E : AddSubgroup G) (F : AddSubgroup H) : Prop where
  /-- The Ulm invariants of `H` are at most those of `G`. -/
  absolute : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
    ulmInvariant p β (G := H) ≤ ulmInvariant p β (G := G)
  /-- The marked-graded invariants of `(G, E)` are at most those of `(H, F)`. -/
  marked : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
    markedGradedInvariant p E β ≤ markedGradedInvariant p F β

namespace EvenWindowCrossed

/-- Equality of the Ulm invariants and of the marked-graded invariants on `[base, cap)`
gives the crossed window. -/
theorem of_eq
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {base cap : Ordinal.{0}} {E : AddSubgroup G} {F : AddSubgroup H}
    (hulm : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
      ulmInvariant p β (G := H) = ulmInvariant p β (G := G))
    (hmarked : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
      markedGradedInvariant p E β = markedGradedInvariant p F β) :
    EvenWindowCrossed p base cap E F where
  absolute β hbase hcap := (hulm β hbase hcap).le
  marked β hbase hcap := (hmarked β hbase hcap).le

end EvenWindowCrossed

/-- The window of the even condition on `[base, cap)`: for every `β` in the interval,
`f_β(H, F) ≤ f_β(G, E)` for the Hill invariants and `dim R_β(G, E) ≤ dim R_β(H, F)` for the
rooms. Here `G`, marked by `E`, is the left side of the relation and `H`, marked by `F`, the
right side. -/
structure EvenWindowHillRoom
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (base cap : Ordinal.{0}) (E : AddSubgroup G) (F : AddSubgroup H) : Prop where
  /-- The Hill invariants of `(H, F)` are at most those of `(G, E)`. -/
  hill_forward : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
    hillInvariant p F β ≤ hillInvariant p E β
  /-- The rooms of `(G, E)` are at most those of `(H, F)`. -/
  room_reverse : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
    roomInvariant p E β ≤ roomInvariant p F β

namespace EvenWindowHillRoom

/-- Equality of the Hill invariants and of the rooms on `[base, cap)` gives the window of the
even condition. -/
theorem of_eq
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {base cap : Ordinal.{0}} {E : AddSubgroup G} {F : AddSubgroup H}
    (hhill : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
      hillInvariant p F β = hillInvariant p E β)
    (hroom : ∀ β : Ordinal.{0}, base ≤ β → β < cap →
      roomInvariant p E β = roomInvariant p F β) :
    EvenWindowHillRoom p base cap E F where
  hill_forward β hbase hcap := (hhill β hbase hcap).le
  room_reverse β hbase hcap := (hroom β hbase hcap).le

end EvenWindowHillRoom
