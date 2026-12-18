/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenFiniteExtension

/-!
# The finite responses in the even case

This file pins the steps by which the strong even condition at `α` yields the relation
`≤_{2α+2}`. A finite challenge `c` from `H` is answered in three steps: a high part built by
a countdown, then the response tuple with its tuple isomorphism and height clause, then the
room–kernel budget, which is where countability enters. The answers form odd data in the
reverse orientation (`EvenFiniteTupleOddResponses`), and odd sufficiency at `2α + 1`
then gives the even relation. The test fails if a step acquires a hypothesis (for instance
countability in the first two steps) or if the orientation of the response changes.
-/

open Ordinal

universe u

open AlgebraicBFConditions

/-- The high part of the response to a finite challenge exists for arbitrary reduced
groups: neither is assumed finite or countable. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleHighMapData p hG hH
      (EvenHighCountdown.Context.ofStrong p hG hH C) c) :=
  exists_evenFiniteTupleHighMapData p hG hH
    (EvenHighCountdown.Context.ofStrong p hG hH C) c

/-- The high part, followed by the low climb, gives the response tuple, the tuple
isomorphism in the reverse orientation, and the odd height clause. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    {m : ℕ} (c : Fin m → H)
    (M : EvenFiniteTupleHighMapData p hG hH
      (EvenHighCountdown.Context.ofStrong p hG hH C) c) :
    Nonempty (EvenFiniteTupleOddCoreData p hG hH
      (EvenHighCountdown.Context.ofStrong p hG hH C) c) :=
  exists_evenFiniteTupleOddCoreData_of_highMap p hG hH
    (EvenHighCountdown.Context.ofStrong p hG hH C) c M

/-- For countable groups the room–kernel budget for the enlarged tuples also holds. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleOddMapData p hG hH
      (EvenHighCountdown.Context.ofStrong p hG hH C) c) :=
  exists_evenFiniteTupleOddMapData_of_context p hG hH _
    (C.toEvenCondData p hG hH).window.room_reverse c

/-- Hence, for countable groups, strong even data answers every finite challenge with
odd data in the reverse orientation. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  evenFiniteTupleOddResponses_of_strongEvenData p hG hH C

/-- The responses follow from the map data alone; the clauses on the ambient groups are
inherited from the even data. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hmap : ∀ (m : ℕ) (c : Fin m → H),
      Nonempty (EvenFiniteTupleOddMapData p hG hH
        (EvenHighCountdown.Context.ofStrong p hG hH C) c)) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  evenFiniteTupleOddResponses_of_mapData p hG hH
    (EvenHighCountdown.Context.ofStrong p hG hH C) hmap

/-- Responses together with odd sufficiency at `2α + 1` (from `H` to `G`) give
`≤_{2α+2}` from `G` to `H`, matching the reversal in the successor clause of `BFRel`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (hresponse : EvenFiniteTupleOddResponses p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v → BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b :=
  bf_even_of_evenFiniteTupleOddResponses_of_oddSufficiency
    p hG hH hresponse hOdd

/-- Strong even data and odd sufficiency one level down give the even relation; no other
hypothesis is needed. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v → BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b :=
  bf_even_of_strongEvenData_of_oddSufficiency p hG hH C hOdd
