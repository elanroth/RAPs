/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenFiniteExtension
import RAPs.BackForth.LimitRestriction
import RAPs.BackForth.Necessity
import RAPs.BackForth.OddFiniteExtension

/-!
# The window inequalities of the even case

On the window `ω·α ≤ β < ω·α + ω` the even condition compares invariants of the two groups
and of the two marked subgroups, and the comparisons run in different directions. This file
pins the direction of each inequality, namely `f_β(H, ⟨b̄⟩) ≤ f_β(G, ⟨ā⟩)` for Hill
invariants and `dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` for rooms, and, in the crossed
strengthening, `f_β(H) ≤ f_β(G)` for Ulm invariants and the marked-graded invariant of
`⟨ā⟩` at most that of `⟨b̄⟩`; it also pins the conversions between the even condition,
its strengthening and the odd condition, and the necessity of the even condition at
`α = 0`. Swapping a group or a marked subgroup in any of these statements makes this file
fail.
-/

open Ordinal Cardinal

universe u

/-- Crossed window: the Ulm invariants of `H` are bounded by those of `G`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {base cap : Ordinal.{0}} {E : AddSubgroup G} {F : AddSubgroup H}
    (C : EvenWindowCrossed p base cap E F)
    (β : Ordinal.{0}) (hbase : base ≤ β) (hcap : β < cap) :
    ulmInvariant p β (G := H) ≤ ulmInvariant p β (G := G) :=
  C.absolute β hbase hcap

/-- Crossed window: the marked-graded invariants of `E ≤ G` are bounded by those of
`F ≤ H`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {base cap : Ordinal.{0}} {E : AddSubgroup G} {F : AddSubgroup H}
    (C : EvenWindowCrossed p base cap E F)
    (β : Ordinal.{0}) (hbase : base ≤ β) (hcap : β < cap) :
    markedGradedInvariant p E β ≤ markedGradedInvariant p F β :=
  C.marked β hbase hcap

/-- Even window: Hill invariants of `F ≤ H` are bounded by those of `E ≤ G`, and rooms of
`E` by those of `F`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {base cap : Ordinal.{0}} {E : AddSubgroup G} {F : AddSubgroup H}
    (C : EvenWindowHillRoom p base cap E F)
    (β : Ordinal.{0}) (hbase : base ≤ β) (hcap : β < cap) :
    hillInvariant p F β ≤ hillInvariant p E β ∧
      roomInvariant p E β ≤ roomInvariant p F β :=
  ⟨C.hill_forward β hbase hcap, C.room_reverse β hbase hcap⟩

/-- Even data gives a tuple isomorphism preserving heights below `ω·α + ω`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b) :
    IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom (ω * α + ω) :=
  C.isHeightPresBelowOn_cap p hG hH

/-- For countable groups, even data answers every finite challenge from `H` with odd data
in the reverse orientation. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b) :
    AlgebraicBFConditions.EvenFiniteTupleOddResponses p hG hH α a b :=
  AlgebraicBFConditions.evenFiniteTupleOddResponses_of_evenData
    p hG hH C

/-- Even data gives `≤_{2α+2}` once odd sufficiency is known at `2α + 1`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v → BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b :=
  AlgebraicBFConditions.bf_even_of_evenData_of_oddSufficiency
    p hG hH C hOdd

/-- Strong even data gives even data once equality of the Hill invariants and of the rooms
on the window is supplied; equality of marked-graded invariants is not enough. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hhill : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      hillInvariant p (tupleSubgroup b) β = hillInvariant p (tupleSubgroup a) β)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β = roomInvariant p (tupleSubgroup b) β) :
    AlgBFEvenCondData p hG hH α a b :=
  C.toEvenCondData_of_windowEq p hG hH hhill hroom

/-- For countable groups, strong even data gives even data outright: the overhang
comparison supplies both equalities. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    AlgBFEvenCondData p hG hH α a b :=
  C.toEvenCondData p hG hH

/-- For countable groups, `≤_2` implies the even condition at `α = 0`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) :
    AlgBFEvenCond p hG hH 0 a b :=
  AlgBFNecessity.even_necessity_of_bfRel p hG hH (alpha := 0) (by simpa using h)

/-- Across an isomorphism of finite marked subgroups preserving heights below `θ`, equal
Ulm invariants at `γ < θ` are equivalent to equal marked-graded invariants; no
reducedness, countability or back-and-forth relation is assumed. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H)
    (hF : Set.Finite (F : Set G)) (φ : F ≃+ E) (θ : Ordinal.{0})
    (hφ : ∀ x : F,
      (ulmHeight p (φ x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < θ) ∨
      (θ ≤ ulmHeight p (x : G) ∧ θ ≤ ulmHeight p (φ x : H)))
    (γ : Ordinal.{0}) (hγ : γ < θ) :
    ulmInvariant p γ (G := G) = ulmInvariant p γ (G := H) ↔
      markedGradedInvariant p F γ = markedGradedInvariant p E γ :=
  markedGradedInvariant_eq_iff_of_finiteHeightEquiv
    p F E hF φ θ hφ γ hγ

/-- The limit condition at `α` implies the limit condition at every `β ≤ α`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α β : Ordinal.{0}} (hβα : β ≤ α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFLimitCond p hG hH α a b) :
    AlgBFLimitCond p hG hH β a b :=
  C.antitone p hG hH hβα

/-- Strong even data together with `dim R_β(H, ⟨b̄⟩) ≤ dim R_β(G, ⟨ā⟩)` on the window gives
odd data: the jump kernel vanishes there. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup b) β ≤ roomInvariant p (tupleSubgroup a) β) :
    Nonempty (AlgBFOddCondData p hG hH α a b) :=
  ⟨C.toOddData_of_roomDom p hG hH hroom⟩

/-- For the finite marked subgroups `⟨ā⟩` and `⟨b̄⟩`, the crossed inequalities are
equalities on the window. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    ulmInvariant p β (G := G) = ulmInvariant p β (G := H) ∧
      markedGradedInvariant p (tupleSubgroup a) β =
        markedGradedInvariant p (tupleSubgroup b) β :=
  C.window_eq p hG hH β hbase hcap

/-- `dim R_β(G, E) = (marked-graded invariant at β) + dim R_{β+1}(G, E)`, for any group. -/
example {p : ℕ} [Fact p.Prime]
    {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) (β : Ordinal.{0}) :
    markedGradedInvariant p E β + roomInvariant p E (Order.succ β) =
      roomInvariant p E β :=
  markedGradedInvariant_add_roomInvariant_succ p E β

/-- If both groups have the same length `< ω·α + ω`, strong even data forces equal rooms
on the window. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hshort :
      (ulmLength p (G := G) hG : Ordinal.{0}) =
          (ulmLength p (G := H) hH : Ordinal.{0}) ∧
        (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    roomInvariant p (tupleSubgroup b) β =
      roomInvariant p (tupleSubgroup a) β :=
  C.roomInvariant_eq_of_shortLengths p hG hH hshort β hbase hcap

/-- For countable groups, strong even data gives odd data, with no hypothesis on rooms. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    Nonempty (AlgBFOddCondData p hG hH α a b) :=
  ⟨C.toOddData p hG hH⟩

/-- Strong even data also gives odd data with the two groups swapped. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    Nonempty (AlgBFOddCondData p hH hG α b a) :=
  ⟨C.toOddDataSymm p hG hH⟩

/-- When `λ_G < ω·(δ + 1) + ω`, odd data at `δ + 1` answers every finite challenge from `H`
with strong even data at `δ` in the reverse orientation. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n m : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) <
      ω * Order.succ δ + ω)
    (d : Fin m → H) :
    ∃ c : Fin m → G,
      Nonempty
        (AlgBFEvenStrongCondData p hH hG δ (Fin.append b d) (Fin.append a c)) :=
  AlgebraicBFConditions.exists_finiteTuple_evenPredecessorData_of_oddData_of_boundedTarget
    p hG hH C hGcap d

/-- In the same case, odd data at `δ + 1` gives `≤_{2(δ+1)+1}` from strong even
sufficiency at `δ` alone; no characterization theorem is assumed. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) <
      ω * Order.succ δ + ω)
    (hEven : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFEvenStrongCond p hH hG δ u v → BFRel (2 * δ + 2) k u v) :
    BFRel (2 * Order.succ δ + 1) n a b :=
  AlgebraicBFConditions.bf_odd_succ_of_oddData_of_boundedTarget_of_evenSufficiency
    p hG hH C hGcap hEven
