/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.BackForth.Defs
import AbelianPGroups.Filtration.Height
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# The clauses of Theorem W, Theorem C, and Lemma M

Each part of Theorem W ([BF, Theorem 1.1]) gets one `Prop`-valued structure whose
fields are its clauses, named after the labels of [BF]: `a_iso` is (a), `bstar_socle` is (b*),
`c_ulm` is (c), `d_room`/`d_hill`/`d_height` are (d), `e_height` is (e). Each is built as
`CoreClauses` (a), (c) ⊂ `OddCore`/`EvenCore`/`LimitCore` (adds (d), (e)) ⊂ `*Clauses` (adds (b*)),
so that the characterization theorem of [M] (the reduced case) is `*Core ∧ paperLength*` with the
same fields.
The structures depend only on `p`, the level parameter `α`, and the two tuples; they are not
indexed by any hypothesis proof.

Conventions ([BF, Section 1]): `θ = ω * α` (Mathlib's `ω * α` is the `ω·α` of [BF]),
the window is `[θ, θ + ω)`, all invariants and heights are read in the whole group, heights live in
`WithTop Ordinal` with `⊤ = ∞`, and the map `g : ⟨b̄⟩ → ⟨ā⟩` is `∑ c • b ↦ ∑ c • a` (so a clause
"for every `b ∈ ⟨b̄⟩` and `a = g(b)`" is "for every `c : Fin n → ℤ`" with `b = tupleComb b c` and
`a = tupleComb a c`). Dimensions are cardinals; equalities and inequalities are in `Cardinal.{u}`.

Theorem W states the room clause of part 2 with **equality** (`d_room`), as [BF] does.

## Main definitions
* `CoreClauses p α a b` : (a), (c), common to the three parts.
* `OddCore`, `EvenCore`, `LimitCore` : each part without its length clause, shared with
  the characterization theorem of [M] (whose length clause is `paperLength*`).
* `OddClauses p α a b` (part 1, level `2α + 1`), `EvenClauses p α a b` (part 2, level `2α + 2`),
  `LimitClauses p α a b` (part 3, level `α`, for `α` a limit or `0`): the core plus (b*).
* `Room p G ζ` ([Sc, Section 6]): `dim P_β = ℵ₀` for all `β < ζ`.
* `HtPresBelow p a b λ`, `HtNondecBelow p a b λ` ([M]).
* `CBase`, `COddClauses`, `CEvenClauses` : the clauses of Theorem C ([Sc, Theorem 8.1]),
  parameter-free.
* `paperLengthOdd/Even/Limit` : the length clause (b) of the characterization theorem of [M], for
  the bridge to the reduced library.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable (p : ℕ) {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- `Room(G, ζ)` ([Sc, Definition 6.1]): `dim P^G_β = ℵ₀` for every
`β < ζ`. -/
def Room (G : Type u) [AddCommGroup G] (ζ : Ordinal.{u}) : Prop :=
  ∀ β < ζ, socleDim p G β = ℵ₀

variable {p} in
/-- `Room` passes to smaller bounds. -/
theorem Room.mono {G : Type u} [AddCommGroup G] {ζ ζ' : Ordinal.{u}} (h : Room p G ζ)
    (hle : ζ' ≤ ζ) : Room p G ζ' :=
  fun β hβ => h β (hβ.trans_le hle)

/-- `g` is height preserving below `λ`: `min (h x) λ = min (h (g x)) λ` for every `x ∈ ⟨b̄⟩`
([M]). -/
def HtPresBelow (a : Fin n → A) (b : Fin n → B) (l : Ordinal.{u}) : Prop :=
  ∀ c : Fin n → ℤ, min (ulmHeight p B (tupleComb b c)) (l : WithTop Ordinal.{u}) =
    min (ulmHeight p A (tupleComb a c)) (l : WithTop Ordinal.{u})

/-- `g` is height nondecreasing below `λ`: `min (h x) λ ≤ min (h (g x)) λ` for every `x ∈ ⟨b̄⟩`. -/
def HtNondecBelow (a : Fin n → A) (b : Fin n → B) (l : Ordinal.{u}) : Prop :=
  ∀ c : Fin n → ℤ, min (ulmHeight p B (tupleComb b c)) (l : WithTop Ordinal.{u}) ≤
    min (ulmHeight p A (tupleComb a c)) (l : WithTop Ordinal.{u})

/-- Clauses (a) and (c) of Theorem W, common to its three parts and to the characterization
theorem of [M] (`θ = ω * α`). -/
structure CoreClauses (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop where
  /-- (a) `g : b̄ ↦ ā` extends to an isomorphism `⟨b̄⟩ → ⟨ā⟩`. -/
  a_iso : QFEquiv a b
  /-- (c) `u_B(β) = u_A(β)` (Ulm invariants) for every `β < θ`. -/
  c_ulm : ∀ β < ω * α, ulmDim p B β = ulmDim p A β

/-- Clauses (a), (c), (d), (e) of part 1 (level `2α + 1`): everything except the length clause.
Shared by Theorem W (with (b*)) and the characterization theorem of [M] (with its (b)). -/
structure OddCore (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends CoreClauses p α a b where
  /-- (d) `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for `θ ≤ β < θ + ω`. -/
  d_room : ∀ β, ω * α ≤ β → β < ω * α + ω →
    roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β
  /-- (e) for `b' ∈ ⟨b̄⟩`, `a' = g b'`: `h(b') = h(a') < θ`, or (`h(b') ≥ θ` and
  `h(a') ≥ min (h(b'), θ + ω)`). -/
  e_height : ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        min (ulmHeight p B (tupleComb b c)) ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
          ulmHeight p A (tupleComb a c))

/-- **Theorem W, part 1** (level `2α + 1`): (a), (c), (d), (e) and (b*). -/
structure OddClauses (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends OddCore p α a b where
  /-- (b*) `dim P^A_β = dim P^B_β` for every `β < θ`. -/
  bstar_socle : ∀ β < ω * α, socleDim p A β = socleDim p B β

/-- Clauses (a), (c), (d), (e) of part 2 (level `2α + 2`). The room clause is an equality. -/
structure EvenCore (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends CoreClauses p α a b where
  /-- (d), Hill part: `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` for `θ ≤ β < θ + ω`. -/
  d_hill : ∀ β, ω * α ≤ β → β < ω * α + ω →
    hillDim p (tupleSpan b) β ≤ hillDim p (tupleSpan a) β
  /-- (d), room part: `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` for `θ ≤ β < θ + ω`. -/
  d_room : ∀ β, ω * α ≤ β → β < ω * α + ω →
    roomDim p (tupleSpan b) β = roomDim p (tupleSpan a) β
  /-- (e) `h(b') = h(a') < θ + ω`, or `h(b'), h(a') ≥ θ + ω`. -/
  e_height : ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c))

/-- **Theorem W, part 2** (level `2α + 2`): (a), (c), (d), (e) and (b*). -/
structure EvenClauses (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends EvenCore p α a b where
  /-- (b*) `dim P^A_β = dim P^B_β` for every `β < θ`. -/
  bstar_socle : ∀ β < ω * α, socleDim p A β = socleDim p B β

/-- Clauses (a), (c), (d) of part 3 (level `α`, `α` a limit or `0`). -/
structure LimitCore (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends CoreClauses p α a b where
  /-- (d) `h(b') = h(a') < θ`, or `h(b'), h(a') ≥ θ`. -/
  d_height : ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c))

/-- **Theorem W, part 3** (level `α`, for `α` a limit or `0`): (a), (c), (d) and (b*). -/
structure LimitClauses (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop
    extends LimitCore p α a b where
  /-- (b*) `dim P^A_β = dim P^B_β` for every `β < θ`. -/
  bstar_socle : ∀ β < ω * α, socleDim p A β = socleDim p B β

/-! ### Theorem C (parameter-free), [Sc, Theorem 8.1] -/

variable (A B) in
/-- Clauses (a) and (c) of Theorem C (`θ = ω * α`). -/
structure CBase (α : Ordinal.{u}) : Prop where
  /-- (a) `u_A(β) = u_B(β)` for every `β < θ`. -/
  a_ulm : ∀ β < ω * α, ulmDim p A β = ulmDim p B β
  /-- (c) `dim P^A_β = dim P^B_β` for every `β < θ`. -/
  c_socle : ∀ β < ω * α, socleDim p A β = socleDim p B β

variable (A B) in
/-- Theorem C, part 1 (level `2α + 1`): (a), (c), (b1). -/
structure COddClauses (α : Ordinal.{u}) : Prop extends CBase p A B α where
  /-- (b1) `dim P^B_β ≤ dim P^A_β` for `θ ≤ β < θ + ω`. -/
  b1_socle : ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β ≤ socleDim p A β

variable (A B) in
/-- Theorem C, part 2 (level `2α + 2`): (a), (c), (b2). -/
structure CEvenClauses (α : Ordinal.{u}) : Prop extends CBase p A B α where
  /-- (b2), first half: `u_B(β) ≤ u_A(β)` for `θ ≤ β < θ + ω`. -/
  b2_ulm : ∀ β, ω * α ≤ β → β < ω * α + ω → ulmDim p B β ≤ ulmDim p A β
  /-- (b2), second half: `dim P^B_β = dim P^A_β` for `θ ≤ β < θ + ω`. -/
  b2_socle : ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β = socleDim p A β

/-! ### The length clause (b) of the characterization theorem of [M], for the reduced bridge -/

variable (A B) in
/-- Clause 1(b) of the characterization theorem of [M]: `λ_A = λ_B < θ`, or `θ ≤ λ_B` and
`λ_A ≥ min (λ_B, θ + ω)`. -/
def paperLengthOdd (α : Ordinal.{u}) : Prop :=
  (reducedLength p A = reducedLength p B ∧ reducedLength p A < ω * α) ∨
    (ω * α ≤ reducedLength p B ∧ min (reducedLength p B) (ω * α + ω) ≤ reducedLength p A)

variable (A B) in
/-- Clause 2(b) of the characterization theorem of [M]: `λ_A = λ_B < θ + ω`, or both `≥ θ + ω`. -/
def paperLengthEven (α : Ordinal.{u}) : Prop :=
  (reducedLength p A = reducedLength p B ∧ reducedLength p A < ω * α + ω) ∨
    (ω * α + ω ≤ reducedLength p A ∧ ω * α + ω ≤ reducedLength p B)

variable (A B) in
/-- Clause 3(b) of the characterization theorem of [M]: `λ_A = λ_B < θ`, or both `≥ θ`. -/
def paperLengthLimit (α : Ordinal.{u}) : Prop :=
  (reducedLength p A = reducedLength p B ∧ reducedLength p A < ω * α) ∨
    (ω * α ≤ reducedLength p A ∧ ω * α ≤ reducedLength p B)

/-! ### Sanity lemmas -/

variable {p}

theorem HtPresBelow.htNondecBelow {a : Fin n → A} {b : Fin n → B} {l : Ordinal.{u}}
    (h : HtPresBelow p a b l) : HtNondecBelow p a b l :=
  fun c => (h c).le

/-- The limit height clause is height preservation below `θ`. -/
theorem limit_height_iff_htPresBelow {a : Fin n → A} {b : Fin n → B} {l : Ordinal.{u}} :
    (∀ c : Fin n → ℤ,
      (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
          ulmHeight p B (tupleComb b c) < (l : WithTop Ordinal.{u})) ∨
        ((l : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
          (l : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c))) ↔
      HtPresBelow p a b l := by
  refine forall_congr' fun c => ?_
  set x := ulmHeight p B (tupleComb b c)
  set y := ulmHeight p A (tupleComb a c)
  set L := (l : WithTop Ordinal.{u})
  constructor
  · rintro (⟨hxy, hx⟩ | ⟨hx, hy⟩)
    · rw [hxy]
    · rw [min_eq_right hx, min_eq_right hy]
  · intro h
    rcases lt_or_ge x L with hx | hx
    · rw [min_eq_left hx.le] at h
      have hy : y < L := (min_lt_iff.1 (h ▸ hx : min y L < L)).resolve_right (lt_irrefl _)
      exact Or.inl ⟨h.trans (min_eq_left hy.le), hx⟩
    · exact Or.inr ⟨hx, min_eq_right_iff.1 (h.symm.trans (min_eq_right hx))⟩

/-- With empty tuples the height clauses hold trivially (`h(0) = ⊤`). -/
theorem limitClauses_elim0_iff {α : Ordinal.{u}} (a : Fin 0 → A) (b : Fin 0 → B) :
    LimitClauses p α a b ↔ CBase p A B α := by
  refine ⟨fun h => ⟨fun β hβ => (h.c_ulm β hβ).symm, h.bstar_socle⟩, fun h => ?_⟩
  refine ⟨⟨⟨qfEquiv_elim0 a b, fun β hβ => (h.a_ulm β hβ).symm⟩, fun c => Or.inr ?_⟩, h.c_socle⟩
  simp [tupleComb_apply, ulmHeight_zero]

end AbelianPGroups
