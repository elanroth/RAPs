/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Basic.PPrimary

/-!
# Targets: extension lemmas, direct sums, terms, socle comparison

All `def ... : Prop`.

* `LemmaV` ([BF, Lemma 4.1]): a height-preserving isomorphism between finite subgroups
  of a countable `p`-group extends to an automorphism. Proof: Kaplansky's Exercise 38 on the
  reduced part (`Targets/Classical.lean`, `KaplanskyEx38`) plus injectivity of `D`; a second proof
  by back and forth avoids the exercise.
* `LemmaX` ([BF, Lemma 6.3]): non-reduced Fuchs lemma (height-preserving embedding
  under Hill domination). Proof: [M, Lemma 3.9] (`FuchsLemma39`) on the reduced parts.
* `BFRelDirectSum` ([Sc, Lemma 2.7]): `(A, ā) ≤_γ (B, b̄)` gives
  `(C ⊕ A, ūā) ≤_γ (C ⊕ B, ūb̄)`. General group theory; no `p` needed.
* `Terms` ([Sc, Lemma 2.6]): `≤_γ` is preserved by applying the same integer terms.
* `HeightClauseOdd`, `HeightClauseEven`, `HeightClauseLimit`: the height clauses 1(e), 2(e), 3(d)
  of Theorem W as stand-alone propositions (definitionally the fields `OddCore.e_height`,
  `EvenCore.e_height`, `LimitCore.d_height`; checked by the `*_of_*Core` lemmas below), for
  statements whose hypotheses are single clauses.
* `LemmaSocle` ([BF, Lemma 3.2]): the socle comparison (i), (ii), (iii), each under
  exactly the clauses [BF] assumes.
* `LemmaShort` ([BF, Lemma 4.2]): with (c), `λ_A < θ ↔ λ_B < θ`, and then the
  reduced parts `A / D_A`, `B / D_B` are isomorphic. Needs Zippin and Ulm.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- **Lemma V** ([BF, Lemma 4.1]). `F`, `F'` finite subgroups of a countable `p`-group
`G`; every isomorphism `g : F ≃+ F'` with `h(g x) = h(x)` (`⊤` included) extends to an
automorphism of `G`.
Proved as `Unconditional.lemmaV` in `Assembly/Main.lean` (conditional form `lemmaV hK` in
`Extension/LemmaV.lean`). -/
@[nolint unusedArguments]
def LemmaV (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] [Countable G] (F F' : AddSubgroup G),
    Finite F → ∀ g : F ≃+ F', (∀ x : F, ulmHeight p G (g x) = ulmHeight p G x) →
      ∃ Φ : G ≃+ G, ∀ x : F, Φ x = g x

/-- **Lemma X** ([BF, Lemma 6.3], non-reduced Fuchs). If `d_B ≤ d_A`,
`g : F ≃+ E` is a height-preserving isomorphism of finite subgroups `F ≤ B`, `E ≤ A`, and
`dim f_β(B, F) ≤ dim f_β(A, E)` for every ordinal `β`, then `g` extends to an injective
height-preserving homomorphism `B → A`.
Proved as `Unconditional.lemmaX` in `Assembly/Main.lean` (conditional form `lemmaX hF` in
`Extension/LemmaX.lean`). -/
@[nolint unusedArguments]
def LemmaX (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (F : AddSubgroup B) (E : AddSubgroup A), Finite F →
    ∀ g : F ≃+ E, divisibleRank p B ≤ divisibleRank p A →
      (∀ x : F, ulmHeight p A (g x) = ulmHeight p B x) →
      (∀ β : Ordinal.{u}, hillDim p F β ≤ hillDim p E β) →
      ∃ Ψ : B →+ A, Function.Injective Ψ ∧ (∀ x : F, Ψ x = g x) ∧
        ∀ x : B, ulmHeight p A (Ψ x) = ulmHeight p B x

/-- **Direct sums** ([Sc, Lemma 2.7]): if `(A, ā) ≤_γ (B, b̄)` then
`(C × A, (ū, 0) ++ (0, ā)) ≤_γ (C × B, (ū, 0) ++ (0, b̄))`.
Proved as `bfRelDirectSum` in `BackForth/Lemmas.lean`. -/
def BFRelDirectSum : Prop :=
  ∀ ⦃C A B : Type u⦄ [AddCommGroup C] [AddCommGroup A] [AddCommGroup B] (γ : Ordinal.{u})
    {k n : ℕ} (w : Fin k → C) (a : Fin n → A) (b : Fin n → B), BFRel γ a b →
      BFRel γ (Fin.append (fun i => ((w i, 0) : C × A)) (fun i => ((0, a i) : C × A)))
        (Fin.append (fun i => ((w i, 0) : C × B)) (fun i => ((0, b i) : C × B)))

/-- **Terms** ([Sc, Lemma 2.6]): `≤_γ` passes to tuples of integer combinations
`t j = ∑ i, c j i • x i` taken with the same coefficients on both sides.
Proved as `terms` in `BackForth/Lemmas.lean`. -/
def Terms : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] (γ : Ordinal.{u}) {n m : ℕ}
    (a : Fin n → A) (b : Fin n → B) (t : Fin m → Fin n → ℤ), BFRel γ a b →
      BFRel γ (fun j => tupleComb a (t j)) (fun j => tupleComb b (t j))

section HeightClauses

variable (p : ℕ) {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- Clause 1(e) of Theorem W (`θ = ω * α`): for every `c`, `h(b') = h(a') < θ`, or (`h(b') ≥ θ` and
`h(a') ≥ min (h(b'), θ + ω)`), where `b' = tupleComb b c`, `a' = tupleComb a c`.
Not a target statement: a predicate on a pair of tuples, used inside `LemmaSocle`,
`RoomBstar`, `IsoCase`, `OddCaseSplit`. -/
def HeightClauseOdd (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        min (ulmHeight p B (tupleComb b c)) ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
          ulmHeight p A (tupleComb a c))

/-- Clause 2(e) of Theorem W: `h(b') = h(a') < θ + ω`, or `h(b'), h(a') ≥ θ + ω`.
Not a target statement: a predicate on a pair of tuples, used inside other targets. -/
def HeightClauseEven (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c))

/-- Clause 3(d) of Theorem W: `h(b') = h(a') < θ`, or `h(b'), h(a') ≥ θ`.
Not a target statement: a predicate on a pair of tuples, used inside other targets. -/
def HeightClauseLimit (α : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ c : Fin n → ℤ,
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c))

variable {p}

theorem heightClauseOdd_of_oddCore {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : OddCore p α a b) : HeightClauseOdd p α a b := h.e_height

theorem heightClauseEven_of_evenCore {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : EvenCore p α a b) : HeightClauseEven p α a b := h.e_height

theorem heightClauseLimit_of_limitCore {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : LimitCore p α a b) : HeightClauseLimit p α a b := h.d_height

end HeightClauses

/-- **Socle comparison** ([BF, Lemma 3.2]), each part under exactly
the clauses [BF] assumes (clause (c) is not assumed):
(i) under 1(a), 1(d), 1(e): `dim P^B_β ≤ dim P^A_β` for `β` in the window;
(ii) under 2(a), the room part of 2(d), and 2(e): `dim P^B_β = dim P^A_β` in the window;
(iii) under (a) and a height clause preserving heights below `θ` (`HtPresBelow p a b θ`):
`g(F ∩ P^B_β) = E ∩ P^A_β` for `β < θ`, stated through coefficient vectors as
`b' ∈ P^B_β ↔ g b' ∈ P^A_β` (with (a), `g` is a bijection `F → E`, so this is the set equality).
The proof of (ii) in [BF] uses only the room equality of 2(d), not its Hill part.
Proved as `lemmaSocle` in `Characterization/Socle.lean`. -/
@[nolint unusedArguments]
def LemmaSocle (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
    (QFEquiv a b →
      (∀ β, ω * α ≤ β → β < ω * α + ω →
        roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β) →
      HeightClauseOdd p α a b →
      ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β ≤ socleDim p A β) ∧
    (QFEquiv a b →
      (∀ β, ω * α ≤ β → β < ω * α + ω → roomDim p (tupleSpan b) β = roomDim p (tupleSpan a) β) →
      HeightClauseEven p α a b →
      ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β = socleDim p A β) ∧
    (QFEquiv a b → HtPresBelow p a b (ω * α) →
      ∀ β < ω * α, ∀ c : Fin n → ℤ,
        (tupleComb b c ∈ socle p B β ↔ tupleComb a c ∈ socle p A β))

/-- **Lengths below `θ`** ([BF, Lemma 4.2]): under (c), `λ_A < θ ↔ λ_B < θ`, and then
`λ_A = λ_B` and the reduced parts `A / D_A ≅ B / D_B`.
Proved as `Unconditional.lemmaShort` in `Assembly/Main.lean` (conditional form `lemmaShort hZ
hU` in `Structure/FactS.lean`). -/
@[nolint unusedArguments]
def LemmaShort (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
    (∀ β < ω * α, ulmDim p B β = ulmDim p A β) →
    (reducedLength p A < ω * α ↔ reducedLength p B < ω * α) ∧
    (reducedLength p B < ω * α → reducedLength p A = reducedLength p B ∧
      Nonempty ((A ⧸ divisiblePart p A) ≃+ (B ⧸ divisiblePart p B)))

end AbelianPGroups.Targets
