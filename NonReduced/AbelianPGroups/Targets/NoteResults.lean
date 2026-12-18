/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.Extension

/-!
# Targets: the remaining results of [BF]

All `def ... : Prop`, each stated as in [BF]; the docstring of each names the
source. Countable abelian `p`-groups, `θ = ω * α`, `g : ⟨b̄⟩ → ⟨ā⟩` through coefficient vectors, as
in `Characterization/Clauses.lean`.

* `RoomBstar` : Corollary 1.2(iii): given (a) and a height clause, (b*) is
  equivalent to equality of the rooms below `θ`.
* `WClauses`, `ClauseMonotonicity` : Remark 3.3, monotonicity of the clauses.
* `IsoCase` : Proposition 4.3, the isomorphic case `λ_B < θ`.
* `UnionLemma` : Lemma 5.1. `Sandwich` : Lemma 5.2.
* `SplittingBF` : Lemma 5.5.
* `OddCaseSplit` : Lemma 6.1.

Target `def`s take `[Fact p.Prime]` without using it; convention: `@[nolint unusedArguments]`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- **Corollary 1.2(iii)** of [BF]: given (a) and any of the height
clauses 1(e), 2(e), 3(d), clause (b*) is equivalent to
`dim R_β(A, ⟨ā⟩) = dim R_β(B, ⟨b̄⟩)` for every `β < θ`. Proof: Lemma 3.2(iii)
(`LemmaSocle`, third part) and finite cancellation.
Proved as `roomBstar` in `Characterization/Socle.lean`. -/
@[nolint unusedArguments]
def RoomBstar (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), QFEquiv a b →
    (HeightClauseOdd p α a b ∨ HeightClauseEven p α a b ∨ HeightClauseLimit p α a b) →
    ((∀ β < ω * α, socleDim p A β = socleDim p B β) ↔
      ∀ β < ω * α, roomDim p (tupleSpan a) β = roomDim p (tupleSpan b) β)

/-- `C_γ(A, ā; B, b̄)`: the clauses of Theorem W at the level `γ` ([BF], notation of
Remark 3.3). Every ordinal is exactly one of `2 * α + 1`, `2 * α + 2`, or a limit or `0`, and `α`
is determined by `γ`; `C_γ` is the clause structure of that part.
Not a target statement: the clauses `C_γ` of a pair of tuples, a predicate used inside
`ClauseMonotonicity`. -/
def WClauses (p : ℕ) {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ} (γ : Ordinal.{u})
    (a : Fin n → A) (b : Fin n → B) : Prop :=
  (∃ α : Ordinal.{u}, γ = 2 * α + 1 ∧ OddClauses p α a b) ∨
    (∃ α : Ordinal.{u}, γ = 2 * α + 2 ∧ EvenClauses p α a b) ∨
    ((Order.IsSuccLimit γ ∨ γ = 0) ∧ LimitClauses p γ a b)

/-- **Remark 3.3** of [BF]: `C_γ(A, ā; B, b̄)` implies
`C_{γ'}(A, ā; B, b̄)` for `γ' ≤ γ`, and `C_{γ'}(B, b̄; A, ā)` for `γ' < γ`, as [M, Definition 5.1]
demands of the relations. Proof in the remark (uses Lemma 3.2(iii), (b*),
[M, Lemmas 2.9, 3.7]).
Proved as `clauseMonotonicity` in `Necessity/Limit.lean`. -/
@[nolint unusedArguments]
def ClauseMonotonicity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (γ : Ordinal.{u}), γ < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B), WClauses p γ a b →
      (∀ γ' ≤ γ, WClauses p γ' a b) ∧ (∀ γ' < γ, WClauses p γ' b a)

/-- **Proposition 4.3** of [BF] (the isomorphic case): for `α ≥ 1` and
`λ_B < θ`, (a), (b*), (c) and the height clause of one part of Theorem W give an isomorphism
`Ψ : B ≃+ A` with `Ψ b̄ = ā`; so `(A, ā) ≤_γ (B, b̄)` and `(B, b̄) ≤_γ (A, ā)` for every `γ`.
Proof: Lemma 4.2 (`LemmaShort`), Lemma V (`LemmaV`).
Proved as `Unconditional.isoCase` in `Assembly/Main.lean` (conditional form `isoCase hK hS` in
`Extension/LemmaV.lean`). -/
@[nolint unusedArguments]
def IsoCase (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → 1 ≤ α →
    reducedLength p B < ω * α → ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * α, socleDim p A β = socleDim p B β) →
    (∀ β < ω * α, ulmDim p B β = ulmDim p A β) →
    (HeightClauseOdd p α a b ∨ HeightClauseEven p α a b ∨ HeightClauseLimit p α a b) →
      (∃ Ψ : B ≃+ A, ∀ i, Ψ (b i) = a i) ∧ ∀ γ : Ordinal.{u}, BFRel γ a b ∧ BFRel γ b a

/-- **Lemma 5.1, union lemma** of [BF]. Let `H_0 ≤ H_1 ≤ ⋯` be subgroups
of `G` with union `G`, and `(H_k, x̄) ≤_η (H_{k+1}, x̄)` for every `k` and every tuple `x̄` of
`H_k`. Then (i) `(H_k, x̄) ≤_η (G, x̄)` and (ii) `(G, x̄) ≤_{η+1} (H_k, x̄)`. No `p` is involved;
the `H = ⋃ H_k` of [BF] is the ambient group `G` (hypothesis `⨆ k, H k = ⊤`), and its chain starts
at `H_1` instead of `H_0`. Proved as `unionLemma` in `BackForth/Lemmas.lean`. -/
def UnionLemma : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] (H : ℕ → AddSubgroup G) (hH : Monotone H),
    (⨆ k, H k) = ⊤ → ∀ η : Ordinal.{u},
    (∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
      BFRel η x (fun i => AddSubgroup.inclusion (hH k.le_succ) (x i))) →
    ∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
      BFRel η x (fun i => (x i : G)) ∧ BFRel (η + 1) (fun i => (x i : G)) x

/-- **Lemma 5.2, sandwich with parameters** of [BF]. `A = ⋃ A_k`,
`B = ⋃ B_j` increasing unions (subgroups `HA k`, `HB j` with `⨆ = ⊤`); `(A_k, x̄) ≤_η (A_{k+1}, x̄)`
for all `k`, `x̄ ∈ A_k`; `(B_j, ȳ) ≤_ζ (B_{j+1}, ȳ)` for all `j`, `ȳ ∈ B_j`, with `ζ + 1 ≥ η`; and
for cofinally many `j` with `b̄ ∈ B_j` there is `k` with `ā ∈ A_k` and
`(A_k, ā) ≤_{η+1} (B_j, b̄)`. Then `(A, ā) ≤_{η+1} (B, b̄)`.
Proved as `sandwich` in `BackForth/Lemmas.lean`. -/
def Sandwich : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] (HA : ℕ → AddSubgroup A)
    (HB : ℕ → AddSubgroup B) (hA : Monotone HA) (hB : Monotone HB),
    (⨆ k, HA k) = ⊤ → (⨆ j, HB j) = ⊤ → ∀ η ζ : Ordinal.{u}, η ≤ ζ + 1 →
    (∀ (k : ℕ) {n : ℕ} (x : Fin n → HA k),
      BFRel η x (fun i => AddSubgroup.inclusion (hA k.le_succ) (x i))) →
    (∀ (j : ℕ) {n : ℕ} (y : Fin n → HB j),
      BFRel ζ y (fun i => AddSubgroup.inclusion (hB j.le_succ) (y i))) →
    ∀ {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      (∀ j₀ : ℕ, ∃ j, j₀ ≤ j ∧ ∃ hb : ∀ i, b i ∈ HB j, ∃ k, ∃ ha : ∀ i, a i ∈ HA k,
        BFRel (η + 1) (fun i => (⟨a i, ha i⟩ : HA k)) (fun i => (⟨b i, hb i⟩ : HB j))) →
      BFRel (η + 1) a b

/-- **Lemma 5.5, splitting** of [BF]. Let `g : ⟨b̄⟩ → ⟨ā⟩` be an
isomorphism (`QFEquiv a b`), `γ` any level, `R_A`, `R_B` complements of the divisible parts with
projections `π_A : A → R_A`, `π_B : B → R_B` along `D_A`, `D_B` (identity on `R`, kernel `D`).
Assume (i) `d_A = d_B`; (ii) `g(F ∩ D_B) = E ∩ D_A`, stated through coefficients as
`b' ∈ D_B ↔ g b' ∈ D_A` (equivalent, as `g` is a bijection `F → E`); (iii)
`(R_A, π_A ā) ≤_γ (R_B, π_B b̄)`. Then `(A, ā) ≤_γ (B, b̄)`.
Proved as `splittingBF` in `Extension/Split.lean`. -/
@[nolint unusedArguments]
def SplittingBF (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (RA : AddSubgroup A) (RB : AddSubgroup B),
    IsCompl (divisiblePart p A) RA → IsCompl (divisiblePart p B) RB →
    ∀ (πA : A →+ RA) (πB : B →+ RB), (∀ r : RA, πA r = r) → πA.ker = divisiblePart p A →
    (∀ r : RB, πB r = r) → πB.ker = divisiblePart p B →
    ∀ (γ : Ordinal.{u}) {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
      divisibleRank p A = divisibleRank p B →
      (∀ c : Fin n → ℤ, tupleComb b c ∈ divisiblePart p B ↔ tupleComb a c ∈ divisiblePart p A) →
      BFRel γ (fun i => πA (a i)) (fun i => πB (b i)) →
      BFRel γ a b

/-- **Lemma 6.1, odd case split** of [BF]. Under 1(c), 1(d), 1(e)
and (b*) (clause (a) is not assumed), exactly one of
(L) `Room(A, θ + ω)`, and then `Room(B, θ)`;
(O1) `λ_A < θ` and `d_A` finite, and then `A ≅ B` and `g` preserves all heights;
(O2) `θ ≤ λ_A < θ + ω` and `Room(A, θ + ω)` fails, and then `θ ≤ λ_B < θ + ω`.
"Exactly one" is stated as: one of the three holds, and no two hold.
Proved as `Unconditional.oddCaseSplit` in `Assembly/Main.lean` (conditional form `oddCaseSplit
hZ hU` in `Characterization/Socle.lean`). -/
@[nolint unusedArguments]
def OddCaseSplit (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → ∀ {n : ℕ} (a : Fin n → A)
    (b : Fin n → B),
    (∀ β < ω * α, ulmDim p B β = ulmDim p A β) →
    (∀ β, ω * α ≤ β → β < ω * α + ω →
      roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β) →
    HeightClauseOdd p α a b →
    (∀ β < ω * α, socleDim p A β = socleDim p B β) →
    let L := Room p A (ω * α + ω)
    let O1 := reducedLength p A < ω * α ∧ divisibleRank p A < ℵ₀
    let O2 := ω * α ≤ reducedLength p A ∧ reducedLength p A < ω * α + ω ∧ ¬ Room p A (ω * α + ω)
    ((L ∨ O1 ∨ O2) ∧ ¬ (L ∧ O1) ∧ ¬ (L ∧ O2) ∧ ¬ (O1 ∧ O2)) ∧
    (L → Room p B (ω * α)) ∧
    (O1 → Nonempty (A ≃+ B) ∧
      ∀ c : Fin n → ℤ, ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c)) ∧
    (O2 → ω * α ≤ reducedLength p B ∧ reducedLength p B < ω * α + ω)

end AbelianPGroups.Targets
