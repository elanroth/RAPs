/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Targets.TheoremW
import AbelianPGroups.Basic.PPrimary

/-!
# Targets: Theorem C (parameter-free back-and-forth relations)

[Sc, Theorem 8.1]. For countable abelian
`p`-groups `A`, `B`, `α < ω₁`, `θ = ω * α`, with empty tuples (`Fin 0`):

1. `OddPart`: `A ≤_{2α+1} B ↔ COddClauses p A B α` ((a) Ulm equality below `θ`, (c) socle
   equality below `θ`, (b1) `dim P^B_β ≤ dim P^A_β` on the window);
2. `EvenPart`: `A ≤_{2α+2} B ↔ CEvenClauses p A B α` ((a), (c), (b2) `u_B ≤ u_A` and socle
   equality on the window);
3. `LimitPart`: for `α` a limit, `A ≤_α B ↔ CBase p A B α`.

It is also the special case of Theorem W with empty tuples ([BF, Corollary 1.2(ii)]);
`CFromW` states that reduction, which is the cheapest route once W is proved. `SocleClause_iff`
is the sentence inside the statement of Theorem 8.1 (between the clauses and the three parts):
given (a), clause (c) is equivalent to "if `λ_B < θ` then `d_A = d_B`". (The second equivalent
form there, "if `λ_B < θ` then `A ≅ B`", is not a target; it is proved as
`TheoremC.socleClause_iff_nonempty_addEquiv`, `Characterization/ClauseC.lean`.) Every target in
this file is proved with no hypothesis beyond `[Fact p.Prime]` (`theoremC`, `Assembly/Main.lean`).

Target `def`s take `[Fact p.Prime]` without using it; convention: `@[nolint unusedArguments]`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.TheoremC

/-- Theorem C, part 1.
Proved as `TheoremC.oddPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def OddPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
    (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ COddClauses p A B α)

/-- Theorem C, part 2.
Proved as `TheoremC.evenPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def EvenPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
    (BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ CEvenClauses p A B α)

/-- Theorem C, part 3.
Proved as `TheoremC.limitPart` in `Assembly/Main.lean`. -/
@[nolint unusedArguments]
def LimitPart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → Order.IsSuccLimit α →
    (BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ CBase p A B α)

/-- **Theorem C** ([Sc, Theorem 8.1]).
Proved, with no hypotheses beyond `[Fact p.Prime]`, as `theoremC` in `Assembly/Main.lean`. -/
def Statement (p : ℕ) [Fact p.Prime] : Prop := OddPart.{u} p ∧ EvenPart.{u} p ∧ LimitPart.{u} p

/-- Given (a), clause (c) of Theorem C is equivalent to "if `λ_B < θ` then `d_A = d_B`".
Proved as `Unconditional.socleClause_iff` in `Assembly/Main.lean` (conditional form
`TheoremC.socleClause_iff hZ hU` in `Structure/FactS.lean`). The second equivalent form of [Sc], "if
`λ_B < θ` then `A ≅ B`", is `TheoremC.socleClause_iff_nonempty_addEquiv`
(`Characterization/ClauseC.lean`, not a target). -/
@[nolint unusedArguments]
def SocleClause_iff (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
    (∀ β < ω * α, ulmDim p A β = ulmDim p B β) →
    ((∀ β < ω * α, socleDim p A β = socleDim p B β) ↔
      (reducedLength p B < ω * α → divisibleRank p A = divisibleRank p B))

/-- With empty tuples, the clauses of Theorem W are those of Theorem C ([BF,
Corollary 1.2(ii)]); stated for the odd part, where the room and kernel terms must be computed
(`R_β(G, 0) = P_β`, `S_β(G, 0) = 0`).
Proved as `TheoremC.oddClausesElim0_iff` in `Invariants/InducedMapLemmas.lean`. -/
@[nolint unusedArguments]
def OddClausesElim0_iff (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] (α : Ordinal.{u}),
    OddClauses p α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ COddClauses p A B α

/-- As `OddClausesElim0_iff`, for the even part (`f_β(G, 0) = f_β(G)`).
Proved as `TheoremC.evenClausesElim0_iff` in `Invariants/InducedMapLemmas.lean`. -/
@[nolint unusedArguments]
def EvenClausesElim0_iff (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] (α : Ordinal.{u}),
    EvenClauses p α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ CEvenClauses p A B α

/-- Theorem C from Theorem W ([BF, Corollary 1.2(ii)]): with `*ClausesElim0_iff`
and `limitClauses_elim0_iff`, Theorem W with empty tuples gives Theorem C.
Proved as `Assembly.cFromW` in `Assembly/Necessity.lean`. -/
def CFromW (p : ℕ) [Fact p.Prime] : Prop := TheoremW.Statement.{u} p → TheoremC.Statement.{u} p

end AbelianPGroups.TheoremC
