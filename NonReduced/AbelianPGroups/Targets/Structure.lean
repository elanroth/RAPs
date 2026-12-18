/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.Basic.PPrimary

/-!
# Targets: structure of a `p`-group with a divisible part (splitting, (F), Facts T and S)

All `def ... : Prop`. References: [Sc, Section 2.2] (Lemmas 2.1 = F1 and
2.2 = (F)); [BF, Section 6], "Two facts" (Facts T and S). Related lemmas elsewhere in the
library: `ulmSubgroup_eq_divisiblePart_iff`, `socleDim_of_reducedLength_le`,
`ulmDim_of_reducedLength_le` (the first clauses of Fact T).

* `Splitting` : `D_G` has a reduced complement (needs `Module.Baer.of_divisible`).
* `ComplementLength` : any complement `R` of `D_G` has `reducedLength p R = reducedLength p G`
  and is reduced (so `reducedLength` is the Barwise-Eklof length).
* `FactF` : `G_β = D ⊕ R_β`, `h(u + r) = h_R(r)`, `dim P^G_β = d_G + dim P^R_β`,
  `u_G(β) = u_R(β)`.
* `CountableStabilization` : `λ_G < ω₁` for countable `G`.
* `FactT` : beyond `λ_G`, heights `≥ β` are `⊤`, rooms and jump spaces are constant.
* `FactS` : `dim P_β < ℵ₀` forces `d_G < ℵ₀` and `λ_G < β + ω` (needs Zippin (b) on `R`).
* `DivisibleClassification` : divisible `p`-groups of equal divisible rank are isomorphic
  ([Sc, Lemma 2.1]; countable case suffices).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- `G = D ⊕ R` with `R` reduced ([F, Ch. 4, Thm 2.5]; [Sc, Lemma 2.1]).
Proved as `splitting` in `Structure/Splitting.lean`. -/
@[nolint unusedArguments]
def Splitting (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G],
    ∃ R : AddSubgroup G, IsCompl (divisiblePart p G) R ∧ IsReduced p R

/-- Every complement of `D_G` is reduced, and its length is `λ_G`.
Proved as `complementLength` in `Structure/Splitting.lean`. -/
@[nolint unusedArguments]
def ComplementLength (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] (R : AddSubgroup G),
    IsCompl (divisiblePart p G) R → IsReduced p R ∧ reducedLength p R = reducedLength p G

/-- **Fact (F)** ([Sc, Lemma 2.2]), for any complement `R` of `D = D_G`:
`G_β = D ⊕ R_β`, `h_G(u + r) = h_R(r)` for `u ∈ D`, `r ∈ R`, `dim P^G_β = d_G + dim P^R_β`, and
`u_G(β) = u_R(β)`. Dimensions are added, never subtracted.
Proved as `factF` in `Structure/FactF.lean`. -/
@[nolint unusedArguments]
def FactF (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] (R : AddSubgroup G),
    IsCompl (divisiblePart p G) R → ∀ β : Ordinal.{u},
      ulmSubgroup p G β = divisiblePart p G ⊔ (ulmSubgroup p R β).map R.subtype ∧
      (∀ u ∈ divisiblePart p G, ∀ r : R, ulmHeight p G (u + r) = ulmHeight p R r) ∧
      socleDim p G β = divisibleRank p G + socleDim p R β ∧
      ulmDim p G β = ulmDim p R β

/-- The filtration of a countable group stabilizes at a countable ordinal: `λ_G < ω₁`.
Proved as `countableStabilization` in `Structure/FactF.lean`. -/
def CountableStabilization (p : ℕ) : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [Countable G], reducedLength p G < ω₁

/-- **Fact T** ([BF, Section 6]), the clauses not in `Filtration/Lemmas.lean`: for
`β ≥ λ_G`, `h(x) ≥ β ↔ h(x) = ∞`, and rooms and jump spaces do not depend on `β`.
Proved as `factT` in `Structure/FactF.lean`. -/
@[nolint unusedArguments]
def FactT (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] (β : Ordinal.{u}),
    reducedLength p G ≤ β →
      (∀ x : G, (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x ↔ ulmHeight p G x = ⊤) ∧
      ∀ E : AddSubgroup G, roomDim p E β = roomDim p E (reducedLength p G) ∧
        jumpDim p E β = jumpDim p E (reducedLength p G)

/-- **Fact S** ([BF, Section 6]): if `dim P^G_β` is finite then `d_G` is finite and
`λ_G < β + ω`. Proof: (F) and [M, Prop. 3.4] (Zippin (b)) on the reduced part.
Proved as `Unconditional.factS` in `Assembly/Main.lean` (conditional form `factS hZ` in
`Structure/FactS.lean`). -/
@[nolint unusedArguments]
def FactS (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [IsPPrimary p G] [Countable G] (β : Ordinal.{u}),
    socleDim p G β < ℵ₀ → divisibleRank p G < ℵ₀ ∧ reducedLength p G < β + ω

/-- Divisible `p`-groups with the same divisible rank are isomorphic ([Sc, Lemma 2.1];
[F, Ch. 4, Thm 3.1]). No countability is assumed: the proof does not use it.
Proved as `divisibleClassification` in `Structure/Splitting.lean`. -/
@[nolint unusedArguments]
def DivisibleClassification (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G H : Type u⦄ [AddCommGroup G] [AddCommGroup H] [IsPPrimary p G] [IsPPrimary p H],
    divisiblePart p G = ⊤ → divisiblePart p H = ⊤ →
      divisibleRank p G = divisibleRank p H → Nonempty (G ≃+ H)

end AbelianPGroups.Targets
