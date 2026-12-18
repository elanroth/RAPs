/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Characterization

/-!
# The induction behind the characterization

This file pins the statements that the proof of the characterization theorems is assembled
from: the recursive clause of `BFRel`, the case split of ordinals into zero, odd, even and
limit, the passage from odd data to data one level down in each case, the well-founded
induction that proves sufficiency at every rank without further hypotheses, the first
necessity facts at ranks one and two, and the characterization theorems themselves. The
test fails if one of these steps acquires a hypothesis (countability, finiteness), loses a
case, or changes orientation.
-/

open Ordinal
open AlgebraicBFConditions

universe u

/-- At a positive rank `α`, `(G, ā) ≤_α (H, b̄)` iff every finite challenge from `H` has a
response from `G` at every smaller rank, in the reverse orientation. -/
noncomputable example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (α : Ordinal.{0}) (hα : α ≠ 0)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel α n a b ↔
      ∀ β (_hβ : β < α) (m : ℕ) (c : Fin m → H),
        ∃ d : Fin m → G,
          BFRelReverse β (n + m) (Fin.append b c) (Fin.append a d) :=
  bfRel_positive_iff α hα a b

/-- Every ordinal is `0`, `2α + 1`, `2α + 2`, or a limit. -/
example (γ : Ordinal.{0}) :
    γ = 0 ∨
      (∃ α : Ordinal.{0}, γ = 2 * α + 1) ∨
      (∃ α : Ordinal.{0}, γ = 2 * α + 2) ∨
      Order.IsSuccLimit γ :=
  Ordinal.zero_odd_even_limit_cases γ

/-- At a limit `α`, `2α = α`, so the odd rank `2α + 1` sits directly above the limit rank
`α`. -/
example {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) : 2 * α = α :=
  Ordinal.two_mul_eq_self_of_isSuccLimit hα

/-- Limit data at `α` gives strong even data at every `δ` with `δ + 1 ≤ α`. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α δ : Ordinal.{0}} (hδα : Order.succ δ ≤ α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFLimitCondData p hG hH α a b) :
    AlgBFEvenStrongCondData p hG hH δ a b :=
  C.toEvenStrong p hG hH hδα

/-- When `λ_G < ω·α + ω`, odd data at `α` answers every finite challenge from `H` with limit
data at `α` in the reverse orientation; no relation-level induction is used. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ c : Fin m → G,
      Nonempty (AlgBFLimitCondData p hH hG α
        (Fin.append b d) (Fin.append a c)) :=
  exists_finiteTuple_limitPredecessorData_of_oddData_of_boundedTarget
    p hG hH C hGcap d

/-- When `ω·α + ω ≤ λ_G`, the countdown embeds any finite subgroup `D ⊇ ⟨b̄⟩` of `H` into
`G`, extending the tuple isomorphism, preserving heights below `ω·α`, and with the height
floor at `ω·α`. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (hD : Set.Finite (D : Set H))
    (hmarkD : tupleSubgroup b ≤ D) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      IsHeightFloorAt p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hmarkD x.property⟩ : G) =
          (C.iso.equiv x : G) :=
  AlgebraicBFConditions.OddLongCountdown.finite_countdown_within
    p hG hH C hlong D hD hmarkD

/-- Odd sufficiency in the case `ω·α + ω ≤ λ_G` follows from strong even sufficiency at the
predecessor of `α` (if `α` is a successor) and limit sufficiency at `α` (if `α` is a
limit). -/
example {p : ℕ} [Fact p.Prime]
    {α : Ordinal.{0}}
    (hSucc : ∀ δ : Ordinal.{0}, α = Order.succ δ →
      AlgBFEvenStrongSufficiencyAt.{u} p δ)
    (hLimit : Order.IsSuccLimit α →
      AlgBFLimitSufficiencyAt.{u} p α) :
    AlgBFOddLongSufficiencyAt.{u} p α :=
  AlgBFOddLongSufficiencyAt.of_parameter_cases p hSucc hLimit

/-- Odd sufficiency in the case `ω·α + ω ≤ λ_G` at every `α` gives sufficiency at every
rank. -/
example {p : ℕ} [Fact p.Prime]
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (γ : Ordinal.{0}) : AlgBFSufficiencyAtRank.{u} p γ :=
  algBFSufficiencyAtRank_of_oddLong p hLong γ

/-- The same hypothesis gives the odd, strong even and limit sufficiency statements at
each `α`. -/
example {p : ℕ} [Fact p.Prime]
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (α : Ordinal.{0}) :
    AlgBFOddSufficiencyAt.{u} p α ∧
      AlgBFEvenStrongSufficiencyAt.{u} p α ∧
      AlgBFLimitSufficiencyAt.{u} p α :=
  ⟨algBFOddSufficiencyAt_of_oddLong p hLong α,
    algBFEvenStrongSufficiencyAt_of_oddLong p hLong α,
    algBFLimitSufficiencyAt_of_oddLong p hLong α⟩

/-- Sufficiency holds at every rank, with no hypotheses. -/
example {p : ℕ} [Fact p.Prime] (γ : Ordinal.{0}) :
    AlgBFSufficiencyAtRank.{u} p γ :=
  algBFSufficiencyAtRank p γ

/-- Odd, strong even and limit sufficiency hold at every `α`. -/
example {p : ℕ} [Fact p.Prime] (α : Ordinal.{0}) :
    AlgBFOddSufficiencyAt.{u} p α ∧
      AlgBFEvenStrongSufficiencyAt.{u} p α ∧
      AlgBFLimitSufficiencyAt.{u} p α :=
  ⟨algBFOddSufficiencyAt p α,
    algBFEvenStrongSufficiencyAt p α,
    algBFLimitSufficiencyAt p α⟩

/-- At a positive rank, every finite challenge from `H` has a response `c` from `G` such that
the enlarged tuples generate isomorphic subgroups. -/
noncomputable example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {α : Ordinal.{0}} (hα : α ≠ 0)
    {a : Fin n → G} {b : Fin n → H}
    (h : BFRel α n a b) {m : ℕ} (d : Fin m → H) :
    ∃ c : Fin m → G,
      Nonempty (TupleIsoMap (Fin.append a c) (Fin.append b d)) :=
  exists_finiteTuple_baseResponse_of_bfRel hα h d

/-- `≤_1` gives a tuple isomorphism satisfying the height floor at every finite level, in
arbitrary groups. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    ∃ C : TupleIsoMap a b,
      ∀ k : ℕ,
        IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}) :=
  AlgBFNecessity.exists_tupleIsoMap_natFloor_of_bfRel_one p h

/-- Hence `≤_1` gives the height clause of the odd condition at `α = 0`, in arbitrary
groups. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    GeneratedHeightsDirectional p 0 ω a b :=
  AlgBFNecessity.generatedHeightsDirectional_zero_of_bfRel_one p h

/-- `≤_1` gives `min(λ_H, ω) ≤ λ_G`, the length clause of the odd condition at `α = 0`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    min (ulmLength p (G := H) hH : Ordinal.{0}) ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) :=
  AlgBFNecessity.length_min_omega_le_of_bfRel_one p hG hH h

/-- When `P_β(G)` is infinite, the room–kernel budget at `β` holds for any tuple
isomorphism with the height floor; only finite `P_β(G)` needs an argument. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H} (C : TupleIsoMap a b)
    (β : Ordinal.{0})
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p C.equiv.toAddMonoidHom β)
    (hinfinite : Set.Infinite (pSocleAt p β (G := G) : Set G)) :
    KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β hsucc hβ :=
  AlgBFNecessity.kernelRoomBudgetAt_of_infinite_targetSocle
    p hG hH C β hsucc hβ hinfinite

/-- For finite groups, `≤_1` gives a tuple isomorphism satisfying the height floor and the
room–kernel budget at every height. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H]
    {n : ℕ} (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    ∃ (C : TupleIsoMap a b) (hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom),
      ∀ β : Ordinal.{0},
        KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
          (hfloor (Order.succ β)) (hfloor β) :=
  AlgBFNecessity.exists_kernelRoomBudget_of_finite_bfRel_one p hH h

/-- The odd characterization at `α = 0`, for finite groups. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel 1 n a b ↔ AlgBFOddCond p hG hH 0 a b :=
  bf_one_iff_algebraic_odd_zero_finite p hG hH a b

/-- The odd characterization at `α = 0`, for countable groups. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel 1 n a b ↔ AlgBFOddCond p hG hH 0 a b :=
  bf_one_iff_algebraic_odd_zero p hG hH a b

/-- **The even characterization.** -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    BFRel (2 * α + 2) n a b ↔
      AlgBFEvenCond p hG hH α a b :=
  bf_even_iff_algebraic p hG hH α a b

/-- `≤_2` transfers every finite linearly independent family in the Ulm quotient at a
finite level `k` from `H` to `G`. -/
noncomputable example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b)
    (v : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := H))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := G),
      LinearIndependent (ZMod p) w :=
  AlgBFNecessity.exists_ulmQuotient_linearIndependent_response_nat p h v hv

/-- For countable groups, `≤_2` gives `f_k(H) ≤ f_k(G)` for every finite `k`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) (k : ℕ) :
    ulmInvariant p (k : Ordinal.{0}) (G := H) ≤
      ulmInvariant p (k : Ordinal.{0}) (G := G) :=
  AlgBFNecessity.ulmInvariant_nat_le_of_bfRel_two p h k

/-- The strong even condition is sufficient for `≤_{2α+2}`. It is not necessary, which is
why it is separate from `AlgBFEvenCond`. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    {n : ℕ} (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    AlgBFEvenStrongCond p hG hH α a b → BFRel (2 * α + 2) n a b :=
  bf_even_of_strong_algebraic p hG hH α a b

/-- The three characterization theorems at every rank, as one statement. -/
example {p : ℕ} [Fact p.Prime] (γ : Ordinal.{0}) :
    AlgBFCharacterizationAtRank p γ :=
  algBFCharacterizationAtRank p γ

/-- Necessity at every rank, as one statement. -/
example {p : ℕ} [Fact p.Prime] (γ : Ordinal.{0}) :
    AlgBFNecessityAtRank p γ :=
  algBFNecessityAtRank p γ
