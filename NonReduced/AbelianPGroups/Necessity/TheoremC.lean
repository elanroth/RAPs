/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Necessity.Limit
import AbelianPGroups.Necessity.Odd
import AbelianPGroups.Necessity.Even
import AbelianPGroups.Invariants.InducedMapLemmas
import AbelianPGroups.Targets.TheoremC

/-!
# Theorem C, necessity (parameter-free case)

[Sc, Theorem 8.1] (= [BF, Corollary 1.2(ii)]): Theorem C is
Theorem W with empty tuples. This file proves the necessity direction (`→`) of each of the three
parts of `TheoremC.Statement`, each stated literally as that direction of the target:

* `TheoremC.limitPart_mp` : the `→` direction of `TheoremC.LimitPart`, proved outright, from
  `TheoremW.limitNecessity` (`Necessity/Limit.lean`) and `limitClauses_elim0_iff`.
* `TheoremC.oddPart_mp_of_oddNecessity`, `TheoremC.evenPart_mp_of_evenNecessity` : the `→`
  directions of `TheoremC.OddPart` and `TheoremC.EvenPart` from Theorem W's necessity
  (`TheoremW.OddNecessity`, `TheoremW.EvenNecessity`) taken as a hypothesis. With empty tuples the
  clauses of Theorem W are those of Theorem C (`TheoremC.oddClausesElim0_iff`,
  `TheoremC.evenClausesElim0_iff`).
* `TheoremC.oddPart_mp`, `TheoremC.evenPart_mp` : the same with no hypothesis, from
  `TheoremW.oddNecessity` (`Necessity/Odd.lean`) and `TheoremW.evenNecessity`
  (`Necessity/Even.lean`).
* `TheoremC.statement_of_mpr` : `TheoremC.Statement` from the three `←` halves alone.
-/

universe u

open Ordinal

namespace AbelianPGroups.TheoremC

/-- **Theorem C, part 3, necessity**: the `→` direction of `TheoremC.LimitPart`. -/
theorem limitPart_mp (p : ℕ) [Fact p.Prime] :
    ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → Order.IsSuccLimit α →
      (BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) → CBase p A B α) :=
  fun _ _ _ _ _ _ _ _ α hα hl h =>
    (limitClauses_elim0_iff _ _).1 (TheoremW.limitNecessity p α hα (Or.inl hl) _ _ h)

/-- **Theorem C, part 1, necessity, from Theorem W**: the `→` direction of `TheoremC.OddPart`,
given `TheoremW.OddNecessity` (explicit hypothesis). -/
theorem oddPart_mp_of_oddNecessity (p : ℕ) [Fact p.Prime]
    (hW : TheoremW.OddNecessity.{u} p) :
    ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        COddClauses p A B α) :=
  fun _ _ _ _ _ _ _ _ α hα h => (oddClausesElim0_iff p α).1 (hW α hα _ _ h)

/-- **Theorem C, part 2, necessity, from Theorem W**: the `→` direction of `TheoremC.EvenPart`,
given `TheoremW.EvenNecessity` (explicit hypothesis). -/
theorem evenPart_mp_of_evenNecessity (p : ℕ) [Fact p.Prime]
    (hW : TheoremW.EvenNecessity.{u} p) :
    ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        CEvenClauses p A B α) :=
  fun _ _ _ _ _ _ _ _ α hα h => (evenClausesElim0_iff p α).1 (hW α hα _ _ h)

/-- **Theorem C, part 1, necessity**: the `→` direction of `TheoremC.OddPart`, unconditional. -/
theorem oddPart_mp (p : ℕ) [Fact p.Prime] :
    ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        COddClauses p A B α) :=
  oddPart_mp_of_oddNecessity p (TheoremW.oddNecessity p)

/-- **Theorem C, part 2, necessity**: the `→` direction of `TheoremC.EvenPart`, unconditional. -/
theorem evenPart_mp (p : ℕ) [Fact p.Prime] :
    ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        CEvenClauses p A B α) :=
  evenPart_mp_of_evenNecessity p (TheoremW.evenNecessity p)

/-- The three statements above are the `→` halves of the targets: from them and the three `←`
halves, `TheoremC.Statement` follows. Its only hypotheses are the `←` halves (sufficiency). -/
theorem statement_of_mpr (p : ℕ) [Fact p.Prime]
    (ho : ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (COddClauses p A B α →
        BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)))
    (he : ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (CEvenClauses p A B α →
        BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)))
    (hl : ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → Order.IsSuccLimit α →
      (CBase p A B α → BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))) :
    TheoremC.Statement.{u} p :=
  ⟨fun _ _ _ _ _ _ _ _ α hα =>
      ⟨oddPart_mp p α hα, ho α hα⟩,
    fun _ _ _ _ _ _ _ _ α hα =>
      ⟨evenPart_mp p α hα, he α hα⟩,
    fun _ _ _ _ _ _ _ _ α hα hl' => ⟨limitPart_mp p α hα hl', hl α hα hl'⟩⟩

end AbelianPGroups.TheoremC
