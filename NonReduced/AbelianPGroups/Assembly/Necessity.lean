/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Necessity.TheoremC
import AbelianPGroups.Extension.LemmaV
import AbelianPGroups.Structure.FactS

/-!
# Necessity of Theorems W and C, and the isomorphic case

Named compositions, so that the sufficiency proofs and the final assembly can cite one name each.
Every theorem here is a one-line composition of results proved elsewhere; nothing is re-proved.

## Main results
* Theorem W, necessity, as the three target constants (`TheoremW.OddNecessity`,
  `TheoremW.EvenNecessity`, `TheoremW.LimitNecessity`): `Assembly.oddNecessity`,
  `Assembly.evenNecessity`, `Assembly.limitNecessity`, and their conjunction
  `Assembly.theoremW_necessity`.
* `Assembly.theoremW_of_sufficiency`: `TheoremW.Statement` from the three sufficiency targets.
* Theorem C, necessity: `Assembly.theoremC_necessity` (the three `→` halves of
  `TheoremC.Statement`), and `Assembly.theoremC_of_mpr` (`TheoremC.Statement` from the three `←`
  halves).
* `Assembly.cFromW : TheoremC.CFromW p` ([BF, Corollary 1.2(ii)]: Theorem C from
  Theorem W), with no hypothesis.
* `Assembly.isoCase`: `Targets.IsoCase p` ([BF, Proposition 4.3]) from Kaplansky's Exercise 38,
  Zippin (b) and Ulm's theorem, as `isoCase hK (lemmaShort hZ hU)`.
-/

universe u

open Ordinal

namespace AbelianPGroups.Assembly

variable (p : ℕ) [Fact p.Prime]

/-- **Theorem W, part 1, necessity** ([BF, Theorem 3.1]). -/
theorem oddNecessity : TheoremW.OddNecessity.{u} p := TheoremW.oddNecessity p

/-- **Theorem W, part 2, necessity**. -/
theorem evenNecessity : TheoremW.EvenNecessity.{u} p := TheoremW.evenNecessity p

/-- **Theorem W, part 3, necessity**. -/
theorem limitNecessity : TheoremW.LimitNecessity.{u} p := TheoremW.limitNecessity p

/-- **Theorem W, necessity**, all three parts. -/
theorem theoremW_necessity :
    TheoremW.OddNecessity.{u} p ∧ TheoremW.EvenNecessity.{u} p ∧ TheoremW.LimitNecessity.{u} p :=
  ⟨oddNecessity p, evenNecessity p, limitNecessity p⟩

/-- **Theorem W from its sufficiency halves.** -/
theorem theoremW_of_sufficiency (ho : TheoremW.OddSufficiency.{u} p)
    (he : TheoremW.EvenSufficiency.{u} p) (hl : TheoremW.LimitSufficiency.{u} p) :
    TheoremW.Statement.{u} p :=
  ⟨TheoremW.odd_of_nec_suff p (oddNecessity p) ho,
    TheoremW.even_of_nec_suff p (evenNecessity p) he,
    TheoremW.limit_of_nec_suff p (limitNecessity p) hl⟩

/-- **Theorem C, necessity** ([Sc, Theorem 8.1]): the `→` halves of the three
parts of `TheoremC.Statement`. -/
theorem theoremC_necessity :
    (∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        COddClauses p A B α)) ∧
    (∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ →
      (BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) →
        CEvenClauses p A B α)) ∧
    (∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
      [Countable A] [Countable B] (α : Ordinal.{u}), α < ω₁ → Order.IsSuccLimit α →
      (BFRel α (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) → CBase p A B α)) :=
  ⟨TheoremC.oddPart_mp p, TheoremC.evenPart_mp p, TheoremC.limitPart_mp p⟩

/-- **Theorem C from its sufficiency halves**: the `←` halves of the three parts give
`TheoremC.Statement` (`TheoremC.statement_of_mpr`). -/
theorem theoremC_of_mpr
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
  TheoremC.statement_of_mpr p ho he hl

/-- **Target `TheoremC.CFromW`** ([BF, Corollary 1.2(ii)]): Theorem W with empty
tuples is Theorem C, through `TheoremC.oddClausesElim0_iff`, `TheoremC.evenClausesElim0_iff` and
`limitClauses_elim0_iff`. -/
theorem cFromW : TheoremC.CFromW.{u} p := by
  rintro ⟨ho, he, hl⟩
  exact ⟨fun A B _ _ _ _ _ _ α hα => (ho α hα _ _).trans (TheoremC.oddClausesElim0_iff p α),
    fun A B _ _ _ _ _ _ α hα => (he α hα _ _).trans (TheoremC.evenClausesElim0_iff p α),
    fun A B _ _ _ _ _ _ α hα hl' => (hl α hα (Or.inl hl') _ _).trans (limitClauses_elim0_iff _ _)⟩

variable {p}

/-- **[BF, Proposition 4.3]** from the classical inputs: Kaplansky's
Exercise 38 (for Lemma V), Zippin (b) and Ulm's theorem (for Lemma 4.2, `lemmaShort`). -/
theorem isoCase (hK : Targets.KaplanskyEx38.{u} p) (hZ : Targets.ZippinB.{u} p)
    (hU : Targets.Ulm.{u} p) : Targets.IsoCase.{u} p :=
  AbelianPGroups.isoCase hK (lemmaShort hZ hU)

end AbelianPGroups.Assembly
