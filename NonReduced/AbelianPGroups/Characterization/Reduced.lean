/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Necessity
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.Classical.Zippin
import AbelianPGroups.Classical.Ulm

/-!
# The reduced case: [BF, Corollary 1.2(i)] and the characterization theorem of [M]

[BF, Corollary 1.2(i)]: on reduced groups, given the other clauses of Theorem W, clause (b*) is
equivalent to the length clause (b) of the characterization theorem of [M], so Theorem W
restricted to reduced groups is that theorem.

**What the proof uses.** On a reduced group the divisible rank is `0`, so given (c) clause (b*)
always holds (`TheoremC.socleClause_iff`, with `d_A = d_B = 0`). The length clause of [M] follows
from the core clauses alone: [BF, Lemma 4.2] (`lemmaShort`) gives "`λ_A = λ_B < θ`, or both `≥ θ`"
(that is part 3); in part 1, Lemma 3.2(i) (`lemmaSocle`) gives `dim P^B_β ≤ dim P^A_β` on the
window, and on a reduced group `P_β = 0 ↔ β ≥ λ`; in part 2, Lemma 3.2(ii) gives equality on the
window. So in each part both sides of the iff hold under the core clauses. The classical inputs
(Zippin (b), Ulm) are used through `Classical.zippinB`, `Classical.ulm`, proved outright.

The characterization theorem of [M] (`Targets.M52*`): necessity is outright (Theorem W necessity,
then the restriction); sufficiency is Theorem W sufficiency, taken here as an explicit hypothesis
(`TheoremW.OddSufficiency p` etc.); `Assembly/Main.lean` discharges it (`m52Odd`, `m52Even`,
`m52Limit`, outright).

## Main results
* `socleDim_eq_zero_iff_of_isReduced` (reduced: `P_β = 0` iff `λ ≤ β`) is in
  `Structure/FactS.lean`, `divisibleRank_eq_zero_of_isReduced` in `Invariants/Socle.lean`.
* `ReducedScott.eq_bot_of_inf_torsionBy_eq_bot` (a subgroup with no element of order `p` is
  `0`), `ReducedScott.isReduced_of_divisibleRank_eq_zero`,
  `ReducedScott.ulmSubgroup_eq_bot_of_socleDim_eq_zero`.
* `bstar_of_isReduced` : on reduced groups, (c) gives (b*).
* targets `restrictBstarOdd`, `restrictBstarEven`, `restrictBstarLimit` (outright).
* `m52Odd_mp`, `m52Even_mp`, `m52Limit_mp` : the `→` halves of the characterization theorem of
  [M] (outright).
* targets `m52Odd_of_oddSufficiency`, `m52Even_of_evenSufficiency`,
  `m52Limit_of_limitSufficiency` (from the sufficiency half of Theorem W), and
  `m52Odd_of_oddPart` etc. (from the part of Theorem W).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### Reduced from the socle (namespace `ReducedScott`) -/

namespace ReducedScott

section General

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-- In a `p`-primary group a subgroup with no element of order `p` is trivial. -/
theorem eq_bot_of_inf_torsionBy_eq_bot [IsPPrimary p G] {S : AddSubgroup G}
    (h : S ⊓ AddSubgroup.torsionBy G (p : ℤ) = ⊥) : S = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall S).2 fun x hx => ?_
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := p) x
  induction k generalizing x with
  | zero => simpa using hk
  | succ k ih =>
    refine ih _ hx ?_
    have hmem : p ^ k • x ∈ S ⊓ AddSubgroup.torsionBy G (p : ℤ) := by
      refine AddSubgroup.mem_inf.2 ⟨S.nsmul_mem hx _, ?_⟩
      rwa [AddSubgroup.torsionBy.nsmul_iff, smul_smul, ← pow_succ']
    exact AddSubgroup.mem_bot.1 (h ▸ hmem)

variable [Fact p.Prime]

/-- A `p`-group with divisible rank `0` is reduced. -/
theorem isReduced_of_divisibleRank_eq_zero [IsPPrimary p G] (h : divisibleRank p G = 0) :
    IsReduced p G := by
  have h1 := socleDim_of_reducedLength_le (p := p) (G := G) (le_refl (reducedLength p G))
  rw [h, socleDim_eq_zero_iff, socle_of_reducedLength_le le_rfl] at h1
  exact eq_bot_of_inf_torsionBy_eq_bot h1

/-- In a `p`-group, `dim P_β = 0` gives `G_β = 0`. -/
theorem ulmSubgroup_eq_bot_of_socleDim_eq_zero [IsPPrimary p G] {β : Ordinal.{u}}
    (h : socleDim p G β = 0) : ulmSubgroup p G β = ⊥ :=
  eq_bot_of_inf_torsionBy_eq_bot (socleDim_eq_zero_iff.1 h)

end General

end ReducedScott

section Restrict

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]

/-- On reduced groups, clause (c) gives (b*) (`TheoremC.socleClause_iff` with `d_A = d_B = 0`). -/
theorem bstar_of_isReduced (hA : IsReduced p A) (hB : IsReduced p B) {α : Ordinal.{u}}
    (hα : α < ω₁) (hc : ∀ β < ω * α, ulmDim p B β = ulmDim p A β) :
    ∀ β < ω * α, socleDim p A β = socleDim p B β :=
  (TheoremC.socleClause_iff Classical.zippinB (Classical.ulm p) α hα
    (fun β hβ => (hc β hβ).symm)).2 fun _ => by
      rw [divisibleRank_eq_zero_of_isReduced hA, divisibleRank_eq_zero_of_isReduced hB]

/-- [BF, Lemma 4.2] (`lemmaShort`) as the part-3 length clause of [M]: under (c), `λ_A = λ_B < θ`,
or both are `≥ θ`. No reducedness needed. -/
theorem paperLengthLimit_of_ulmDim {α : Ordinal.{u}} (hα : α < ω₁)
    (hc : ∀ β < ω * α, ulmDim p B β = ulmDim p A β) : paperLengthLimit p A B α := by
  obtain ⟨hiff, heq⟩ := lemmaShort Classical.zippinB (Classical.ulm p) α hα hc
  by_cases hB : reducedLength p B < ω * α
  · exact Or.inl ⟨(heq hB).1, hiff.2 hB⟩
  · exact Or.inr ⟨not_lt.1 fun hA => hB (hiff.1 hA), not_lt.1 hB⟩

/-- Part 1 of the length clause from the core: on the window `dim P^B_β ≤ dim P^A_β`
(Lemma 3.2(i)), and on reduced groups `P_β = 0 ↔ β ≥ λ`. -/
theorem paperLengthOdd_of_oddCore (hA : IsReduced p A) (hB : IsReduced p B) {α : Ordinal.{u}}
    (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : OddCore p α a b) :
    paperLengthOdd p A B α := by
  rcases paperLengthLimit_of_ulmDim hα h.c_ulm with h1 | ⟨hθA, hθB⟩
  · exact Or.inl h1
  refine Or.inr ⟨hθB, ?_⟩
  by_contra hlt
  obtain ⟨hAB, hAω⟩ := lt_min_iff.1 (not_le.1 hlt)
  have hsoc := ((lemmaSocle (p := p)) α a b).1 h.a_iso h.d_room h.e_height
    (reducedLength p A) hθA hAω
  rw [(socleDim_eq_zero_iff_of_isReduced hA).2 le_rfl, nonpos_iff_eq_zero,
    socleDim_eq_zero_iff_of_isReduced hB] at hsoc
  exact absurd hAB (not_lt.2 hsoc)

/-- Part 2 of the length clause from the core: on the window `dim P^B_β = dim P^A_β`
(Lemma 3.2(ii)). -/
theorem paperLengthEven_of_evenCore (hA : IsReduced p A) (hB : IsReduced p B) {α : Ordinal.{u}}
    (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : EvenCore p α a b) :
    paperLengthEven p A B α := by
  rcases paperLengthLimit_of_ulmDim hα h.c_ulm with ⟨heq, hlt⟩ | ⟨hθA, hθB⟩
  · exact Or.inl ⟨heq, hlt.trans (lt_add_of_pos_right _ omega0_pos)⟩
  have hw := ((lemmaSocle (p := p)) α a b).2.1 h.a_iso h.d_room h.e_height
  -- on the window, `λ_A ≤ β ↔ λ_B ≤ β`
  have key : ∀ β, ω * α ≤ β → β < ω * α + ω →
      (reducedLength p A ≤ β ↔ reducedLength p B ≤ β) := fun β h1 h2 => by
    rw [← socleDim_eq_zero_iff_of_isReduced hA, ← socleDim_eq_zero_iff_of_isReduced hB,
      hw β h1 h2]
  by_cases hAω : reducedLength p A < ω * α + ω
  · have hBA := (key _ hθA hAω).1 le_rfl
    have hAB := (key _ hθB (hBA.trans_lt hAω)).2 le_rfl
    exact Or.inl ⟨le_antisymm hAB hBA, hAω⟩
  · by_cases hBω : reducedLength p B < ω * α + ω
    · exact absurd (((key _ hθB hBω).2 le_rfl).trans_lt hBω) hAω
    · exact Or.inr ⟨not_lt.1 hAω, not_lt.1 hBω⟩

end Restrict

/-! ### The targets `RestrictBstar*` (Corollary 1.2(i)) -/

section Targets

variable (p : ℕ) [Fact p.Prime]

/-- **Target `RestrictBstarOdd`** ([BF, Corollary 1.2(i)], part 1), outright. -/
theorem restrictBstarOdd : Targets.RestrictBstarOdd.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα n a b h
  exact ⟨fun _ => paperLengthOdd_of_oddCore hA hB hα h,
    fun _ => bstar_of_isReduced hA hB hα h.c_ulm⟩

/-- **Target `RestrictBstarEven`** (Corollary 1.2(i), part 2), outright. -/
theorem restrictBstarEven : Targets.RestrictBstarEven.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα n a b h
  exact ⟨fun _ => paperLengthEven_of_evenCore hA hB hα h,
    fun _ => bstar_of_isReduced hA hB hα h.c_ulm⟩

/-- **Target `RestrictBstarLimit`** (Corollary 1.2(i), part 3), outright. -/
theorem restrictBstarLimit : Targets.RestrictBstarLimit.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα _ n a b h
  exact ⟨fun _ => paperLengthLimit_of_ulmDim hα h.c_ulm,
    fun _ => bstar_of_isReduced hA hB hα h.c_ulm⟩

/-! ### The characterization theorem of [M]: necessity outright, sufficiency from Theorem W -/

/-- The characterization theorem of [M], part 1, `→`, outright (Theorem W necessity and
Corollary 1.2(i)). -/
theorem m52Odd_mp {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A]
    [IsPPrimary p B] [Countable A] [Countable B] (hA : IsReduced p A) (hB : IsReduced p B)
    {α : Ordinal.{u}} (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 1) a b) : OddCore p α a b ∧ paperLengthOdd p A B α :=
  have hW := TheoremW.oddNecessity p α hα a b h
  ⟨hW.toOddCore, paperLengthOdd_of_oddCore hA hB hα hW.toOddCore⟩

/-- The characterization theorem of [M], part 2, `→`, outright. -/
theorem m52Even_mp {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A]
    [IsPPrimary p B] [Countable A] [Countable B] (hA : IsReduced p A) (hB : IsReduced p B)
    {α : Ordinal.{u}} (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 2) a b) : EvenCore p α a b ∧ paperLengthEven p A B α :=
  have hW := TheoremW.evenNecessity p α hα a b h
  ⟨hW.toEvenCore, paperLengthEven_of_evenCore hA hB hα hW.toEvenCore⟩

/-- The characterization theorem of [M], part 3, `→`, outright. -/
theorem m52Limit_mp {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A]
    [IsPPrimary p B] [Countable A] [Countable B] {α : Ordinal.{u}} (hα : α < ω₁)
    (hl : Order.IsSuccLimit α ∨ α = 0) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel α a b) : LimitCore p α a b ∧ paperLengthLimit p A B α :=
  have hW := TheoremW.limitNecessity p α hα hl a b h
  ⟨hW.toLimitCore, paperLengthLimit_of_ulmDim hα hW.c_ulm⟩

/-- **Target `M52Odd`** (the characterization theorem of [M], part 1) from Theorem W, part 1,
sufficiency. -/
theorem m52Odd_of_oddSufficiency (hS : TheoremW.OddSufficiency.{u} p) :
    Targets.M52Odd.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα n a b
  exact ⟨m52Odd_mp p hA hB hα, fun ⟨h, _⟩ =>
    hS α hα a b ⟨h, bstar_of_isReduced hA hB hα h.c_ulm⟩⟩

/-- **Target `M52Even`** (the characterization theorem of [M], part 2) from Theorem W, part 2,
sufficiency. -/
theorem m52Even_of_evenSufficiency (hS : TheoremW.EvenSufficiency.{u} p) :
    Targets.M52Even.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα n a b
  exact ⟨m52Even_mp p hA hB hα, fun ⟨h, _⟩ =>
    hS α hα a b ⟨h, bstar_of_isReduced hA hB hα h.c_ulm⟩⟩

/-- **Target `M52Limit`** (the characterization theorem of [M], part 3) from Theorem W, part 3,
sufficiency. -/
theorem m52Limit_of_limitSufficiency (hS : TheoremW.LimitSufficiency.{u} p) :
    Targets.M52Limit.{u} p := by
  intro A B _ _ _ _ _ _ hA hB α hα hl n a b
  exact ⟨m52Limit_mp p hα hl, fun ⟨h, _⟩ =>
    hS α hα hl a b ⟨h, bstar_of_isReduced hA hB hα h.c_ulm⟩⟩

/-- **Target `M52Odd`** from Theorem W, part 1. -/
theorem m52Odd_of_oddPart (hW : TheoremW.OddPart.{u} p) : Targets.M52Odd.{u} p :=
  m52Odd_of_oddSufficiency p fun _ _ _ _ _ _ _ _ α hα _ a b => (hW α hα a b).2

/-- **Target `M52Even`** from Theorem W, part 2. -/
theorem m52Even_of_evenPart (hW : TheoremW.EvenPart.{u} p) : Targets.M52Even.{u} p :=
  m52Even_of_evenSufficiency p fun _ _ _ _ _ _ _ _ α hα _ a b => (hW α hα a b).2

/-- **Target `M52Limit`** from Theorem W, part 3. -/
theorem m52Limit_of_limitPart (hW : TheoremW.LimitPart.{u} p) : Targets.M52Limit.{u} p :=
  m52Limit_of_limitSufficiency p fun _ _ _ _ _ _ _ _ α hα hl _ a b => (hW α hα hl a b).2

end Targets

end AbelianPGroups
