/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Spine
import AbelianPGroups.LemmaM.Main
import AbelianPGroups.Classical.Kaplansky
import AbelianPGroups.Classical.Ulm
import AbelianPGroups.Classical.Zippin

/-!
# The odd step from Theorem O2

[BF, Theorem 6.2], the case split of its proof: under the clauses of
part 1 (`OddClauses`), Lemma 6.1 (`oddCaseSplit`, read off as `OddClauses.cases`) gives one of
* (L) `Room(A, θ + ω)` and `Room(B, θ)`: (M1) at `α` (`LemmaM.m1At_and_m2At_and_m3At`), whose
  height hypothesis is clause 1(e) verbatim;
* (O1) `λ_A < θ`, `d_A` finite, `A ≅ B`: then `λ_B < θ` (Lemma 4.2, `lemmaShort`), and the
  isomorphic case (Proposition 4.3, `Assembly.isoCase`, which is Lemma V applied to `ι ∘ g`)
  gives `(A, ā) ≤_γ (B, b̄)` at every `γ`;
* (O2) both lengths in the window and `Room(A, θ + ω)` fails: exactly the hypotheses of
  `TheoremO2`.

The classical inputs (Zippin's theorem (b), Ulm's theorem, Kaplansky's Exercise 38) are the proved
`Classical.zippinB`, `Classical.ulm`, `Classical.kaplanskyEx38`, so the result has no hypothesis
beyond `TheoremO2`. The induction hypothesis of the odd step is not used.

## Main result
* `oddStepOfO2 : Sufficiency.OddStepOfO2 p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency

variable {p : ℕ} [Fact p.Prime]

/-- Case (L) of the odd step: (M1) at `α`. -/
theorem bfRel_of_oddClauses_of_room {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [IsPPrimary p A] [IsPPrimary p B] {α : Ordinal.{u}} {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (h : OddClauses p α a b) (hA : Room p A (ω * α + ω))
    (hB : Room p B (ω * α)) : BFRel (2 * α + 1) a b :=
  (LemmaM.m1At_and_m2At_and_m3At (p := p) α).1 a b h.a_iso
    (fun β hβ => (h.c_ulm β hβ).symm) hA hB h.e_height

/-- Case (O1) of the odd step: `λ_A < θ` gives `λ_B < θ` (Lemma 4.2), and the isomorphic case
(Proposition 4.3, through Lemma V) gives the relation at every level. -/
theorem bfRel_of_oddClauses_of_reducedLength_lt {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]
    {α : Ordinal.{u}} (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : OddClauses p α a b) (hlA : reducedLength p A < ω * α) (γ : Ordinal.{u}) :
    BFRel γ a b := by
  have hZ : Targets.ZippinB.{u} p := Classical.zippinB
  have hU : Targets.Ulm.{u} p := Classical.ulm p
  have hK : Targets.KaplanskyEx38.{u} p := Classical.kaplanskyEx38 p
  have hlB : reducedLength p B < ω * α :=
    ((lemmaShort hZ hU α hα h.c_ulm).1).1 hlA
  have h1 : 1 ≤ α := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (by rintro rfl; simp at hlA))
  exact ((Assembly.isoCase hK hZ hU α hα h1 hlB a b h.a_iso h.bstar_socle h.c_ulm
    (Or.inl h.e_height)).2 γ).1

/-- **The odd step from Theorem O2** ([BF, Theorem 6.2]): case (L) by (M1), case
(O1) by Lemma V (the isomorphic case), case (O2) by `TheoremO2`. No classical hypothesis: Zippin,
Ulm and Kaplansky's Exercise 38 are the proved `Classical` theorems. -/
theorem oddStepOfO2 : Sufficiency.OddStepOfO2.{u} p := by
  intro hO2 α _ A B _ _ _ _ _ _ hα n a b h
  rcases OddClauses.cases Classical.zippinB (Classical.ulm p) hα h with
    ⟨hA, hB⟩ | ⟨hlA, -, -, -⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact bfRel_of_oddClauses_of_room h hA hB
  · exact bfRel_of_oddClauses_of_reducedLength_lt hα h hlA _
  · exact hO2 α hα a b h h1 h2 h3 h4 h5

end AbelianPGroups.Sufficiency
