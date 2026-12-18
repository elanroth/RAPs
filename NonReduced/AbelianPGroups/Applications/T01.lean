/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.LowerBound.GammaZeroRows
import Mathlib.GroupTheory.Divisible

/-!
# The symmetric form of Theorem C, and the divisible rank is invisible at long length

Theorem C (`TheoremC.oddPart`, `TheoremC.evenPart`, `Assembly/Main.lean`) describes the one-sided
relation `A ≤_γ B` (`BFRel γ` on the empty tuples). Asking for it in both directions turns every
inequality on the window `[θ, θ + ω)` (`θ = ω * α`) into an equality:

* `A ≡_{2α+1} B` iff the Ulm invariants agree below `θ` and the socle dimensions `dim P_β` agree
  below `θ + ω`;
* `A ≡_{2α+2} B` iff both the Ulm invariants and the socle dimensions agree below `θ + ω`.

Consequence: when the reduced length is at least `θ + ω`, adding a countable divisible group does
not change the `≡_{2α+2}` class. Every socle below `θ + ω` is already infinite (Fact S, from
Zippin's Exercise 36 `Classical.zippinB`), and a divisible group has no Ulm invariants.

Range: countable `p`-groups and `α < ω₁`, as in Theorem C.

## Main results
* `bfRel_odd_symm_iff` : `≡_{2α+1}` by invariants.
* `bfRel_even_symm_iff` : `≡_{2α+2}` by invariants.
* `room_of_le_reducedLength` : `θ + ω ≤ λ_A` gives `dim P^A_β = ℵ₀` for every `β < θ + ω`.
* `bfRel_even_prod_divisible`, `bfRel_even_prod_divisible_symm` : `A ≡_{2α+2} A × D` for `D`
  countable divisible when `θ + ω ≤ λ_A`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T01

variable {p : ℕ} [Fact p.Prime]

section Symmetric

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
  [Countable A] [Countable B] {α : Ordinal.{u}}

/-- **Symmetric Theorem C, odd level.** For countable `p`-groups `A`, `B` and `α < ω₁`, with
`θ = ω * α`: the back-and-forth relation of level `2α + 1` holds between the empty tuples in both
directions (`A ≤_{2α+1} B` and `B ≤_{2α+1} A`) iff `u_A(β) = u_B(β)` for every `β < θ` and
`dim P^A_β = dim P^B_β` for every `β < θ + ω`. -/
theorem bfRel_odd_symm_iff (hα : α < ω₁) :
    (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A)) ↔
      (∀ β < ω * α, ulmDim p A β = ulmDim p B β) ∧
        (∀ β < ω * α + ω, socleDim p A β = socleDim p B β) := by
  rw [TheoremC.oddPart p α hα, TheoremC.oddPart p α hα]
  constructor
  · rintro ⟨hAB, hBA⟩
    refine ⟨hAB.a_ulm, fun β hβ => ?_⟩
    rcases lt_or_ge β (ω * α) with h | h
    · exact hAB.c_socle β h
    · exact le_antisymm (hBA.b1_socle β h hβ) (hAB.b1_socle β h hβ)
  · rintro ⟨hu, hs⟩
    have hθ : ∀ β < ω * α, β < ω * α + ω := fun β hβ => hβ.trans_le le_self_add
    refine ⟨⟨⟨hu, fun β hβ => hs β (hθ β hβ)⟩, fun β _ h2 => (hs β h2).ge⟩,
      ⟨⟨fun β hβ => (hu β hβ).symm, fun β hβ => (hs β (hθ β hβ)).symm⟩,
        fun β _ h2 => (hs β h2).le⟩⟩

/-- **Symmetric Theorem C, even level.** For countable `p`-groups `A`, `B` and `α < ω₁`, with
`θ = ω * α`: the back-and-forth relation of level `2α + 2` holds between the empty tuples in both
directions iff `u_A(β) = u_B(β)` and `dim P^A_β = dim P^B_β` for every `β < θ + ω`. -/
theorem bfRel_even_symm_iff (hα : α < ω₁) :
    (BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A)) ↔
      (∀ β < ω * α + ω, ulmDim p A β = ulmDim p B β) ∧
        (∀ β < ω * α + ω, socleDim p A β = socleDim p B β) := by
  rw [TheoremC.evenPart p α hα, TheoremC.evenPart p α hα]
  constructor
  · rintro ⟨hAB, hBA⟩
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · rcases lt_or_ge β (ω * α) with h | h
      · exact hAB.a_ulm β h
      · exact le_antisymm (hBA.b2_ulm β h hβ) (hAB.b2_ulm β h hβ)
    · rcases lt_or_ge β (ω * α) with h | h
      · exact hAB.c_socle β h
      · exact (hAB.b2_socle β h hβ).symm
  · rintro ⟨hu, hs⟩
    have hθ : ∀ β < ω * α, β < ω * α + ω := fun β hβ => hβ.trans_le le_self_add
    refine ⟨⟨⟨fun β hβ => hu β (hθ β hβ), fun β hβ => hs β (hθ β hβ)⟩,
        fun β _ h2 => (hu β h2).ge, fun β _ h2 => (hs β h2).symm⟩,
      ⟨⟨fun β hβ => (hu β (hθ β hβ)).symm, fun β hβ => (hs β (hθ β hβ)).symm⟩,
        fun β _ h2 => (hu β h2).le, fun β _ h2 => hs β h2⟩⟩

end Symmetric

section Divisible

variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] [IsPPrimary p A] [IsPPrimary p D]
  [Countable A] [Countable D]

/-- **Infinite room below a long length.** For a countable `p`-group `A` (not necessarily
reduced) and any `α`: if `ω * α + ω ≤ λ_A`, then `dim P^A_β = ℵ₀` for every `β < ω * α + ω`.
From Fact S (`divisibleRank_lt_and_reducedLength_lt_of_not_room`, with Zippin's Exercise 36
`Classical.zippinB`). -/
theorem room_of_le_reducedLength {α : Ordinal.{u}} (hl : ω * α + ω ≤ reducedLength p A) :
    Room p A (ω * α + ω) := by
  by_contra h
  obtain ⟨-, -, -, -, hlt⟩ :=
    divisibleRank_lt_and_reducedLength_lt_of_not_room Classical.zippinB ⟨α, rfl⟩ h
  exact (not_le.2 hlt) hl

omit [IsPPrimary p D] [Countable D] in
/-- A divisible group is its own Ulm subgroup at every level, so it has no Ulm invariants:
`u_D(β) = 0` for every `β`. -/
theorem ulmDim_eq_zero_of_divisibleBy [DivisibleBy D ℤ] (β : Ordinal.{u}) :
    ulmDim p D β = 0 := by
  have htop : divisiblePart p D = ⊤ := divisiblePart_eq_top_iff.2 fun x =>
    ⟨DivisibleBy.div x (p : ℤ), by
      rw [← natCast_zsmul]
      exact DivisibleBy.div_cancel x (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩
  exact ulmDim_of_reducedLength_le ((reducedLength_eq_zero_iff.2 htop).symm ▸ zero_le)

omit [IsPPrimary p D] in
/-- The invariants of `A` and of `A × D` agree below `θ + ω` when `θ + ω ≤ λ_A` and `D` is
countable divisible: `u_D = 0`, and `dim P^A_β = ℵ₀` absorbs `dim P^D_β ≤ ℵ₀`. -/
private theorem invariants_prod_divisible [DivisibleBy D ℤ] {α : Ordinal.{u}}
    (hl : ω * α + ω ≤ reducedLength p A) :
    (∀ β < ω * α + ω, ulmDim p A β = ulmDim p (A × D) β) ∧
      (∀ β < ω * α + ω, socleDim p A β = socleDim p (A × D) β) := by
  refine ⟨fun β _ => ?_, fun β hβ => ?_⟩
  · rw [ulmDim_prod_eq, ulmDim_eq_zero_of_divisibleBy (D := D), add_zero]
  · rw [socleDim_prod_eq, room_of_le_reducedLength hl β hβ]
    exact (Cardinal.add_eq_left le_rfl (socleDim_le_aleph0 β)).symm

/-- **The divisible rank is invisible at long length.** For countable `p`-groups `A` and `D`
with `D` divisible, and `α < ω₁`: if `ω * α + ω ≤ λ_A`, then `A ≤_{2α+2} A × D` (the
back-and-forth relation of level `2α + 2` between the empty tuples of `A` and of `A × D`). -/
theorem bfRel_even_prod_divisible [DivisibleBy D ℤ] {α : Ordinal.{u}} (hα : α < ω₁)
    (hl : ω * α + ω ≤ reducedLength p A) :
    BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → A × D) :=
  ((bfRel_even_symm_iff (p := p) hα).2 (invariants_prod_divisible hl)).1

/-- The same with the two sides swapped: `A × D ≤_{2α+2} A` when `ω * α + ω ≤ λ_A` and `D` is
countable divisible. Together with `bfRel_even_prod_divisible`, `A ≡_{2α+2} A × D`. -/
theorem bfRel_even_prod_divisible_symm [DivisibleBy D ℤ] {α : Ordinal.{u}} (hα : α < ω₁)
    (hl : ω * α + ω ≤ reducedLength p A) :
    BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A × D) (Fin.elim0 : Fin 0 → A) :=
  ((bfRel_even_symm_iff (p := p) hα).2 (invariants_prod_divisible hl)).2

end Divisible

end AbelianPGroups.Applications.T01
