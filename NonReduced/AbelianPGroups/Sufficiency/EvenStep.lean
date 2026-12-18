/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Statements
import AbelianPGroups.Necessity.Limit
import AbelianPGroups.LemmaM.Main
import AbelianPGroups.Classical.Zippin

/-!
# The even step of sufficiency

[BF, Theorem 6.4], the part before case (E). Under the clauses of
part 2 at `α` (`θ = ω·α`), Lemma 3.2(ii) and (b*) give `dim P^A_β = dim P^B_β` for every
`β < θ + ω`, so `Room(A, θ + ω) ↔ Room(B, θ + ω)`. Either both hold, and (M2) applies (Ulm
domination on the window from Hill domination 2(d), [M, Lemma 2.9],
`hillDim_le_hillDim_iff_ulmDim_le_ulmDim`); or both fail, and Fact S (from Zippin (b), proved
as `Classical.zippinB`) gives `d_A`, `d_B` finite and `λ_A, λ_B < θ + ω`; Fact T at
`max λ_A λ_B` with the socle equality gives `d_A = d_B`. That is case (E), `TheoremE2At`, which
is the hypothesis of `EvenStepOfE2`.

## Main results
* (`EvenClauses.socleDim_eq_of_lt`, `EvenClauses.room_iff`, `EvenClauses.ulmDim_le_of_window`,
  used here, are in `Necessity/Limit.lean`.)
* `EvenClauses.caseE_of_not_room` : case (E) when `Room(A, θ + ω)` fails.
* `evenStepOfE2 : Sufficiency.EvenStepOfE2 p`.
-/

universe u

open Ordinal Order Cardinal

namespace AbelianPGroups

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] {n : ℕ} {a : Fin n → A} {b : Fin n → B} {α : Ordinal.{u}}

/-- **Case (E)**: if `Room(A, θ + ω)` fails under the even clauses, then `d_A` is finite,
`d_A = d_B`, and `λ_A, λ_B < θ + ω` (Fact S, Lemma 3.2(ii), Fact T). -/
theorem EvenClauses.caseE_of_not_room [Countable A] [Countable B] (h : EvenClauses p α a b)
    (hR : ¬ Room p A (ω * α + ω)) :
    divisibleRank p A < ℵ₀ ∧ divisibleRank p A = divisibleRank p B ∧
      reducedLength p A < ω * α + ω ∧ reducedLength p B < ω * α + ω := by
  have hRB : ¬ Room p B (ω * α + ω) := fun hB => hR (h.room_iff.2 hB)
  obtain ⟨-, -, -, hdA, hlA⟩ := divisibleRank_lt_and_reducedLength_lt_of_not_room
    Classical.zippinB ⟨α, rfl⟩ hR
  obtain ⟨-, -, -, -, hlB⟩ := divisibleRank_lt_and_reducedLength_lt_of_not_room
    Classical.zippinB ⟨α, rfl⟩ hRB
  refine ⟨hdA, ?_, hlA, hlB⟩
  have hs := h.socleDim_eq_of_lt (max_lt hlA hlB)
  rwa [socleDim_of_reducedLength_le (le_max_left _ _),
    socleDim_of_reducedLength_le (le_max_right _ _)] at hs

namespace Sufficiency

/-- **Even step from E2**: if Theorem E2 in case (E) holds at `α` whenever sufficiency
holds below `2α + 2`, the even step holds. Both window rooms infinite: (M2). Otherwise case (E),
discharged by the hypothesis. -/
theorem evenStepOfE2 : Sufficiency.EvenStepOfE2.{u} p := by
  intro hE2 α ih A B _ _ _ _ _ _ hα n a b h
  by_cases hR : Room p A (ω * α + ω)
  · exact LemmaM.m2 α hα a b h.a_iso (fun β hβ => (h.c_ulm β hβ).symm)
      (fun β h1 h2 => h.ulmDim_le_of_window h2 h1) hR (h.room_iff.1 hR) h.htPresBelow
  · obtain ⟨hd, hdd, hlA, hlB⟩ := h.caseE_of_not_room hR
    exact hE2 α ih hα a b h hd hdd hlA hlB

end Sufficiency

end AbelianPGroups
