/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# In part 2 of Theorem W the socle clause (b*) is redundant

In the even case of Theorem W (level `2α + 2`, `θ = ω * α`, for `α < ω₁`), the clauses (a), (c),
(d), (e) of `EvenCore` already imply (b*) (`dim P^A_β = dim P^B_β` for `β < θ`), for all countable
`p`-groups, reduced or not. So `(A, ā) ≤_{2α+2} (B, b̄)` iff `EvenCore p α a b`, and part 2 of
the characterization theorem of [M] holds for every countable `p`-group with its length clause (b)
deleted.
With empty tuples, part 2 of Theorem C holds without its clause (c) (this is [M, Corollary 5.3]
part 2 word for word).

Proof: (d) (room equality on the window) with (a), (e) gives socle equality on the window
`[θ, θ + ω)` (`lemmaSocle`, second component). By `Unconditional.socleClause_iff`, given the Ulm
clause (c), (b*) is "if `λ_B < θ` then `d_A = d_B`". If `λ_B < θ`, then `λ_A = λ_B`
(`Unconditional.lemmaShort`), so at `β = θ` both socles are `D[p]`
(`socleDim_of_reducedLength_le`), and window equality at `θ` reads `d_B = d_A`.

The analogue fails in part 1 (room inequality: `(ℤ(p^∞)², c₁) ≤₃ (ℤ(p^∞), c₁)` is false) and in
part 3 (no window: `ℤ(p^∞)² ≤_ω ℤ(p^∞)` is false); not formalized here.

## Main results
* `bstar_of_evenCore` : `EvenCore p α a b → (b*)`.
* `evenClauses_iff_evenCore` : `EvenClauses p α a b ↔ EvenCore p α a b`.
* `bfRel_iff_evenCore` : `BFRel (2 * α + 2) a b ↔ EvenCore p α a b` (Theorem W part 2 without (b*)).
* `bfRel_elim0_iff` : Theorem C part 2 without clause (c).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T18

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B] {α : Ordinal.{u}}

/-- The divisible-rank step: given Ulm equality below `θ = ω * α` and socle equality at `β = θ`,
if `λ_B < θ` then `d_A = d_B`. -/
theorem divisibleRank_eq_of_socleDim_eq (hα : α < ω₁)
    (hc : ∀ β < ω * α, ulmDim p B β = ulmDim p A β)
    (hθ : socleDim p B (ω * α) = socleDim p A (ω * α)) (hlB : reducedLength p B < ω * α) :
    divisibleRank p A = divisibleRank p B := by
  have hl : reducedLength p A = reducedLength p B :=
    ((Unconditional.lemmaShort p α hα hc).2 hlB).1
  rw [socleDim_of_reducedLength_le hlB.le,
    socleDim_of_reducedLength_le (hl ▸ hlB).le] at hθ
  exact hθ.symm

/-- **(b*) from the even core.** For countable `p`-groups and `α < ω₁`, the clauses (a), (c),
(d), (e) of Theorem W part 2 (level `2α + 2`) imply (b*): `dim P^A_β = dim P^B_β` for every
`β < θ = ω * α`. No reducedness is assumed. -/
theorem bstar_of_evenCore (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : EvenCore p α a b) : ∀ β < ω * α, socleDim p A β = socleDim p B β := by
  have hw := ((lemmaSocle (p := p)) α a b).2.1 h.a_iso h.d_room h.e_height
  refine (Unconditional.socleClause_iff p α hα fun β hβ => (h.c_ulm β hβ).symm).2 fun hlB => ?_
  exact divisibleRank_eq_of_socleDim_eq hα h.c_ulm
    (hw (ω * α) le_rfl (lt_add_of_pos_right _ omega0_pos)) hlB

/-- The clauses of Theorem W part 2 are equivalent to the same clauses without (b*). -/
theorem evenClauses_iff_evenCore (hα : α < ω₁) {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    EvenClauses p α a b ↔ EvenCore p α a b :=
  ⟨fun h => h.toEvenCore, fun h => ⟨h, bstar_of_evenCore hα h⟩⟩

/-- **Theorem W part 2 without (b*).** For countable `p`-groups and `α < ω₁`,
`(A, ā) ≤_{2α+2} (B, b̄)` iff (a), (c), (d), (e) of part 2 hold. On reduced groups this is part 2
of the characterization theorem of [M] with its length clause (b) deleted; the same holds for every
group. -/
theorem bfRel_iff_evenCore (hα : α < ω₁) {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BFRel (2 * α + 2) a b ↔ EvenCore p α a b :=
  (TheoremW.evenPart p α hα a b).trans (evenClauses_iff_evenCore hα a b)

/-- **Theorem C part 2 without clause (c)** ([M, Corollary 5.3] part 2 word for word, for every
countable `p`-group). `A ≤_{2α+2} B` iff `u_A(β) = u_B(β)` for `β < θ`, and on the window
`[θ, θ + ω)`: `u_B(β) ≤ u_A(β)` and `dim P^B_β = dim P^A_β`. -/
theorem bfRel_elim0_iff (hα : α < ω₁) :
    BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      ((∀ β < ω * α, ulmDim p A β = ulmDim p B β) ∧
        (∀ β, ω * α ≤ β → β < ω * α + ω → ulmDim p B β ≤ ulmDim p A β) ∧
        (∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β = socleDim p A β)) := by
  rw [TheoremC.evenPart p α hα]
  refine ⟨fun h => ⟨h.a_ulm, h.b2_ulm, h.b2_socle⟩, fun ⟨ha, hu, hs⟩ => ⟨⟨ha, ?_⟩, hu, hs⟩⟩
  refine (Unconditional.socleClause_iff p α hα ha).2 fun hlB => ?_
  exact divisibleRank_eq_of_socleDim_eq hα (fun β hβ => (ha β hβ).symm)
    (hs (ω * α) le_rfl (lt_add_of_pos_right _ omega0_pos)) hlB

end AbelianPGroups.Applications.T18
