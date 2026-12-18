/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Structure.FactS
import AbelianPGroups.Classical.Zippin
import AbelianPGroups.Classical.Ulm

/-!
# Clause (c) of Theorem C, second equivalent form

[Sc, Theorem 8.1] (Theorem C's letters): given the Ulm clause (a)
(`u_A(β) = u_B(β)` for `β < θ`, `θ = ω·α`), the socle clause (c) (`dim P^A_β = dim P^B_β` for
`β < θ`) is equivalent to
"if `λ_B < θ` then `d_A = d_B`" (conditional form `TheoremC.socleClause_iff`,
`Structure/FactS.lean`; closed form `Unconditional.socleClause_iff`, `Assembly/Main.lean`)
**and to "if `λ_B < θ` then `A ≅ B`"**. This file proves the second form.

Proof: if `λ_B < θ` then `λ_A < θ` (`reducedLength_lt_of_ulmDim_eq`, Zippin (b)), so the Ulm
invariants of both groups vanish from `θ` on (`ulmDim_of_reducedLength_le`) and agree everywhere;
with equal divisible ranks the groups are isomorphic (`nonempty_addEquiv_of_ulmDim_eq`, Ulm).
Conversely an isomorphism gives equal divisible ranks (`divisibleRank_map_equiv`). Both directions
then go through the first form.

## Main results
* `TheoremC.socleClause_iff_nonempty_addEquiv`: the second form, with no hypotheses beyond
  `[Fact p.Prime]` (Zippin (b) and Ulm enter as the proved `Classical.zippinB`, `Classical.ulm`).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem C, the socle clause (c), second form** ([Sc, Theorem 8.1]): for
countable `p`-groups and `α < ω₁` with equal Ulm invariants below `θ = ω·α`, equal socle
dimensions below `θ` is equivalent to "if `λ_B < θ` then `A ≅ B`". -/
theorem TheoremC.socleClause_iff_nonempty_addEquiv {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]
    (α : Ordinal.{u}) (hα : α < ω₁) (hc : ∀ β < ω * α, ulmDim p A β = ulmDim p B β) :
    (∀ β < ω * α, socleDim p A β = socleDim p B β) ↔
      (reducedLength p B < ω * α → Nonempty (A ≃+ B)) := by
  rw [TheoremC.socleClause_iff (p := p) Classical.zippinB (Classical.ulm p) α hα hc]
  refine ⟨fun hd hB => ?_, fun he hB => divisibleRank_map_equiv (he hB).some⟩
  have hA := reducedLength_lt_of_ulmDim_eq Classical.zippinB ⟨α, rfl⟩ hc hB
  refine nonempty_addEquiv_of_ulmDim_eq (Classical.ulm p) (fun β => ?_) (hd hB)
  rcases lt_or_ge β (ω * α) with hβ | hβ
  · exact hc β hβ
  · rw [ulmDim_of_reducedLength_le (hA.le.trans hβ), ulmDim_of_reducedLength_le (hB.le.trans hβ)]

end AbelianPGroups
