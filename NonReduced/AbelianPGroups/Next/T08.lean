/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# The Ulm clause and the socle clause as one clause on `Ord ∪ {∞}`

Put the divisible rank in as the Ulm invariant at the level `∞`: `ū_G(β) = u_G(β)` for an ordinal
`β` and `ū_G(∞) = d_G` (`ulmDimTop`). Say that a level is *below `θ` for `G`* when it is an ordinal
`β < θ`, or it is `∞` and `λ_G < θ` (`BelowTheta`). Then, for countable `p`-groups and `α < ω₁`,
with `θ = ω * α`: the Ulm clause (`u_A(β) = u_B(β)` for `β < θ`) together with the socle clause (b*)
(`dim P^A_β = dim P^B_β` for `β < θ`) holds iff `ū_A(γ) = ū_B(γ)` for every level `γ` below `θ` for
`B` (the uniform clause); and, given the Ulm clause, "below `θ` for `B`" and "below `θ` for `A`"
agree.

Range: `α < ω₁`, the range of `Unconditional.socleClause_iff`. The case `α ≥ ω₁` is not
formalised here.

## Main definitions
* `ulmDimTop p G : WithTop Ordinal → Cardinal` : `ū_G`, with `ū_G(⊤) = divisibleRank p G`.
* `BelowTheta p G θ : WithTop Ordinal → Prop` : `β < θ` at an ordinal, `λ_G < θ` at `⊤`.

## Main results
* `belowTheta_iff_of_ulmDim_eq` : under the Ulm clause, `≺_A` and `≺_B` agree.
* `ulm_and_socle_iff_ulmDimTop` : the uniform clause, with `≺_B`.
* `ulm_and_socle_iff_ulmDimTop'` : the uniform clause, with `≺_A`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Next.T08

variable (p : ℕ)

/-- The Ulm function on `Ord ∪ {∞}`: `ū_G(β) = u_G(β)` (`ulmDim`) at an ordinal
`β`, and `ū_G(∞) = d_G` (`divisibleRank`, the dimension of `D[p]`) at `∞ = ⊤`. Jacoby and Loth
write the capped value at `∞` as `û(∞, G)`. -/
noncomputable def ulmDimTop (G : Type u) [AddCommGroup G] : WithTop Ordinal.{u} → Cardinal.{u} :=
  WithTop.recTopCoe (divisibleRank p G) (ulmDim p G)

/-- "The level `γ` lies below `θ` for `G`" (written `γ ≺_G θ`): an ordinal `β` is
below `θ` iff `β < θ`; the level `∞ = ⊤` is below `θ` iff the reduced length `λ_G` is `< θ`. -/
def BelowTheta (G : Type u) [AddCommGroup G] (θ : Ordinal.{u}) : WithTop Ordinal.{u} → Prop :=
  WithTop.recTopCoe (reducedLength p G < θ) (· < θ)

variable {p}

section Sanity

variable {G : Type u} [AddCommGroup G]

@[simp]
theorem ulmDimTop_top : ulmDimTop p G ⊤ = divisibleRank p G := rfl

@[simp]
theorem ulmDimTop_coe (β : Ordinal.{u}) : ulmDimTop p G β = ulmDim p G β := rfl

@[simp]
theorem belowTheta_top (θ : Ordinal.{u}) : BelowTheta p G θ ⊤ ↔ reducedLength p G < θ :=
  Iff.rfl

@[simp]
theorem belowTheta_coe (θ β : Ordinal.{u}) : BelowTheta p G θ β ↔ β < θ :=
  Iff.rfl

end Sanity

variable [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B] {α : Ordinal.{u}}

/-- **Both groups agree on whether `∞` is below `θ`.** For countable `p`-groups `A`, `B` and
any ordinal `α`: if `u_A(β) = u_B(β)` for every `β < θ = ω * α`, then `λ_A < θ ↔ λ_B < θ`, so
`BelowTheta p A θ` and `BelowTheta p B θ` are the same predicate. From Zippin (b)
(`reducedLength_lt_of_ulmDim_eq`, `Classical.zippinB`), used both ways. -/
theorem belowTheta_iff_of_ulmDim_eq (hc : ∀ β < ω * α, ulmDim p A β = ulmDim p B β)
    (γ : WithTop Ordinal.{u}) :
    BelowTheta p A (ω * α) γ ↔ BelowTheta p B (ω * α) γ := by
  induction γ using WithTop.recTopCoe with
  | top =>
    rw [belowTheta_top, belowTheta_top]
    exact ⟨reducedLength_lt_of_ulmDim_eq (B := A) Classical.zippinB ⟨α, rfl⟩
        fun β hβ => (hc β hβ).symm,
      reducedLength_lt_of_ulmDim_eq Classical.zippinB ⟨α, rfl⟩ hc⟩
  | coe β => exact Iff.rfl

/-- **The uniform clause, with `≺_B`.** For countable `p`-groups `A`, `B` and `α < ω₁`, with
`θ = ω * α`: the Ulm clause (`u_A(β) = u_B(β)` for every `β < θ`) and the socle clause (b*)
(`dim P^A_β = dim P^B_β` for every `β < θ`) both hold iff `ū_A(γ) = ū_B(γ)` for every level
`γ ∈ Ord ∪ {∞}` that is below `θ` for `B` (an ordinal `γ < θ`, or `γ = ∞` when `λ_B < θ`). -/
theorem ulm_and_socle_iff_ulmDimTop (hα : α < ω₁) :
    ((∀ β < ω * α, ulmDim p A β = ulmDim p B β) ∧
        (∀ β < ω * α, socleDim p A β = socleDim p B β)) ↔
      ∀ γ : WithTop Ordinal.{u}, BelowTheta p B (ω * α) γ →
        ulmDimTop p A γ = ulmDimTop p B γ := by
  constructor
  · rintro ⟨hc, hb⟩ γ hγ
    induction γ using WithTop.recTopCoe with
    | top => exact (Unconditional.socleClause_iff p α hα hc).1 hb hγ
    | coe β => exact hc β hγ
  · intro h
    have hc : ∀ β < ω * α, ulmDim p A β = ulmDim p B β := fun β hβ => h β hβ
    exact ⟨hc, (Unconditional.socleClause_iff p α hα hc).2 fun hl => h ⊤ hl⟩

/-- **The uniform clause, with `≺_A`.** As `ulm_and_socle_iff_ulmDimTop`, with "below `θ` for `A`"
in place of "below `θ` for `B`" (the two agree under the Ulm clause, `belowTheta_iff_of_ulmDim_eq`).
-/
theorem ulm_and_socle_iff_ulmDimTop' (hα : α < ω₁) :
    ((∀ β < ω * α, ulmDim p A β = ulmDim p B β) ∧
        (∀ β < ω * α, socleDim p A β = socleDim p B β)) ↔
      ∀ γ : WithTop Ordinal.{u}, BelowTheta p A (ω * α) γ →
        ulmDimTop p A γ = ulmDimTop p B γ := by
  rw [ulm_and_socle_iff_ulmDimTop hα]
  exact ⟨fun h γ hγ => h γ ((belowTheta_iff_of_ulmDim_eq (fun β hβ => h β hβ) γ).1 hγ),
    fun h γ hγ => h γ ((belowTheta_iff_of_ulmDim_eq (fun β hβ => h β hβ) γ).2 hγ)⟩

end AbelianPGroups.Next.T08
