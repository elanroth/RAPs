/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.LowerBound.GammaZeroRows
import AbelianPGroups.Structure.FactF
import AbelianPGroups.Characterization.Reduced

/-!
# The separation level: two corollaries of Theorem C

Write `θ = ω * α` and call `[θ, θ + ω)` the window. Theorem C (`TheoremC.oddPart`,
`TheoremC.evenPart`, `Assembly/Main.lean`) reads the one-sided relation `A ≤_γ B` (`BFRel γ` on
the empty tuples) off the Ulm invariants `u` and the socle dimensions `dim P_β`.

* **Symmetric odd level.** Assume the common base `CBase p A B α`: `u` and `dim P` agree
  below `θ`. Then `A ≤_{2α+1} B` and `B ≤_{2α+1} A` both hold iff `dim P` also agrees on the whole
  window. (Each direction gives one inequality on the window, clause (b1).)
* **Different divisible ranks, same reduced part.** Let `A ≅ D₁ × R` and `B ≅ D₂ × R`
  with `D₁, D₂` divisible, `R` reduced, `d(D₂) < d(D₁)`, and the length of `R` in the window
  `[ω * μ, ω * μ + ω)`. Then `A ≤_{2μ+1} B` holds and `A ≤_{2μ+2} B` fails: the richer side `A`
  wins the odd game but loses the even one, because at level `λ_R` the socles are `d(D₁)` and
  `d(D₂)`, which clause (b2) would have to make equal.

Range: countable `p`-groups, `α < ω₁`, as in Theorem C. In the second result `μ < ω₁` is not
assumed: it follows from `ω * μ ≤ λ_R = λ_B < ω₁`.

## Main results
* `bfRel_odd_symm_iff_of_cBase` : symmetric odd level under `CBase`.
* `bfRel_odd_and_not_even_of_divisibleRank_lt` : different divisible ranks, same reduced part.

Helper lemmas (invariants of `D × R` with `D` divisible; `λ` under `≃+`) are in the section
`Helpers`; they could move to core (`Invariants/Socle.lean`, `Filtration/Divisible.lean`).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T02

variable {p : ℕ} [Fact p.Prime]

/-! ### Symmetric odd level -/

section Symmetric

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
  [Countable A] [Countable B] {α : Ordinal.{u}}

omit [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B] in
/-- The base clauses (a) and (c) of Theorem C are symmetric in `A` and `B`. -/
theorem cBase_symm (h : CBase p A B α) : CBase p B A α :=
  ⟨fun β hβ => (h.a_ulm β hβ).symm, fun β hβ => (h.c_socle β hβ).symm⟩

/-- **Symmetric odd level.** For countable `p`-groups `A`, `B` and `α < ω₁`, suppose
the Ulm invariants and the socle dimensions of `A` and `B` agree below `θ = ω * α`
(`CBase p A B α`). Then the back-and-forth relation of level `2α + 1` holds between the empty
tuples in both directions (`A ≤_{2α+1} B` and `B ≤_{2α+1} A`) iff
`dim P^A_β = dim P^B_β` for every `β` in the window `θ ≤ β < θ + ω`. -/
theorem bfRel_odd_symm_iff_of_cBase (hα : α < ω₁) (hb : CBase p A B α) :
    (BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A)) ↔
      ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p A β = socleDim p B β := by
  rw [TheoremC.oddPart p α hα, TheoremC.oddPart p α hα]
  constructor
  · rintro ⟨hAB, hBA⟩ β h1 h2
    exact le_antisymm (hBA.b1_socle β h1 h2) (hAB.b1_socle β h1 h2)
  · intro hw
    exact ⟨⟨hb, fun β h1 h2 => (hw β h1 h2).ge⟩,
      ⟨cBase_symm hb, fun β h1 h2 => (hw β h1 h2).le⟩⟩

end Symmetric

/-! ### Helpers: invariants of `D × R` -/

section Helpers

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

omit [Fact p.Prime] in
/-- `λ_G = λ_H` as soon as the two filtrations reach the divisible part at the same levels. -/
theorem reducedLength_eq_of_forall_iff
    (h : ∀ β : Ordinal.{u}, ulmSubgroup p G β = divisiblePart p G ↔
      ulmSubgroup p H β = divisiblePart p H) :
    reducedLength p G = reducedLength p H :=
  le_antisymm
    (ulmSubgroup_eq_divisiblePart_iff.1 ((h _).2 (ulmSubgroup_eq_divisiblePart_iff.2 le_rfl)))
    (ulmSubgroup_eq_divisiblePart_iff.1 ((h _).1 (ulmSubgroup_eq_divisiblePart_iff.2 le_rfl)))

omit [Fact p.Prime] in
/-- The length of the reduced part is an isomorphism invariant. -/
theorem reducedLength_map_equiv (e : G ≃+ H) : reducedLength p G = reducedLength p H := by
  refine reducedLength_eq_of_forall_iff fun β => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← ulmSubgroup_map_equiv (p := p) e, ← divisiblePart_map_equiv (p := p) e, h]
  · apply AddSubgroup.map_injective (f := e.toAddMonoidHom) e.injective
    rw [ulmSubgroup_map_equiv, divisiblePart_map_equiv]
    exact h

omit [Fact p.Prime] in
/-- Adding a divisible factor does not change the length of the reduced part:
`λ_{D × R} = λ_R` when `D` is divisible. -/
theorem reducedLength_prod_of_divisible (hD : divisiblePart p G = ⊤) :
    reducedLength p (G × H) = reducedLength p H := by
  have htop : ∀ β : Ordinal.{u}, ulmSubgroup p G β = ⊤ := fun β =>
    top_le_iff.1 (hD ▸ divisiblePart_le_ulmSubgroup β)
  refine reducedLength_eq_of_forall_iff fun β => ?_
  rw [ulmSubgroup_prod, divisiblePart_prod, htop, hD]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  ext x
  simpa [AddSubgroup.mem_prod] using congrArg (fun S : AddSubgroup (G × H) => ((0 : G), x) ∈ S) h

omit [Fact p.Prime] in
/-- A divisible group has `dim P_β = d` at every `β`. -/
theorem socleDim_of_divisible (hD : divisiblePart p G = ⊤) (β : Ordinal.{u}) :
    socleDim p G β = divisibleRank p G :=
  socleDim_of_reducedLength_le ((reducedLength_eq_zero_iff.2 hD).symm ▸ zero_le)

/-- A divisible group has no Ulm invariants. -/
theorem ulmDim_of_divisible (hD : divisiblePart p G = ⊤) (β : Ordinal.{u}) :
    ulmDim p G β = 0 :=
  ulmDim_of_reducedLength_le ((reducedLength_eq_zero_iff.2 hD).symm ▸ zero_le)

end Helpers

/-! ### Different divisible ranks over a common reduced part -/

section Separation

variable {A B D₁ D₂ R : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D₁]
  [AddCommGroup D₂] [AddCommGroup R] [IsPPrimary p A] [IsPPrimary p B] [Countable A]
  [Countable B]

/-- **Different divisible ranks over a common reduced part.** Let `A ≅ D₁ × R` and `B ≅ D₂ × R`,
where `D₁` and `D₂` are divisible (`divisiblePart = ⊤`), `R` is reduced, `A` and `B` are countable
`p`-groups, the divisible rank of `D₂` is strictly smaller than that of `D₁`, and the length of `R`
lies in the window `ω * μ ≤ λ_R < ω * μ + ω`. Then on the empty tuples `A ≤_{2μ+1} B` holds and
`A ≤_{2μ+2} B` fails. (So the separation level from `A` to `B` is `2μ + 2`.) -/
theorem bfRel_odd_and_not_even_of_divisibleRank_lt (eA : A ≃+ D₁ × R) (eB : B ≃+ D₂ × R)
    (hD₁ : divisiblePart p D₁ = ⊤) (hD₂ : divisiblePart p D₂ = ⊤) (hR : IsReduced p R)
    (hd : divisibleRank p D₂ < divisibleRank p D₁) {μ : Ordinal.{u}}
    (hlo : ω * μ ≤ reducedLength p R) (hhi : reducedLength p R < ω * μ + ω) :
    BFRel (2 * μ + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
      ¬ BFRel (2 * μ + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  have socA : ∀ β, socleDim p A β = divisibleRank p D₁ + socleDim p R β := fun β => by
    rw [socleDim_map_equiv eA, socleDim_prod_eq, socleDim_of_divisible hD₁]
  have socB : ∀ β, socleDim p B β = divisibleRank p D₂ + socleDim p R β := fun β => by
    rw [socleDim_map_equiv eB, socleDim_prod_eq, socleDim_of_divisible hD₂]
  have ulmA : ∀ β, ulmDim p A β = ulmDim p R β := fun β => by
    rw [ulmDim_map_equiv eA, ulmDim_prod_eq, ulmDim_of_divisible hD₁, zero_add]
  have ulmB : ∀ β, ulmDim p B β = ulmDim p R β := fun β => by
    rw [ulmDim_map_equiv eB, ulmDim_prod_eq, ulmDim_of_divisible hD₂, zero_add]
  have lenB : reducedLength p B = reducedLength p R := by
    rw [reducedLength_map_equiv (p := p) eB, reducedLength_prod_of_divisible hD₂]
  have hμ : μ < ω₁ :=
    lt_of_le_of_lt ((Ordinal.le_mul_right μ Ordinal.omega0_pos).trans (hlo.trans lenB.ge))
      reducedLength_lt_omega_one
  have ha : ∀ β < ω * μ, ulmDim p A β = ulmDim p B β := fun β _ => by rw [ulmA, ulmB]
  refine ⟨(TheoremC.oddPart p μ hμ).2 ⟨⟨ha, ?_⟩, ?_⟩, fun h => ?_⟩
  · refine (Unconditional.socleClause_iff p μ hμ ha).2 fun hlt => ?_
    exact absurd (lenB ▸ hlt) (not_lt.2 hlo)
  · intro β _ _
    rw [socA, socB]
    exact add_le_add_left hd.le _
  · have h2 := ((TheoremC.evenPart p μ hμ).1 h).b2_socle (reducedLength p R) hlo hhi
    rw [socA, socB, socleDim_of_reducedLength_le le_rfl,
      divisibleRank_eq_zero_of_isReduced hR, add_zero, add_zero] at h2
    exact hd.ne h2

end Separation

end AbelianPGroups.Applications.T02
