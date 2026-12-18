/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Algebraic
import RAPs.BackForth.OverhangTransfer
import RAPs.BackForth.RoomTail
import RAPs.PGroups.FiniteSocle

/-!
# Consequences of the strong even condition

Let `G` and `H` be countable reduced abelian `p`-groups with tuples `ā` and `b̄`, and suppose the
strong even condition `AlgBFEvenStrongCondData` holds at `α`: an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩` matching the tuples that preserves heights below `ωα + ω` (elements of height at
least `ωα + ω` go to such elements), the even length clause, equal Ulm invariants below `ωα`, and
on the window `[ωα, ωα + ω)` the crossed inequalities `f_β(H) ≤ f_β(G)` between Ulm invariants
and `dim M_β(G, ⟨ā⟩) ≤ dim M_β(H, ⟨b̄⟩)` between the marked-graded spaces
`M_β(G, E) = P_β / (P_{β+1} + (E ∩ P_β))`. This file derives from these data the conditions that
the rest of the argument needs.

* Since `g` preserves heights below `ωα + ω`, its jump maps `ḡ_β` are injective for
  `β < ωα + ω` (the jump kernels vanish).
* For finite subgroups, the crossed inequalities are equalities on the window (`window_eq`).
* On the window the rooms `R_β(G, ⟨ā⟩)` and `R_β(H, ⟨b̄⟩)` have the same dimension. If the common
  length is below `ωα + ω`, the room sequence telescopes down to a level where both groups
  vanish; otherwise `P_β` is infinite in both groups and both rooms are `ℵ₀`.

Consequently the strong even condition implies the odd condition at `α` in both orientations
(`toOddData`, `toOddDataSymm`), an algebraic counterpart of `≤_{2α+2} ⟹ ≤_{2α+1}`, and implies the
even condition in its Hill and room form (`toEvenCondData`), using the transfer of overhangs in
`RAPs.BackForth.OverhangTransfer`. These statements concern the given tuples; answers to
challenges are constructed in `RAPs.BackForth.EvenFiniteExtension`.

## Main definitions

* `AlgBFEvenStrongCondData.symm`: the strong even data with the two groups exchanged.
* `AlgBFEvenStrongCondData.toOddData`, `AlgBFEvenStrongCondData.toOddDataSymm`: the odd data at
  `α`, in either orientation.
* `AlgBFEvenStrongCondData.toEvenCondData`: the even data in Hill and room form.

## Main statements

* `AlgBFEvenStrongCondData.isHeightPresBelowOn_cap`: `g` preserves heights below `ωα + ω`.
* `AlgBFEvenStrongCondData.window_eq`: the crossed inequalities are equalities on the window.
* `AlgBFEvenStrongCondData.roomDomination`: `dim R_β(H, ⟨b̄⟩) ≤ dim R_β(G, ⟨ā⟩)` on the window.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

namespace AlgBFEvenStrongCondData

/-- The height clause of the strong even condition says that `g` preserves heights below
`ωα + ω`. -/
theorem isHeightPresBelowOn_cap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom (ω * α + ω) := by
  intro γ hγ x
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  rcases C.heights x with hlow | hhigh
  · rw [hlow.1]
    rfl
  · have hγcap := WithTop.coe_le_coe.mpr hγ.le
    exact iff_of_true (hγcap.trans hhigh.1) (hγcap.trans hhigh.2)

/-- For `β < ωα + ω`, the jump map `ḡ_β` of the strong even data has zero kernel. -/
theorem jumpKernelInvariant_eq_zero_belowCap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (β : Ordinal.{0}) (hβ : β < ω * α + ω) :
    jumpKernelInvariant p C.iso.equiv.toAddMonoidHom
        (fun x hx ↦ (C.isHeightPresBelowOn_cap p hG hH
          (Order.succ β)
          ((Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).succ_lt hβ) x).mp hx)
        (fun x hx ↦ (C.isHeightPresBelowOn_cap p hG hH β hβ x).mp hx) = 0 :=
  jumpKernelInvariant_eq_zero_of_equiv_of_heightPresBelow p C.iso.equiv
    ((Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).succ_lt hβ)
    (C.isHeightPresBelowOn_cap p hG hH)

/-- On the window `[ωα, ωα + ω)`, the crossed inequalities of the strong even data are
equalities: `f_β(G) = f_β(H)` and `dim M_β(G, ⟨ā⟩) = dim M_β(H, ⟨b̄⟩)`. The two invariants differ
by a correction term that `g` transfers and that is finite because `⟨ā⟩` is finite. -/
theorem window_eq
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    ulmInvariant p β (G := G) = ulmInvariant p β (G := H) ∧
      markedGradedInvariant p (tupleSubgroup a) β =
        markedGradedInvariant p (tupleSubgroup b) β := by
  have hsymm : ∀ x : tupleSubgroup a,
      (ulmHeight p (C.iso.equiv.symm x : H) = ulmHeight p (x : G) ∧
        ulmHeight p (x : G) < ω * α + ω) ∨
      (ω * α + ω ≤ ulmHeight p (x : G) ∧
        ω * α + ω ≤ ulmHeight p (C.iso.equiv.symm x : H)) := by
    intro x
    obtain ⟨y, rfl⟩ := C.iso.equiv.surjective x
    rw [AddEquiv.symm_apply_apply]
    rcases C.heights y with h | h
    · exact .inl ⟨h.1, h.1 ▸ h.2⟩
    · exact .inr h.symm
  exact crossedInvariantInequalities_eq_of_finiteHeightEquiv p
    (tupleSubgroup a) (tupleSubgroup b) (tupleSubgroup_finite p hG.primary a)
    C.iso.equiv.symm (ω * α + ω) hsymm β hcap
    (C.window.absolute β hbase hcap) (C.window.marked β hbase hcap)

/-- The strong even data gives `f_β(H) = f_β(G)` for every `β < ωα + ω`: below `ωα` this is a
clause of the condition, and on the window it is `window_eq`. -/
theorem ulm_eq_belowCap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (β : Ordinal.{0}) (hβ : β < ω * α + ω) :
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G) := by
  by_cases hbase : β < ω * α
  · exact C.ulm_below β hbase
  · exact (C.window_eq p hG hH β (not_lt.1 hbase) hβ).1.symm

/-- The strong even condition is symmetric: exchanging `(G, ā)` and `(H, b̄)` and inverting `g`
gives strong even data again, because by `window_eq` both crossed inequalities are
equalities. -/
noncomputable def symm
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    AlgBFEvenStrongCondData p hH hG α b a := by
  let hsymm : ∀ x : tupleSubgroup a,
      (ulmHeight p (x : G) = ulmHeight p (C.iso.equiv.symm x : H) ∧
        ulmHeight p (x : G) < ω * α + ω) ∨
      (ω * α + ω ≤ ulmHeight p (x : G) ∧
        ω * α + ω ≤ ulmHeight p (C.iso.equiv.symm x : H)) := by
    intro x
    let y : tupleSubgroup b := C.iso.equiv.symm x
    have hy : C.iso.equiv y = x := C.iso.equiv.apply_symm_apply x
    rcases C.heights y with hlow | hhigh
    · exact Or.inl ⟨by simpa [y, hy] using hlow.1.symm,
        by
          calc
            ulmHeight p (x : G) = ulmHeight p (y : H) := by
              simpa [hy] using hlow.1.symm
            _ < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) := hlow.2⟩
    · exact Or.inr ⟨by simpa [hy] using hhigh.2,
        by simpa [y] using hhigh.1⟩
  refine {
    iso := C.iso.symm
    lengths := ?_
    ulm_below := ?_
    window := ?_
    heights := hsymm }
  · rcases C.lengths with hshort | hlong
    · exact Or.inl ⟨hshort.1.symm, by simpa [← hshort.1] using hshort.2⟩
    · exact Or.inr ⟨hlong.2, hlong.1⟩
  · intro β hβ
    exact (C.ulm_below β hβ).symm
  · apply EvenWindowCrossed.of_eq
    · intro β hbase hcap
      exact (C.window_eq p hG hH β hbase hcap).1
    · intro β hbase hcap
      exact (C.window_eq p hG hH β hbase hcap).2.symm

/-- If `ωα ≤ β < ωα + ω`, then `β + ω = ωα + ω`. -/
theorem add_omega_eq_of_mem_window
    {α β : Ordinal.{0}} (hbase : ω * α ≤ β)
    (hcap : β < ω * α + ω) :
    β + ω = ω * α + ω := by
  have hdiff : β - ω * α < ω := by
    rwa [← Ordinal.add_sub_cancel_of_le hbase, add_lt_add_iff_left] at hcap
  rw [← Ordinal.add_sub_cancel_of_le hbase, add_assoc, Ordinal.add_omega0 hdiff]

/-- If `λ_G = λ_H < ωα + ω`, then `dim R_β(H, ⟨b̄⟩) = dim R_β(G, ⟨ā⟩)` for every `β` in the
window. Both groups vanish at some level `β + N`, so the rooms there are zero, and the room
sequence telescopes back to `β` along the equal marked-graded invariants. -/
theorem roomInvariant_eq_of_shortLengths
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hshort :
      (ulmLength p (G := G) hG : Ordinal.{0}) =
          (ulmLength p (G := H) hH : Ordinal.{0}) ∧
        (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    roomInvariant p (tupleSubgroup b) β =
      roomInvariant p (tupleSubgroup a) β := by
  have hβomega := add_omega_eq_of_mem_window hbase hcap
  have hlengthTail :
      (ulmLength p (G := G) hG : Ordinal.{0}) < β + ω := by
    simpa [hβomega] using hshort.2
  rw [← Ordinal.iSup_add_natCast β] at hlengthTail
  obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.mp hlengthTail
  have hGbot : ulmSubgroup p (β + N) (G := G) = ⊥ := le_bot_iff.mp <|
    (ulmSubgroup_antitone p hN.le).trans_eq (ulmLength.at_ulmLength (p := p) (hred := hG))
  have hHbot : ulmSubgroup p (β + N) (G := H) = ⊥ := le_bot_iff.mp <|
    (ulmSubgroup_antitone p (hshort.1 ▸ hN).le).trans_eq
      (ulmLength.at_ulmLength (p := p) (hred := hH))
  refine (roomInvariant_eq_of_markedGraded_eq_to_add_nat p (tupleSubgroup a) (tupleSubgroup b)
    β N (fun k _ ↦ (C.window_eq p hG hH (β + k) (hbase.trans le_self_add)
      (hβomega ▸ (add_lt_add_iff_left β).2 (natCast_lt_omega0 k))).2) ?_).symm
  rw [roomInvariant_eq_zero_of_ulmSubgroup_eq_bot p (tupleSubgroup a) (β + N) hGbot,
    roomInvariant_eq_zero_of_ulmSubgroup_eq_bot p (tupleSubgroup b) (β + N) hHbot]

/-- For countable groups, if `P_β(G)` and `P_β(H)` are infinite, then both rooms
`R_β(G, ⟨ā⟩)` and `R_β(H, ⟨b̄⟩)` have dimension `ℵ₀`, since the tuples generate finite
subgroups. -/
theorem roomInvariant_eq_of_infiniteSocles
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (β : Ordinal.{0})
    (hGinf : Set.Infinite (pSocleAt p β (G := G) : Set G))
    (hHinf : Set.Infinite (pSocleAt p β (G := H) : Set H)) :
    roomInvariant p (tupleSubgroup b) β =
      roomInvariant p (tupleSubgroup a) β := by
  rw [roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup b)
      (tupleSubgroup_finite p hH.primary b) β hHinf,
    roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup a)
      (tupleSubgroup_finite p hG.primary a) β hGinf]

omit [Fact p.Prime] in
/-- If `ωα + ω ≤ λ_G`, then `P_β(G)` is infinite for every `β ∈ [ωα, ωα + ω)`. -/
theorem infinite_pSocleAt_of_longWindow
    (hG : IsReducedPGroup p G)
    {α β : Ordinal.{0}}
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    Set.Infinite (pSocleAt p β (G := G) : Set G) :=
  infinite_pSocleAt_of_add_omega_le_ulmLength p hG β
    (by rwa [add_omega_eq_of_mem_window hbase hcap])

/-- For countable groups, the strong even data gives `dim R_β(H, ⟨b̄⟩) ≤ dim R_β(G, ⟨ā⟩)` on the
window `[ωα, ωα + ω)` (in fact equality): by telescoping when the common length is below
`ωα + ω`, and because both rooms are `ℵ₀` otherwise. -/
theorem roomDomination
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup b) β ≤
        roomInvariant p (tupleSubgroup a) β := by
  intro β hbase hcap
  rcases C.lengths with hshort | hlong
  · exact (C.roomInvariant_eq_of_shortLengths p hG hH hshort β hbase hcap).le
  · exact (roomInvariant_eq_of_infiniteSocles p hG hH β
      (infinite_pSocleAt_of_longWindow p hG hlong.1 hbase hcap)
      (infinite_pSocleAt_of_longWindow p hH hlong.2 hbase hcap)).le

/-- For countable groups, the strong even condition implies the even condition (in Hill and room
form). On the window, the Hill invariants of `⟨ā⟩` and `⟨b̄⟩` are equal because the marked-graded
invariants are and `g` transfers the overhangs, and the rooms are equal as in
`roomDomination`. -/
noncomputable def toEvenCondData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    AlgBFEvenCondData p hG hH α a b := by
  have hhill : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      hillInvariant p (tupleSubgroup b) β =
        hillInvariant p (tupleSubgroup a) β := by
    intro β _hbase hcap
    have hβ₁ : Order.succ β < ω * α + ω :=
      (Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).succ_lt hcap
    have hβ₂ : Order.succ (Order.succ β) < ω * α + ω :=
      (Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).succ_lt hβ₁
    exact hillInvariant_eq_of_markedGraded_eq_of_heightPresBelow p
      (tupleSubgroup b) (tupleSubgroup a)
      (tupleSubgroup_finite p hH.primary b) C.iso.equiv (ω * α + ω)
      (C.isHeightPresBelowOn_cap p hG hH) β hcap hβ₂
      (C.window_eq p hG hH β _hbase hcap).2.symm
  have hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β =
        roomInvariant p (tupleSubgroup b) β := by
    intro β hbase hcap
    rcases C.lengths with hshort | hlong
    · exact (C.roomInvariant_eq_of_shortLengths p hG hH
        hshort β hbase hcap).symm
    · exact (roomInvariant_eq_of_infiniteSocles p hG hH β
        (infinite_pSocleAt_of_longWindow p hG hlong.1 hbase hcap)
        (infinite_pSocleAt_of_longWindow p hH hlong.2 hbase hcap)).symm
  exact C.toEvenCondData_of_windowEq p hG hH hhill hroom

/-- The room comparison of `roomDomination`, with the infinitude of `P_β(G)` and `P_β(H)` for
`β < ωα + ω` when the lengths are at least `ωα + ω` taken as hypotheses. These hypotheses always
hold (`infinite_pSocleAt_of_longWindow`), since a reduced `p`-group with finite socle is
finite. -/
theorem roomDomination_of_kaplanskyLongSocles
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hGkap : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) →
      ∀ β : Ordinal.{0}, β < ω * α + ω →
        Set.Infinite (pSocleAt p β (G := G) : Set G))
    (hHkap : ω * α + ω ≤ (ulmLength p (G := H) hH : Ordinal.{0}) →
      ∀ β : Ordinal.{0}, β < ω * α + ω →
        Set.Infinite (pSocleAt p β (G := H) : Set H)) :
    ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup b) β ≤
        roomInvariant p (tupleSubgroup a) β := by
  intro β hbase hcap
  rcases C.lengths with hshort | hlong
  · exact (C.roomInvariant_eq_of_shortLengths p hG hH hshort β hbase hcap).le
  · exact (roomInvariant_eq_of_infiniteSocles p hG hH β
      (hGkap hlong.1 β hcap) (hHkap hlong.2 β hcap)).le

/-- Strong even data at `α` gives odd data at `α` for the same tuples, provided
`dim R_β(H, ⟨b̄⟩) ≤ dim R_β(G, ⟨ā⟩)` on the window. The jump kernels in the room–kernel inequality
vanish because `g` preserves heights below `ωα + ω`. -/
noncomputable def toOddData_of_roomDom
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup b) β ≤ roomInvariant p (tupleSubgroup a) β) :
    AlgBFOddCondData p hG hH α a b := by
  let hoddHeights : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.iso.equiv x : G) ∧
        ulmHeight p (x : H) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * α + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (C.iso.equiv x : G)) := by
    intro x
    rcases C.heights x with hlow | hhigh
    · rcases lt_or_ge (ulmHeight p (x : H))
        (((ω * α : Ordinal.{0})) : WithTop Ordinal.{0}) with hxlt | hxge
      · exact Or.inl ⟨hlow.1, hxlt⟩
      · exact Or.inr ⟨hxge, by
          rw [min_eq_left (le_of_lt hlow.2), ← hlow.1]⟩
    · have hbaseCap :
          ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
            ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) :=
        WithTop.coe_le_coe.mpr le_self_add
      exact Or.inr ⟨hbaseCap.trans hhigh.1,
        (min_le_right _ _).trans hhigh.2⟩
  refine {
    iso := C.iso
    lengths := ?_
    ulm_below := C.ulm_below
    heights := hoddHeights
    kernel_room := ?_ }
  · rcases C.lengths with hshort | hlong
    · rcases lt_or_ge (ulmLength p (G := G) hG : Ordinal.{0}) (ω * α) with hlt | hge
      · exact Or.inl ⟨hshort.1, hlt⟩
      · exact Or.inr ⟨by rw [← hshort.1]; exact hge, by
          rw [← hshort.1]
          exact min_le_left _ _⟩
    · exact Or.inr ⟨le_self_add.trans hlong.2,
        (min_le_right _ _).trans hlong.1⟩
  · intro β hbase hcap
    have hinj : Function.Injective
        (jumpMap p C.iso.equiv.toAddMonoidHom
          (heightFloorAt_of_heights p C.iso hoddHeights (Order.succ β)
            (Order.succ_le_of_lt hcap))
          (heightFloorAt_of_heights p C.iso hoddHeights β (le_of_lt hcap))) := by
      apply jumpMap_injective_of_equiv_of_reflectsAt p C.iso.equiv
      intro x hx
      exact (C.isHeightPresBelowOn_cap p hG hH β hcap x).mpr hx
    have hker : jumpKernelInvariant p C.iso.equiv.toAddMonoidHom
          (heightFloorAt_of_heights p C.iso hoddHeights (Order.succ β)
            (Order.succ_le_of_lt hcap))
          (heightFloorAt_of_heights p C.iso hoddHeights β (le_of_lt hcap)) = 0 :=
      (jumpKernelInvariant_eq_zero_iff p C.iso.equiv.toAddMonoidHom _ _).2 hinj
    rw [hker, add_zero]
    exact hroom β hbase hcap

/-- Strong even data at `α` gives odd data at `α`, with the infinitude of the filtered socles in
the long case taken as hypotheses, as in `roomDomination_of_kaplanskyLongSocles`. -/
noncomputable def toOddData_of_kaplanskyLongSocles
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hGkap : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) →
      ∀ β : Ordinal.{0}, β < ω * α + ω →
        Set.Infinite (pSocleAt p β (G := G) : Set G))
    (hHkap : ω * α + ω ≤ (ulmLength p (G := H) hH : Ordinal.{0}) →
      ∀ β : Ordinal.{0}, β < ω * α + ω →
        Set.Infinite (pSocleAt p β (G := H) : Set H)) :
    AlgBFOddCondData p hG hH α a b :=
  C.toOddData_of_roomDom p hG hH
    (C.roomDomination_of_kaplanskyLongSocles p hG hH hGkap hHkap)

/-- For countable groups, strong even data at `α` gives odd data at `α` for the same tuples:
an algebraic counterpart of `(G, ā) ≤_{2α+2} (H, b̄) ⟹ (G, ā) ≤_{2α+1} (H, b̄)`. -/
noncomputable def toOddData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    AlgBFOddCondData p hG hH α a b :=
  C.toOddData_of_roomDom p hG hH (C.roomDomination p hG hH)

/-- For countable groups, strong even data at `α` also gives odd data at `α` with the two groups
exchanged, for `(H, b̄)` and `(G, ā)`. -/
noncomputable def toOddDataSymm
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    AlgBFOddCondData p hH hG α b a :=
  (C.symm p hG hH).toOddData p hH hG

end AlgBFEvenStrongCondData
