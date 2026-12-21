/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Paper.Claim
import RAPs.BackForth.ExactStageTransfer
import RAPs.BackForth.FiniteRado

/-!
# The root lemmas, extension by one element, and Rado's theorem

This file follows the second half of Section 4 of the paper, claim by claim: the Relative and
Proper Root Lemmas, the lemma that finds a proper image of the same height, the lemma that
extends an isomorphism by one element, and Rado's theorem. Throughout, `A` and `B` are abelian
groups, `A_β = p^β A` and `B_β = p^β B` are their Ulm subgroups, `P_β = A[p] ∩ A_β`, and a height
condition `h(v) ≥ β` is written as membership `v ∈ A_β` (so `h(v) = β` is `v ∈ A_β` and
`v ∉ A_{β+1}`). Following the paper's direction convention, the isomorphisms go from a subgroup
`F ≤ B` to a subgroup `E ≤ A`. Most statements hold for arbitrary abelian groups; the paper's
standing assumption that the groups are reduced `p`-groups is used only where it is needed
(`AdjoinSetup.hB`), and countability is never used.

## The Relative Root Lemma

`relative_root_lemma`: an element `y ∈ A` has a `p`-th root of height at least `β` outside a
subgroup `E` exactly when `y ∈ A_{β+1}` and either the room `R_β(A, E)` is nonzero or `y` is not
`p` times an element of `E ∩ A_β`. For (⇒), a root `w ∈ A_β` puts `y` in `A_{β+1}`
(`mem_succ_of_root`). If the room were zero, `P_β ⊆ E` (`pSocle_le_of_room_eq_zero`); if moreover
`y = p z` with `z ∈ E ∩ A_β`, then `w - z ∈ P_β ⊆ E` (`sub_mem_of_root_of_mem_jumpDen`) and so
`w ∈ E` (`mem_of_sub_mem`). For (⇐), `y` has some root `w ∈ A_β` (`exists_root_of_mem_succ`).
If `w ∉ E` we are done (`exists_root_notMem_of_notMem`). If `w ∈ E`, the disjunction forces the
room to be nonzero, so some `z ∈ P_β` lies outside `E` (`room_nontrivial_of_root_mem`), and
`w + z` is a root of `y` of height at least `β` outside `E` (`root_add_of_mem_pSocle`).

## The Proper Root Lemma

`proper_root_lemma`: `y` has a root `w` of height exactly `β` with `w ∉ E + A_{β+1}` exactly when
`y ∈ A_{β+1}` and either the Hill space `H_β(A, E)` is nonzero or
`y ∉ p(E ∩ A_β) + A_{β+2}`. The proof applies the Relative Root Lemma to `E + A_{β+1}`
(`relative_root_lemma_sup`). An element outside `E + A_{β+1}` is outside `A_{β+1}`
(`notMem_succ_of_notMem_sup`), so the two existence statements are the same
(`star_iff_and_exists_iff`). The room of `E + A_{β+1}` at `β` is the Hill space of `E`
(`room_sup_eq_hill`), and Dedekind's modular law turns `p((E + A_{β+1}) ∩ A_β)` into
`p(E ∩ A_β) + A_{β+2}` (`jumpDen_sup_eq_dedekind`).

## Height conditions on maps

The paper's definitions are stated literally: `HeightPresBelow p φ λ`
(`min {h(b), λ} = min {h(φ b), λ}`), `HeightNondecBelow p φ λ` (`≤` in place of `=`) and
`Respects p φ γ δ` (preserving below `γ` and nondecreasing below `δ`). `heightPresBelow_iff` and
`heightNondecBelow_iff` give their membership forms (`b ∈ B_γ ↔ φ b ∈ A_γ`, respectively `→`,
for all `γ ≤ λ`); in the library's vocabulary these are `IsHeightPresBelowOn p φ (λ + 1)` and
`∀ γ ≤ λ, IsHeightFloorAt p φ γ`.

## A proper image of the same height

The hypotheses of this lemma are the fields of `ProperImageSetup`: finite `E ≤ A` and `F ≤ B`,
an isomorphism `g : F → E` height preserving below `β + 2`, an element `x ∈ B` proper with
respect to `F` with `p x ∈ F` and `h(x) = β`, and `dim U_β(B) ≤ dim U_β(A)`. The conclusion,
`ProperImageSetup.proper_image`, is a `w ∈ A`, proper with respect to `E`, with `p w = g(p x)`
and `h(w) = β`. The proof is the paper's. Let `y = g(p x)` (`ProperImageSetup.y`). By Fuchs'
criterion `x ∉ F + B_{β+1}` (`x_witnesses_star`), so the Proper Root Lemma in `B` gives
`p x ∈ B_{β+1}` and a disjunction (`px_star_star`); height preservation gives `y ∈ A_{β+1}`
(`y_mem_succ`). We split on the disjunction (`cases`). If `H_β(B, F) ≠ 0`, the Ulm–Hill
transfer (`hill_le`) makes `H_β(A, E) ≠ 0` (`star_star_of_hill`). If
`p x ∉ p(F ∩ B_β) + B_{β+2}`, suppose `y = p e + z` with `e ∈ E ∩ A_β` and `z ∈ A_{β+2}`
(`y_decomp`); then `z ∈ E` (`z_mem`), its preimage is `p x - p g⁻¹(e)` of height at least
`β + 2` (`pullback`), and `p x ∈ p(F ∩ B_β) + B_{β+2}` (`px_mem`), a contradiction
(`y_notMem_of_px_notMem`, `star_star_of_notMem`). In both cases the Proper Root Lemma in `A`
gives the root `w` (`exists_root`), which is proper by Fuchs' criterion (`isProper_of_notMem`).

The library's own version of this step (`FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow_of_hill`)
assumes Kaplansky's normalization and Hill domination or equal Ulm invariants, and splits on
`p x ∈ B_{β+2}`. The statement here is the paper's, with the paper's case split.

## Adjoining one element

The hypotheses are the fields of `AdjoinSetup`: an isomorphism `g : F → E` respecting `[γ, δ)`,
an element `x ∈ B \ F` proper with respect to `F` with `p x ∈ F`, and `w ∈ A` with
`p w = g(p x)`. The conclusion is `AdjoinSetup.adjoin_lemma`. For `0 < n < p`, `n x ∈ F` forces
`x ∈ F` and `n w ∈ E` forces `w ∈ E` (`mem_F_of_nsmul_mem`, `mem_E_of_nsmul_mem`). Every element of
`F' = ⟨F, x⟩` is `b + n x` with `b ∈ F` and `0 ≤ n < p` (`exists_mkF`), and uniquely so
(`sub_smul_mem`, `mkF_inj`), so `ĝ(b + n x) = g(b) + n w` is well defined
(`value_eq_of_mkF_eq`; the map is `ghat`). It is additive, by the two cases `n + n' < p` and
`n + n' ≥ p` (`ghatFun_add_of_lt`, `ghatFun_add_of_ge`, `ghatFun_add`), onto `E' = ⟨E, w⟩`
(`ghat_surjective`), and extends `g` (`ghat_extends`). It is injective exactly when `w ∉ E`
(`ghat_injective_iff`): if `ĝ(b + n x) = 0` with `n ≠ 0` then `w ∈ E`
(`mem_of_value_eq_zero`), and if `n = 0` then `b = 0` (`eq_zero_of_value_eq_zero`); if
`w = g(b) ∈ E` then `ĝ(x - b) = 0` (`not_injective_of_eq`). In case (1) (`Case1`: `w` proper
with respect to `E`, `h(w) = h(x)`) `w ≠ 0` (`w_ne_zero`) and `w ∉ E` (`w_notMem_of_case1`); in
case (2) (`Case2`) `w ∉ E` is assumed (`w_notMem`), so `ĝ` is injective (`ghat_injective`).
For the heights, fix `β ≤ δ`. If `β ≤ h(x)`, then `x ∈ B_β` and `w ∈ A_β` (`mem_of_le_height`),
Dedekind's law describes `F' ∩ B_β` and `E' ∩ A_β` (`inf_eq_of_mem`), `ĝ(F' ∩ B_β)` is
`g(F ∩ B_β) + ⟨w⟩` (`imageAt_ghat_of_mem`), and this is `E' ∩ A_β` for `β ≤ γ` and inside it
always (`image_add_eq`). If `β > h(x)`, properness of `x` gives `F' ∩ B_β = F ∩ B_β`
(`F'_inf_of_lt`), so `ĝ(F' ∩ B_β) = g(F ∩ B_β) ⊆ E' ∩ A_β` (`imageAt_ghat_of_lt`); in case (2)
`β > γ` and nothing more is needed (`gamma_lt_of_case2`); in case (1) properness of `w` gives
`E' ∩ A_β = E ∩ A_β` (`E'_inf_of_case1`), hence equality for `β ≤ γ`
(`imageAt_ghat_eq_of_case1`). So `ĝ` respects `[γ, δ)` (`ghat_respects`). Here `imageAt p φ β`
is the set `φ(F ∩ B_β) ⊆ A`.

## Rado's theorem

`rado`: finitely many subsets `L_1, …, L_n` of a vector space `Z` over `ℤ/p` have linearly
independent representatives `ℓ_j ∈ L_j` exactly when `dim span (⋃_{j ∈ J} L_j) ≥ |J|` for every
`J ⊆ {1, …, n}`. The sets may be infinite and `Z` infinite-dimensional, with dimensions as
cardinals; these are the two remarks after the theorem, which the paper states without proof.
Necessity is `card_le_rank_of_linearIndependent`. For sufficiency
(`exists_linearIndependent_of_card_le_rank`), each `J` has a finite subset `T_J` of
`⋃_{j ∈ J} L_j` whose span already has dimension at least `|J|` (`exists_finite_subset_rank`);
inside the finite-dimensional span `W` of all the `T_J`, the sets `L_j ∩ W` satisfy Rado's
condition, and the library's `FiniteRado.hasIndependentTransversalOn_of_conditionOn` applies.

## Claims of this part that Lean does not check

* `thm:rado/c04`: in Step 1 of the odd middle case, every choice from the affine sets `L_j`
  keeps the needed heights, so only linear independence is left. This is a preview of the proof
  of `thm:bf`; its sets `L_j` are defined there, and it belongs to that part of the proof (in the
  library, `HeightRado` and `SocleLift` carry it, by another route).
* `thm:rado/c05`: by Rado's theorem it remains to check the dimension inequality for every `J`,
  which comes from condition 1(d). Also a preview of the odd middle case; the library does not
  check Rado's condition for every `J` directly but derives the transversal in `HeightRado` from
  a per-height budget.

The setup sentences `lemma:rel-root/c02`, `lemma:rel-root/c04`, `lemma:proper-image/c10` and
`lemma:adjoin/c14` only open a case or a contradiction and need no Lean statement.
-/

open Ordinal

universe u

namespace RAPs.Paper.RootLemmas

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## The Relative Root Lemma -/

section RelRoot

variable {A : Type u} [AddCommGroup A] (E : AddSubgroup A) (y : A) (β : Ordinal.{0})

/-- **Relative Root Lemma.** There is `w ∈ A` with `p w = y`, `h(w) ≥ β` and `w ∉ E` if and
only if `y ∈ A_{β+1}` and either the room `R_β(A, E)` is nonzero or `y ∉ p(E ∩ A_β)`.
The library's `exists_root_notMem_iff` states the room condition as `P_β ⊄ E`;
`room_nontrivial_iff` translates. -/
@[paper_claim "lemma:rel-root/c01"]
theorem relative_root_lemma :
    (∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧ w ∉ E) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
        (Nontrivial (room p E β) ∨ y ∉ jumpDen p E β) := by
  rw [room_nontrivial_iff]
  exact exists_root_notMem_iff p E y β

omit hp in
/-- (⇒) A root `w ∈ A_β` of `y` puts `y = p w` in `p A_β = A_{β+1}`.
This is `mem_ulmSubgroup_succ_iff`. -/
@[paper_claim "lemma:rel-root/c03"]
theorem mem_succ_of_root {w : A} (hw : w ∈ ulmSubgroup p β (G := A)) (hpw : p • w = y) :
    y ∈ ulmSubgroup p (Order.succ β) (G := A) :=
  (mem_ulmSubgroup_succ_iff p β y).2 ⟨w, hw, hpw⟩

/-- The remark after the definition of the room: if `R_β(A, E) = 0` then `P_β ⊆ E`.
This is one direction of `room_subsingleton_iff`. -/
@[paper_claim "lemma:rel-root/c05"]
theorem pSocle_le_of_room_eq_zero (h : Subsingleton (room p E β)) :
    pSocleAt p β (G := A) ≤ E :=
  (room_subsingleton_iff p E β).1 h

omit hp in
/-- (⇒) Let `w ∈ A_β` be a root of `y`, let `y ∈ p(E ∩ A_β)` and `P_β ⊆ E`. Then `y = p z` for
some `z ∈ E ∩ A_β`, and `w - z` has order dividing `p` and height at least `β`, so
`w - z ∈ P_β ⊆ E`. -/
@[paper_claim "lemma:rel-root/c06"]
theorem sub_mem_of_root_of_mem_jumpDen {w : A} (hw : w ∈ ulmSubgroup p β (G := A))
    (hpw : p • w = y) (hy : y ∈ jumpDen p E β) (hP : pSocleAt p β (G := A) ≤ E) :
    ∃ z ∈ E ⊓ ulmSubgroup p β (G := A), p • z = y ∧
      w - z ∈ pSocleAt p β (G := A) ∧ w - z ∈ E := by
  obtain ⟨z, hz, hpz⟩ := hy
  have hsub : w - z ∈ pSocleAt p β (G := A) :=
    (mem_pSocleAt p β _).2 ⟨by simp [smul_sub, hpz, hpw], (ulmSubgroup p β).sub_mem hw hz.2⟩
  exact ⟨z, hz, hpz, hsub, hP hsub⟩

omit hp in
/-- (⇒) Then `w = (w - z) + z ∈ E`, which contradicts `w ∉ E`. -/
@[paper_claim "lemma:rel-root/c07"]
theorem mem_of_sub_mem {w z : A} (hwz : w - z ∈ E) (hz : z ∈ E) : w ∈ E := by
  simpa using E.add_mem hwz hz

omit hp in
/-- (⇐) Since `y ∈ A_{β+1} = p A_β`, there is `w ∈ A_β` with `p w = y`.
This is `mem_ulmSubgroup_succ_iff`. -/
@[paper_claim "lemma:rel-root/c08"]
theorem exists_root_of_mem_succ (hy : y ∈ ulmSubgroup p (Order.succ β) (G := A)) :
    ∃ w ∈ ulmSubgroup p β (G := A), p • w = y :=
  (mem_ulmSubgroup_succ_iff p β y).1 hy

omit hp in
/-- (⇐) If the root `w ∈ A_β` is not in `E`, it is the root we want. -/
@[paper_claim "lemma:rel-root/c09"]
theorem exists_root_notMem_of_notMem {w : A} (hw : w ∈ ulmSubgroup p β (G := A))
    (hpw : p • w = y) (hwE : w ∉ E) :
    ∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧ w ∉ E :=
  ⟨w, hpw, hw, hwE⟩

/-- (⇐) If the root `w ∈ A_β` lies in `E`, then `y = p w ∈ p(E ∩ A_β)`, so the disjunction
forces `R_β(A, E) ≠ 0`, that is `P_β ⊄ E`. -/
@[paper_claim "lemma:rel-root/c10"]
theorem room_nontrivial_of_root_mem
    (hdisj : Nontrivial (room p E β) ∨ y ∉ jumpDen p E β)
    {w : A} (hw : w ∈ ulmSubgroup p β (G := A)) (hpw : p • w = y) (hwE : w ∈ E) :
    Nontrivial (room p E β) ∧ ¬ pSocleAt p β (G := A) ≤ E := by
  have hroom := hdisj.resolve_right (not_not.2 ⟨w, ⟨hwE, hw⟩, hpw⟩)
  exact ⟨hroom, (room_nontrivial_iff p E β).1 hroom⟩

omit hp in
/-- (⇐) For `z ∈ P_β \ E` and a root `w ∈ E ∩ A_β` of `y`, the element `w + z` is again a root of
`y`, has height at least `β`, and is not in `E` (else `z = (w + z) - w ∈ E`). -/
@[paper_claim "lemma:rel-root/c11"]
theorem root_add_of_mem_pSocle {w z : A} (hw : w ∈ ulmSubgroup p β (G := A))
    (hpw : p • w = y) (hwE : w ∈ E) (hz : z ∈ pSocleAt p β (G := A)) (hzE : z ∉ E) :
    p • (w + z) = y ∧ w + z ∈ ulmSubgroup p β (G := A) ∧ w + z ∉ E := by
  have hz' := (mem_pSocleAt p β z).1 hz
  refine ⟨by rw [smul_add, hz'.1, add_zero, hpw], (ulmSubgroup p β).add_mem hw hz'.2,
    fun h => hzE ?_⟩
  simpa using E.sub_mem h hwE

end RelRoot

/-! ## The Proper Root Lemma -/

section ProperRoot

variable {A : Type u} [AddCommGroup A] (E : AddSubgroup A) (y : A) (β : Ordinal.{0})

/-- **Proper Root Lemma.** There is `w ∈ A` with `p w = y`, `h(w) = β` (that is, `w ∈ A_β` and
`w ∉ A_{β+1}`) and `w ∉ E + A_{β+1}` (condition `(∗)`) if and only if `y ∈ A_{β+1}` and either
the Hill space `H_β(A, E)` is nonzero or `y ∉ p(E ∩ A_β) + A_{β+2}` (condition `(∗∗)`).
The library's `exists_proper_root_iff` has properness in place of `w ∉ E + A_{β+1}`; the proof
here follows the paper: the Relative Root Lemma for `E + A_{β+1}`. -/
@[paper_claim "lemma:proper-root/c01"]
theorem proper_root_lemma :
    (∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧
        w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧
        w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
        (Nontrivial (hillQuotient p E β) ∨
          y ∉ jumpDen p E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A)) := by
  rw [hillQuotient_nontrivial_iff, ← jumpDen_sup_eq, ← exists_root_notMem_iff]
  exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.2, fun h => ⟨fun h' => h (AddSubgroup.mem_sup_right h'), h⟩⟩

/-- The Relative Root Lemma applied to the subgroup `E + A_{β+1}`. -/
@[paper_claim "lemma:proper-root/c02"]
theorem relative_root_lemma_sup :
    (∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧
        w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
        (Nontrivial (room p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β) ∨
          y ∉ jumpDen p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β) :=
  relative_root_lemma p _ y β

/-- Every `w ∉ E + A_{β+1}` has `w ∉ A_{β+1}`, so `h(w) ≤ β`. -/
@[paper_claim "lemma:proper-root/c03"]
theorem notMem_succ_of_notMem_sup {w : A}
    (hw : w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) :
    w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧ ulmHeight p w ≤ (β : WithTop Ordinal.{0}) := by
  have hws : w ∉ ulmSubgroup p (Order.succ β) (G := A) :=
    fun h' => hw (AddSubgroup.mem_sup_right h')
  exact ⟨hws, ulmHeight_le_of_not_mem_succ p w β hws⟩

/-- So `w` satisfies `(∗)` exactly when `p w = y`, `h(w) ≥ β` and `w ∉ E + A_{β+1}`; and such a
`w` exists exactly when `y ∈ A_{β+1}` and either `R_β(A, E + A_{β+1}) ≠ 0` or
`y ∉ p((E + A_{β+1}) ∩ A_β)`. -/
@[paper_claim "lemma:proper-root/c04"]
theorem star_iff_and_exists_iff :
    (∀ w : A, (p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧
        w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧
        w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ↔
      (p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧
        w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A))) ∧
    ((∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β (G := A) ∧
        w ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
        (Nontrivial (room p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β) ∨
          y ∉ jumpDen p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β)) :=
  ⟨fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.2, fun h => ⟨(notMem_succ_of_notMem_sup p E β h).1, h⟩⟩,
    relative_root_lemma_sup p E y β⟩

/-- `H_β(A, E) = R_β(A, E + A_{β+1})`: both are `P_β` modulo `(E + A_{β+1}) ∩ P_β`. The library
lemma `roomSubmodule_sup_eq_hillSubmodule` says the two denominators are the same subspace of
`P_β`; the quotients are then identified by `Submodule.quotEquivOfEq`. -/
@[paper_claim "lemma:proper-root/c05"]
theorem room_sup_eq_hill :
    roomSubmodule p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β = hillSubmodule p E β ∧
      Nonempty (room p (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) β ≃ₗ[ZMod p]
        hillQuotient p E β) :=
  ⟨roomSubmodule_sup_eq_hillSubmodule p E β,
    ⟨Submodule.quotEquivOfEq _ _ (roomSubmodule_sup_eq_hillSubmodule p E β)⟩⟩

omit hp in
/-- Dedekind's modular law with `H = A_{β+1} ≤ L = A_β` and `K = E`, then `p A_{β+1} = A_{β+2}`:
`p((E + A_{β+1}) ∩ A_β) = p((E ∩ A_β) + A_{β+1}) = p(E ∩ A_β) + A_{β+2}`. -/
@[paper_claim "lemma:proper-root/c06"]
theorem jumpDen_sup_eq_dedekind :
    pImage p ((E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ⊓ ulmSubgroup p β (G := A)) =
        pImage p ((E ⊓ ulmSubgroup p β (G := A)) ⊔ ulmSubgroup p (Order.succ β) (G := A)) ∧
      pImage p ((E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ⊓ ulmSubgroup p β (G := A)) =
        jumpDen p E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A) := by
  refine ⟨?_, jumpDen_sup_eq p E β⟩
  rw [sup_comm E, sup_inf_assoc_of_le E (ulmSubgroup_antitone p (Order.le_succ β)), sup_comm]

end ProperRoot

/-! ## Height conditions on maps

The paper says that `g : F → E` is height preserving below `λ` if
`min {h(b), λ} = min {h(g b), λ}` for every `b ∈ F`, and height nondecreasing below `λ` if
`min {h(b), λ} ≤ min {h(g b), λ}`. We state these literally, with `h = ulmHeight`, and prove the
membership forms that the proofs below use (the content of the paper's Proposition on the two
forms of these conditions, for the direction we need). In the library's vocabulary,
`HeightPresBelow p φ λ` is `IsHeightPresBelowOn p φ (λ + 1)` and `HeightNondecBelow p φ λ` is
`∀ γ ≤ λ, IsHeightFloorAt p φ γ`. -/

section MapHeights

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- `φ : F → E` is **height preserving below `λ`**: `min {h(b), λ} = min {h(φ b), λ}` for every
`b ∈ F`. -/
def HeightPresBelow {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (lam : Ordinal.{0}) :
    Prop :=
  ∀ b : F, min (ulmHeight p (b : B)) (lam : WithTop Ordinal.{0}) =
    min (ulmHeight p (φ b : A)) (lam : WithTop Ordinal.{0})

/-- `φ : F → E` is **height nondecreasing below `λ`**: `min {h(b), λ} ≤ min {h(φ b), λ}` for
every `b ∈ F`. -/
def HeightNondecBelow {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (lam : Ordinal.{0}) :
    Prop :=
  ∀ b : F, min (ulmHeight p (b : B)) (lam : WithTop Ordinal.{0}) ≤
    min (ulmHeight p (φ b : A)) (lam : WithTop Ordinal.{0})

/-- `φ : F → E` **respects `[γ, δ)`**: it is height preserving below `γ` and height
nondecreasing below `δ`. -/
def Respects {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (γ δ : Ordinal.{0}) : Prop :=
  HeightPresBelow p φ γ ∧ HeightNondecBelow p φ δ

section Aux
/-! Auxiliary: comparing truncated heights. -/

/-- If two values of `WithTop Ordinal` have the same ordinals `γ ≤ λ` below them, their
truncations at `λ` agree in the order. -/
lemma min_le_min_of_forall {m m' : WithTop Ordinal.{0}} {lam : Ordinal.{0}}
    (h : ∀ γ : Ordinal.{0}, γ ≤ lam → (γ : WithTop Ordinal.{0}) ≤ m →
      (γ : WithTop Ordinal.{0}) ≤ m') :
    min m (lam : WithTop Ordinal.{0}) ≤ min m' (lam : WithTop Ordinal.{0}) := by
  have hle : min m (lam : WithTop Ordinal.{0}) ≤ lam := min_le_right _ _
  obtain ⟨α, hα⟩ : ∃ α : Ordinal.{0}, min m (lam : WithTop Ordinal.{0}) = α :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle) |>.imp
      fun _ h => h.symm
  rw [hα] at hle ⊢
  have hαm : (α : WithTop Ordinal.{0}) ≤ m := hα ▸ min_le_left _ _
  exact le_min (h α (WithTop.coe_le_coe.1 hle) hαm) hle

end Aux

/-- The membership form of height preservation below `λ`: `b ∈ B_γ ↔ φ b ∈ A_γ` for every
`γ ≤ λ`. -/
theorem heightPresBelow_iff {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (lam : Ordinal.{0}) :
    HeightPresBelow p φ lam ↔ ∀ γ ≤ lam, ∀ b : F,
      ((b : B) ∈ ulmSubgroup p γ (G := B) ↔ (φ b : A) ∈ ulmSubgroup p γ (G := A)) := by
  simp only [mem_ulmSubgroup_iff_le_ulmHeight]
  constructor
  · intro h γ hγ b
    have hγ' : (γ : WithTop Ordinal.{0}) ≤ lam := WithTop.coe_le_coe.2 hγ
    have key : ∀ m : WithTop Ordinal.{0},
        (γ : WithTop Ordinal.{0}) ≤ m ↔ (γ : WithTop Ordinal.{0}) ≤ min m lam :=
      fun m => by rw [le_min_iff]; exact (and_iff_left hγ').symm
    rw [key, key (ulmHeight p (φ b : A)), h b]
  · intro h b
    exact le_antisymm (min_le_min_of_forall fun γ hγ => (h γ hγ b).1)
      (min_le_min_of_forall fun γ hγ => (h γ hγ b).2)

/-- The membership form of height nondecrease below `λ`: `b ∈ B_γ → φ b ∈ A_γ` for every
`γ ≤ λ`. -/
theorem heightNondecBelow_iff {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (lam : Ordinal.{0}) :
    HeightNondecBelow p φ lam ↔ ∀ γ ≤ lam, ∀ b : F,
      ((b : B) ∈ ulmSubgroup p γ (G := B) → (φ b : A) ∈ ulmSubgroup p γ (G := A)) := by
  simp only [mem_ulmSubgroup_iff_le_ulmHeight]
  constructor
  · intro h γ hγ b hb
    have hγ' : (γ : WithTop Ordinal.{0}) ≤ lam := WithTop.coe_le_coe.2 hγ
    exact ((le_min hb hγ').trans (h b)).trans (min_le_left _ _)
  · intro h b
    exact min_le_min_of_forall fun γ hγ => h γ hγ b

end MapHeights

/-! ## Finding a proper image -/

section ProperImage

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The hypotheses of the lemma on proper images. -/
structure ProperImageSetup (A B : Type u) [AddCommGroup A] [AddCommGroup B]
    (β : Ordinal.{0}) where
  /-- The finite subgroup `E ≤ A`. -/
  E : AddSubgroup A
  /-- The finite subgroup `F ≤ B`. -/
  F : AddSubgroup B
  /-- `E` is finite. -/
  hE : (E : Set A).Finite
  /-- `F` is finite. -/
  hF : (F : Set B).Finite
  /-- The isomorphism `g : F → E`. -/
  g : F ≃+ E
  /-- `g` is height preserving below `β + 2`. -/
  hg : HeightPresBelow p g.toAddMonoidHom (Order.succ (Order.succ β))
  /-- The element `x ∈ B`. -/
  x : B
  /-- `x` is proper with respect to `F`. -/
  hxProper : IsProper p F x
  /-- `p x ∈ F`. -/
  hpx : p • x ∈ F
  /-- `h(x) ≥ β`. -/
  hxβ : x ∈ ulmSubgroup p β (G := B)
  /-- `h(x) ≤ β`, so `h(x) = β`. -/
  hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)
  /-- `dim U_β(B) ≤ dim U_β(A)` for the Ulm invariants. -/
  hulm : ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A)

namespace ProperImageSetup

variable {p} {β : Ordinal.{0}} (S : ProperImageSetup p A B β)

/-- `p x` as an element of `F`. -/
def px : S.F := ⟨p • S.x, S.hpx⟩

/-- The target `y = g(p x)`, the element whose root we look for. -/
@[paper_claim "lemma:proper-image/c02"]
def y : A := (S.g S.px : A)

/-- `y ∈ E`. -/
lemma y_mem : S.y ∈ S.E := (S.g S.px).2

/-- `g` preserves membership in `B_γ` for `γ ≤ β + 2`. -/
lemma mem_iff {γ : Ordinal.{0}} (hγ : γ ≤ Order.succ (Order.succ β)) (b : S.F) :
    (b : B) ∈ ulmSubgroup p γ (G := B) ↔ (S.g b : A) ∈ ulmSubgroup p γ (G := A) :=
  (heightPresBelow_iff p _ _).1 S.hg γ hγ b

/-- The stage of the Ulm library made of `g`, at height `β`. -/
def stage : UlmStageAt p (G := B) (H := A) β where
  A := S.F
  B := S.E
  hAfinite := S.hF
  hBfinite := S.hE
  e := S.g
  hφ_at := S.mem_iff ((Order.le_succ β).trans (Order.le_succ _))
  hφ_succ := S.mem_iff (Order.le_succ _)
  hφ_succSucc := S.mem_iff le_rfl

/-- By Proposition `prop:proper`, `x ∉ F + B_{β+1}`; so `x` witnesses `(∗)` in `B` for `p x`. -/
@[paper_claim "lemma:proper-image/c03"]
theorem x_witnesses_star :
    S.x ∉ S.F ⊔ ulmSubgroup p (Order.succ β) (G := B) ∧
      ∃ x' : B, p • x' = p • S.x ∧ x' ∈ ulmSubgroup p β (G := B) ∧
        x' ∉ ulmSubgroup p (Order.succ β) (G := B) ∧
        x' ∉ S.F ⊔ ulmSubgroup p (Order.succ β) (G := B) := by
  have h := (isProper_iff_notMem_sup p S.F S.x β S.hxβ S.hxSucc).1 S.hxProper
  exact ⟨h, S.x, rfl, S.hxβ, S.hxSucc, h⟩

/-- By the Proper Root Lemma in `B`: `p x ∈ B_{β+1}`, and either `H_β(B, F) ≠ 0` or
`p x ∉ p(F ∩ B_β) + B_{β+2}`. -/
@[paper_claim "lemma:proper-image/c04"]
theorem px_star_star :
    p • S.x ∈ ulmSubgroup p (Order.succ β) (G := B) ∧
      (Nontrivial (hillQuotient p S.F β) ∨
        p • S.x ∉ jumpDen p S.F β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := B)) :=
  (proper_root_lemma p S.F (p • S.x) β).1 S.x_witnesses_star.2

/-- Since `h(p x) ≥ β + 1` and `g` is height preserving below `β + 2`, `h(y) ≥ β + 1`. -/
@[paper_claim "lemma:proper-image/c05"]
theorem y_mem_succ : S.y ∈ ulmSubgroup p (Order.succ β) (G := A) :=
  (S.mem_iff (Order.le_succ _) S.px).1 S.px_star_star.1

/-- The two cases of the proof: `H_β(B, F) ≠ 0`, or `p x ∉ p(F ∩ B_β) + B_{β+2}`. -/
@[paper_claim "lemma:proper-image/c06"]
theorem cases :
    Nontrivial (hillQuotient p S.F β) ∨
      p • S.x ∉ jumpDen p S.F β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := B) :=
  S.px_star_star.2

/-- The Ulm–Hill transfer: since `dim U_β(B) ≤ dim U_β(A)` and `g` is height preserving below
`β + 2`, `dim H_β(B, F) ≤ dim H_β(A, E)`. This is
`ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le` for the stage made of `g`. -/
@[paper_claim "lemma:proper-image/c07"]
theorem hill_le : hillInvariant p S.F β ≤ hillInvariant p S.E β :=
  ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le p S.stage S.hulm

/-- First case: if `H_β(B, F) ≠ 0` then `H_β(A, E) ≠ 0`, and `(∗∗)` holds for `y` in `A`. -/
@[paper_claim "lemma:proper-image/c08"]
theorem star_star_of_hill (hB : Nontrivial (hillQuotient p S.F β))
    (hle : hillInvariant p S.F β ≤ hillInvariant p S.E β) :
    Nontrivial (hillQuotient p S.E β) ∧
      (S.y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
        (Nontrivial (hillQuotient p S.E β) ∨
          S.y ∉ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A))) := by
  have hpos : 0 < hillInvariant p S.F β := (rank_pos_iff_nontrivial (R := ZMod p)).2 hB
  have hA : Nontrivial (hillQuotient p S.E β) :=
    (rank_pos_iff_nontrivial (R := ZMod p)).1 (hpos.trans_le hle)
  exact ⟨hA, S.y_mem_succ, .inl hA⟩

/-- Second case, first step: if `y ∈ p(E ∩ A_β) + A_{β+2}`, then `y = p e + z` with
`e ∈ E ∩ A_β` and `z ∈ A_{β+2}`. -/
@[paper_claim "lemma:proper-image/c11"]
theorem y_decomp
    (hy : S.y ∈ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A)) :
    ∃ e ∈ S.E ⊓ ulmSubgroup p β (G := A), ∃ z ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := A),
      S.y = p • e + z := by
  obtain ⟨a, ⟨e, he, rfl⟩, z, hz, hsum⟩ := AddSubgroup.mem_sup.1 hy
  exact ⟨e, he, z, hz, hsum.symm⟩

/-- Since `y, p e ∈ E`, also `z = y - p e ∈ E ∩ A_{β+2}`. -/
@[paper_claim "lemma:proper-image/c12"]
theorem z_mem {e z : A} (he : e ∈ S.E)
    (hz : z ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := A)) (hyz : S.y = p • e + z) :
    z ∈ S.E ⊓ ulmSubgroup p (Order.succ (Order.succ β)) (G := A) := by
  refine ⟨?_, hz⟩
  have : z = S.y - p • e := by rw [hyz]; abel
  rw [this]
  exact S.E.sub_mem S.y_mem (S.E.nsmul_mem he p)

/-- Pulling back along `g`: `b = g⁻¹(e) ∈ F ∩ B_β` and `g⁻¹(z) = p x - p b ∈ F ∩ B_{β+2}`, since
`g` is height preserving below `β + 2`. -/
@[paper_claim "lemma:proper-image/c13"]
theorem pullback {e z : A} (he : e ∈ S.E ⊓ ulmSubgroup p β (G := A))
    (hz : z ∈ S.E ⊓ ulmSubgroup p (Order.succ (Order.succ β)) (G := A))
    (hyz : S.y = p • e + z) :
    ∃ b : S.F, (S.g b : A) = e ∧ (b : B) ∈ ulmSubgroup p β (G := B) ∧
      ∃ c : S.F, (S.g c : A) = z ∧ (c : B) = p • S.x - p • (b : B) ∧
        (c : B) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := B) := by
  set b := S.g.symm ⟨e, he.1⟩ with hb
  set c := S.g.symm ⟨z, hz.1⟩ with hc
  have hgb : (S.g b : A) = e := by simp [hb]
  have hgc : (S.g c : A) = z := by simp [hc]
  refine ⟨b, hgb, (S.mem_iff ((Order.le_succ β).trans (Order.le_succ _)) b).2 (hgb ▸ he.2),
    c, hgc, ?_, (S.mem_iff le_rfl c).2 (hgc ▸ hz.2)⟩
  -- `g c = z = y - p e = g (p x - p b)`, and `g` is injective.
  have hcx : c = S.px - p • b := S.g.injective <| Subtype.ext <| by
    rw [hgc, map_sub, map_nsmul]
    change z = S.y - p • (S.g b : A)
    rw [hgb, hyz]; abel
  rw [hcx]
  simp [px]

/-- Hence `p x = p b + g⁻¹(z) ∈ p(F ∩ B_β) + B_{β+2}`. -/
@[paper_claim "lemma:proper-image/c14"]
theorem px_mem {b c : S.F} (hb : (b : B) ∈ ulmSubgroup p β (G := B))
    (hc : (c : B) = p • S.x - p • (b : B))
    (hcmem : (c : B) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := B)) :
    p • S.x ∈ jumpDen p S.F β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := B) :=
  AddSubgroup.mem_sup.2 ⟨p • (b : B), ⟨b, ⟨b.2, hb⟩, rfl⟩, c, hcmem, by rw [hc]; abel⟩

/-- Second case: if `p x ∉ p(F ∩ B_β) + B_{β+2}`, then `y ∉ p(E ∩ A_β) + A_{β+2}`. The proof is
by contradiction, through the three previous steps. -/
@[paper_claim "lemma:proper-image/c09"]
theorem y_notMem_of_px_notMem
    (hx : p • S.x ∉ jumpDen p S.F β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := B)) :
    S.y ∉ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A) := by
  intro hy
  obtain ⟨e, he, z, hz, hyz⟩ := S.y_decomp hy
  obtain ⟨b, -, hb, c, -, hc, hcmem⟩ := S.pullback he (S.z_mem he.1 hz hyz) hyz
  exact hx (S.px_mem hb hc hcmem)

/-- In the second case `y ∈ A_{β+1}` and `y ∉ p(E ∩ A_β) + A_{β+2}`, so `(∗∗)` holds for `y`. -/
@[paper_claim "lemma:proper-image/c15"]
theorem star_star_of_notMem
    (hx : p • S.x ∉ jumpDen p S.F β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := B)) :
    S.y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
      (Nontrivial (hillQuotient p S.E β) ∨
        S.y ∉ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A)) :=
  ⟨S.y_mem_succ, .inr (S.y_notMem_of_px_notMem hx)⟩

/-- By the Proper Root Lemma in `A`: once `(∗∗)` holds for `y`, there is `w ∈ A` with `p w = y`,
`h(w) = β` and `w ∉ E + A_{β+1}`. -/
@[paper_claim "lemma:proper-image/c16"]
theorem exists_root
    (h : S.y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
      (Nontrivial (hillQuotient p S.E β) ∨
        S.y ∉ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A))) :
    ∃ w : A, p • w = S.y ∧ w ∈ ulmSubgroup p β (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧
      w ∉ S.E ⊔ ulmSubgroup p (Order.succ β) (G := A) :=
  (proper_root_lemma p S.E S.y β).2 h

/-- By Proposition `prop:proper`, such a `w` is proper with respect to `E`. -/
@[paper_claim "lemma:proper-image/c17"]
theorem isProper_of_notMem {w : A} (hw : w ∈ ulmSubgroup p β (G := A))
    (hws : w ∉ ulmSubgroup p (Order.succ β) (G := A))
    (hwE : w ∉ S.E ⊔ ulmSubgroup p (Order.succ β) (G := A)) :
    IsProper p S.E w :=
  (isProper_iff_notMem_sup p S.E w β hw hws).2 hwE

/-- **The proper image lemma.** Let `E ≤ A`, `F ≤ B` be finite, `g : F → E` an isomorphism that
is height preserving below `β + 2`, `x ∈ B` proper with respect to `F` with `p x ∈ F` and
`h(x) = β`, and `dim U_β(B) ≤ dim U_β(A)`. Then some `w ∈ A`, proper with respect to `E`, has
`p w = g(p x)` and `h(w) = β`. The proof is the paper's: the Proper Root Lemma on both sides,
with the case split on its disjunction. -/
@[paper_claim "lemma:proper-image/c01"]
theorem proper_image :
    ∃ w : A, IsProper p S.E w ∧ p • w = S.y ∧ w ∈ ulmSubgroup p β (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := A) := by
  have hstar : S.y ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
      (Nontrivial (hillQuotient p S.E β) ∨
        S.y ∉ jumpDen p S.E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := A)) := by
    rcases S.cases with hB | hx
    · exact (S.star_star_of_hill hB S.hill_le).2
    · exact S.star_star_of_notMem hx
  obtain ⟨w, hpw, hw, hws, hwE⟩ := S.exists_root hstar
  exact ⟨w, S.isProper_of_notMem hw hws hwE, hpw, hw, hws⟩

end ProperImageSetup

end ProperImage

/-! ## Extending an isomorphism by one element -/

section AdjoinAux
/-! Auxiliary facts used by the lemma on adjoining one element. -/

variable {A B G : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

/-- `φ(F ∩ B_β)`, the image of the elements of `F` of height at least `β`, as a subset of `A`. -/
def imageAt {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (β : Ordinal.{0}) : Set A :=
  {a | ∃ b : F, (b : B) ∈ ulmSubgroup p β (G := B) ∧ (φ b : A) = a}

omit hp in
/-- If `φ` preserves membership in the Ulm subgroup at `β` and is onto, then
`φ(F ∩ B_β) = E ∩ A_β`. -/
lemma imageAt_eq_of_mem_iff {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (hφ : Function.Surjective φ) {β : Ordinal.{0}}
    (h : ∀ b : F, (b : B) ∈ ulmSubgroup p β (G := B) ↔ (φ b : A) ∈ ulmSubgroup p β (G := A)) :
    imageAt p φ β = (E : Set A) ∩ ulmSubgroup p β (G := A) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(φ b).2, (h b).1 hb⟩
  · rintro ⟨haE, ha⟩
    obtain ⟨b, hb⟩ := hφ ⟨a, haE⟩
    exact ⟨b, (h b).2 (by rw [hb]; exact ha), by rw [hb]⟩

omit hp in
/-- If `φ` is height nondecreasing at `β`, then `φ(F ∩ B_β) ⊆ E ∩ A_β`. -/
lemma imageAt_subset_of_mem_imp {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    {β : Ordinal.{0}}
    (h : ∀ b : F, (b : B) ∈ ulmSubgroup p β (G := B) → (φ b : A) ∈ ulmSubgroup p β (G := A)) :
    imageAt p φ β ⊆ (E : Set A) ∩ ulmSubgroup p β (G := A) := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨(φ b).2, h b hb⟩

/-- An injective `φ` with `φ(F ∩ B_β) = E ∩ A_β` for `β ≤ γ` and `φ(F ∩ B_β) ⊆ E ∩ A_β` for
`β ≤ δ` respects `[γ, δ)`. -/
lemma respects_of_imageAt {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (hinj : Function.Injective φ) {γ δ : Ordinal.{0}}
    (hpres : ∀ β ≤ γ, imageAt p φ β = (E : Set A) ∩ ulmSubgroup p β (G := A))
    (hnd : ∀ β ≤ δ, imageAt p φ β ⊆ (E : Set A) ∩ ulmSubgroup p β (G := A)) :
    Respects p φ γ δ := by
  refine ⟨(heightPresBelow_iff p φ γ).2 fun β hβ b => ⟨fun hb => ?_, fun hb => ?_⟩,
    (heightNondecBelow_iff p φ δ).2 fun β hβ b hb => (hnd β hβ ⟨b, hb, rfl⟩).2⟩
  · have h1 : (φ b : A) ∈ imageAt p φ β := ⟨b, hb, rfl⟩
    rw [hpres β hβ] at h1
    exact h1.2
  · have h1 : (φ b : A) ∈ (E : Set A) ∩ ulmSubgroup p β (G := A) := ⟨(φ b).2, hb⟩
    rw [← hpres β hβ] at h1
    obtain ⟨b', hb', hbb'⟩ := h1
    rwa [← hinj (Subtype.ext hbb')]

/-- For `0 < n < p`: if `p v ∈ H` and `n v ∈ H` then `v ∈ H`, since `v` is an integer multiple of
`n v` modulo `p v`. -/
lemma mem_of_nsmul_mem {H : AddSubgroup G} {v : G} (hpv : p • v ∈ H) {n : ℕ} (hn0 : 0 < n)
    (hnp : n < p) (hnv : n • v ∈ H) : v ∈ H := by
  by_contra hv
  have hdvd := dvd_of_zsmul_mem_of_not_mem p hv hpv (n : ℤ) (by rwa [natCast_zsmul])
  exact absurd (Nat.le_of_dvd hn0 (Int.natCast_dvd_natCast.1 hdvd)) (not_le.2 hnp)

/-- Dedekind's modular law for `⟨K, v⟩`: if `v ∈ L` then `⟨K, v⟩ ∩ L = ⟨K ∩ L, v⟩`. -/
lemma adjoinElem_inf_of_mem {K L : AddSubgroup G} {v : G} (hv : v ∈ L) :
    adjoinElem K v ⊓ L = adjoinElem (K ⊓ L) v := by
  have hC : AddSubgroup.closure ({v} : Set G) ≤ L :=
    (AddSubgroup.closure_le L).2 (Set.singleton_subset_iff.2 hv)
  unfold adjoinElem
  rw [sup_comm K, sup_inf_assoc_of_le K hC, sup_comm]

/-- A proper `v` with `p v ∈ K` and `h(v) < β`: then `⟨K, v⟩ ∩ G_β = K ∩ G_β` (the second half of
the lemma on adjoining a proper element). -/
lemma adjoinElem_inf_of_lt {K : AddSubgroup G} {v : G} (hv : IsProper p K v) (hpv : p • v ∈ K)
    {β : Ordinal.{0}} (hlt : ulmHeight p v < (β : WithTop Ordinal.{0})) :
    adjoinElem K v ⊓ ulmSubgroup p β (G := G) = K ⊓ ulmSubgroup p β (G := G) := by
  obtain ⟨ρ, hρ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have hvρ : v ∈ ulmSubgroup p ρ (G := G) := mem_ulmSubgroup_of_le_ulmHeight p v ρ hρ.le
  have hvs : v ∉ ulmSubgroup p (Order.succ ρ) (G := G) := fun h => by
    have := (coe_le_ulmHeight_of_mem p v _ h).trans_eq hρ.symm
    exact (Order.lt_succ ρ).not_ge (WithTop.coe_le_coe.1 this)
  have hsucc : Order.succ ρ ≤ β :=
    Order.succ_le_of_lt (WithTop.coe_lt_coe.1 (hρ ▸ hlt))
  refine le_antisymm ?_ (inf_le_inf_right _ (le_adjoinElem K v))
  rintro u ⟨hu, huβ⟩
  obtain ⟨a, ha, m, rfl⟩ := mem_adjoinElem_iff.1 hu
  refine ⟨?_, huβ⟩
  by_cases hm : (p : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hm
    have : a + ((p : ℤ) * k) • v = a + k • (p • v) := by
      rw [mul_comm, mul_zsmul, natCast_zsmul]
    rw [this]
    exact K.add_mem ha (K.zsmul_mem hpv k)
  · exact absurd (ulmSubgroup_antitone p hsucc huβ)
      (not_mem_succ_add_zsmul_of_proper p hvρ hvs hv hpv ⟨a, ha⟩ m hm)

end AdjoinAux

section Adjoin

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The hypotheses of the lemma on adjoining one element. -/
structure AdjoinSetup (A B : Type u) [AddCommGroup A] [AddCommGroup B] where
  /-- The paper's standing assumption on `B`: a reduced abelian `p`-group. -/
  hB : IsReducedPGroup p B
  /-- The subgroup `E ≤ A`. -/
  E : AddSubgroup A
  /-- The subgroup `F ≤ B`. -/
  F : AddSubgroup B
  /-- The isomorphism `g : F → E`. -/
  g : F ≃+ E
  /-- The left end of the interval `[γ, δ)`. -/
  γ : Ordinal.{0}
  /-- The right end of the interval `[γ, δ)`. -/
  δ : Ordinal.{0}
  /-- `γ ≤ δ`. -/
  hγδ : γ ≤ δ
  /-- `g` respects `[γ, δ)`. -/
  hg : Respects p g.toAddMonoidHom γ δ
  /-- The element `x ∈ B` to adjoin. -/
  x : B
  /-- `x ∉ F`. -/
  hxF : x ∉ F
  /-- `x` is proper with respect to `F`. -/
  hxProper : IsProper p F x
  /-- `p x ∈ F`. -/
  hpx : p • x ∈ F
  /-- The proposed image `w ∈ A` of `x`. -/
  w : A
  /-- `p w = g(p x)`. -/
  hpw : p • w = (g ⟨p • x, hpx⟩ : A)

namespace AdjoinSetup

variable {p} (S : AdjoinSetup p A B)

/-- `F' = ⟨F, x⟩`. -/
abbrev F' : AddSubgroup B := adjoinElem S.F S.x

/-- `E' = ⟨E, w⟩`. -/
abbrev E' : AddSubgroup A := adjoinElem S.E S.w

/-- `p x` as an element of `F`. -/
def px : S.F := ⟨p • S.x, S.hpx⟩

omit hp in
lemma hpwE : p • S.w ∈ S.E := by
  rw [S.hpw]; exact (S.g _).2

omit hp in
lemma g_px : (S.g S.px : A) = p • S.w := S.hpw.symm

/-- The element `b + n x` of `F'`. -/
def mkF (b : S.F) (n : ℕ) : S.F' :=
  ⟨(b : B) + n • S.x, (S.F').add_mem (le_adjoinElem _ _ b.2)
    ((S.F').nsmul_mem (mem_adjoinElem_right _ _) n)⟩

/-- The element `e + n w` of `E'`. -/
def mkE (e : S.E) (n : ℕ) : S.E' :=
  ⟨(e : A) + n • S.w, (S.E').add_mem (le_adjoinElem _ _ e.2)
    ((S.E').nsmul_mem (mem_adjoinElem_right _ _) n)⟩

omit hp in
@[simp] lemma coe_mkF (b : S.F) (n : ℕ) : (S.mkF b n : B) = (b : B) + n • S.x := rfl

omit hp in
@[simp] lemma coe_mkE (e : S.E) (n : ℕ) : (S.mkE e n : A) = (e : A) + n • S.w := rfl

omit hp in
lemma x_ne_zero : S.x ≠ 0 := fun h => S.hxF (h ▸ S.F.zero_mem)

/-- In the reduced group `B`, the nonzero `x` has an ordinal height. -/
lemma exists_height_x : ∃ ρ : Ordinal.{0}, ulmHeight p S.x = ρ := by
  obtain ⟨ρ, hρ, hρs⟩ := exists_ulmHeight_eq_of_ne_zero p S.hB S.x_ne_zero
  exact ⟨ρ, ulmHeight_eq_of_mem_not_mem_succ p S.x ρ hρ hρs⟩

/-- For `0 < n < p`, if `n x ∈ F` then `x ∈ F`: `x` is an integer multiple of `n x` modulo
`p x ∈ F`. -/
@[paper_claim "lemma:adjoin/c02"]
theorem mem_F_of_nsmul_mem {n : ℕ} (hn0 : 0 < n) (hnp : n < p) (h : n • S.x ∈ S.F) :
    S.x ∈ S.F :=
  mem_of_nsmul_mem p S.hpx hn0 hnp h

/-- Likewise, for `0 < n < p`, `n w ∈ E` implies `w ∈ E` (as `p w = g(p x) ∈ E`). -/
@[paper_claim "lemma:adjoin/c03"]
theorem mem_E_of_nsmul_mem {n : ℕ} (hn0 : 0 < n) (hnp : n < p) (h : n • S.w ∈ S.E) :
    S.w ∈ S.E :=
  mem_of_nsmul_mem p S.hpwE hn0 hnp h

/-- Since `p x ∈ F`, every element of `⟨F, x⟩` is `b + n x` with `b ∈ F` and `0 ≤ n < p`. -/
@[paper_claim "lemma:adjoin/c04"]
theorem exists_mkF (u : S.F') : ∃ b : S.F, ∃ n : ℕ, n < p ∧ S.mkF b n = u := by
  obtain ⟨a, ha, m, hm⟩ := mem_adjoinElem_iff.1 u.2
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hnn : 0 ≤ m % p := Int.emod_nonneg m hp0.ne'
  have hlt : m % p < p := Int.emod_lt_of_pos m hp0
  refine ⟨⟨a, ha⟩ + (m / p) • S.px, (m % p).toNat, by omega, Subtype.ext ?_⟩
  rw [coe_mkF, ← hm, ← natCast_zsmul, Int.toNat_of_nonneg hnn]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, px]
  rw [← natCast_zsmul, ← mul_zsmul, add_assoc, ← add_zsmul]
  congr 2
  rw [Int.emod_def]
  ring

/-- If `b + n x = b' + n' x` with `n' < n < p`, then `(n - n') x = b' - b ∈ F` with
`0 < n - n' < p`, so `x ∈ F`, which is impossible. -/
@[paper_claim "lemma:adjoin/c06"]
theorem sub_smul_mem {b b' : S.F} {n n' : ℕ} (h : S.mkF b n = S.mkF b' n') (hlt : n' < n)
    (hn : n < p) :
    (n - n') • S.x = (b' : B) - b ∧ (n - n') • S.x ∈ S.F ∧ 0 < n - n' ∧ n - n' < p ∧
      S.x ∈ S.F := by
  have h' : (b : B) + n • S.x = b' + n' • S.x := congrArg Subtype.val h
  have hsub : (n - n') • S.x = (b' : B) - b := by
    have hn' : n • S.x = (b' : B) + n' • S.x - b := by rw [← h']; abel
    rw [sub_nsmul _ hlt.le, hn']
    abel
  have hmem : (n - n') • S.x ∈ S.F := hsub ▸ S.F.sub_mem b'.2 b.2
  exact ⟨hsub, hmem, by omega, by omega, S.mem_F_of_nsmul_mem (by omega) (by omega) hmem⟩

/-- Hence the representation is unique: `n = n'` and `b = b'`. -/
@[paper_claim "lemma:adjoin/c07"]
theorem mkF_inj {b b' : S.F} {n n' : ℕ} (h : S.mkF b n = S.mkF b' n') (hn : n < p)
    (hn' : n' < p) : n = n' ∧ b = b' := by
  have hnn : n = n' := by
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · exact absurd (S.sub_smul_mem h.symm hlt hn').2.2.2.2 S.hxF
    · exact heq
    · exact absurd (S.sub_smul_mem h hgt hn).2.2.2.2 S.hxF
  subst hnn
  exact ⟨rfl, Subtype.ext (add_right_cancel (congrArg Subtype.val h :
    (b : B) + n • S.x = b' + n • S.x))⟩

/-- `ĝ(b + n x) = g(b) + n w` is well defined: two representations of the same element with
`0 ≤ n, n' < p` give the same value. -/
@[paper_claim "lemma:adjoin/c05"]
theorem value_eq_of_mkF_eq {b b' : S.F} {n n' : ℕ} (h : S.mkF b n = S.mkF b' n') (hn : n < p)
    (hn' : n' < p) : (S.g b : A) + n • S.w = (S.g b' : A) + n' • S.w := by
  obtain ⟨rfl, rfl⟩ := S.mkF_inj h hn hn'
  rfl

/-- The chosen representation `b + n x` of an element of `F'`. -/
noncomputable def repB (u : S.F') : S.F := (S.exists_mkF u).choose

/-- The chosen coefficient `n < p` of an element of `F'`. -/
noncomputable def repN (u : S.F') : ℕ := (S.exists_mkF u).choose_spec.choose

lemma repN_lt (u : S.F') : S.repN u < p := (S.exists_mkF u).choose_spec.choose_spec.1

lemma mkF_rep (u : S.F') : S.mkF (S.repB u) (S.repN u) = u :=
  (S.exists_mkF u).choose_spec.choose_spec.2

/-- The map `ĝ(b + n x) = g(b) + n w` on `F'`, as a function. -/
noncomputable def ghatFun (u : S.F') : S.E' := S.mkE (S.g (S.repB u)) (S.repN u)

lemma ghatFun_mkF (b : S.F) {n : ℕ} (hn : n < p) :
    S.ghatFun (S.mkF b n) = S.mkE (S.g b) n :=
  Subtype.ext (S.value_eq_of_mkF_eq (S.mkF_rep _) (S.repN_lt _) hn)

/-- Additivity, first case: if `n + n' < p`, the sum is `(b + b') + (n + n') x`, sent to
`g(b) + g(b') + (n + n') w`. -/
@[paper_claim "lemma:adjoin/c08"]
theorem ghatFun_add_of_lt (b b' : S.F) {n n' : ℕ} (h : n + n' < p) :
    S.mkF b n + S.mkF b' n' = S.mkF (b + b') (n + n') ∧
      (S.ghatFun (S.mkF b n + S.mkF b' n') : A) = (S.g b : A) + S.g b' + (n + n') • S.w := by
  have hsum : S.mkF b n + S.mkF b' n' = S.mkF (b + b') (n + n') := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, coe_mkF, add_nsmul]
    abel
  refine ⟨hsum, ?_⟩
  rw [hsum, S.ghatFun_mkF _ h, coe_mkE, map_add, AddSubgroup.coe_add]

/-- Additivity, second case: if `n + n' ≥ p`, the sum is `(b + b' + p x) + (n + n' - p) x`, sent
to `g(b) + g(b') + p w + (n + n' - p) w`, using `g(p x) = p w`. -/
@[paper_claim "lemma:adjoin/c09"]
theorem ghatFun_add_of_ge (b b' : S.F) {n n' : ℕ} (hn : n < p) (hn' : n' < p) (h : p ≤ n + n') :
    S.mkF b n + S.mkF b' n' = S.mkF (b + b' + S.px) (n + n' - p) ∧
      (S.ghatFun (S.mkF b n + S.mkF b' n') : A) =
        (S.g b : A) + S.g b' + p • S.w + (n + n' - p) • S.w := by
  have hsum : S.mkF b n + S.mkF b' n' = S.mkF (b + b' + S.px) (n + n' - p) := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, coe_mkF, px]
    rw [sub_nsmul _ h, add_nsmul]
    abel
  refine ⟨hsum, ?_⟩
  rw [hsum, S.ghatFun_mkF _ (by omega), coe_mkE, map_add, map_add, AddSubgroup.coe_add,
    AddSubgroup.coe_add, S.g_px]

/-- In either case `ĝ` of a sum is the sum of the values: `ĝ` is additive. -/
@[paper_claim "lemma:adjoin/c10"]
theorem ghatFun_add (u v : S.F') : S.ghatFun (u + v) = S.ghatFun u + S.ghatFun v := by
  rw [← S.mkF_rep u, ← S.mkF_rep v]
  set b := S.repB u
  set b' := S.repB v
  have hn := S.repN_lt u
  have hn' := S.repN_lt v
  set n := S.repN u
  set n' := S.repN v
  apply Subtype.ext
  rw [AddSubgroup.coe_add, S.ghatFun_mkF b hn, S.ghatFun_mkF b' hn', coe_mkE, coe_mkE]
  rcases lt_or_ge (n + n') p with h | h
  · rw [(S.ghatFun_add_of_lt b b' h).2, add_nsmul]
    abel
  · rw [(S.ghatFun_add_of_ge b b' hn hn' h).2, add_assoc _ (p • S.w), ← add_nsmul,
      Nat.add_sub_cancel' h, add_nsmul]
    abel

/-- The extension `ĝ : ⟨F, x⟩ → ⟨E, w⟩`, `b + n x ↦ g(b) + n w`, as a homomorphism. -/
noncomputable def ghat : S.F' →+ S.E' := AddMonoidHom.mk' S.ghatFun S.ghatFun_add

lemma ghat_mkF (b : S.F) {n : ℕ} (hn : n < p) : S.ghat (S.mkF b n) = S.mkE (S.g b) n :=
  S.ghatFun_mkF b hn

/-- Taking `n = 0`: `ĝ(b) = g(b)`, so `ĝ` extends `g`. -/
@[paper_claim "lemma:adjoin/c12"]
theorem ghat_extends (b : S.F) :
    (S.ghat ⟨b, le_adjoinElem _ _ b.2⟩ : A) = (S.g b : A) := by
  have : (⟨b, le_adjoinElem _ _ b.2⟩ : S.F') = S.mkF b 0 := Subtype.ext (by simp)
  rw [this, S.ghat_mkF b hp.out.pos]
  simp

lemma ghat_x : (S.ghat ⟨S.x, mem_adjoinElem_right _ _⟩ : A) = S.w := by
  have : (⟨S.x, mem_adjoinElem_right _ _⟩ : S.F') = S.mkF 0 1 := Subtype.ext (by simp)
  rw [this, S.ghat_mkF 0 hp.out.one_lt]
  simp

omit hp in
lemma mem_F'_add_zsmul (b : S.F) (m : ℤ) : (b : B) + m • S.x ∈ S.F' :=
  (S.F').add_mem (le_adjoinElem _ _ b.2) ((S.F').zsmul_mem (mem_adjoinElem_right _ _) m)

/-- `ĝ(b + m x) = g(b) + m w` for every integer `m`. -/
lemma ghat_add_zsmul (b : S.F) (m : ℤ) :
    (S.ghat ⟨(b : B) + m • S.x, S.mem_F'_add_zsmul b m⟩ : A) = (S.g b : A) + m • S.w := by
  have : (⟨(b : B) + m • S.x, S.mem_F'_add_zsmul b m⟩ : S.F') =
      ⟨b, le_adjoinElem _ _ b.2⟩ + m • ⟨S.x, mem_adjoinElem_right _ _⟩ := rfl
  rw [this, map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, S.ghat_extends,
    S.ghat_x]

/-- Since `p w ∈ E`, the image of `ĝ` is all of `⟨E, w⟩`. -/
@[paper_claim "lemma:adjoin/c11"]
theorem ghat_surjective : Function.Surjective S.ghat := by
  intro v
  obtain ⟨e, he, m, hv⟩ := mem_adjoinElem_iff.1 v.2
  refine ⟨⟨(S.g.symm ⟨e, he⟩ : B) + m • S.x, S.mem_F'_add_zsmul _ m⟩, Subtype.ext ?_⟩
  rw [S.ghat_add_zsmul, AddEquiv.apply_symm_apply, ← hv]

/-- If `w ∉ E` and `g(b) + n w = 0` with `0 < n < p`, then `n w = -g(b) ∈ E`, so `w ∈ E`, which
is impossible. -/
@[paper_claim "lemma:adjoin/c15"]
theorem mem_of_value_eq_zero (b : S.F) {n : ℕ} (hn : n < p) (hn0 : n ≠ 0)
    (h : (S.g b : A) + n • S.w = 0) : n • S.w ∈ S.E ∧ S.w ∈ S.E := by
  have hnw : n • S.w ∈ S.E := by
    rw [show n • S.w = -(S.g b : A) from eq_neg_of_add_eq_zero_right h]
    exact S.E.neg_mem (S.g b).2
  exact ⟨hnw, S.mem_E_of_nsmul_mem (Nat.pos_of_ne_zero hn0) hn hnw⟩

omit hp in
/-- So `n = 0`, and as `g` is injective, `b = 0`. -/
@[paper_claim "lemma:adjoin/c16"]
theorem eq_zero_of_value_eq_zero (b : S.F) {n : ℕ} (h : (S.g b : A) + n • S.w = 0)
    (hn : n = 0) : b = 0 := by
  subst hn
  rw [zero_nsmul, add_zero] at h
  exact S.g.map_eq_zero_iff.1 (Subtype.ext h)

/-- If `w = g(b) ∈ E`, then `ĝ(x - b) = w - g(b) = 0` while `x - b ≠ 0`, so `ĝ` is not
injective. -/
@[paper_claim "lemma:adjoin/c17"]
theorem not_injective_of_eq (b : S.F) (hb : (S.g b : A) = S.w) :
    S.ghat ⟨S.x - b, (S.F').sub_mem (mem_adjoinElem_right _ _) (le_adjoinElem _ _ b.2)⟩ = 0 ∧
      S.x - (b : B) ≠ 0 ∧ ¬ Function.Injective S.ghat := by
  have heq : (⟨S.x - b, (S.F').sub_mem (mem_adjoinElem_right _ _) (le_adjoinElem _ _ b.2)⟩ :
      S.F') = ⟨(-b : S.F) + (1 : ℤ) • S.x, S.mem_F'_add_zsmul (-b) 1⟩ :=
    Subtype.ext (by simp [sub_eq_neg_add])
  have h0 : S.ghat ⟨S.x - b, (S.F').sub_mem (mem_adjoinElem_right _ _)
      (le_adjoinElem _ _ b.2)⟩ = 0 := by
    rw [heq]
    exact Subtype.ext (by rw [S.ghat_add_zsmul, map_neg, one_zsmul, AddSubgroup.coe_neg, hb]; simp)
  have hne : S.x - (b : B) ≠ 0 := fun h => S.hxF (by rw [sub_eq_zero.1 h]; exact b.2)
  refine ⟨h0, hne, fun hinj => hne ?_⟩
  exact congrArg Subtype.val (hinj (h0.trans (map_zero S.ghat).symm))

/-- `ĝ` is injective if and only if `w ∉ E`. -/
@[paper_claim "lemma:adjoin/c13"]
theorem ghat_injective_iff : Function.Injective S.ghat ↔ S.w ∉ S.E := by
  constructor
  · intro hinj hw
    obtain ⟨b, hb⟩ := S.g.surjective ⟨S.w, hw⟩
    exact (S.not_injective_of_eq b (congrArg Subtype.val hb)).2.2 hinj
  · intro hw
    refine (injective_iff_map_eq_zero S.ghat).2 fun u hu => ?_
    rw [← S.mkF_rep u] at hu ⊢
    have hn := S.repN_lt u
    have hval : (S.g (S.repB u) : A) + S.repN u • S.w = 0 := by
      have := congrArg Subtype.val hu
      rwa [S.ghat_mkF _ hn, coe_mkE] at this
    have hn0 : S.repN u = 0 := by
      by_contra hne
      exact hw (S.mem_of_value_eq_zero _ hn hne hval).2
    have hb0 := S.eq_zero_of_value_eq_zero _ hval hn0
    rw [hn0, hb0]
    exact Subtype.ext (by simp)

/-- Case (1): `w` is proper with respect to `E` and `h(w) = h(x)`. -/
def Case1 : Prop := IsProper p S.E S.w ∧ ulmHeight p S.w = ulmHeight p S.x

/-- Case (2): `γ ≤ h(x)`, `h(w) ≥ min {h(x), δ}` and `w ∉ E`. -/
def Case2 : Prop :=
  (S.γ : WithTop Ordinal.{0}) ≤ ulmHeight p S.x ∧
    min (ulmHeight p S.x) (S.δ : WithTop Ordinal.{0}) ≤ ulmHeight p S.w ∧ S.w ∉ S.E

/-- In case (1), `w ≠ 0`, since `h(w) = h(x)` and `x ≠ 0` has an ordinal height. -/
@[paper_claim "lemma:adjoin/c18"]
theorem w_ne_zero (h1 : S.Case1) : S.w ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := S.exists_height_x
  intro hw
  have := (coe_le_ulmHeight_of_mem p S.w (Order.succ ρ)
    (hw ▸ (ulmSubgroup p (Order.succ ρ) (G := A)).zero_mem)).trans_eq (h1.2.trans hρ)
  exact (Order.lt_succ ρ).not_ge (WithTop.coe_le_coe.1 this)

/-- In case (1), `w ∉ E`: otherwise `h(w - w) = ∞ > h(w)` contradicts properness of `w`. -/
@[paper_claim "lemma:adjoin/c19"]
theorem w_notMem_of_case1 (h1 : S.Case1) : S.w ∉ S.E := by
  obtain ⟨ρ, hρ⟩ := S.exists_height_x
  intro hwE
  have hle : ulmHeight p (S.w + -S.w) ≤ ulmHeight p S.w := h1.1 ⟨-S.w, S.E.neg_mem hwE⟩
  rw [add_neg_cancel] at hle
  have := ((coe_le_ulmHeight_of_mem p (0 : A) (Order.succ ρ)
    (ulmSubgroup p (Order.succ ρ) (G := A)).zero_mem).trans hle).trans_eq (h1.2.trans hρ)
  exact (Order.lt_succ ρ).not_ge (WithTop.coe_le_coe.1 this)

/-- So `w ∉ E` in both cases (in case (2) by hypothesis). -/
@[paper_claim "lemma:adjoin/c20"]
theorem w_notMem (h : S.Case1 ∨ S.Case2) : S.w ∉ S.E :=
  h.elim S.w_notMem_of_case1 fun h2 => h2.2.2

/-- Hence `ĝ` is injective in both cases. -/
@[paper_claim "lemma:adjoin/c21"]
theorem ghat_injective (h : S.Case1 ∨ S.Case2) : Function.Injective S.ghat :=
  S.ghat_injective_iff.2 (S.w_notMem h)

-- The paper writes `F' = ⟨F, x⟩` and `E' = ⟨E, w⟩`; the library's `adjoinElem K v = K + ⟨v⟩`.
attribute [paper_claim "lemma:adjoin/c22"] adjoinElem

/-- Let `β ≤ δ` with `β ≤ h(x)`. Then `x ∈ B_β`, and `w ∈ A_β`: in case (1) since
`h(w) = h(x) ≥ β`, in case (2) since `h(w) ≥ min {h(x), δ} ≥ β`. -/
@[paper_claim "lemma:adjoin/c23"]
theorem mem_of_le_height {β : Ordinal.{0}} (hβ : β ≤ S.δ)
    (hβx : (β : WithTop Ordinal.{0}) ≤ ulmHeight p S.x) (h : S.Case1 ∨ S.Case2) :
    S.x ∈ ulmSubgroup p β (G := B) ∧ S.w ∈ ulmSubgroup p β (G := A) := by
  refine ⟨mem_ulmSubgroup_of_le_ulmHeight p _ _ hβx, mem_ulmSubgroup_of_le_ulmHeight p _ _ ?_⟩
  rcases h with h1 | h2
  · exact h1.2 ▸ hβx
  · exact (le_min hβx (WithTop.coe_le_coe.2 hβ)).trans h2.2.1

omit hp in
/-- Dedekind's modular law: if `x ∈ B_β` then `F' ∩ B_β = (F ∩ B_β) + ⟨x⟩`, and if `w ∈ A_β`
then `E' ∩ A_β = (E ∩ A_β) + ⟨w⟩`. -/
@[paper_claim "lemma:adjoin/c24"]
theorem inf_eq_of_mem {β : Ordinal.{0}} (hx : S.x ∈ ulmSubgroup p β (G := B))
    (hw : S.w ∈ ulmSubgroup p β (G := A)) :
    S.F' ⊓ ulmSubgroup p β (G := B) = adjoinElem (S.F ⊓ ulmSubgroup p β (G := B)) S.x ∧
      S.E' ⊓ ulmSubgroup p β (G := A) = adjoinElem (S.E ⊓ ulmSubgroup p β (G := A)) S.w :=
  ⟨adjoinElem_inf_of_mem hx, adjoinElem_inf_of_mem hw⟩

/-- So, if `x ∈ B_β`, then `ĝ(F' ∩ B_β) = g(F ∩ B_β) + ⟨w⟩`. -/
@[paper_claim "lemma:adjoin/c25"]
theorem imageAt_ghat_of_mem {β : Ordinal.{0}} (hx : S.x ∈ ulmSubgroup p β (G := B)) :
    imageAt p S.ghat β =
      {a | ∃ c ∈ imageAt p S.g.toAddMonoidHom β, ∃ m : ℤ, c + m • S.w = a} := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨b, hb, m, hbm⟩ := mem_adjoinElem_iff.1 u.2
    have hu' : u = ⟨(⟨b, hb⟩ : S.F) + m • S.x, S.mem_F'_add_zsmul ⟨b, hb⟩ m⟩ :=
      Subtype.ext hbm.symm
    have hbβ : b ∈ ulmSubgroup p β (G := B) :=
      (add_zsmul_mem_iff_of_mem p hx m).1 (hbm ▸ hu)
    refine ⟨S.g ⟨b, hb⟩, ⟨⟨b, hb⟩, hbβ, rfl⟩, m, ?_⟩
    rw [hu', S.ghat_add_zsmul]
  · rintro ⟨_, ⟨b, hb, rfl⟩, m, rfl⟩
    refine ⟨⟨(b : B) + m • S.x, S.mem_F'_add_zsmul b m⟩,
      (add_zsmul_mem_iff_of_mem p hx m).2 hb, ?_⟩
    rw [S.ghat_add_zsmul]
    rfl

lemma g_mem_iff {β : Ordinal.{0}} (hβ : β ≤ S.γ) (b : S.F) :
    (b : B) ∈ ulmSubgroup p β (G := B) ↔ (S.g b : A) ∈ ulmSubgroup p β (G := A) :=
  (heightPresBelow_iff p _ _).1 S.hg.1 β hβ b

lemma g_mem_imp {β : Ordinal.{0}} (hβ : β ≤ S.δ) (b : S.F) :
    (b : B) ∈ ulmSubgroup p β (G := B) → (S.g b : A) ∈ ulmSubgroup p β (G := A) :=
  (heightNondecBelow_iff p _ _).1 S.hg.2 β hβ b

/-- `g(F ∩ B_β) = E ∩ A_β` for `β ≤ γ`, as `g` respects `[γ, δ)`. -/
lemma imageAt_g_eq {β : Ordinal.{0}} (hβ : β ≤ S.γ) :
    imageAt p S.g.toAddMonoidHom β = (S.E : Set A) ∩ ulmSubgroup p β (G := A) :=
  imageAt_eq_of_mem_iff p _ S.g.surjective (S.g_mem_iff hβ)

/-- `g(F ∩ B_β) ⊆ E ∩ A_β` for `β ≤ δ`, as `g` respects `[γ, δ)`. -/
lemma imageAt_g_subset {β : Ordinal.{0}} (hβ : β ≤ S.δ) :
    imageAt p S.g.toAddMonoidHom β ⊆ (S.E : Set A) ∩ ulmSubgroup p β (G := A) :=
  imageAt_subset_of_mem_imp p _ (S.g_mem_imp hβ)

/-- Since `g` respects `[γ, δ)` and `w ∈ A_β` (with `β ≤ δ`), the set `g(F ∩ B_β) + ⟨w⟩` is
`E' ∩ A_β` when `β ≤ γ`, and is contained in `E' ∩ A_β` in any case. -/
@[paper_claim "lemma:adjoin/c26"]
theorem image_add_eq {β : Ordinal.{0}} (hβ : β ≤ S.δ) (hw : S.w ∈ ulmSubgroup p β (G := A)) :
    (β ≤ S.γ → {a | ∃ c ∈ imageAt p S.g.toAddMonoidHom β, ∃ m : ℤ, c + m • S.w = a} =
        (S.E' : Set A) ∩ ulmSubgroup p β (G := A)) ∧
      {a | ∃ c ∈ imageAt p S.g.toAddMonoidHom β, ∃ m : ℤ, c + m • S.w = a} ⊆
        (S.E' : Set A) ∩ ulmSubgroup p β (G := A) := by
  have hsub : {a | ∃ c ∈ imageAt p S.g.toAddMonoidHom β, ∃ m : ℤ, c + m • S.w = a} ⊆
      (S.E' : Set A) ∩ ulmSubgroup p β (G := A) := by
    rintro _ ⟨c, hc, m, rfl⟩
    obtain ⟨hcE, hcβ⟩ := S.imageAt_g_subset hβ hc
    exact ⟨mem_adjoinElem_iff.2 ⟨c, hcE, m, rfl⟩, (add_zsmul_mem_iff_of_mem p hw m).2 hcβ⟩
  refine ⟨fun hγ => le_antisymm hsub ?_, hsub⟩
  rintro a ⟨ha, haβ⟩
  obtain ⟨e, he, m, rfl⟩ := mem_adjoinElem_iff.1 ha
  refine ⟨e, ?_, m, rfl⟩
  rw [S.imageAt_g_eq hγ]
  exact ⟨he, (add_zsmul_mem_iff_of_mem p hw m).1 haβ⟩

/-- If `β > h(x)`, then `F' ∩ B_β = F ∩ B_β`, since `x` is proper with respect to `F` (the lemma
on adjoining a proper element). -/
@[paper_claim "lemma:adjoin/c27"]
theorem F'_inf_of_lt {β : Ordinal.{0}} (hlt : ulmHeight p S.x < (β : WithTop Ordinal.{0})) :
    S.F' ⊓ ulmSubgroup p β (G := B) = S.F ⊓ ulmSubgroup p β (G := B) :=
  adjoinElem_inf_of_lt p S.hxProper S.hpx hlt

/-- So, for `h(x) < β ≤ δ`: `ĝ(F' ∩ B_β) = g(F ∩ B_β) ⊆ E ∩ A_β ⊆ E' ∩ A_β`. -/
@[paper_claim "lemma:adjoin/c28"]
theorem imageAt_ghat_of_lt {β : Ordinal.{0}} (hβ : β ≤ S.δ)
    (hlt : ulmHeight p S.x < (β : WithTop Ordinal.{0})) :
    imageAt p S.ghat β = imageAt p S.g.toAddMonoidHom β ∧
      imageAt p S.g.toAddMonoidHom β ⊆ (S.E : Set A) ∩ ulmSubgroup p β (G := A) ∧
      (S.E : Set A) ∩ ulmSubgroup p β (G := A) ⊆ (S.E' : Set A) ∩ ulmSubgroup p β (G := A) := by
  refine ⟨?_, S.imageAt_g_subset hβ, fun a ha => ⟨le_adjoinElem _ _ ha.1, ha.2⟩⟩
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huF : (u : B) ∈ S.F := ((S.F'_inf_of_lt hlt).le ⟨u.2, hu⟩).1
    exact ⟨⟨u, huF⟩, hu, (S.ghat_extends ⟨u, huF⟩).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, le_adjoinElem _ _ b.2⟩, hb, S.ghat_extends b⟩

omit hp in
/-- In case (2), `β > h(x) ≥ γ`, so `β > γ` and the inclusion is all that is needed. -/
@[paper_claim "lemma:adjoin/c29"]
theorem gamma_lt_of_case2 (h2 : S.Case2) {β : Ordinal.{0}}
    (hlt : ulmHeight p S.x < (β : WithTop Ordinal.{0})) : S.γ < β :=
  WithTop.coe_lt_coe.1 (h2.1.trans_lt hlt)

/-- In case (1), `w` is proper with respect to `E` with `p w ∈ E` and `h(w) = h(x) < β`, so
`E' ∩ A_β = E ∩ A_β` (the lemma on adjoining a proper element). -/
@[paper_claim "lemma:adjoin/c30"]
theorem E'_inf_of_case1 (h1 : S.Case1) {β : Ordinal.{0}}
    (hlt : ulmHeight p S.x < (β : WithTop Ordinal.{0})) :
    S.E' ⊓ ulmSubgroup p β (G := A) = S.E ⊓ ulmSubgroup p β (G := A) :=
  adjoinElem_inf_of_lt p h1.1 S.hpwE (h1.2 ▸ hlt)

/-- So in case (1), for `h(x) < β ≤ γ`:
`ĝ(F' ∩ B_β) = g(F ∩ B_β) = E ∩ A_β = E' ∩ A_β`. -/
@[paper_claim "lemma:adjoin/c31"]
theorem imageAt_ghat_eq_of_case1 (h1 : S.Case1) {β : Ordinal.{0}} (hβ : β ≤ S.γ)
    (hlt : ulmHeight p S.x < (β : WithTop Ordinal.{0})) :
    imageAt p S.ghat β = (S.E' : Set A) ∩ ulmSubgroup p β (G := A) := by
  rw [(S.imageAt_ghat_of_lt (hβ.trans S.hγδ) hlt).1, S.imageAt_g_eq hβ]
  have := congrArg (fun K : AddSubgroup A => (K : Set A)) (S.E'_inf_of_case1 h1 hlt)
  simpa using this.symm

/-- Therefore, in either case, `ĝ` respects `[γ, δ)`. -/
@[paper_claim "lemma:adjoin/c31"]
theorem ghat_respects (h : S.Case1 ∨ S.Case2) : Respects p S.ghat S.γ S.δ := by
  refine respects_of_imageAt p S.ghat (S.ghat_injective h) (fun β hβ => ?_) fun β hβ => ?_
  · rcases le_or_gt (β : WithTop Ordinal.{0}) (ulmHeight p S.x) with hβx | hlt
    · obtain ⟨hx, hw⟩ := S.mem_of_le_height (hβ.trans S.hγδ) hβx h
      rw [S.imageAt_ghat_of_mem hx]
      exact (S.image_add_eq (hβ.trans S.hγδ) hw).1 hβ
    · rcases h with h1 | h2
      · exact S.imageAt_ghat_eq_of_case1 h1 hβ hlt
      · exact absurd hβ (not_le.2 (S.gamma_lt_of_case2 h2 hlt))
  · rcases le_or_gt (β : WithTop Ordinal.{0}) (ulmHeight p S.x) with hβx | hlt
    · obtain ⟨hx, hw⟩ := S.mem_of_le_height hβ hβx h
      rw [S.imageAt_ghat_of_mem hx]
      exact (S.image_add_eq hβ hw).2
    · obtain ⟨h1, h2, h3⟩ := S.imageAt_ghat_of_lt hβ hlt
      rw [h1]
      exact h2.trans h3

/-- **The lemma on adjoining one element.** Let `g : F → E` respect `[γ, δ)`, let `x ∈ B \ F` be
proper with respect to `F` with `p x ∈ F`, and let `w ∈ A` with `p w = g(p x)`. Then
`b + n x ↦ g(b) + n w` (for `b ∈ F`, `0 ≤ n < p`) is a well-defined homomorphism from `⟨F, x⟩`
onto `⟨E, w⟩` that extends `g`; it is injective if and only if `w ∉ E`; and it is injective and
respects `[γ, δ)` in case (1) and in case (2). The homomorphism is `ghat` above. -/
@[paper_claim "lemma:adjoin/c01"]
theorem adjoin_lemma :
    ∃ φ : S.F' →+ S.E',
      (∀ (b : S.F) (n : ℕ), n < p → φ (S.mkF b n) = S.mkE (S.g b) n) ∧
      Function.Surjective φ ∧
      (∀ b : S.F, (φ ⟨b, le_adjoinElem _ _ b.2⟩ : A) = (S.g b : A)) ∧
      (Function.Injective φ ↔ S.w ∉ S.E) ∧
      (S.Case1 ∨ S.Case2 → Function.Injective φ ∧ Respects p φ S.γ S.δ) :=
  ⟨S.ghat, fun b _ hn => S.ghat_mkF b hn, S.ghat_surjective, S.ghat_extends,
    S.ghat_injective_iff, fun h => ⟨S.ghat_injective h, S.ghat_respects h⟩⟩

end AdjoinSetup

end Adjoin

/-! ## Rado's theorem -/

section RadoAux
/-! Auxiliary: Rado's theorem for a finite family of arbitrary subsets of an arbitrary vector
space, reduced to the library's finite-dimensional version `FiniteRado`. -/

open Cardinal Submodule

variable {K : Type*} {V : Type*} {ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Rado's condition is necessary: if `ℓ_j ∈ L_j` are linearly independent, then for every finite
`J` the span of `⋃_{j ∈ J} L_j` contains the `|J|` independent vectors `ℓ_j`, `j ∈ J`. -/
lemma card_le_rank_of_linearIndependent (L : ι → Set V) {ℓ : ι → V} (hℓ : ∀ j, ℓ j ∈ L j)
    (hind : LinearIndependent K ℓ) (J : Finset ι) :
    (J.card : Cardinal) ≤ Module.rank K (span K (⋃ j ∈ J, L j)) := by
  classical
  set T : Finset V := J.image ℓ
  have hT : LinearIndepOn K id (T : Set V) := by
    have hJ : LinearIndepOn K ℓ (J : Set ι) := by
      unfold LinearIndepOn
      exact hind.comp _ Subtype.val_injective
    rw [Finset.coe_image]
    exact hJ.id_image
  have hcard : (J.card : Cardinal) = Module.rank K (span K (T : Set V)) := by
    rw [rank_span_set hT, Finset.coe_sort_coe, Cardinal.mk_coe_finset,
      Finset.card_image_of_injective _ hind.injective]
  rw [hcard]
  refine Submodule.rank_mono (span_mono ?_)
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  exact Set.mem_biUnion hj (hℓ j)

/-- For each finite `J` with `|J| ≤ dim span (⋃_{j ∈ J} L_j)`, some finite subset `T` of
`⋃_{j ∈ J} L_j` already has `|J| ≤ dim span T`. -/
lemma exists_finite_subset_rank (S : Set V) (n : ℕ) (h : (n : Cardinal) ≤ Module.rank K (span K S)) :
    ∃ T ⊆ S, T.Finite ∧ (n : Cardinal) ≤ Module.rank K (span K T) := by
  obtain ⟨b, hbS, hspan, hind⟩ := exists_linearIndependent K S
  have hb : LinearIndepOn K id b := hind
  rw [← hspan, rank_span_set hb] at h
  obtain ⟨T, hTb, hTcard⟩ := Cardinal.le_mk_iff_exists_subset.1 h
  have hTfin : T.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (hTcard ▸ Cardinal.natCast_lt_aleph0)
  exact ⟨T, hTb.trans hbS, hTfin, by rw [rank_span_set (hb.mono hTb), hTcard]⟩

/-- Rado's condition is sufficient, for a finite family of arbitrary subsets of an arbitrary
vector space. For every `J` choose a finite `T_J ⊆ ⋃_{j ∈ J} L_j` with `|J| ≤ dim span T_J`; all
the `T_J` lie in the finite-dimensional space `W` spanned by their union, and the family
`L_j ∩ W` satisfies Rado's condition in `W`, so `FiniteRado` applies there. -/
lemma exists_linearIndependent_of_card_le_rank [Fintype ι] (L : ι → Set V)
    (h : ∀ J : Finset ι, (J.card : Cardinal) ≤ Module.rank K (span K (⋃ j ∈ J, L j))) :
    ∃ ℓ : ι → V, (∀ j, ℓ j ∈ L j) ∧ LinearIndependent K ℓ := by
  classical
  choose T hTsub hTfin hTrank using fun J : Finset ι => exists_finite_subset_rank _ _ (h J)
  set U : Set V := ⋃ J : Finset ι, T J
  have hUfin : U.Finite := Set.finite_iUnion hTfin
  set W : Submodule K V := span K U
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K hUfin
  let D : ι → Set W := fun j => {v | (v : V) ∈ L j}
  have hcond : FiniteRado.ConditionOn (K := K) D Finset.univ := by
    intro t _
    have hTW : ∀ v ∈ T t, v ∈ W := fun v hv => subset_span (Set.mem_iUnion.2 ⟨t, hv⟩)
    have hle : span K (T t) ≤ (FiniteRado.familySpan (K := K) D t).map W.subtype := by
      rw [FiniteRado.familySpan, Submodule.map_span]
      refine span_mono fun v hv => ?_
      obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.1 (hTsub t hv)
      exact ⟨⟨v, hTW v hv⟩, FiniteRado.mem_familyUnion_of_mem hj hvj, rfl⟩
    have hrank := (hTrank t).trans ((Submodule.rank_mono hle).trans_eq
      (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).rank_eq.symm)
    rw [← Module.finrank_eq_rank] at hrank
    exact_mod_cast hrank
  obtain ⟨f, hfD, hfind⟩ := FiniteRado.hasIndependentTransversalOn_of_conditionOn hcond
  refine ⟨fun j => (f j : V), fun j => hfD j (Finset.mem_univ j), ?_⟩
  have hf : LinearIndependent K f := linearIndepOn_univ_iff.mp (by simpa using hfind)
  exact hf.map' W.subtype (Submodule.ker_subtype W)

end RadoAux

/-- **Rado's theorem.** Let `Z` be a vector space over `ℤ/p` and `L_1, …, L_n ⊆ Z`. There are
linearly independent `ℓ_1, …, ℓ_n` with `ℓ_j ∈ L_j` if and only if
`dim span (⋃_{j ∈ J} L_j) ≥ |J|` for every `J ⊆ {1, …, n}`. Here the sets `L_j` may be infinite
and `Z` may be infinite-dimensional (dimensions are cardinals), which are the two remarks after
the theorem. The proof reduces to the library's `FiniteRado.hasIndependentTransversalOn_of_conditionOn`
for finite-dimensional spaces, through finite subsets of the `L_j`. -/
@[paper_claim "thm:rado/c01", paper_claim "thm:rado/c02", paper_claim "thm:rado/c03"]
theorem rado {Z : Type u} [AddCommGroup Z] [Module (ZMod p) Z] (n : ℕ) (L : Fin n → Set Z) :
    (∃ ℓ : Fin n → Z, (∀ j, ℓ j ∈ L j) ∧ LinearIndependent (ZMod p) ℓ) ↔
      ∀ J : Finset (Fin n),
        (J.card : Cardinal) ≤ Module.rank (ZMod p) (Submodule.span (ZMod p) (⋃ j ∈ J, L j)) :=
  ⟨fun ⟨_, hℓ, hind⟩ => card_le_rank_of_linearIndependent L hℓ hind,
    exists_linearIndependent_of_card_le_rank L⟩

end RAPs.Paper.RootLemmas
