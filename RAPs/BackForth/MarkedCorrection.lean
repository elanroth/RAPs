/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Ulm.PGroups.UlmInvariants

/-!
# The correction term between the Ulm and marked-graded invariants

Let `S ≤ G` be a subgroup, `P_α = G[p] ∩ p^α G`, and write `f_α(G) = dim (P_α / P_{α+1})` for
the Ulm invariant and `dim (P_α / (P_{α+1} + (S ∩ P_α)))` for the marked-graded invariant of
`S`. The denominator `P_{α+1} + (S ∩ P_α)` is the Ulm denominator `P_{α+1}` enlarged by the
part `S ∩ P_α` of `S`, so the Ulm invariant is the marked-graded invariant plus the dimension of
the *correction* `(P_{α+1} + (S ∩ P_α)) / P_{α+1}`, the subspace of `P_α / P_{α+1}` occupied
by `S`. The correction is a quotient of `S ∩ P_α`, hence finite-dimensional when `S` is finite.

This is pure linear algebra about one group and one subgroup. `RAPs.BackForth.MarkedGradedTransfer`
compares the corrections of two finite subgroups matched by a height-preserving isomorphism,
which lets the even case of the main theorem pass between marked-graded and Ulm invariants.

## Main definitions

* `markedPartSubmodule p S α`: `S ∩ P_α`, as a `ℤ/p`-subspace of `P_α`.
* `markedCorrectionSubmodule p S α`: the correction `(P_{α+1} + (S ∩ P_α)) / P_{α+1}` inside
  `P_α / P_{α+1}`.
* `markedPartLayerQuotient p S α`: `S ∩ P_α` modulo the vectors that vanish in
  `P_α / P_{α+1}`; it is isomorphic to the correction (`markedPartLayerEquivCorrection`).

## Main statements

* `markedGradedSubmodule_eq_sup`: `P_{α+1} + (S ∩ P_α)` is the sum of the two subspaces.
* `markedGradedInvariant_add_correctionInvariant`: marked-graded invariant plus the dimension
  of the correction equals `f_α(G)`.
* `markedCorrection_rank_lt_aleph0`: for finite `S` the correction is finite-dimensional.
-/
open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]

/-- The subspace `S ∩ P_α` of `P_α`, where `P_α = G[p] ∩ p^α G`. -/
noncomputable def markedPartSubmodule
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    Submodule (ZMod p) (pSocleAt p α (G := G)) :=
  AddSubgroup.toZModSubmodule p
    ((S ⊓ pSocleAt p α).comap (pSocleAt p α).subtype)

/-- The marked-graded denominator `P_{α+1} + (S ∩ P_α)` is the sum, inside `P_α`, of the Ulm
denominator `P_{α+1}` and `S ∩ P_α`. -/
lemma markedGradedSubmodule_eq_sup
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    markedGradedSubmodule p S α =
      ulmDenSubmodule p α ⊔ markedPartSubmodule p S α := by
  ext x
  change (x : G) ∈ pSocleAt p (Order.succ α) ⊔ (S ⊓ pSocleAt p α) ↔ _
  rw [Submodule.mem_sup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, hyz⟩
    exact ⟨⟨y, pSocleAt_antitone p (Order.le_succ α) hy⟩, hy, ⟨z, hz.2⟩, hz, Subtype.ext hyz⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, z, hz, rfl⟩

lemma ulmDenSubmodule_le_markedGradedSubmodule
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    ulmDenSubmodule p α ≤ markedGradedSubmodule p S α :=
  le_sup_left.trans (markedGradedSubmodule_eq_sup p S α).ge

/-- The correction `(P_{α+1} + (S ∩ P_α)) / P_{α+1}`: the subspace of the Ulm quotient
`P_α / P_{α+1}` occupied by `S`. -/
noncomputable def markedCorrectionSubmodule
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    Submodule (ZMod p) (ulmQuotient p α (G := G)) :=
  (markedGradedSubmodule p S α).map (ulmDenSubmodule p α).mkQ

/-- The Ulm quotient `P_α / P_{α+1}` modulo the correction is the marked-graded quotient
`P_α / (P_{α+1} + (S ∩ P_α))`. -/
noncomputable def markedCorrectionQuotientEquiv
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    (ulmQuotient p α (G := G) ⧸ markedCorrectionSubmodule p S α) ≃ₗ[ZMod p]
      markedGradedQuotient p S α :=
  Submodule.quotientQuotientEquivQuotient
    (ulmDenSubmodule p α) (markedGradedSubmodule p S α)
    (ulmDenSubmodule_le_markedGradedSubmodule p S α)

/-- The Ulm invariant `f_α(G)` is the marked-graded invariant of `S` plus the dimension of the
correction `(P_{α+1} + (S ∩ P_α)) / P_{α+1}`. -/
theorem markedGradedInvariant_add_correctionInvariant
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    markedGradedInvariant p S α +
        Module.rank (ZMod p) (markedCorrectionSubmodule p S α) =
      ulmInvariant p α (G := G) := by
  unfold markedGradedInvariant ulmInvariant
  rw [← (markedCorrectionQuotientEquiv p S α).rank_eq]
  exact Submodule.rank_quotient_add_rank (markedCorrectionSubmodule p S α)

/-- The correction is the image of `S ∩ P_α` in `P_α / P_{α+1}`. -/
lemma markedCorrectionSubmodule_eq_map_part
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    markedCorrectionSubmodule p S α =
      (markedPartSubmodule p S α).map (ulmDenSubmodule p α).mkQ := by
  unfold markedCorrectionSubmodule
  rw [markedGradedSubmodule_eq_sup p S α, Submodule.map_sup,
    Submodule.mkQ_map_self, bot_sup_eq]

/-- `S ∩ P_α` modulo the kernel of its map to the Ulm quotient `P_α / P_{α+1}`, that is,
modulo `S ∩ P_{α+1}`. -/
abbrev markedPartLayerQuotient
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :=
  let f := (ulmDenSubmodule p α).mkQ.domRestrict (markedPartSubmodule p S α)
  markedPartSubmodule p S α ⧸ LinearMap.ker f

/-- The image of `S ∩ P_α` in `P_α / P_{α+1}` is the correction, so the correction is
isomorphic to `markedPartLayerQuotient p S α`. -/
noncomputable def markedPartLayerEquivCorrection
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    markedPartLayerQuotient p S α ≃ₗ[ZMod p]
      markedCorrectionSubmodule p S α :=
  let f := (ulmDenSubmodule p α).mkQ.domRestrict (markedPartSubmodule p S α)
  (LinearMap.quotKerEquivRange f).trans
    (LinearEquiv.ofEq f.range (markedCorrectionSubmodule p S α) (by
      rw [LinearMap.range_domRestrict,
        ← markedCorrectionSubmodule_eq_map_part p S α]))

/-- The correction and `markedPartLayerQuotient p S α` have the same dimension. -/
theorem markedCorrection_rank_eq_partLayer_rank
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (α : Ordinal.{0}) :
    Module.rank (ZMod p) (markedCorrectionSubmodule p S α) =
      Module.rank (ZMod p) (markedPartLayerQuotient p S α) :=
  (markedPartLayerEquivCorrection p S α).rank_eq.symm

/-- If `S` is finite, the correction `(P_{α+1} + (S ∩ P_α)) / P_{α+1}` is
finite-dimensional. -/
theorem markedCorrection_rank_lt_aleph0
    {G : Type u} [AddCommGroup G] (S : AddSubgroup G) (hS : Set.Finite (S : Set G))
    (α : Ordinal.{0}) :
    Module.rank (ZMod p) (markedCorrectionSubmodule p S α) < ℵ₀ := by
  rw [markedCorrection_rank_eq_partLayer_rank p S α]
  let : Finite S := Set.finite_coe_iff.mp hS
  let : Finite (markedPartSubmodule p S α) :=
    Finite.of_injective (fun x ↦ (⟨x, x.2.1⟩ : S))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ (z : G)) h))
  exact Module.rank_lt_aleph0 (ZMod p) (markedPartLayerQuotient p S α)
