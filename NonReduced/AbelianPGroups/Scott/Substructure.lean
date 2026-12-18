/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.AddGroup
import AbelianPGroups.Scott.Bridge
import Mathlib.ModelTheory.Substructures
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Order.Hom.CompleteLattice

/-!
# Subgroups as substructures in the language of groups

Alvir's chain theorem (`InfinitaryLogic/Alvir.lean`, `AlvirChain.statement`) and
`Substructure.SigmaElementary` are stated for `L.Substructure M`; the group-theoretic constructions
build chains of `AddSubgroup`s. In the language `Language.addGroup = {0, -, +}` the substructures of an additive
group `G` are exactly its subgroups. This file makes that precise.

## Main definitions
* `AddSubgroup.toAddGroupSubstructure H`: the subgroup `H` as a `Language.addGroup`-substructure
  of `G` (same carrier).
* `AddSubgroup.ofAddGroupSubstructure S`: a `Language.addGroup`-substructure as a subgroup.
* `AddSubgroup.addGroupSubstructureOrderIso : AddSubgroup G ≃o Language.addGroup.Substructure G`.
* `AddSubgroup.toAddGroupSubstructureEquiv H : H.toAddGroupSubstructure ≃[Language.addGroup] H`:
  the structure induced on the substructure agrees with the structure of the group `↥H`, so an
  isomorphism `G ≃[Language.addGroup] ↥(H.toAddGroupSubstructure)` is an `AddEquiv` `G ≃+ H`
  (with `addGroup.addEquivEquivLEquiv`).

## Main results
* `toAddGroupSubstructure_mono`, `toAddGroupSubstructure_le_iff`: monotone, order embedding
* `toAddGroupSubstructure_iSup`: preserves suprema (all of them, not only of chains), hence
  `toAddGroupSubstructure_iSup_eq_top_iff` for the hypothesis `⨆ i, S i = ⊤` of
  `AlvirChain.Statement`
* `toAddGroupSubstructure_top`, `toAddGroupSubstructure_bot`
* `AbelianPGroups.sigmaElementary_of_bfRel`: `S ⪯_{Σ_η} S'` for subgroups `S ≤ S'` from `BFRel`
  on every tuple of `S`.
* `AbelianPGroups.subgroupLEmbedding H : H ↪[Language.addGroup] G` (the inclusion), and
  `AbelianPGroups.bf_one_of_subgroup`: `(G, d) ≤₁ (H, d)` for a subgroup `H` containing `d`.

By design, `↥S` for `S : Language.addGroup.Substructure G` is never given an
`AddGroup` instance: one passes to the subgroup `ofAddGroupSubstructure S` instead.
-/

namespace AddSubgroup

open FirstOrder Language

variable {G : Type*} [AddGroup G]

/-- The subgroup `H` as a substructure of `G` in the language of groups `{0, -, +}`: the carrier
is `H`, closed under `0`, `-`, `+`. -/
def toAddGroupSubstructure (H : AddSubgroup G) : Language.addGroup.Substructure G where
  carrier := H
  fun_mem {n} f :=
    match n, f with
    | _, addGroupFunc.zero => fun _ _ => H.zero_mem
    | _, addGroupFunc.neg => fun _ hx => H.neg_mem (hx 0)
    | _, addGroupFunc.add => fun _ hx => H.add_mem (hx 0) (hx 1)

@[simp]
theorem mem_toAddGroupSubstructure {H : AddSubgroup G} {x : G} :
    x ∈ H.toAddGroupSubstructure ↔ x ∈ H :=
  Iff.rfl

@[simp]
theorem coe_toAddGroupSubstructure (H : AddSubgroup G) :
    (H.toAddGroupSubstructure : Set G) = H :=
  rfl

/-- A substructure of `G` in the language of groups is a subgroup (closed under `0`, `-`, `+`). -/
def ofAddGroupSubstructure (S : Language.addGroup.Substructure G) : AddSubgroup G where
  carrier := S
  zero_mem' := S.fun_mem addGroupFunc.zero Fin.elim0 (fun i => i.elim0)
  add_mem' {a b} ha hb := by
    have h := S.fun_mem addGroupFunc.add ![a, b] (fun i => by fin_cases i <;> assumption)
    simpa using h
  neg_mem' {a} ha := by
    have h := S.fun_mem addGroupFunc.neg ![a] (fun i => by fin_cases i; exact ha)
    simpa using h

@[simp]
theorem mem_ofAddGroupSubstructure {S : Language.addGroup.Substructure G} {x : G} :
    x ∈ ofAddGroupSubstructure S ↔ x ∈ S :=
  Iff.rfl

@[simp]
theorem toAddGroupSubstructure_ofAddGroupSubstructure (S : Language.addGroup.Substructure G) :
    (ofAddGroupSubstructure S).toAddGroupSubstructure = S :=
  SetLike.ext fun _ => Iff.rfl

@[simp]
theorem ofAddGroupSubstructure_toAddGroupSubstructure (H : AddSubgroup G) :
    ofAddGroupSubstructure H.toAddGroupSubstructure = H :=
  SetLike.ext fun _ => Iff.rfl

/-- Subgroups of `G` and `Language.addGroup`-substructures of `G` are the same thing, as ordered
sets. -/
def addGroupSubstructureOrderIso : AddSubgroup G ≃o Language.addGroup.Substructure G where
  toFun := toAddGroupSubstructure
  invFun := ofAddGroupSubstructure
  left_inv := ofAddGroupSubstructure_toAddGroupSubstructure
  right_inv := toAddGroupSubstructure_ofAddGroupSubstructure
  map_rel_iff' := Iff.rfl

@[simp]
theorem addGroupSubstructureOrderIso_apply (H : AddSubgroup G) :
    addGroupSubstructureOrderIso H = H.toAddGroupSubstructure :=
  rfl

theorem toAddGroupSubstructure_le_iff {H K : AddSubgroup G} :
    H.toAddGroupSubstructure ≤ K.toAddGroupSubstructure ↔ H ≤ K :=
  Iff.rfl

theorem toAddGroupSubstructure_mono : Monotone (toAddGroupSubstructure (G := G)) :=
  addGroupSubstructureOrderIso.monotone

theorem toAddGroupSubstructure_injective :
    Function.Injective (toAddGroupSubstructure (G := G)) :=
  addGroupSubstructureOrderIso.injective

/-- The substructure of a supremum of subgroups is the supremum of the substructures (for every
family, not only for chains). -/
theorem toAddGroupSubstructure_iSup {ι : Sort*} (H : ι → AddSubgroup G) :
    (⨆ i, H i).toAddGroupSubstructure = ⨆ i, (H i).toAddGroupSubstructure :=
  addGroupSubstructureOrderIso.map_iSup H

@[simp]
theorem toAddGroupSubstructure_top :
    (⊤ : AddSubgroup G).toAddGroupSubstructure = ⊤ :=
  addGroupSubstructureOrderIso.map_top

@[simp]
theorem toAddGroupSubstructure_bot :
    (⊥ : AddSubgroup G).toAddGroupSubstructure = ⊥ :=
  addGroupSubstructureOrderIso.map_bot

/-- The hypothesis `⨆ i, S i = ⊤` of `AlvirChain.Statement`, for a family of subgroups. -/
theorem toAddGroupSubstructure_iSup_eq_top_iff {ι : Sort*} (H : ι → AddSubgroup G) :
    (⨆ i, (H i).toAddGroupSubstructure) = ⊤ ↔ (⨆ i, H i) = ⊤ := by
  rw [← toAddGroupSubstructure_iSup, ← toAddGroupSubstructure_top]
  exact toAddGroupSubstructure_injective.eq_iff

/-- The structure induced on the substructure `H.toAddGroupSubstructure` is the structure of the
group `↥H`: the identity on elements is an isomorphism in the language of groups. -/
def toAddGroupSubstructureEquiv (H : AddSubgroup G) :
    H.toAddGroupSubstructure ≃[Language.addGroup] H where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' {n} f _ :=
    match n, f with
    | _, addGroupFunc.zero => rfl
    | _, addGroupFunc.neg => rfl
    | _, addGroupFunc.add => rfl
  map_rel' r _ := isEmptyElim r

@[simp]
theorem coe_toAddGroupSubstructureEquiv_apply (H : AddSubgroup G)
    (x : H.toAddGroupSubstructure) : ((toAddGroupSubstructureEquiv H x : H) : G) = x :=
  rfl

@[simp]
theorem coe_toAddGroupSubstructureEquiv_symm_apply (H : AddSubgroup G) (x : H) :
    ((toAddGroupSubstructureEquiv H).symm x : G) = x :=
  rfl

/-- Sanity: the substructure operation on `H.toAddGroupSubstructure` is the addition of `G`. -/
example (H : AddSubgroup G) (x y : H.toAddGroupSubstructure) :
    ((Structure.funMap (L := Language.addGroup) addGroupFunc.add ![x, y] :
      H.toAddGroupSubstructure) : G) = x + y :=
  rfl

end AddSubgroup

/-! ### `Σ_η`-elementary subgroups from `BFRel` -/

universe u

namespace AbelianPGroups

open FirstOrder FirstOrder.Language

section Elementary

variable {M : Type u} [AddCommGroup M]

/-- If `(S, a) ≤_η (S', a)` for every tuple `a` of `S` (`S ≤ S'` subgroups, `BFRel` on the group
types), then `S ⪯_{Σ_η} S'` as `addGroup`-substructures. -/
theorem sigmaElementary_of_bfRel {S S' : AddSubgroup M} (hle : S ≤ S') {η : Ordinal.{u}}
    (h : ∀ (n : ℕ) (a : Fin n → S), BFRel η a (AddSubgroup.inclusion hle ∘ a))
    (hle' : S.toAddGroupSubstructure ≤ S'.toAddGroupSubstructure) :
    Substructure.SigmaElementary η hle' := by
  intro n a
  let E := AddSubgroup.toAddGroupSubstructureEquiv S
  let E' := AddSubgroup.toAddGroupSubstructureEquiv S'
  -- `a ≡ E a ≤_η (inclusion ∘ E) a ≡ (E'⁻¹ ∘ inclusion ∘ E) a`, and the last map is the inclusion
  exact ((BF.of_equiv E η a).trans ((bf_iff_bfRel _ _ _).2 (h n (E ∘ a)))).trans
    (BF.of_equiv E'.symm η (AddSubgroup.inclusion hle ∘ E ∘ a))

end Elementary

/-! ### The identity answers every challenge -/

/-- A subgroup `H` as an `addGroup`-embedding into `G` (the inclusion). -/
def subgroupLEmbedding {G : Type u} [AddCommGroup G] (H : AddSubgroup G) :
    H ↪[Language.addGroup] G :=
  ((H.toAddGroupSubstructure).subtype).comp
    (AddSubgroup.toAddGroupSubstructureEquiv H).symm.toEmbedding

@[simp]
theorem subgroupLEmbedding_apply {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (x : H) :
    subgroupLEmbedding H x = (x : G) :=
  rfl

/-- **The identity answers every challenge.** If `c` is a tuple of a subgroup `H` with the same
entries as `d` in `G`, then `(G, d) ≤₁ (H, c)`: a challenge `e` in `H` is answered by `e` itself,
read in `G`, and an embedding preserves atomic types. -/
theorem bf_one_of_subgroup {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {m : ℕ}
    (c : Fin m → H) :
    Language.addGroup.BF (1 : Ordinal.{u}) (fun i => (c i : G)) c := by
  rw [← zero_add (1 : Ordinal.{u}), bf_add_one_iff]
  refine ⟨(SameAtomicType.of_embedding (subgroupLEmbedding H) c).symm,
    fun k e => ⟨fun i => (e i : G), ?_⟩⟩
  rw [bf_zero_iff]
  have : Fin.append (fun i => (c i : G)) (fun i => (e i : G)) =
      subgroupLEmbedding H ∘ Fin.append c e := by
    rw [Fin.comp_append]; rfl
  rw [this]
  exact SameAtomicType.of_embedding (subgroupLEmbedding H) _

end AbelianPGroups
