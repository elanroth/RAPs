/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Algebraic
import RAPs.BackForth.ExactStageTransfer
import RAPs.BackForth.FiniteEmbedding
import RAPs.BackForth.RoomTail

/-!
# Necessity of the algebraic conditions

Let `G` and `H` be countable reduced abelian `p`-groups, with tuples `ā` in `G` and `b̄` in `H`,
and suppose `(G, ā) ≤_γ (H, b̄)` (`BFRel γ n a b`). This file proves the direction "relation
implies algebra" of the main theorem: the relation forces the odd condition `AlgBFOddCond` when
`γ = 2α + 1`, the even condition `AlgBFEvenCond` when `γ = 2α + 2`, and the limit condition
`AlgBFLimitCond` when `γ = α` is a nonzero limit. The converse direction and the assembled
characterization are in `RAPs.BackForth.Characterization`.

Write `G_β = p^β G`, `P_β = G[p] ∩ G_β`, `E = ⟨ā⟩` and `F = ⟨b̄⟩`, and let `g : F → E` be the
isomorphism sending `b̄` to `ā` (a `TupleIsoMap a b`); `G` and `H` play the roles of the paper's
`A` and `B`. We say that `g` has a *height floor* at `γ` if `g (F ∩ H_γ) ⊆ G_γ`. The *active block*
of the parameter `α` is the interval `[ω·α, ω·α + ω)`.

The paper proves this direction through the characterization of `≤_γ` by `Σ_γ` formulas. The
proofs here play the back-and-forth game directly: a positive rank lets us choose a finite tuple
in `H` and receive an answer in `G` that generates an isomorphic subgroup (so it satisfies the
same equations), while the relation that remains between the extended tuples, with the sides
exchanged, bounds the heights of the answer from below.

* **Heights and lengths.** If `x = p^k y` lies in `F`, challenge with `y`: the answer `c` satisfies
  `g x = p^k c`. By induction on `α`, the relation at `2α + 1` keeps `c` in `G_{ω·α}`, so `g` has a
  height floor at every level below `ω·α + ω`; read backwards, the relation at `2α` gives the
  reverse floors below `ω·α`. This gives the height clause, and, applied to nonzero elements of
  Ulm subgroups of `H`, the length clause.
* **Ulm invariants.** Representatives of an independent family in `P_β(H)/P_{β+1}(H)` are
  challenged together with roots of them in `H_{ω·δ}`, where `β = ω·δ + k`. The answers lie in
  `P_β(G)`, and a height floor at `β + 1` keeps them independent modulo `P_{β+1}(G)`. For countable
  groups this gives `f_H(β) ≤ f_G(β)`; below the base both orientations are available.
* **Room and kernel.** Let `β` lie in the active block. If `P_β(G)` is infinite, the room
  `R_β(G, E) = P_β(G)/(E ∩ P_β(G))` has dimension `ℵ₀` and the room–kernel inequality
  `dim R_β(H, F) + dim ker ḡ_β ≤ dim R_β(G, E)` holds by counting. If `P_β(G)` is finite, the
  left side is the dimension of the kernel of the selector residue map `ḡ_β ∘ π_β` on the
  reachable space of `(H, F)`; an independent family in that kernel is challenged together with
  roots, and the answers give an independent family of the same size in `R_β(G, E)`.
* **Even and limit cases.** The relation at `2α + 2` gives the odd condition in both orientations.
  Together these give the length and height clauses and reverse room domination (drop the kernel
  term); forward Hill domination follows from the Ulm comparison in the active block by the
  Ulm–Hill transfer of `RAPs.BackForth.ExactStageTransfer`. At a limit, lower even relations give
  lengths and Ulm invariants, and the relation at `2α = α` read in both orientations gives height
  preservation below `ω·α`.

For finite groups there is a separate proof of the odd condition at `α = 0`: challenging with an
enumeration of all of `H` gives a height-nondecreasing embedding `H → G` extending `g`, to which
`FiniteEmbedding.kernelRoomBudget_of_finite_embedding` applies.

## Main definitions

* `AlgBFNecessity.pSocleZeroMap`: the `ℤ/p`-linear map `K[p] → L[p]` induced by a homomorphism.

## Main statements

* `AlgBFNecessity.odd_necessity_of_bfRel`: **necessity, odd case**: `(G, ā) ≤_{2α+1} (H, b̄)`
  implies `AlgBFOddCond`.
* `AlgBFNecessity.even_necessity_of_bfRel`: **necessity, even case**: `(G, ā) ≤_{2α+2} (H, b̄)`
  implies `AlgBFEvenCond`.
* `AlgBFNecessity.limit_necessity_of_bfRel`: **necessity, limit case**: for a nonzero limit `α`,
  `(G, ā) ≤_α (H, b̄)` implies `AlgBFLimitCond`.
* `AlgBFNecessity.odd_zero_necessity_of_bfRel_one`, `AlgBFNecessity.even_zero_of_bfRel_two`: the
  cases `γ = 1` and `γ = 2`.
* `AlgBFNecessity.odd_zero_necessity_of_finite_bfRel_one`: the case `γ = 1` for finite groups.
* `AlgBFNecessity.exists_tupleIsoMap_oddFloorBelowCap_of_bfRel`: the height floors below
  `ω·α + ω` forced by the relation at `2α + 1`.
* `AlgBFNecessity.kernelRoomBudgetAt_of_bfRel_odd`: the room–kernel inequality in the active
  block.
* `AlgBFNecessity.ulmInvariant_block_le_of_bfRel`: `f_H(β) ≤ f_G(β)` in the block of `ω·δ` from
  the relation at `2δ + 2`.

## Implementation notes

The crossed window of `AlgBFEvenStrongCond` is not necessary for the even relation (see the
example before `swapped_bfRel_one_of_bfRel_two`); `evenStrong_zero_of_bfRel_two_of_markedWindow`
takes its marked half as a hypothesis.

## References

* [R. Alvir, B. Csima, L. MacLean, *Scott complexity of countable reduced abelian p-groups*]
* [C. J. Ash, J. F. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Section 15.1]
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]

namespace AlgBFNecessity

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-! ### Auxiliary lemmas -/

/-- Answering the empty challenge of a successor relation gives the relation one rank lower,
with the sides exchanged. -/
private theorem bfRel_swap_of_succ {r : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (Order.succ r) n a b) : BFRel (G := H) (H := G) r n b a := by
  obtain ⟨e, he⟩ := (bfRel_succ r n a b).mp h 0 Fin.elim0
  obtain rfl := Subsingleton.elim e Fin.elim0
  exact (bfRelReverse_iff_bfRel_swap r n b a).mp (by simpa using he)

private theorem two_mul_add_one_lt {d a : Ordinal.{0}} (h : d < a) : 2 * d + 1 < 2 * a :=
  calc 2 * d + 1 < 2 * d + 2 := by simp
    _ = 2 * Order.succ d := by rw [Ordinal.mul_succ]
    _ ≤ 2 * a := mul_le_mul_right (Order.succ_le_of_lt h) 2

private theorem two_mul_add_two_lt {alpha delta : Ordinal.{0}}
    (halpha : Order.IsSuccLimit alpha) (h : delta < alpha) : 2 * delta + 2 < alpha := by
  rw [← Ordinal.two_mul_eq_self_of_isSuccLimit halpha, ← Ordinal.mul_succ]
  exact mul_lt_mul_of_pos_left (halpha.succ_lt h) two_pos

private theorem exists_lt_add_omega_of_lt_mul {g a : Ordinal.{0}} (h : g < ω * a) :
    ∃ d < a, g < ω * d + ω := by
  obtain ⟨d, hd, r, hr, rfl⟩ := lt_mul_iff.mp h
  exact ⟨d, hd, (add_lt_add_iff_left _).2 hr⟩

private theorem exists_nat_eq_add_of_lt_add_omega {b g : Ordinal.{0}} (hb : b ≤ g)
    (hg : g < b + ω) : ∃ k : ℕ, g = b + k := by
  rw [← Ordinal.add_sub_cancel_of_le hb, add_lt_add_iff_left] at hg
  obtain ⟨k, hk⟩ := lt_omega0.1 hg
  exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hb]⟩

omit [Fact p.Prime] in
/-- A tuple map is determined by the tuples, so a height floor of one is a floor of every
other. -/
private theorem heightFloorAt_of_tupleIsoMap {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    {D C : TupleIsoMap a b} {gamma : Ordinal.{0}}
    (hD : IsHeightFloorAt p D.equiv.toAddMonoidHom gamma) :
    IsHeightFloorAt p C.equiv.toAddMonoidHom gamma :=
  fun x hx ↦ D.equiv_apply_eq C x ▸ hD x hx

/-- The tuple map of an extended pair of tuples sends each new entry to its partner. -/
private theorem tupleIsoMap_append_apply {n m : ℕ} {a : Fin n → G} {b : Fin n → H}
    {c : Fin m → G} {d : Fin m → H} (D : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (j : Fin m) :
    (D.equiv ⟨d j, AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right b d j⟩⟩ :
      G) = c j := by
  simpa using congrArg Subtype.val (D.map_gen (Fin.natAdd n j))

omit [Fact p.Prime] in
/-- If `x = p^k d₀` and the answer `c₀` to the challenge `d₀` lies in `G_base`, then
`g x = p^k c₀` lies in `G_{base+k}`. -/
private theorem mem_ulmSubgroup_add_nat_of_appendRoot {base : Ordinal.{0}} {n k : ℕ}
    {a : Fin n → G} {b : Fin n → H} {c : Fin 1 → G} {d : Fin 1 → H} (C : TupleIsoMap a b)
    (D : TupleIsoMap (Fin.append a c) (Fin.append b d)) (hc : c 0 ∈ ulmSubgroup p base)
    (x : tupleSubgroup b) (hpy : p ^ k • d 0 = x) :
    (C.equiv x : G) ∈ ulmSubgroup p (base + k) := by
  refine (mem_ulmSubgroup_add_nat_iff p base k _).2 ⟨c 0, hc, ?_⟩
  rw [C.append_left_equiv_apply_eq D x, ← tupleIsoMap_append_apply D 0,
    ← AddSubgroup.coe_nsmul, ← map_nsmul]
  congr 2
  exact Subtype.ext hpy

private lemma mem_tupleSubgroup_append {n m : ℕ} (a : Fin n → G) (c : Fin m → G)
    (j : Fin m) : c j ∈ tupleSubgroup (Fin.append a c) :=
  AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right a c j⟩

/-- If every finite independent family in `N` has an independent counterpart of the same size
in a finite-dimensional space `M`, then `rank N ≤ rank M`. -/
private lemma rank_le_of_finite_transfer_of_finite {K : Type*} {M N : Type u} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Module.Finite K M]
    (hT : ∀ m (v : Fin m → N), LinearIndependent K v →
      ∃ w : Fin m → M, LinearIndependent K w) :
    Module.rank K N ≤ Module.rank K M := by
  by_contra hle
  rw [not_le, ← Module.finrank_eq_rank, ← Cardinal.natCast_add_one_le_iff] at hle
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (by exact_mod_cast hle)
  obtain ⟨w, hw⟩ := hT _ v hv
  simpa using hw.fintype_card_le_finrank

/-- The same transfer gives `rank N ≤ rank M` when `N` is countable. -/
private lemma rank_le_of_finite_transfer {K : Type*} {M N : Type u} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (hN : Cardinal.mk N ≤ Cardinal.aleph0)
    (hT : ∀ m (v : Fin m → N), LinearIndependent K v →
      ∃ w : Fin m → M, LinearIndependent K w) :
    Module.rank K N ≤ Module.rank K M := by
  rcases le_or_gt Cardinal.aleph0 (Module.rank K M) with hM | hM
  · exact (rank_le_card K N).trans (hN.trans hM)
  have := Module.rank_lt_aleph0_iff.mp hM
  exact rank_le_of_finite_transfer_of_finite hT

/-- A room at a level with finite filtered socle is finite-dimensional. -/
private lemma room_moduleFinite (E : AddSubgroup G) {β : Ordinal.{0}}
    (hfinite : Set.Finite (pSocleAt p β (G := G) : Set G)) :
    Module.Finite (ZMod p) (room p E β) := by
  have : Finite (pSocleAt p β (G := G)) := hfinite.to_subtype
  have : Finite (room p E β) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact .of_finite

/-- Two truncated inequalities `min u c ≤ v` and `min v c ≤ u` give `u = v < c` or
`u, v ≥ c`. -/
private theorem eq_and_lt_or_le_and_le_of_min_le {α : Type*} [LinearOrder α] {u v c : α}
    (hf : min u c ≤ v) (hr : min v c ≤ u) : (u = v ∧ u < c) ∨ (c ≤ u ∧ c ≤ v) := by
  grind

/-! ### Socle maps and the selector-kernel challenge -/

/-- The `ℤ/p`-linear map `K[p] → L[p]` induced by a homomorphism `f : K → L` on the elements of
order dividing `p` (the filtered socles at level `0`). It reads a tuple isomorphism as a linear
map on finitely many elements of order `p`. -/
noncomputable def pSocleZeroMap
    {K L : Type u} [AddCommGroup K] [AddCommGroup L] (f : K →+ L) :
    pSocleAt p (0 : Ordinal.{0}) (G := K) →ₗ[ZMod p]
      pSocleAt p (0 : Ordinal.{0}) (G := L) :=
  ({
    toFun := fun x ↦ ⟨f x, by
      rw [mem_pSocleAt]
      constructor
      · simpa [map_nsmul] using congrArg f
          ((mem_pSocleAt p 0 (x : K)).1 x.property |>.1)
      · simp [ulmSubgroup_zero]⟩
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp
  } : pSocleAt p (0 : Ordinal.{0}) (G := K) →+
      pSocleAt p (0 : Ordinal.{0}) (G := L)).toZModLinearMap p

@[simp] theorem pSocleZeroMap_coe
    {K L : Type u} [AddCommGroup K] [AddCommGroup L] (f : K →+ L)
    (x : pSocleAt p (0 : Ordinal.{0}) (G := K)) :
    (pSocleZeroMap p f x : L) = f x := rfl

/-- Answers to elements of order `p` that are independent modulo the old mark are independent
modulo the old mark.

Let `C` be the tuple map of `(ā, b̄)` and `C'` that of an answer `c̄` to a challenge `d̄`. If
the entries `x i = d (j i)` have order `p` and their classes are independent in
`P_0(H)/(⟨b̄⟩ ∩ P_0(H))`, then the answers `y i = c (j i)` have order `p` and their classes are
independent in `P_0(G)/(⟨ā⟩ ∩ P_0(G))`. Indeed, `C'` sends a combination of the `y i` to the same
combination of the `x i`; if the former lies in `⟨ā⟩`, then, since `C'` extends `C`, the latter
lies in `⟨b̄⟩`. -/
theorem exists_roomZero_linearIndependent_response
    {n r m : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : TupleIsoMap a b)
    (d : Fin r → H) (c : Fin r → G)
    (C' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (j : Fin m → Fin r)
    (x : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := H))
    (hxcoord : ∀ i, d (j i) = (x i : H))
    (hlin : LinearIndependent (ZMod p) (fun i ↦
      (roomSubmodule p (tupleSubgroup b) 0).mkQ (x i))) :
    ∃ y : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := G),
      (∀ i, (y i : G) = c (j i)) ∧
      LinearIndependent (ZMod p) (fun i ↦
        (roomSubmodule p (tupleSubgroup a) 0).mkQ (y i)) := by
  let src (i : Fin m) : pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append b d)) :=
    ⟨⟨d (j i), AddSubgroup.subset_closure ⟨Fin.natAdd n (j i), by simp⟩⟩, by
      rw [mem_pSocleAt]
      constructor
      · apply Subtype.ext
        change p • d (j i) = 0
        rw [hxcoord i]
        exact ((mem_pSocleAt p 0 (x i : H)).1 (x i).2).1
      · simp [ulmSubgroup_zero]⟩
  let toG := pSocleZeroMap p ((tupleSubgroup (Fin.append a c)).subtype.comp
    C'.equiv.toAddMonoidHom)
  let y i := toG (src i)
  refine ⟨y, fun i ↦ tupleIsoMap_append_apply C' (j i),
    Fintype.linearIndependent_iff.mpr fun g hg ↦ Fintype.linearIndependent_iff.mp hlin g ?_⟩
  have hT : ((∑ k, g k • y k : pSocleAt p 0 (G := G)) : G) ∈ tupleSubgroup a := by
    have : (roomSubmodule p (tupleSubgroup a) 0).mkQ (∑ k, g k • y k) = 0 := by
      simpa only [map_sum, map_smul] using hg
    exact ((Submodule.Quotient.mk_eq_zero _).1 this).1
  obtain ⟨o, ho⟩ := C.equiv.surjective ⟨_, hT⟩
  have hsrc : ((∑ k, g k • src k : pSocleAt p 0 (G := tupleSubgroup (Fin.append b d))) :
      tupleSubgroup (Fin.append b d)) =
        AddSubgroup.inclusion (tupleSubgroup_le_append_left b d) o := by
    refine C'.equiv.injective (Subtype.ext ?_)
    rw [← C.append_left_equiv_apply_eq, ho]
    exact congrArg Subtype.val (show toG (∑ k, g k • src k) = ∑ k, g k • y k by simp [y])
  have hS : pSocleZeroMap p (tupleSubgroup (Fin.append b d)).subtype (∑ k, g k • src k) =
      ∑ k, g k • x k := by
    simp only [map_sum, map_smul]
    congr! with k
    exact Subtype.ext (hxcoord k)
  have hmem : ((∑ k, g k • x k : pSocleAt p 0 (G := H)) : H) ∈ tupleSubgroup b := by
    rw [← hS, pSocleZeroMap_coe, AddSubgroup.coe_subtype, hsrc]
    exact o.2
  have : (roomSubmodule p (tupleSubgroup b) 0).mkQ (∑ k, g k • x k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨hmem, (∑ k, g k • x k).2⟩
  simpa only [map_sum, map_smul] using this

/-- The common core of the two selector-kernel transfers. It assumes that every element of
`H_lvl` is `p^k z` with `z ∈ S`, and that every challenge of length `2m` whose last `m` entries
lie in `S` has an answer `c` with `p^k c_{m+i} ∈ G_lvl`. -/
private theorem exists_room_linearIndependent_response_core
    {lvl : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H} (S : AddSubgroup H)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ lvl))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom lvl)
    (hdecomp : ∀ w ∈ ulmSubgroup p lvl, ∃ z ∈ S, p ^ k • z = w)
    (hresp : ∀ d : Fin (m + m) → H, (∀ i, d (Fin.natAdd m i) ∈ S) →
      ∃ (c : Fin (m + m) → G) (_ : TupleIsoMap (Fin.append a c) (Fin.append b d)),
        ∀ i, p ^ k • c (Fin.natAdd m i) ∈ ulmSubgroup p lvl)
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) lvl, LinearIndependent (ZMod p) w := by
  -- Step 1: lift each `v i` to a reachable socle element `x i = e i + p^k z i`, with
  -- `e i ∈ ⟨b̄⟩` and `z i ∈ S`.
  choose x hx using fun i ↦
    (reachableDenSubmodule p (tupleSubgroup b) 0 lvl).mkQ_surjective (v i).1
  let e i := reachableAnchor p (tupleSubgroup b) lvl (x i)
  have he i : e i ∈ tupleSubgroup b := reachableAnchor_mem p _ lvl (x i)
  have hres i : (x i : H) - e i ∈ ulmSubgroup p lvl := reachableResidual_mem p _ lvl (x i)
  choose z hzS hz using fun i ↦ hdecomp _ (hres i)
  -- Step 2: challenge with `(x, z)`. The answers `y i` to the `x i` are independent modulo
  -- `⟨ā⟩` in `P_0(G)`.
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, C', hroot⟩ := hresp d fun i ↦ by simpa only [d, Fin.append_right] using hzS i
  have hsource : LinearIndependent (ZMod p) fun i ↦ (roomSubmodule p (tupleSubgroup b) 0).mkQ
      (reachableNumToSocle p (tupleSubgroup b) lvl (x i)) := by
    simpa only [Function.comp_def, Submodule.subtype_apply, ← hx,
      reachableToRoomZeroLinearMap_mk] using
      (hv.map' _ (Submodule.ker_subtype _)).map_injOn _
        (reachableToRoomZeroLinearMap_injective p (tupleSubgroup b) lvl).injOn
  obtain ⟨y, hycoord, hyind⟩ := exists_roomZero_linearIndependent_response p C d c C'
    (Fin.castAdd m) _ (fun i ↦ Fin.append_left _ _ i) hsource
  -- Step 3: the answers satisfy `y i - g (e i) = p^k c_{m+i}`, an element of `G_lvl`.
  let gen (j : Fin (n + (m + m))) : tupleSubgroup (Fin.append b d) :=
    ⟨_, AddSubgroup.subset_closure (Set.mem_range_self j)⟩
  have hresponseEquation i :
      (y i : G) - C.equiv ⟨e i, he i⟩ = p ^ k • c (Fin.natAdd m i) := by
    have h := congrArg (fun g ↦ (C'.equiv g : G))
      (show gen (Fin.natAdd n (Fin.castAdd m i)) =
        AddSubgroup.inclusion (tupleSubgroup_le_append_left b d) ⟨e i, he i⟩ +
          p ^ k • gen (Fin.natAdd n (Fin.natAdd m i)) from
        Subtype.ext <| by
          simp only [gen, d, Fin.append_right, Fin.append_left, AddSubgroup.coe_add,
            AddSubgroup.coe_nsmul, AddSubgroup.coe_inclusion, hz i]
          abel)
    simp only [map_add, map_nsmul, gen, C'.map_gen] at h
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, ← C.append_left_equiv_apply_eq,
      Fin.append_right] at h
    rw [hycoord i, h]
    abel
  -- Step 4: as `v i` lies in the kernel of the selector map, `g (p e i) = p t i` for some
  -- `t i ∈ ⟨ā⟩ ∩ G_lvl`.
  have hcorrection i : ∃ t : G, t ∈ tupleSubgroup a ∧ t ∈ ulmSubgroup p lvl ∧
      p • t = (C.equiv ⟨p • e i, (tupleSubgroup b).nsmul_mem (he i) p⟩ : G) := by
    have hker : jumpMap p C.equiv.toAddMonoidHom hsucc hk
        (reachableToJumpLinearMap p (tupleSubgroup b) lvl (v i).1) = 0 := (v i).2
    rw [← hx i, reachableToJumpLinearMap_mk_of_anchor p _ lvl (x i) (e i) (he i) (hres i),
      jumpMap_mk] at hker
    obtain ⟨t, ht, hpt⟩ := (QuotientAddGroup.eq_zero_iff _).mp hker
    exact ⟨t, ht.1, ht.2, hpt⟩
  choose t htE htk hpt using hcorrection
  -- Step 5: `s i = y i - g (e i) + t i` lies in `P_lvl(G)` and is congruent to `y i` modulo
  -- `⟨ā⟩`, so the classes of the `s i` in the room at `lvl` are independent.
  let s i : pSocleAt p lvl (G := G) :=
    ⟨(y i : G) - C.equiv ⟨e i, he i⟩ + t i, by
      rw [mem_pSocleAt]
      constructor
      · have hCmul : p • (C.equiv ⟨e i, he i⟩ : G) =
            C.equiv ⟨p • e i, (tupleSubgroup b).nsmul_mem (he i) p⟩ := by
          simpa using congrArg Subtype.val (C.equiv.toAddMonoidHom.map_nsmul p ⟨e i, he i⟩).symm
        rw [smul_add, smul_sub, ((mem_pSocleAt p 0 _).1 (y i).2).1, hCmul, hpt i]
        abel
      · exact add_mem (hresponseEquation i ▸ hroot i) (htk i)⟩
  refine ⟨fun i ↦ (roomSubmodule p (tupleSubgroup a) lvl).mkQ (s i),
    LinearIndependent.of_comp (roomRestriction p (tupleSubgroup a) (zero_le (a := lvl))) ?_⟩
  convert hyind using 2 with i
  refine (Submodule.Quotient.eq _).mpr ⟨?_, (pSocleAt p 0).sub_mem
    (pSocleAt_antitone p zero_le (s i).2) (y i).2⟩
  show _ ∈ tupleSubgroup a
  convert add_mem (neg_mem (C.equiv ⟨e i, he i⟩).2) (htE i) using 1
  change (y i : G) - _ + t i - y i = _
  abel

/-- **Selector-kernel transfer at a finite level.** Suppose `(G, ā) ≤_1 (H, b̄)` and the tuple
map `g` has height floors at `k` and `k + 1`. Every finite independent family in the kernel of
the selector residue map `ḡ_k ∘ π_k` (on the reachable space of `(H, ⟨b̄⟩)`) gives an independent
family of the same size in the room `R_k(G, ⟨ā⟩)`.

Choose reachable representatives `xᵢ = eᵢ + p^k zᵢ` with `eᵢ ∈ ⟨b̄⟩`, and challenge with both the
`xᵢ` and the roots `zᵢ`. The answers `yᵢ` to the `xᵢ` are independent modulo `⟨ā⟩`, and
`yᵢ - g(eᵢ) = p^k cᵢ` lies in `G_k`. Since the class of `xᵢ` is in the kernel, `g(p eᵢ) = p tᵢ`
for some `tᵢ ∈ ⟨ā⟩ ∩ G_k`; then `yᵢ - g(eᵢ) + tᵢ` has order `p`, lies in `G_k`, and is congruent
to `yᵢ` modulo `⟨ā⟩`. -/
theorem exists_room_linearIndependent_response_of_selectorKernel_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (k : Ordinal.{0})))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}))
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) (k : Ordinal.{0}),
      LinearIndependent (ZMod p) w := by
  refine exists_room_linearIndependent_response_core p (k := k) ⊤ C hsucc hk
    (fun w hw ↦ ?_) (fun d _ ↦ ?_) v hv
  · obtain ⟨z, hz⟩ := (mem_ulmSubgroup_nat_iff p k w).1 hw
    exact ⟨z, AddSubgroup.mem_top z, hz⟩
  · obtain ⟨c, ⟨C'⟩⟩ := exists_finiteTuple_baseResponse_of_bfRel one_ne_zero h d
    exact ⟨c, C', fun i ↦ (mem_ulmSubgroup_nat_iff p k _).2 ⟨_, rfl⟩⟩

/-- **Selector-kernel transfer in the active block.** The statement of
`exists_room_linearIndependent_response_of_selectorKernel_nat` at a level `ω·α + k`, for the
relation `(G, ā) ≤_{2α+1} (H, b̄)`. The roots `zᵢ` are taken in `H_{ω·α}`. The hypothesis
`boundary` says that the relation at rank `2α` left after a challenge, read backwards, gives a
tuple map with height floors below `ω·α`; it keeps the answers to the roots in `G_{ω·α}`, after
which the argument is unchanged. -/
theorem exists_room_linearIndependent_response_of_selectorKernel_block
    {alpha : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b)
    (boundary : ∀ {r : ℕ} (d : Fin r → H) (c : Fin r → G),
      BFRelReverse (2 * alpha) (n + r) (Fin.append b d) (Fin.append a c) →
        ∃ C' : TupleIsoMap (Fin.append a c) (Fin.append b d),
          ∀ gamma : Ordinal.{0}, gamma < ω * alpha →
            IsHeightFloorAt p C'.equiv.toAddMonoidHom gamma)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * alpha + k)))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (ω * alpha + k))
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) (ω * alpha + k),
      LinearIndependent (ZMod p) w := by
  have hstep : BFRel (Order.succ (2 * alpha)) n a b := by
    simpa [Order.succ_eq_add_one] using h
  refine exists_room_linearIndependent_response_core p (k := k) (ulmSubgroup p (ω * alpha)) C
    hsucc hk (fun w ↦ (mem_ulmSubgroup_add_nat_iff p (ω * alpha) k w).1) (fun d hd ↦ ?_) v hv
  obtain ⟨c, hc⟩ := (bfRel_succ (2 * alpha) n a b).mp hstep (m + m) d
  obtain ⟨C', hbaseFloor⟩ := boundary d c hc
  refine ⟨c, C', fun i ↦ (mem_ulmSubgroup_add_nat_iff p (ω * alpha) k _).2 ⟨_, ?_, rfl⟩⟩
  rcases eq_or_ne alpha 0 with rfl | halpha
  · simp
  rw [mem_ulmSubgroup_limit_iff p (Ordinal.isSuccLimit_iff.2
    ⟨mul_ne_zero omega0_ne_zero halpha, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩⟩)]
  intro gamma hgamma
  rw [← tupleIsoMap_append_apply C' (Fin.natAdd m i)]
  exact hbaseFloor gamma hgamma _ (ulmSubgroup_antitone p hgamma.le (hd i))

/-- **Room–kernel inequality at a finite level with finite socle.** If `(G, ā) ≤_1 (H, b̄)`, the
tuple map `g` has height floors at `k` and `k + 1`, and `P_k(G)` is finite, then
`dim R_k(H, ⟨b̄⟩) + dim ker ḡ_k ≤ dim R_k(G, ⟨ā⟩)`.

The left side is the dimension of the selector kernel. If it were larger than the finite
dimension of the room `R_k(G, ⟨ā⟩)`, an independent family in the kernel of one more element than
that dimension would transfer to the room. -/
theorem kernelRoomBudgetAt_of_finite_targetSocle_nat
    {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (k : Ordinal.{0})))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}))
    (hfinite : Set.Finite
      (pSocleAt p (k : Ordinal.{0}) (G := G) : Set G)) :
    KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom
      (k : Ordinal.{0}) hsucc hk := by
  rw [KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le]
  have := room_moduleFinite p (tupleSubgroup a) hfinite
  exact rank_le_of_finite_transfer_of_finite fun _ v hv ↦
    exists_room_linearIndependent_response_of_selectorKernel_nat p h C hsucc hk v hv

/-! ### Height floors -/

omit [Fact p.Prime] in
/-- If `(G, ā) ≤_1 (H, b̄)`, some tuple map `g` has a height floor at every finite level:
`g (⟨b̄⟩ ∩ H_k) ⊆ G_k` for `k < ω`.

For `x = p^k y` in `⟨b̄⟩`, challenge with `y`. The answer `c` satisfies `p^k c = g x`, since the
tuple map of the extended tuples is an isomorphism and restricts to `g`. -/
theorem exists_tupleIsoMap_natFloor_of_bfRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    ∃ C : TupleIsoMap a b,
      ∀ k : ℕ, IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}) := by
  obtain ⟨C⟩ := tupleIsoMap_of_bfRel 1 h
  refine ⟨C, fun k x hx ↦ ?_⟩
  rw [mem_ulmSubgroup_nat_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  let d : Fin 1 → H := fun _ ↦ y
  obtain ⟨c, ⟨C'⟩⟩ := exists_finiteTuple_baseResponse_of_bfRel one_ne_zero h d
  let y' : tupleSubgroup (Fin.append b d) :=
    ⟨y, AddSubgroup.subset_closure ⟨Fin.natAdd n 0, by simp [d]⟩⟩
  have hC'y : (C'.equiv y' : G) = c 0 := tupleIsoMap_append_apply C' 0
  refine ⟨c 0, ?_⟩
  change _ = (C.equiv x : G)
  rw [C.append_left_equiv_apply_eq C', show AddSubgroup.inclusion _ x = p ^ k • y' from
    Subtype.ext hy.symm, map_nsmul, AddSubgroup.coe_nsmul, hC'y]

/-- **The height clause of the odd case at `α = 0`.** If `(G, ā) ≤_1 (H, b̄)`, then
`h(g x) ≥ min(h(x), ω)` for every `x ∈ ⟨b̄⟩`: below `ω` this is the floor of
`exists_tupleIsoMap_natFloor_of_bfRel_one`, and an element of height at least `ω` is sent into
every `G_k`, hence into `G_ω`. -/
theorem generatedHeightsDirectional_zero_of_bfRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    GeneratedHeightsDirectional p 0 ω a b := by
  obtain ⟨C, hnat⟩ := exists_tupleIsoMap_natFloor_of_bfRel_one p h
  refine ⟨C, fun x ↦ .inr ⟨by simp, ?_⟩⟩
  rcases lt_or_ge (ulmHeight p (x : H)) ω with hsmall | hlarge
  · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp hsmall.ne_top
    obtain ⟨k, rfl⟩ := lt_omega0.1
      (WithTop.coe_lt_coe.mp (by simpa [hγ] using hsmall) : γ < ω)
    rw [min_eq_left hsmall.le, ← hγ]
    exact coe_le_ulmHeight_of_mem p _ _
      (hnat k x (mem_ulmSubgroup_of_le_ulmHeight p _ _ (by simp [hγ])))
  rw [min_eq_right hlarge]
  apply coe_le_ulmHeight_of_mem p (C.equiv x : G) ω
  rw [mem_ulmSubgroup_limit_iff p Ordinal.isSuccLimit_omega0]
  intro β hβ
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβ
  exact hnat k x (mem_ulmSubgroup_of_le_ulmHeight p _ _
    ((WithTop.coe_le_coe.mpr (natCast_lt_omega0 k).le).trans hlarge))

omit [Fact p.Prime] in
/-- **Height floors, odd case.** If `(G, ā) ≤_{2α+1} (H, b̄)`, some tuple map `g` has a height
floor at every level `γ < ω·α + ω`.

The proof is by induction on `α`. A level below the active block is handled by a lower odd rank.
At `γ = ω·α + k`, write `x = p^k y` with `y ∈ H_{ω·α}` and challenge with `y`: the answer `c`
satisfies `g x = p^k c`. The relation left between the extended tuples gives, after an empty
challenge at a successor `α` or by symmetry of limit relations at a limit `α`, the relation at a
lower odd rank in the original orientation, whose floors put `c` in `G_{ω·α}`. -/
theorem exists_tupleIsoMap_oddFloorBelowCap_of_bfRel
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b) :
    ∃ C : TupleIsoMap a b, ∀ gamma : Ordinal.{0},
      gamma < ω * alpha + ω →
        IsHeightFloorAt p C.equiv.toAddMonoidHom gamma := by
  induction alpha using Ordinal.limitRecOn generalizing G H n with
  | zero =>
      obtain ⟨C, hnat⟩ := exists_tupleIsoMap_natFloor_of_bfRel_one p (by simpa using h)
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      obtain ⟨k, rfl⟩ := lt_omega0.1 (by simpa using hgamma)
      exact hnat k
  | add_one alpha ih =>
      rw [← Order.succ_eq_add_one alpha] at h ⊢
      obtain ⟨C⟩ := tupleIsoMap_of_bfRel (2 * (Order.succ alpha) + 1) h
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      rw [Ordinal.mul_succ] at hgamma h
      -- Below `ω * alpha + ω`, use the induction hypothesis at `alpha`.
      by_cases hlow : gamma < ω * alpha + ω
      · obtain ⟨D, hD⟩ := ih (bfRel_antitone (Order.succ_le_succ le_self_add) a b h)
        exact heightFloorAt_of_tupleIsoMap p (hD gamma hlow)
      -- At `ω * alpha + ω + k`, challenge with a root, then return to rank `2 * alpha + 1`
      -- in the original orientation by an empty challenge.
      obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
      intro x hx
      obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k (x : H)).1 hx
      obtain ⟨c, hc⟩ := (bfRel_succ (2 * alpha + 2) n a b).mp h 1 fun _ ↦ y
      have hsame : BFRel (2 * alpha + 1) (n + 1) (Fin.append a c) (Fin.append b fun _ ↦ y) :=
        bfRel_swap_of_succ (by
          simpa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using
            (bfRelReverse_iff_bfRel_swap _ _ _ _).mp hc)
      obtain ⟨D, hD⟩ := ih hsame
      refine mem_ulmSubgroup_add_nat_of_appendRoot p C D ?_ x hpy
      rw [← tupleIsoMap_append_apply D 0, mem_ulmSubgroup_limit_iff p
        (Ordinal.isSuccLimit_add (ω * alpha) Ordinal.isSuccLimit_omega0)]
      exact fun delta hdelta ↦ hD delta hdelta _ (ulmSubgroup_antitone p hdelta.le hybase)
  | limit alpha halpha ih =>
      obtain ⟨C⟩ := tupleIsoMap_of_bfRel (2 * alpha + 1) h
      have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      -- Below `ω * alpha`, use the induction hypothesis at some `delta < alpha`.
      by_cases hlow : gamma < ω * alpha
      · obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hlow
        obtain ⟨D, hD⟩ := ih delta hdelta
          (bfRel_antitone ((two_mul_add_one_lt hdelta).trans_le le_self_add).le a b h)
        exact heightFloorAt_of_tupleIsoMap p (hD gamma hgamma')
      -- At `ω * alpha + k`, challenge with a root; the limit relation left is symmetric.
      obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
      intro x hx
      obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k (x : H)).1 hx
      have hstep : BFRel (Order.succ alpha) n a b := h2 ▸ h
      obtain ⟨c, hc⟩ := (bfRel_succ alpha n a b).mp hstep 1 fun _ ↦ y
      have hsame := bfRel_symm_of_isSuccLimit halpha _ _
        ((bfRelReverse_iff_bfRel_swap _ _ _ _).mp hc)
      obtain ⟨D⟩ := tupleIsoMap_of_bfRel alpha hsame
      refine mem_ulmSubgroup_add_nat_of_appendRoot p C D ?_ x hpy
      rw [← tupleIsoMap_append_apply D 0, mem_ulmSubgroup_limit_iff p
        (Ordinal.isSuccLimit_mul_right omega0_pos halpha)]
      intro eta heta
      obtain ⟨delta, hdelta, heta'⟩ := exists_lt_add_omega_of_lt_mul heta
      obtain ⟨E, hE⟩ := ih delta hdelta
        (bfRel_antitone ((two_mul_add_one_lt hdelta).trans_eq h2).le _ _ hsame)
      exact heightFloorAt_of_tupleIsoMap p (hE eta heta') _
        (ulmSubgroup_antitone p heta.le hybase)

omit [Fact p.Prime] in
/-- **Height floors, read backwards.** If `(G, ā) ≤_{2α} (H, b̄)`, the tuple map
`⟨ā⟩ → ⟨b̄⟩` in the opposite direction has a height floor at every level `γ < ω·α`.

At `α = δ + 1`, an empty challenge gives `(H, b̄) ≤_{2δ+1} (G, ā)`, and
`exists_tupleIsoMap_oddFloorBelowCap_of_bfRel` applies. At a limit, the relation at `2α = α` is
symmetric and every level below `ω·α` is below the cap of a lower odd rank. -/
theorem exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha) n a b) :
    ∃ C : TupleIsoMap b a, ∀ gamma : Ordinal.{0},
      gamma < ω * alpha → IsHeightFloorAt p C.equiv.toAddMonoidHom gamma := by
  induction alpha using Ordinal.limitRecOn with
  | zero =>
      obtain ⟨D⟩ := tupleIsoMap_of_bfRel 0 (by simpa using h)
      exact ⟨D.symm, by simp⟩
  | add_one alpha _ih =>
      rw [← Order.succ_eq_add_one alpha] at h ⊢
      have hswap : BFRel (G := H) (H := G) (2 * alpha + 1) n b a := by
        apply bfRel_swap_of_succ
        rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two, ← Ordinal.mul_succ]
      obtain ⟨C, hC⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_bfRel p hswap
      exact ⟨C, fun gamma hgamma ↦ hC gamma (by simpa only [Ordinal.mul_succ] using hgamma)⟩
  | limit alpha halpha _ih =>
      have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
      have hswap := bfRel_symm_of_isSuccLimit halpha a b (h2 ▸ h)
      obtain ⟨C⟩ := tupleIsoMap_of_bfRel alpha hswap
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hgamma
      obtain ⟨D, hD⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_bfRel p
        (bfRel_antitone ((two_mul_add_one_lt hdelta).trans_eq h2).le b a hswap)
      exact heightFloorAt_of_tupleIsoMap p (hD gamma hgamma')

/-- Height floors at every level below a limit ordinal `θ` give `h(f x) ≥ min(h(x), θ)`. -/
theorem min_ulmHeight_le_of_floorBelow
    {F : AddSubgroup H} {E : AddSubgroup G} (f : F →+ E)
    {theta : Ordinal.{0}} (htheta : Order.IsSuccLimit theta)
    (hfloor : ∀ gamma : Ordinal.{0}, gamma < theta →
      IsHeightFloorAt p f gamma) (x : F) :
    min (ulmHeight p (x : H)) (theta : WithTop Ordinal.{0}) ≤
      ulmHeight p (f x : G) := by
  by_cases hsmall : ulmHeight p (x : H) < (theta : WithTop Ordinal.{0})
  · obtain ⟨beta, hbeta⟩ := WithTop.ne_top_iff_exists.mp hsmall.ne_top
    rw [min_eq_left hsmall.le, ← hbeta]
    rw [← hbeta] at hsmall
    exact coe_le_ulmHeight_of_mem p _ beta (hfloor beta (WithTop.coe_lt_coe.mp hsmall) x
      (mem_ulmSubgroup_of_le_ulmHeight p _ beta hbeta.le))
  · rw [min_eq_right (not_lt.1 hsmall)]
    refine coe_le_ulmHeight_of_mem p _ theta
      ((mem_ulmSubgroup_limit_iff p htheta _).2 fun gamma hgamma ↦ ?_)
    exact hfloor gamma hgamma x (mem_ulmSubgroup_of_le_ulmHeight p _ gamma
      ((WithTop.coe_le_coe.mpr hgamma.le).trans (not_lt.1 hsmall)))

/-- **The height clause, odd case.** If `(G, ā) ≤_{2α+1} (H, b̄)`, some tuple map `g` satisfies,
for every `x ∈ ⟨b̄⟩`, either `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and
`h(g x) ≥ min(h(x), ω·α + ω)`.

The floors of `exists_tupleIsoMap_oddFloorBelowCap_of_bfRel` give the second inequality. Below
`ω·α` the relation at `2α`, read backwards, gives the reverse floors, so `g` preserves heights
there. -/
theorem generatedHeightsDirectional_of_bfRel_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b) :
    GeneratedHeightsDirectional p (ω * alpha) (ω * alpha + ω) a b := by
  obtain ⟨C, hforward⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_bfRel p h
  have hswap : BFRel (G := H) (H := G) (2 * alpha) n b a := bfRel_swap_of_succ h
  have hpres : IsHeightPresBelowOn p C.equiv.toAddMonoidHom (ω * alpha) := by
    intro gamma hgamma x
    refine ⟨hforward gamma (hgamma.trans_le le_self_add) x, fun hx ↦ ?_⟩
    obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hgamma
    obtain ⟨D, hD⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_bfRel p
      (bfRel_antitone (two_mul_add_one_lt hdelta).le b a hswap)
    simpa using heightFloorAt_of_tupleIsoMap p (C := C.symm) (hD gamma hgamma') (C.equiv x) hx
  refine ⟨C, fun x ↦ (heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩) C hpres x).imp id fun hhigh ↦
      ⟨hhigh.1, min_ulmHeight_le_of_floorBelow p C.equiv.toAddMonoidHom
        (Ordinal.isSuccLimit_add (ω * alpha) Ordinal.isSuccLimit_omega0) hforward x⟩⟩

/-! ### The room–kernel inequality in the active block with finite socle -/

/-- **Room–kernel inequality in the active block with finite socle.** If
`(G, ā) ≤_{2α+1} (H, b̄)`, the tuple map `g` has height floors at `β` and `β + 1` for
`β = ω·α + k`, and `P_β(G)` is finite, then `dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)`,
by the argument of `kernelRoomBudgetAt_of_finite_targetSocle_nat`. -/
theorem kernelRoomBudgetAt_of_finite_targetSocle_block
    {alpha : Ordinal.{0}} {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * alpha + k)))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (ω * alpha + k))
    (hfinite : Set.Finite
      (pSocleAt p (ω * alpha + k) (G := G) : Set G)) :
    KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom
      (ω * alpha + k) hsucc hk := by
  rw [KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le]
  have := room_moduleFinite p (tupleSubgroup a) hfinite
  exact rank_le_of_finite_transfer_of_finite fun _ v hv ↦
    exists_room_linearIndependent_response_of_selectorKernel_block p h
      (fun d c hc ↦ exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary p
        ((bfRelReverse_iff_bfRel_swap (2 * alpha) _ (Fin.append b d) (Fin.append a c)).mp hc))
      C hsucc hk v hv

/-! ### Lengths -/

omit [Fact p.Prime] in
/-- If `(G, ā) ≤_1 (H, b̄)` and `H_k ≠ 0` for some `k < ω`, then `G_k ≠ 0`.

Choose a nonzero `x = p^k y` in `H_k` and challenge with `y`: the answer `c` satisfies
`p^k c ≠ 0`, since the tuple map of the extended tuples is an isomorphism. -/
theorem ulmSubgroup_nat_ne_bot_of_bfRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) (k : ℕ)
    (hne : ulmSubgroup p (k : Ordinal.{0}) (G := H) ≠ ⊥) :
    ulmSubgroup p (k : Ordinal.{0}) (G := G) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  obtain ⟨y, rfl⟩ := (mem_ulmSubgroup_nat_iff p k x).1 hx
  rw [AddSubgroup.mem_bot] at hx0
  obtain ⟨c, ⟨C⟩⟩ :=
    exists_finiteTuple_baseResponse_of_bfRel one_ne_zero h fun _ : Fin 1 ↦ y
  intro hbot
  have hz := (mem_ulmSubgroup_nat_iff p k (p ^ k • c 0)).2 ⟨c 0, rfl⟩
  rw [hbot, AddSubgroup.mem_bot, ← tupleIsoMap_append_apply C 0, ← AddSubgroup.coe_nsmul,
    ← map_nsmul, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff] at hz
  exact hx0 (congrArg Subtype.val hz)

omit [Fact p.Prime] in
/-- Below the Ulm length the Ulm subgroups are nonzero: `β < λ_H` implies `H_β ≠ 0`. -/
theorem ulmSubgroup_ne_bot_of_lt_ulmLength
    (hH : IsReducedPGroup p H) {β : Ordinal.{0}}
    (hβ : β < ulmLength p (G := H) hH) :
    ulmSubgroup p β (G := H) ≠ ⊥ :=
  fun hbot ↦ hβ.not_ge (csInf_le' hbot)

omit [Fact p.Prime] in
/-- If `(G, ā) ≤_{2α+1} (H, b̄)` and `γ < ω·α + ω`, then `H_γ ≠ 0` implies `G_γ ≠ 0`.

Challenge with a nonzero `x ∈ H_γ`. If `γ < ω·α`, the relation at `2α` left after the challenge,
read backwards, gives a floor at `γ` that keeps the answer to `x` in `G_γ`. If `γ = ω·α + k`,
challenge also with `y ∈ H_{ω·α}` such that `x = p^k y`; the same floors keep the answer to `y`
in `G_{ω·α}`, so the answer to `x` lies in `G_γ`. The answer to `x` is nonzero because the
tuple map of the extended tuples is an isomorphism. -/
theorem ulmSubgroup_ne_bot_of_bfRel_odd
    {alpha gamma : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b)
    (hgamma : gamma < ω * alpha + ω)
    (hne : ulmSubgroup p gamma (G := H) ≠ ⊥) :
    ulmSubgroup p gamma (G := G) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  rw [AddSubgroup.mem_bot] at hx0
  intro hbot
  have hstep : BFRel (Order.succ (2 * alpha)) n a b := h
  by_cases hlow : gamma < ω * alpha
  · obtain ⟨c, hc⟩ := (bfRel_succ (2 * alpha) n a b).mp hstep 1 fun _ ↦ x
    obtain ⟨C, hfloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary p
      ((bfRelReverse_iff_bfRel_swap _ _ _ _).mp hc)
    have hmem := hfloor gamma hlow
      ⟨x, AddSubgroup.subset_closure ⟨Fin.natAdd n 0, Fin.append_right _ _ 0⟩⟩ hx
    rw [hbot, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero, AddEquiv.coe_toAddMonoidHom,
      EmbeddingLike.map_eq_zero_iff] at hmem
    exact hx0 (congrArg Subtype.val hmem)
  obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
  obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k x).1 hx
  obtain ⟨c, hc⟩ := (bfRel_succ (2 * alpha) n a b).mp hstep 2 ![x, y]
  obtain ⟨C, hfloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary p
    ((bfRelReverse_iff_bfRel_swap _ _ _ _).mp hc)
  let e (j : Fin 2) : tupleSubgroup (Fin.append b ![x, y]) :=
    ⟨![x, y] j, AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right _ _ j⟩⟩
  have hroot : (C.equiv (e 1) : G) ∈ ulmSubgroup p (ω * alpha) := by
    rcases eq_or_ne alpha 0 with rfl | halpha
    · simp
    rw [mem_ulmSubgroup_limit_iff p (Ordinal.isSuccLimit_iff.2
      ⟨mul_ne_zero omega0_ne_zero halpha, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩⟩)]
    exact fun eta heta ↦ hfloor eta heta (e 1) (ulmSubgroup_antitone p heta.le hybase)
  have hmem : (C.equiv (e 0) : G) ∈ ulmSubgroup p (ω * alpha + k) :=
    (mem_ulmSubgroup_add_nat_iff p _ k _).2 ⟨_, hroot, by
      rw [← AddSubgroup.coe_nsmul, ← map_nsmul,
        show p ^ k • e 1 = e 0 from Subtype.ext hpy]⟩
  rw [hbot, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero,
    EmbeddingLike.map_eq_zero_iff] at hmem
  exact hx0 (congrArg Subtype.val hmem)

omit [Fact p.Prime] in
/-- **The length clause, odd case.** If `(G, ā) ≤_{2α+1} (H, b̄)`, then either
`λ_G = λ_H < ω·α`, or `ω·α ≤ λ_H` and `λ_G ≥ min(λ_H, ω·α + ω)`.

The inequality `λ_G ≥ min(λ_H, ω·α + ω)` is `ulmSubgroup_ne_bot_of_bfRel_odd` at the level
`λ_G`. If `λ_H < ω·α`, the same lemma for a lower odd rank with the sides exchanged gives
`λ_H ≥ λ_G`. -/
theorem odd_lengths_of_bfRel
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b) :
    ((ulmLength p (G := G) hG : Ordinal.{0}) =
        (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) ∨
    (ω * alpha ≤ (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      min (ulmLength p (G := H) hH : Ordinal.{0}) (ω * alpha + ω) ≤
        (ulmLength p (G := G) hG : Ordinal.{0})) := by
  have hcap : min (ulmLength p (G := H) hH : Ordinal.{0})
        (ω * alpha + ω) ≤ (ulmLength p (G := G) hG : Ordinal.{0}) :=
    le_of_not_gt fun hbad ↦ ulmSubgroup_ne_bot_of_bfRel_odd p h
      (hbad.trans_le (min_le_right _ _))
      (ulmSubgroup_ne_bot_of_lt_ulmLength p hH (hbad.trans_le (min_le_left _ _)))
      (ulmLength.at_ulmLength (p := p) (hred := hG))
  by_cases hHbase : (ulmLength p (G := H) hH : Ordinal.{0}) < ω * alpha
  · have hGH : (ulmLength p (G := G) hG : Ordinal.{0}) ≤
        (ulmLength p (G := H) hH : Ordinal.{0}) := by
      refine le_of_not_gt fun hbad ↦ ?_
      obtain ⟨delta, hdelta, hlevelCap⟩ := exists_lt_add_omega_of_lt_mul hHbase
      exact ulmSubgroup_ne_bot_of_bfRel_odd p (bfRel_swap_of_succ (bfRel_antitone
          ((Order.succ_le_of_lt (two_mul_add_one_lt hdelta)).trans le_self_add) a b h))
        hlevelCap (ulmSubgroup_ne_bot_of_lt_ulmLength p hG hbad)
        (ulmLength.at_ulmLength (p := p) (hred := hH))
    exact Or.inl ⟨hGH.antisymm ((min_eq_left (hHbase.le.trans le_self_add)) ▸ hcap),
      hGH.trans_lt hHbase⟩
  · exact Or.inr ⟨le_of_not_gt hHbase, hcap⟩

omit [Fact p.Prime] in
/-- **The length clause of the odd case at `α = 0`.** If `(G, ā) ≤_1 (H, b̄)`, then
`λ_G ≥ min(λ_H, ω)`. -/
theorem length_min_omega_le_of_bfRel_one
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    min (ulmLength p (G := H) hH : Ordinal.{0}) ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) := by
  refine le_of_not_gt fun hbad ↦ ?_
  obtain ⟨k, hk⟩ := lt_omega0.1 (hbad.trans_le (min_le_right _ _))
  rw [hk] at hbad
  exact ulmSubgroup_nat_ne_bot_of_bfRel_one p h k
    (ulmSubgroup_ne_bot_of_lt_ulmLength p hH (hbad.trans_le (min_le_left _ _)))
    (hk ▸ ulmLength.at_ulmLength (p := p) (hred := hG))

/-! ### The room–kernel inequality, and the odd case at rank one -/

/-- **Room–kernel inequality at an infinite socle.** Let `G` and `H` be countable, and let the
tuple map `g` have height floors at `β` and `β + 1`. If `P_β(G)` is infinite, then
`dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)`.

Since `⟨ā⟩` is finite, the room `R_β(G, ⟨ā⟩)` has dimension `ℵ₀`. The room `R_β(H, ⟨b̄⟩)` has
dimension at most `ℵ₀` because `H` is countable, and `ker ḡ_β` is finite-dimensional because
`⟨b̄⟩` is finite. So only levels with finite `P_β(G)` need an argument. -/
theorem kernelRoomBudgetAt_of_infinite_targetSocle
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : TupleIsoMap a b) (β : Ordinal.{0})
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p C.equiv.toAddMonoidHom β)
    (hinfinite : Set.Infinite (pSocleAt p β (G := G) : Set G)) :
    KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β hsucc hβ := by
  unfold KernelRoom.KernelRoomBudgetAt
  rw [roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup a)
    (tupleSubgroup_finite p hG.primary a) β hinfinite]
  exact Cardinal.add_le_aleph0.2
    ⟨(rank_le_card (R := ZMod p) (M := room p (tupleSubgroup b) β)).trans
      ((Cardinal.mk_le_of_surjective
        (roomSubmodule p (tupleSubgroup b) β).mkQ_surjective).trans Cardinal.mk_le_aleph0),
    (jumpKernelInvariant_lt_aleph0_of_finite_source p (tupleSubgroup_finite p hH.primary b)
      C.equiv.toAddMonoidHom hsucc hβ).le⟩

/-- **The room–kernel clause, odd case.** Let `G` and `H` be countable with
`(G, ā) ≤_{2α+1} (H, b̄)`. For every `β` in the active block `[ω·α, ω·α + ω)` and every tuple map
`g` with height floors at `β` and `β + 1`,
`dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)`. -/
theorem kernelRoomBudgetAt_of_bfRel_odd
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha beta : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b)
    (C : TupleIsoMap a b)
    (hbase : ω * alpha ≤ beta) (hcap : beta < ω * alpha + ω)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ beta))
    (hbeta : IsHeightFloorAt p C.equiv.toAddMonoidHom beta) :
    KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom beta hsucc hbeta := by
  obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega hbase hcap
  by_cases htarget : Set.Finite (pSocleAt p (ω * alpha + k) (G := G) : Set G)
  · exact kernelRoomBudgetAt_of_finite_targetSocle_block p h C hsucc hbeta htarget
  · exact kernelRoomBudgetAt_of_infinite_targetSocle p hG hH C _ hsucc hbeta htarget

/-- The odd condition at `α = 0` from its room–kernel clause. Given `(G, ā) ≤_1 (H, b̄)` and a
tuple map `g` satisfying the height clause, the room–kernel inequality for `g` at every `β < ω`
gives `AlgBFOddCond` at `0`; the length clause follows from the relation, and the Ulm clause
(below `ω·0 = 0`) is vacuous. The height floors in the room–kernel inequality are those read off
from the height clause of `g`. -/
theorem odd_zero_necessity_of_kernelRoom
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b)
    (C : TupleIsoMap a b)
    (heights : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) < ω * 0) ∨
      (ω * 0 ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * 0 + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (C.equiv x : G)))
    (hkernel : ∀ (β : Ordinal.{0}) (hβω : β < ω),
      KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
        (heightFloorAt_of_heights p C heights (Order.succ β)
          (by simpa using Order.succ_le_of_lt hβω))
        (heightFloorAt_of_heights p C heights β
          (by simpa using hβω.le))) :
    AlgBFOddCond p hG hH 0 a b :=
  ⟨{ iso := C
     lengths := Or.inr ⟨by simp, by simpa using length_min_omega_le_of_bfRel_one p hG hH h⟩
     ulm_below := fun β hβ ↦ by simp at hβ
     heights := heights
     kernel_room := fun β _ hβω ↦ hkernel β (by simpa using hβω) }⟩

/-- The odd condition at `α = 0` for countable groups from the room–kernel inequality at the
levels `β < ω` where `P_β(G)` is finite; at the other levels it holds by
`kernelRoomBudgetAt_of_infinite_targetSocle`. As in `odd_zero_necessity_of_kernelRoom`, the
inequality is for the given tuple map `g`, with the height floors read off from its height
clause. -/
theorem odd_zero_necessity_of_finiteTargetSocleKernelRoom
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b)
    (C : TupleIsoMap a b)
    (heights : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) < ω * 0) ∨
      (ω * 0 ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * 0 + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (C.equiv x : G)))
    (hfinite : ∀ (β : Ordinal.{0}) (hβω : β < ω),
      Set.Finite (pSocleAt p β (G := G) : Set G) →
      KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
        (heightFloorAt_of_heights p C heights (Order.succ β)
          (by simpa using Order.succ_le_of_lt hβω))
        (heightFloorAt_of_heights p C heights β
          (by simpa using hβω.le))) :
    AlgBFOddCond p hG hH 0 a b :=
  odd_zero_necessity_of_kernelRoom p hG hH h C heights fun β hβω ↦
    (em _).elim (hfinite β hβω) (kernelRoomBudgetAt_of_infinite_targetSocle p hG hH C β _ _)

/-- **Necessity, odd case at rank one.** For countable reduced `p`-groups,
`(G, ā) ≤_1 (H, b̄)` implies the odd condition `AlgBFOddCond` at `α = 0`.

The relation gives a tuple map `g` with `h(g x) ≥ min(h(x), ω)`. At each `β < ω`, the
room–kernel inequality holds by counting when `P_β(G)` is infinite, and by the selector-kernel
challenge when it is finite. -/
theorem odd_zero_necessity_of_bfRel_one
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    AlgBFOddCond p hG hH 0 a b := by
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_zero_of_bfRel_one p h
  refine odd_zero_necessity_of_finiteTargetSocleKernelRoom p hG hH h C (by simpa using heights)
    fun β hβω hfinite ↦ ?_
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβω
  exact kernelRoomBudgetAt_of_finite_targetSocle_nat p h C _ _ hfinite

/-! ### Ulm invariants -/

/-- The answer to a representative-and-root challenge. Let `C` be the tuple map of an answer `c`
to a challenge `d` of length `2m` whose first half consists of elements `x i ∈ P_lvl(H)` and
whose second half consists of roots, `d_i = p^k d_{m+i}`. If `p^k c_{m+i} ∈ G_lvl`, then the
answers `y i = c_i` lie in `P_lvl(G)`, and `C` sends each `ℤ/p`-combination of the `y i` to the
same combination of the `x i`. -/
private lemma exists_socle_response {lvl : Ordinal.{0}} {n m k : ℕ}
    {a : Fin n → G} {b : Fin n → H} {c : Fin (m + m) → G} {d : Fin (m + m) → H}
    (C : TupleIsoMap (Fin.append b d) (Fin.append a c))
    (x : Fin m → pSocleAt p lvl (G := H)) (hx : ∀ i, d (i.castAdd m) = x i)
    (hroot : ∀ i, p ^ k • d (Fin.natAdd m i) = d (i.castAdd m))
    (hc : ∀ i, p ^ k • c (Fin.natAdd m i) ∈ ulmSubgroup p lvl) :
    ∃ y : Fin m → pSocleAt p lvl (G := G),
      ∀ g : Fin m → ZMod p, ∃ s : tupleSubgroup (Fin.append a c),
        (s : G) = ((∑ j, g j • y j : pSocleAt p lvl) : G) ∧
        (C.equiv s : H) = ((∑ j, g j • x j : pSocleAt p lvl) : H) := by
  let responseGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (i.castAdd m), mem_tupleSubgroup_append a c _⟩
  let responseRootGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (Fin.natAdd m i), mem_tupleSubgroup_append a c _⟩
  let challengeGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨d (i.castAdd m), mem_tupleSubgroup_append b d _⟩
  let challengeRootGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨d (Fin.natAdd m i), mem_tupleSubgroup_append b d _⟩
  have hmap i : C.equiv (responseGen i) = challengeGen i :=
    Subtype.ext (tupleIsoMap_append_apply C (i.castAdd m))
  have hmapRoot i : C.equiv (responseRootGen i) = challengeRootGen i :=
    Subtype.ext (tupleIsoMap_append_apply C (Fin.natAdd m i))
  -- The answers satisfy the equations `c_i = p^k c_{m+i}` and `p c_i = 0` of the challenge.
  have hresponseEq i : responseGen i = p ^ k • responseRootGen i := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, hmapRoot i]
    exact Subtype.ext (hroot i).symm
  have hresponseOrder i : p • responseGen i = 0 := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, map_zero]
    refine Subtype.ext ?_
    change p • d (i.castAdd m) = 0
    rw [hx i]
    exact (x i).2.1
  have hresponseMem (i : Fin m) : c (i.castAdd m) ∈ ulmSubgroup p lvl := by
    rw [show c (i.castAdd m) = p ^ k • c (Fin.natAdd m i) from
      congrArg Subtype.val (hresponseEq i)]
    exact hc i
  let y : Fin m → pSocleAt p lvl (G := G) := fun i ↦
    ⟨c (i.castAdd m), congrArg Subtype.val (hresponseOrder i), hresponseMem i⟩
  -- Read `C` as a linear map on elements of order `p` to compare combinations.
  let responseSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append a c)) :=
    ⟨responseGen i, hresponseOrder i, by simp [ulmSubgroup_zero]⟩
  let challengeSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append b d)) :=
    ⟨challengeGen i,
      (by rw [← hmap i, ← map_nsmul, hresponseOrder i, map_zero] : p • challengeGen i = 0),
      by simp [ulmSubgroup_zero]⟩
  let includeResponse := pSocleZeroMap p (tupleSubgroup (Fin.append a c)).subtype
  let includeChallenge := pSocleZeroMap p (tupleSubgroup (Fin.append b d)).subtype
  let Φ := pSocleZeroMap p C.equiv.toAddMonoidHom
  have hΦ i : Φ (responseSocleGen i) = challengeSocleGen i := Subtype.ext (hmap i)
  have hincludeY i : includeResponse (responseSocleGen i) =
      pSocleRestriction p zero_le (y i) := rfl
  have hincludeX i : includeChallenge (challengeSocleGen i) =
      pSocleRestriction p zero_le (x i) := Subtype.ext (hx i)
  refine ⟨y, fun g ↦ ⟨(∑ j, g j • responseSocleGen j :), ?_, ?_⟩⟩
  · have : includeResponse (∑ j, g j • responseSocleGen j) =
        pSocleRestriction p zero_le (∑ j, g j • y j) := by
      simp only [map_sum, map_smul, hincludeY]
    exact congrArg Subtype.val this
  · have : includeChallenge (Φ (∑ j, g j • responseSocleGen j)) =
        pSocleRestriction p zero_le (∑ j, g j • x j) := by
      simp only [map_sum, map_smul, hΦ, hincludeX]
    exact congrArg Subtype.val this

/-- Independence passes to the answers. In the situation of `exists_socle_response`, if `C` has
a height floor at `lvl + 1` and the classes of the `x i` are independent in
`P_lvl(H)/P_{lvl+1}(H)`, then the classes of the `y i` are independent in
`P_lvl(G)/P_{lvl+1}(G)`: `C` sends a combination of the `y i` in `G_{lvl+1}` to the same
combination of the `x i`, which the floor keeps in `H_{lvl+1}`. -/
private lemma linearIndependent_ulmQuotient_of_response {lvl : Ordinal.{0}} {n m r : ℕ}
    {a : Fin n → G} {b : Fin n → H} {c : Fin r → G} {d : Fin r → H}
    (C : TupleIsoMap (Fin.append b d) (Fin.append a c))
    (hfloor : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ lvl))
    (x : Fin m → pSocleAt p lvl (G := H)) (y : Fin m → pSocleAt p lvl (G := G))
    (hsum : ∀ g : Fin m → ZMod p, ∃ s : tupleSubgroup (Fin.append a c),
      (s : G) = ((∑ j, g j • y j : pSocleAt p lvl) : G) ∧
      (C.equiv s : H) = ((∑ j, g j • x j : pSocleAt p lvl) : H))
    (hx : LinearIndependent (ZMod p) fun i ↦ (ulmDenSubmodule p lvl).mkQ (x i)) :
    LinearIndependent (ZMod p) fun i ↦ (ulmDenSubmodule p lvl).mkQ (y i) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦
    Fintype.linearIndependent_iff.mp hx g ?_ i
  obtain ⟨s, hsy, hsx⟩ := hsum g
  have hq : (ulmDenSubmodule p lvl).mkQ (∑ j, g j • y j) = 0 := by
    simpa only [map_sum, map_smul] using hg
  have hy := (Submodule.Quotient.mk_eq_zero (ulmDenSubmodule p lvl)).1 hq
  have hxs : ((∑ j, g j • x j : pSocleAt p _) : H) ∈ pSocleAt p (Order.succ lvl) :=
    ⟨(∑ j, g j • x j).2.1, hsx ▸ hfloor s (hsy ▸ hy.2)⟩
  have hxq : (ulmDenSubmodule p lvl).mkQ (∑ j, g j • x j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hxs
  simpa only [map_sum, map_smul] using hxq

/-- The representative-and-root challenge at a finite level `k`: a relation at rank two answers
elements `x` of `P_k(H)` by elements `y` of `P_k(G)`, through a tuple map with a height floor at
`k + 1` that sends every `ℤ/p`-combination of the `y` to the same combination of the `x`. -/
private lemma exists_nat_response {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) (x : Fin m → pSocleAt p (k : Ordinal.{0}) (G := H)) :
    ∃ (r : ℕ) (c : Fin r → G) (d : Fin r → H)
      (C : TupleIsoMap (Fin.append b d) (Fin.append a c))
      (y : Fin m → pSocleAt p (k : Ordinal.{0}) (G := G)),
      IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ (k : Ordinal.{0})) ∧
      ∀ g : Fin m → ZMod p, ∃ s : tupleSubgroup (Fin.append a c),
        (s : G) = ((∑ j, g j • y j : pSocleAt p (k : Ordinal.{0})) : G) ∧
        (C.equiv s : H) = ((∑ j, g j • x j : pSocleAt p (k : Ordinal.{0})) : H) := by
  choose z hz using fun i ↦ (mem_ulmSubgroup_nat_iff p k (x i : H)).mp (x i).2.2
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, hc⟩ := (bfRel_succ 1 n a b).mp
    (by rwa [show Order.succ (1 : Ordinal.{0}) = 2 by norm_num]) (m + m) d
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_zero_of_bfRel_one p
    ((bfRelReverse_iff_bfRel_swap 1 _ _ _).mp hc)
  obtain ⟨y, hy⟩ := exists_socle_response p C x (fun i ↦ Fin.append_left _ _ i)
    (fun i ↦ by simpa only [d, Fin.append_left, Fin.append_right] using hz i)
    fun i ↦ (mem_ulmSubgroup_nat_iff p k _).2 ⟨_, rfl⟩
  exact ⟨m + m, c, d, C, y, heightFloorAt_of_heights (α := 0) p C (by simpa using heights)
    _ (by simp [Order.succ_eq_add_one]), hy⟩

/-- **Ulm transfer at a finite level.** If `(G, ā) ≤_2 (H, b̄)` and `k < ω`, every finite
independent family in `P_k(H)/P_{k+1}(H)` has an independent counterpart of the same size in
`P_k(G)/P_{k+1}(G)`.

Representatives of the family are challenged together with `p^k`-th roots of them, so the
answers lie in `P_k(G)`. The relation at rank one left after the challenge gives a height floor
at `k + 1`, so a combination of the answers lies in `P_{k+1}(G)` only if the same combination
of the representatives lies in `P_{k+1}(H)`. -/
theorem exists_ulmQuotient_linearIndependent_response_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b)
    (v : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := H))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := G),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (ulmDenSubmodule p (k : Ordinal.{0})).mkQ_surjective (v i)
  obtain ⟨_, c, d, C, y, hfloor, hsum⟩ := exists_nat_response p h x
  exact ⟨_, linearIndependent_ulmQuotient_of_response p C hfloor x y hsum
    (by simpa only [hx] using hv)⟩

/-- **Ulm transfer in a block.** If `(G, ā) ≤_{2δ+2} (H, b̄)`, then for `β = ω·δ + k` every
finite independent family in `P_β(H)/P_{β+1}(H)` has an independent counterpart of the same size
in `P_β(G)/P_{β+1}(G)`.

The representatives are challenged together with roots in `H_{ω·δ}`. The relation at rank
`2δ + 1` left after the challenge gives the height floor at `β + 1`, and, read backwards at rank
`2δ`, the floors below `ω·δ` that keep the answers to the roots in `G_{ω·δ}`. -/
theorem exists_ulmQuotient_linearIndependent_response_block
    {delta : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * delta + 2) n a b)
    (v : Fin m → ulmQuotient p (ω * delta + k) (G := H))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → ulmQuotient p (ω * delta + k) (G := G),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (ulmDenSubmodule p (ω * delta + k)).mkQ_surjective (v i)
  choose z hzbase hz using fun i ↦
    (mem_ulmSubgroup_add_nat_iff p (ω * delta) k (x i : H)).mp (x i).2.2
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, hc⟩ := (bfRel_succ (2 * delta + 1) n a b).mp
    (by rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]) (m + m) d
  have hrev := (bfRelReverse_iff_bfRel_swap (2 * delta + 1) _ _ _).mp hc
  obtain ⟨C, hfloor⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_bfRel p hrev
  have hfloorSucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * delta + k)) := by
    apply hfloor
    simpa [Order.succ_eq_add_one, add_assoc] using
      (add_lt_add_iff_left (ω * delta)).2 (natCast_lt_omega0 (k + 1))
  obtain ⟨Cbase, hbaseFloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary
    p (bfRel_antitone le_self_add _ _ hrev)
  have hroot i : c (Fin.natAdd m i) ∈ ulmSubgroup p (ω * delta) := by
    rcases eq_or_ne delta 0 with rfl | hdelta
    · simp
    refine (mem_ulmSubgroup_limit_iff p (isSuccLimit_mul_left isSuccLimit_omega0
      (pos_iff_ne_zero.2 hdelta)) _).2 fun gamma hgamma ↦ ?_
    rw [← tupleIsoMap_append_apply Cbase]
    exact hbaseFloor gamma hgamma ⟨d (Fin.natAdd m i), mem_tupleSubgroup_append b d _⟩
      (by simpa only [d, Fin.append_right] using ulmSubgroup_antitone p hgamma.le (hzbase i))
  obtain ⟨y, hy⟩ := exists_socle_response p C x (fun i ↦ Fin.append_left _ _ i)
    (fun i ↦ by simpa only [d, Fin.append_left, Fin.append_right] using hz i)
    fun i ↦ (mem_ulmSubgroup_add_nat_iff p _ k _).2 ⟨_, hroot i, rfl⟩
  exact ⟨_, linearIndependent_ulmQuotient_of_response p C hfloorSucc x y hy
    (by simpa only [hx] using hv)⟩

/-- **Ulm comparison in a block.** If `G` and `H` are countable and `(G, ā) ≤_{2δ+2} (H, b̄)`,
then `f_H(ω·δ + k) ≤ f_G(ω·δ + k)` for every `k < ω`. -/
theorem ulmInvariant_block_le_of_bfRel
    [Countable G] [Countable H]
    {delta : Ordinal.{0}} {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * delta + 2) n a b) :
    ulmInvariant p (ω * delta + k) (G := H) ≤
      ulmInvariant p (ω * delta + k) (G := G) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (ulmDenSubmodule p (ω * delta + k)).mkQ_surjective).trans Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_ulmQuotient_linearIndependent_response_block p h v hv

/-- **The Ulm clause, odd case.** If `G` and `H` are countable and `(G, ā) ≤_{2α+1} (H, b̄)`,
then `f_G(β) = f_H(β)` for every `β < ω·α`. For `β` in the block of `ω·δ` with `δ < α`, the
relation at `2δ + 2` gives `f_H(β) ≤ f_G(β)`, and the relation at `2δ + 3` with an empty
challenge gives the reverse inequality. -/
theorem ulmInvariant_eq_belowBase_of_bfRel_odd
    [Countable G] [Countable H]
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b) :
    ∀ beta : Ordinal.{0}, beta < ω * alpha →
      ulmInvariant p beta (G := H) = ulmInvariant p beta (G := G) := by
  intro beta hbeta
  obtain ⟨delta, hdelta, r, hr, rfl⟩ := lt_mul_iff.mp hbeta
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  have htwoSucc : 2 * delta + 2 ≤ 2 * alpha :=
    (Ordinal.mul_succ 2 delta).symm.trans_le
      (mul_le_mul_right (Order.succ_le_of_lt hdelta) 2)
  exact le_antisymm
    (ulmInvariant_block_le_of_bfRel p (bfRel_antitone (htwoSucc.trans le_self_add) a b h))
    (ulmInvariant_block_le_of_bfRel p
      (bfRel_swap_of_succ (bfRel_antitone (Order.succ_le_succ htwoSucc) a b h)))

/-! ### The odd case -/

/-- **Necessity, odd case.** For countable reduced abelian `p`-groups,
`(G, ā) ≤_{2α+1} (H, b̄)` implies the odd condition `AlgBFOddCond p hG hH α a b`. The tuple map of
the height clause (`generatedHeightsDirectional_of_bfRel_odd`) is the one in the room–kernel
clause (`kernelRoomBudgetAt_of_bfRel_odd`); the length and Ulm clauses are
`odd_lengths_of_bfRel` and `ulmInvariant_eq_belowBase_of_bfRel_odd`. -/
theorem odd_necessity_of_bfRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 1) n a b) :
    AlgBFOddCond p hG hH alpha a b := by
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_of_bfRel_odd p hG hH h
  exact ⟨{
    iso := C
    lengths := odd_lengths_of_bfRel p hG hH h
    ulm_below := ulmInvariant_eq_belowBase_of_bfRel_odd p h
    heights := heights
    kernel_room := fun _ hbase hcap ↦ kernelRoomBudgetAt_of_bfRel_odd p hG hH h C hbase hcap
      (heightFloorAt_of_heights p C heights _ (Order.succ_le_of_lt hcap))
      (heightFloorAt_of_heights p C heights _ hcap.le) }⟩

/-! ### The even case -/

/-- **Hill transfer at a finite level.** If `(G, ā) ≤_2 (H, b̄)` and `k < ω`, every finite
independent family in the Hill space `P_k(H)/(P_k(H) ∩ (⟨b̄⟩ + H_{k+1}))` has an independent
counterpart of the same size in `P_k(G)/(P_k(G) ∩ (⟨ā⟩ + G_{k+1}))`.

The challenge is the one of `exists_ulmQuotient_linearIndependent_response_nat`. If a
combination of the answers is `e + t` with `e ∈ ⟨ā⟩` and `t ∈ G_{k+1}`, the tuple map of the
extended tuples sends `e` to `g⁻¹ e ∈ ⟨b̄⟩` and, by its height floor at `k + 1`, sends `t` into
`H_{k+1}`; so the same combination of the representatives lies in `⟨b̄⟩ + H_{k+1}`. -/
theorem exists_hillQuotient_linearIndependent_response_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) (C₀ : TupleIsoMap a b)
    (v : Fin m → hillQuotient p (tupleSubgroup b) (k : Ordinal.{0}))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → hillQuotient p (tupleSubgroup a) (k : Ordinal.{0}),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ_surjective (v i)
  obtain ⟨_, c, d, C, y, hfloor, hsum⟩ := exists_nat_response p h x
  refine ⟨fun i ↦ (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0})).mkQ (y i),
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ Fintype.linearIndependent_iff.mp hv g ?_ i⟩
  obtain ⟨s, hsy, hsx⟩ := hsum g
  have hq : (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0})).mkQ (∑ j, g j • y j) = 0 := by
    simpa only [map_sum, map_smul] using hg
  obtain ⟨e, he, t, ht, het : e + t = ((∑ j, g j • y j : pSocleAt p _) : G)⟩ :=
    AddSubgroup.mem_sup.mp ((Submodule.Quotient.mk_eq_zero
      (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0}))).1 hq).2
  let oldResponse : tupleSubgroup a := ⟨e, he⟩
  let oldResponseIn : tupleSubgroup (Fin.append a c) :=
    AddSubgroup.inclusion (tupleSubgroup_le_append_left a c) oldResponse
  have hhighImage : (C.equiv (s - oldResponseIn) : H) ∈
      ulmSubgroup p (Order.succ (k : Ordinal.{0})) := by
    refine hfloor _ ?_
    change (s : G) - e ∈ _
    rwa [hsy, ← het, add_sub_cancel_left]
  have hxsumDecomp : ((∑ j, g j • x j : pSocleAt p _) : H) =
      (C₀.symm.equiv oldResponse : H) + (C.equiv (s - oldResponseIn) : H) := by
    rw [C₀.symm.append_left_equiv_apply_eq C oldResponse, ← AddSubgroup.coe_add, ← map_add,
      _root_.add_sub_cancel, hsx]
  have hxq :
      (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ (∑ j, g j • x j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨(∑ j, g j • x j).2, AddSubgroup.mem_sup.mpr
      ⟨_, (C₀.symm.equiv oldResponse).2, _, hhighImage, hxsumDecomp.symm⟩⟩
  simpa only [map_sum, map_smul, hx] using hxq

/-- If `G` and `H` are countable and `(G, ā) ≤_2 (H, b̄)`, then `f_H(k) ≤ f_G(k)` for every
`k < ω`. -/
theorem ulmInvariant_nat_le_of_bfRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) (k : ℕ) :
    ulmInvariant p (k : Ordinal.{0}) (G := H) ≤
      ulmInvariant p (k : Ordinal.{0}) (G := G) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (ulmDenSubmodule p (k : Ordinal.{0})).mkQ_surjective).trans Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_ulmQuotient_linearIndependent_response_nat p h v hv

/-- **Hill domination at finite levels.** If `G` and `H` are countable and
`(G, ā) ≤_2 (H, b̄)`, then the Hill invariants satisfy `f_k(H, ⟨b̄⟩) ≤ f_k(G, ⟨ā⟩)` for every
`k < ω`. -/
theorem hillInvariant_nat_le_of_bfRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) (C : TupleIsoMap a b) (k : ℕ) :
    hillInvariant p (tupleSubgroup b) (k : Ordinal.{0}) ≤
      hillInvariant p (tupleSubgroup a) (k : Ordinal.{0}) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ_surjective).trans
    Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_hillQuotient_linearIndependent_response_nat p h C v hv

/-- The ambient half of the crossed window at `α = 0`: if `G` and `H` are countable and
`(G, ā) ≤_2 (H, b̄)`, then `f_H(β) ≤ f_G(β)` for every `β < ω`. -/
theorem even_zero_absolute_of_bfRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) :
    ∀ β : Ordinal.{0}, 0 ≤ β → β < ω →
      ulmInvariant p β (G := H) ≤ ulmInvariant p β (G := G) := by
  intro β _hzero hβ
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβ
  exact ulmInvariant_nat_le_of_bfRel_two p h k

/-!
The marked half of the crossed window of `AlgBFEvenStrongCond` is not necessary for the even
relation. Let `B = ⊕_ℕ ℤ/p²` and `A = B ⊕ ℤ/p`, with empty tuples. Then `(A, ∅) ≤_2 (B, ∅)`:
every finite challenge involves finitely many coordinates, and the extra element of order `p`
of `A` can be answered by `p` times an unused coordinate of `B`. But the Ulm invariant at `0`,
which is the marked-graded invariant for the empty mark, is `1` for `A` and `0` for `B`, so the
marked comparison fails at `0`. This is why the even condition `AlgBFEvenCond` uses Hill and
room comparisons instead. Over finite groups the example has no analogue, since a finite group
has no unused coordinates.
-/

/-- If `(G, ā) ≤_2 (H, b̄)`, then `(H, b̄) ≤_1 (G, ā)`: answer the empty challenge. -/
theorem swapped_bfRel_one_of_bfRel_two
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) :
    BFRel (G := H) (H := G) 1 n b a :=
  bfRel_swap_of_succ (by rwa [show Order.succ (1 : Ordinal.{0}) = 2 by norm_num])

/-- If `(G, ā) ≤_{2α+2} (H, b̄)`, then `(H, b̄) ≤_{2α+1} (G, ā)`: answer the empty challenge. -/
theorem swapped_bfRel_odd_of_bfRel_even
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 2) n a b) :
    BFRel (G := H) (H := G) (2 * alpha + 1) n b a :=
  bfRel_swap_of_succ
    (by rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two])

/-- The tuple maps of the odd conditions in the two orientations are inverse to each other,
since a tuple map is determined by the tuples. -/
theorem reverse_odd_iso_comp_forward_eq
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b)
    (D : AlgBFOddCondData p hH hG alpha b a)
    (x : tupleSubgroup b) :
    (D.iso.equiv (C.iso.equiv x) : H) = (x : H) :=
  (TupleIsoMap.equiv_apply_eq D.iso C.iso.symm _).trans
    (congrArg Subtype.val (C.iso.equiv.symm_apply_apply x))

/-- Reverse room domination at finite levels: the odd condition at `α = 0` for `(H, b̄)` and
`(G, ā)` gives `dim R_k(G, ⟨ā⟩) ≤ dim R_k(H, ⟨b̄⟩)` for `k < ω`, by dropping the kernel term of
its room–kernel inequality. -/
theorem roomInvariant_nat_le_of_reverse_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (D : AlgBFOddCondData p hH hG 0 b a) (k : ℕ) :
    roomInvariant p (tupleSubgroup a) (k : Ordinal.{0}) ≤
      roomInvariant p (tupleSubgroup b) (k : Ordinal.{0}) :=
  le_self_add.trans (D.kernel_room _ (by simp) (by simp))

/-- Reverse room domination in the active block: the odd condition at `α` for `(H, b̄)` and
`(G, ā)` gives `dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` for `β ∈ [ω·α, ω·α + ω)`, by dropping the
kernel term of its room–kernel inequality. -/
theorem roomInvariant_le_of_reverse_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha beta : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (D : AlgBFOddCondData p hH hG alpha b a)
    (hbase : ω * alpha ≤ beta) (hcap : beta < ω * alpha + ω) :
    roomInvariant p (tupleSubgroup a) beta ≤
      roomInvariant p (tupleSubgroup b) beta :=
  le_self_add.trans (D.kernel_room beta hbase hcap)

/-- Both cases of the length clause of the odd condition at `α` give
`λ_G ≥ min(λ_H, ω·α + ω)`. -/
theorem min_ulmLength_cap_le_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b) :
    min (ulmLength p (G := H) hH : Ordinal.{0}) (ω * alpha + ω) ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) :=
  C.lengths.elim (fun h ↦ (min_le_left _ _).trans_eq h.1.symm) (·.2)

/-- Both cases of the height clause of the odd condition at `α` give
`h(g x) ≥ min(h(x), ω·α + ω)` for every `x ∈ ⟨b̄⟩`. -/
theorem min_ulmHeight_cap_le_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b)
    (x : tupleSubgroup b) :
    min (ulmHeight p (x : H))
        ((ω * alpha + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ulmHeight p (C.iso.equiv x : G) :=
  (C.heights x).elim (fun h ↦ (min_le_left _ _).trans_eq h.1) (·.2)

/-- The crossed-window even condition `AlgBFEvenStrongCond` at `α = 0`, given its marked half.
If `G` and `H` are countable, `(G, ā) ≤_2 (H, b̄)`, and the marked-graded invariants of
`(G, ⟨ā⟩)` are at most those of `(H, ⟨b̄⟩)` at every level below `ω`, then the condition holds.

The relation at rank two gives rank one in both orientations (directly, and by an empty
challenge), hence the odd condition at `α = 0` in both orientations. Their length and height
clauses combine into the exact clauses of the even condition, and the ambient half of the window
is `even_zero_absolute_of_bfRel_two`. The marked half is a genuine hypothesis: it does not follow
from the relation (see the example above). -/
theorem evenStrong_zero_of_bfRel_two_of_markedWindow
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b)
    (hmarked : ∀ β : Ordinal.{0}, 0 ≤ β → β < ω →
      markedGradedInvariant p (tupleSubgroup a) β ≤
        markedGradedInvariant p (tupleSubgroup b) β) :
    AlgBFEvenStrongCond p hG hH 0 a b := by
  obtain ⟨C⟩ := odd_zero_necessity_of_bfRel_one p hG hH (bfRel_antitone (by norm_num) a b h)
  obtain ⟨D⟩ := odd_zero_necessity_of_bfRel_one p hH hG (swapped_bfRel_one_of_bfRel_two h)
  exact ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      absolute := by simpa using even_zero_absolute_of_bfRel_two p h
      marked := by simpa using hmarked }
    heights := fun x ↦ eq_and_lt_or_le_and_le_of_min_le
      (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
        simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
          min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x) }⟩

/-- **Necessity, even case at rank two.** For countable reduced `p`-groups,
`(G, ā) ≤_2 (H, b̄)` implies the even condition `AlgBFEvenCond` at `α = 0`.

Forward Hill domination is `hillInvariant_nat_le_of_bfRel_two`. The odd condition at `α = 0` in
the reverse orientation gives reverse room domination after its kernel term is dropped, and the
two odd conditions together give the length and height clauses. -/
theorem even_zero_of_bfRel_two
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 2 n a b) :
    AlgBFEvenCond p hG hH 0 a b := by
  obtain ⟨C⟩ := odd_zero_necessity_of_bfRel_one p hG hH (bfRel_antitone (by norm_num) a b h)
  obtain ⟨D⟩ := odd_zero_necessity_of_bfRel_one p hH hG (swapped_bfRel_one_of_bfRel_two h)
  refine ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      hill_forward := ?_
      room_reverse := ?_ }
    heights := fun x ↦ eq_and_lt_or_le_and_le_of_min_le
      (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
        simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
          min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x) }⟩
  · intro β _ hβ
    obtain ⟨k, rfl⟩ := lt_omega0.1 (show β < ω by simpa using hβ)
    exact hillInvariant_nat_le_of_bfRel_two p h C.iso k
  · intro β _ hβ
    obtain ⟨k, rfl⟩ := lt_omega0.1 (show β < ω by simpa using hβ)
    exact roomInvariant_nat_le_of_reverse_odd p hG hH D k

/-- **Necessity, even case.** For countable reduced abelian `p`-groups,
`(G, ā) ≤_{2α+2} (H, b̄)` implies the even condition `AlgBFEvenCond p hG hH α a b`.

The relation gives the odd condition at `α` in both orientations, and together these give the
length and height clauses; in particular `g` preserves heights below `ω·α + ω`. Reverse room
domination is the reversed room–kernel inequality with its kernel term dropped. Forward Hill
domination in the active block follows from the Ulm comparison
`ulmInvariant_block_le_of_bfRel` by the Ulm–Hill transfer
`ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le`, applied to `g`. -/
theorem even_necessity_of_bfRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel (2 * alpha + 2) n a b) :
    AlgBFEvenCond p hG hH alpha a b := by
  obtain ⟨C⟩ := odd_necessity_of_bfRel p hG hH
    (bfRel_antitone (by simp) a b h : BFRel (2 * alpha + 1) n a b)
  obtain ⟨D⟩ := odd_necessity_of_bfRel p hH hG (swapped_bfRel_odd_of_bfRel_even h)
  have hheights := fun x : tupleSubgroup b ↦
    eq_and_lt_or_le_and_le_of_min_le (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
      simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
        min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x)
  have hpres : IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom
      (ω * alpha + ω) := by
    intro gamma hgamma x
    rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
    rcases hheights x with h | h
    · exact iff_of_eq (congrArg (_ ≤ ·) h.1)
    · have hγ : (gamma : WithTop Ordinal.{0}) ≤ ↑(ω * alpha + ω) :=
        WithTop.coe_le_coe.mpr hgamma.le
      exact iff_of_true (hγ.trans h.1) (hγ.trans h.2)
  refine ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      hill_forward := ?_
      room_reverse := fun _ hbase hcap ↦ roomInvariant_le_of_reverse_odd p hG hH D hbase hcap }
    heights := hheights }⟩
  -- Hill domination at `β = ω·α + k`: `g` preserves heights up to `β + 2 < ω·α + ω`.
  intro beta hbase hcap
  obtain ⟨d, rfl⟩ := exists_add_of_le hbase
  obtain ⟨k, rfl⟩ := lt_omega0.1 ((add_lt_add_iff_left _).1 hcap)
  have hcapLimit : Order.IsSuccLimit (ω * alpha + ω) :=
    Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  have hsuccCap := hcapLimit.succ_lt hcap
  exact ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le p (G := H) (H := G)
    { A := tupleSubgroup b
      B := tupleSubgroup a
      hAfinite := tupleSubgroup_finite p hH.primary b
      hBfinite := tupleSubgroup_finite p hG.primary a
      e := C.iso.equiv
      hφ_at := hpres _ hcap
      hφ_succ := hpres _ hsuccCap
      hφ_succSucc := hpres _ (hcapLimit.succ_lt hsuccCap) }
    (ulmInvariant_block_le_of_bfRel p h)

/-! ### The limit case -/

/-- If `α` is a nonzero limit, `(G, ā) ≤_α (H, b̄)` and `λ_G < ω·α`, then `λ_G = λ_H`: choose
`δ < α` with `λ_G < ω·δ + ω` and use the length clause of the even condition at `δ`. -/
theorem ulmLength_eq_of_lt_limitBase
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b)
    (hshort : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) :
    (ulmLength p (G := G) hG : Ordinal.{0}) =
      (ulmLength p (G := H) hH : Ordinal.{0}) := by
  obtain ⟨delta, hdelta, r, hr, hlength⟩ := lt_mul_iff.mp hshort
  obtain ⟨E⟩ := even_necessity_of_bfRel p hG hH
    (bfRel_antitone (two_mul_add_two_lt halpha hdelta).le a b h)
  exact (E.lengths.resolve_right fun hl ↦
    hl.1.not_gt (hlength.trans_lt ((add_lt_add_iff_left _).2 hr))).1

/-- **The length clause, limit case.** If `α` is a nonzero limit and `(G, ā) ≤_α (H, b̄)`, then
either `λ_G = λ_H < ω·α` or `λ_G, λ_H ≥ ω·α`; the relation is symmetric, so
`ulmLength_eq_of_lt_limitBase` applies on both sides. -/
theorem limit_lengths_of_bfRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b) :
    ((ulmLength p (G := G) hG : Ordinal.{0}) =
        (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) ∨
    (ω * alpha ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * alpha ≤ (ulmLength p (G := H) hH : Ordinal.{0})) := by
  by_cases hGshort : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha
  · exact .inl ⟨ulmLength_eq_of_lt_limitBase p hG hH halpha h hGshort, hGshort⟩
  refine .inr ⟨le_of_not_gt hGshort, le_of_not_gt fun hHshort ↦ hGshort ?_⟩
  rwa [← ulmLength_eq_of_lt_limitBase p hH hG halpha
    (bfRel_symm_of_isSuccLimit halpha a b h) hHshort]

/-- **The Ulm clause, limit case.** If `G` and `H` are countable, `α` is a nonzero limit and
`(G, ā) ≤_α (H, b̄)`, then `f_G(β) = f_H(β)` for every `β < ω·α`: each such `β` lies in the block
of some `ω·δ` with `2δ + 2 < α`, and the relation is symmetric. -/
theorem ulmInvariant_eq_belowBase_of_bfRel_limit
    [Countable G] [Countable H]
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b) :
    ∀ beta : Ordinal.{0}, beta < ω * alpha →
      ulmInvariant p beta (G := H) = ulmInvariant p beta (G := G) := by
  intro beta hbeta
  obtain ⟨delta, hdelta, r, hr, rfl⟩ := lt_mul_iff.mp hbeta
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  have hrank := (two_mul_add_two_lt halpha hdelta).le
  exact le_antisymm (ulmInvariant_block_le_of_bfRel p (bfRel_antitone hrank a b h))
    (ulmInvariant_block_le_of_bfRel p
      (bfRel_antitone hrank b a (bfRel_symm_of_isSuccLimit halpha a b h)))

omit [Fact p.Prime] in
/-- If `α` is a nonzero limit and `(G, ā) ≤_α (H, b̄)`, some tuple map `g` preserves heights
below `ω·α`: for `γ < ω·α`, `x ∈ H_γ` if and only if `g x ∈ G_γ`. The relation at `α = 2α`,
read backwards in both orientations, gives height floors below `ω·α` for `g` and for a tuple map
in the opposite direction, which is `g⁻¹`. -/
theorem exists_tupleIsoMap_heightPresBelow_limit
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b) :
    ∃ C : TupleIsoMap a b,
      IsHeightPresBelowOn p C.equiv.toAddMonoidHom (ω * alpha) := by
  have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
  have hswap := bfRel_symm_of_isSuccLimit halpha a b h
  obtain ⟨R, hR⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary p
    (by rwa [h2] : BFRel (2 * alpha) n a b)
  obtain ⟨C, hC⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_bfRel_evenBoundary p
    (by rwa [h2] : BFRel (G := H) (H := G) (2 * alpha) n b a)
  refine ⟨C, fun gamma hgamma x ↦ ⟨hC gamma hgamma x, fun hx ↦ ?_⟩⟩
  simpa [TupleIsoMap.equiv_apply_eq R C.symm] using hR gamma hgamma (C.equiv x) hx

/-- **The height clause, limit case.** If `α` is a nonzero limit and `(G, ā) ≤_α (H, b̄)`, some
tuple map `g` satisfies, for every `x ∈ ⟨b̄⟩`, either `h(x) = h(g x) < ω·α` or
`h(x), h(g x) ≥ ω·α`. -/
theorem limit_heights_of_bfRel
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b) :
    ∃ C : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) <
          ((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (x : H) ∧
        ((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (C.equiv x : G)) := by
  obtain ⟨C, hpres⟩ := exists_tupleIsoMap_heightPresBelow_limit p halpha h
  exact ⟨C, heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩) C hpres⟩

/-- **Necessity, limit case.** For countable reduced abelian `p`-groups and a nonzero limit `α`,
`(G, ā) ≤_α (H, b̄)` implies the limit condition `AlgBFLimitCond p hG hH α a b`. -/
theorem limit_necessity_of_bfRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel alpha n a b) :
    AlgBFLimitCond p hG hH alpha a b := by
  obtain ⟨C, heights⟩ := limit_heights_of_bfRel p hG hH halpha h
  exact ⟨{
    iso := C
    lengths := limit_lengths_of_bfRel p hG hH halpha h
    ulm_below := ulmInvariant_eq_belowBase_of_bfRel_limit p halpha h
    heights := heights }⟩

/-! ### Finite groups -/

/-- An enumeration of a finite group generates the whole group. -/
theorem tupleSubgroup_equivFin_symm_eq_top [Fintype H] :
    tupleSubgroup ((Fintype.equivFin H).symm : Fin (Fintype.card H) → H) = ⊤ :=
  top_unique fun x _ ↦ AddSubgroup.subset_closure ⟨Fintype.equivFin H x, by simp⟩

omit [Fact p.Prime] in
/-- If `H` is finite and `(G, ā) ≤_1 (H, b̄)`, there is an injective, height-nondecreasing
homomorphism `f : H → G` extending the tuple map `g : ⟨b̄⟩ → ⟨ā⟩`.

Challenge with an enumeration of `H`. The tuple map of the extended tuples is an isomorphism
from a subgroup containing all of `H` onto a subgroup of `G`, and it extends `g`. A homomorphism
never lowers heights. -/
theorem exists_finiteSource_embedding_of_bfRel_one
    [Fintype H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    ∃ (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
      (C : TupleIsoMap a b),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
        ∀ x : tupleSubgroup b,
          (f ⟨(x : H), trivial⟩ : G) = (C.equiv x : G) := by
  let enumH : Fin (Fintype.card H) → H := (Fintype.equivFin H).symm
  obtain ⟨c, ⟨C'⟩⟩ :=
    exists_finiteTuple_baseResponse_of_bfRel (by norm_num) h enumH
  have htop_le : (⊤ : AddSubgroup H) ≤ tupleSubgroup (Fin.append b enumH) := fun x _ ↦
    AddSubgroup.subset_closure ⟨Fin.natAdd n (Fintype.equivFin H x), by simp [enumH]⟩
  let toTopH : H →+ (⊤ : AddSubgroup H) := (AddMonoidHom.id H).codRestrict ⊤ fun _ ↦ trivial
  let inclusion : (⊤ : AddSubgroup H) →+
      tupleSubgroup (Fin.append b enumH) :=
    AddSubgroup.inclusion htop_le
  let fAmbient : H →+ G :=
    (tupleSubgroup (Fin.append a c)).subtype.comp
      (C'.equiv.toAddMonoidHom.comp (inclusion.comp toTopH))
  have hfAmbient : Function.Injective fAmbient :=
    Subtype.val_injective.comp <| C'.equiv.injective.comp <|
      (AddSubgroup.inclusion_injective htop_le).comp fun _ _ ↦ congrArg Subtype.val
  let f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G) :=
    (fAmbient.comp (⊤ : AddSubgroup H).subtype).codRestrict
      (⊤ : AddSubgroup G) (fun _ ↦ trivial)
  let fMarked : tupleSubgroup b →+ G :=
    fAmbient.comp (tupleSubgroup b).subtype
  have hfMarked : Function.Injective fMarked := fun _ _ hxy ↦ Subtype.ext (hfAmbient hxy)
  have hgen : ∀ i : Fin n,
      fMarked ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ = a i := fun i ↦ by
    have hm := congrArg Subtype.val (C'.map_gen (i.castAdd (Fintype.card H)))
    simp at hm
    exact hm
  exact ⟨f, TupleIsoMap.ofInjectiveOnGenerators fMarked hfMarked hgen,
    fun _ _ hxy ↦ Subtype.ext <| hfAmbient <| by
      have h := congrArg Subtype.val hxy
      exact h,
    fun γ x hx ↦ map_ulmSubgroup_le p fAmbient γ ⟨(x : H), hx, rfl⟩,
    fun x ↦ (TupleIsoMap.ofInjectiveOnGenerators_apply fMarked hfMarked hgen x).symm⟩

omit [Fact p.Prime] in
/-- The embedding of `exists_finiteSource_embedding_of_bfRel_one` from a relation at any rank
`α ≥ 1`. -/
theorem exists_finiteSource_embedding_of_bfRel
    [Fintype H]
    {α : Ordinal.{0}} (hα : 1 ≤ α)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel α n a b) :
    ∃ (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
      (C : TupleIsoMap a b),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
        ∀ x : tupleSubgroup b,
          (f ⟨(x : H), trivial⟩ : G) = (C.equiv x : G) :=
  exists_finiteSource_embedding_of_bfRel_one p (bfRel_antitone hα a b h)

omit [Fact p.Prime] in
/-- An injective, height-nondecreasing homomorphism `f : H → G` gives `λ_H ≤ λ_G`. -/
theorem ulmLength_le_of_wholeSource_embedding
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
    (hf : Function.Injective f) (hfloor : IsHeightFloorOn p f) :
    (ulmLength p (G := H) hH : Ordinal.{0}) ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) := by
  apply csInf_le'
  refine le_bot_iff.mp fun x hx ↦ AddSubgroup.mem_bot.2 <| congrArg Subtype.val <|
    hf (a₁ := ⟨x, trivial⟩) (a₂ := 0) (Subtype.ext ?_)
  simpa [ulmLength.at_ulmLength (p := p) (hred := hG)] using
    hfloor (ulmLength p (G := G) hG) ⟨x, trivial⟩ hx

omit [Fact p.Prime] in
/-- A finite reduced `p`-group has finite Ulm length: `λ_H < ω`. -/
theorem ulmLength_lt_omega_of_finite
    [Finite H] (hH : IsReducedPGroup p H) :
    (ulmLength p (G := H) hH : Ordinal.{0}) < ω := by
  obtain ⟨N, hN⟩ := FiniteEmbedding.exists_ulmSubgroup_nat_eq_bot p hH.primary
  exact lt_of_le_of_lt (csInf_le' hN) (natCast_lt_omega0 N)

/-- **Room–kernel inequality for finite groups.** If `G` and `H` are finite and
`(G, ā) ≤_1 (H, b̄)`, some tuple map `g` is height nondecreasing and satisfies
`dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)` at every ordinal `β`. This is
`FiniteEmbedding.kernelRoomBudget_of_finite_embedding` applied to the embedding of
`exists_finiteSource_embedding_of_bfRel_one`. -/
theorem exists_kernelRoomBudget_of_finite_bfRel_one
    [Fintype G] [Fintype H]
    (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    ∃ (C : TupleIsoMap a b) (hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom),
      ∀ β : Ordinal.{0},
        KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
          (hfloor (Order.succ β)) (hfloor β) := by
  obtain ⟨f, C, hf, hffloor, hext⟩ :=
    exists_finiteSource_embedding_of_bfRel_one p h
  have hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom := fun γ x hx ↦ by
    simpa [← hext] using hffloor γ ⟨(x : H), trivial⟩ hx
  exact ⟨C, hfloor, FiniteEmbedding.kernelRoomBudget_of_finite_embedding p hH (tupleSubgroup b)
    (tupleSubgroup a) C.equiv.toAddMonoidHom C.equiv.surjective hfloor f hf hffloor hext⟩

/-- The room–kernel inequality of `exists_kernelRoomBudget_of_finite_bfRel_one` from a relation
at any rank `α ≥ 1`. -/
theorem exists_kernelRoomBudget_of_finite_bfRel
    [Fintype G] [Fintype H]
    (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} (hα : 1 ≤ α)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel α n a b) :
    ∃ (C : TupleIsoMap a b) (hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom),
      ∀ β : Ordinal.{0},
        KernelRoom.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
          (hfloor (Order.succ β)) (hfloor β) :=
  exists_kernelRoomBudget_of_finite_bfRel_one p hH (bfRel_antitone hα a b h)

/-- **Necessity, odd case at rank one, for finite groups.** If `G` and `H` are finite reduced
`p`-groups, then `(G, ā) ≤_1 (H, b̄)` implies the odd condition `AlgBFOddCond` at `α = 0`.

The embedding `H → G` of `exists_finiteSource_embedding_of_bfRel_one` gives `λ_H ≤ λ_G` and the
height clause, and the room–kernel clause is `exists_kernelRoomBudget_of_finite_bfRel_one`; the
Ulm clause (below `ω·0 = 0`) is vacuous. -/
theorem odd_zero_necessity_of_finite_bfRel_one
    [Fintype G] [Fintype H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel 1 n a b) :
    AlgBFOddCond p hG hH 0 a b := by
  obtain ⟨f, -, hf, hffloor, -⟩ := exists_finiteSource_embedding_of_bfRel_one p h
  obtain ⟨C, hfloor, hbudget⟩ := exists_kernelRoomBudget_of_finite_bfRel_one p hH h
  exact ⟨{
    iso := C
    lengths := .inr ⟨by simp,
      min_le_of_left_le (ulmLength_le_of_wholeSource_embedding p hG hH f hf hffloor)⟩
    ulm_below := fun β hβ ↦ by simp at hβ
    heights := fun x ↦ .inr ⟨by simp, min_le_of_left_le
      (iSup₂_le fun γ hx ↦ coe_le_ulmHeight_of_mem p _ γ (hfloor γ x hx))⟩
    kernel_room := fun β _ _ ↦ hbudget β }⟩

end AlgBFNecessity
