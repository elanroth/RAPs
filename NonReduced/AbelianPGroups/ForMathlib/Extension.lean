/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.ForMathlib.Divisible
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending homomorphisms into divisible groups; injective linear maps; independent sequences

The file also holds linear maps hitting prescribed values (section `Hit`).

General facts, with no `p`-group in sight. Candidates for Mathlib, which has the pieces
(`LinearPMap.sup`, `Module.Baer.extension_property`, `LinearMap.exists_extend`,
`nonempty_linearEquiv_of_rank_eq`, `rank_le_iff_exists_linearMap`) but not these composites.

## Main results
* `exists_addMonoidHom_extend_of_agree` : two homomorphisms into a divisible group that agree
  on the intersection of their domains have a common extension to the whole group.
* `exists_linearMap_extend_of_rank_le` : an injective linear map from a finite-dimensional
  subspace extends to an injective linear map of the whole space when the dimensions allow it,
  and to a bijective one when they are equal; `exists_addMonoidHom_extend_of_rank_le` is its
  form for `ZMod p`-modules with a finite subgroup.
* `linearIndependent_of_notMem_span_Iio` : a sequence with each term outside the span of the
  earlier ones is linearly independent.
* `exists_mem_notMem_span_of_infinite` : over a finite field an infinite set is not inside the
  span of a finite set.
* `exists_linearIndepOn_adapted` : a decreasing chain of subspaces ending in `0` has an
  independent set `B` with `B ∩ W j` spanning `W j` for every `j`.
* `exists_linearMap_hit`, `exists_addMonoidHom_hit` : over a finite field (`ZMod p` for the
  second), some linear map sends an element of each infinite set `W m` to a prescribed `e m`.
-/

universe u

open Cardinal

namespace AbelianPGroups

section General

/-- **Gluing and extending into a divisible group.** Two homomorphisms `f₁ : H₁ →+ T`,
`f₂ : H₂ →+ T` into a divisible group `T` that agree on `H₁ ⊓ H₂` have a common extension
`G →+ T` (`LinearPMap.sup` over `ℤ`, then Baer's criterion, `Module.Baer.of_divisible`). -/
theorem exists_addMonoidHom_extend_of_agree {G T : Type u} [AddCommGroup G] [AddCommGroup T]
    [DivisibleBy T ℤ] (H₁ H₂ : AddSubgroup G) (f₁ : H₁ →+ T) (f₂ : H₂ →+ T)
    (h : ∀ (x : H₁) (y : H₂), (x : G) = y → f₁ x = f₂ y) :
    ∃ f : G →+ T, (∀ x : H₁, f x = f₁ x) ∧ ∀ x : H₂, f x = f₂ x := by
  let P₁ : G →ₗ.[ℤ] T := ⟨AddSubgroup.toIntSubmodule H₁, f₁.toIntLinearMap⟩
  let P₂ : G →ₗ.[ℤ] T := ⟨AddSubgroup.toIntSubmodule H₂, f₂.toIntLinearMap⟩
  have h' : ∀ (x : P₁.domain) (y : P₂.domain), (x : G) = y → P₁ x = P₂ y :=
    fun x y hxy => h ⟨x, x.2⟩ ⟨y, y.2⟩ hxy
  let P := P₁.sup P₂ h'
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible T).extension_property P.domain.subtype
    Subtype.val_injective P.toFun
  have hFP : ∀ z : P.domain, F z = P z := fun z => LinearMap.congr_fun hF z
  have h1 := P₁.left_le_sup P₂ h'
  have h2 := P₁.right_le_sup P₂ h'
  refine ⟨F.toAddMonoidHom, fun x => ?_, fun y => ?_⟩
  · exact (hFP ⟨x, h1.1 x.2⟩).trans (h1.2 (x := ⟨x, x.2⟩) rfl).symm
  · exact (hFP ⟨y, h2.1 y.2⟩).trans (h2.2 (x := ⟨y, y.2⟩) rfl).symm

/-- **Extending an injective linear map from a finite-dimensional subspace.** If
`dim V ≤ dim V'`, an injective `f : W →ₗ V'` (`W ≤ V` finite-dimensional) extends to an
injective `L : V →ₗ V'`; if `dim V = dim V'`, the extension can be taken bijective. Proof:
`V = W ⊕ C`, `V' = f(W) ⊕ C'`, and `dim C ≤ dim C'` (resp. `=`) by cancelling the finite
`dim W` (no subtraction of cardinals). -/
theorem exists_linearMap_extend_of_rank_le {K : Type*} {V V' : Type u} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup V'] [Module K V'] (W : Submodule K V)
    (hW : Module.rank K W < ℵ₀) (f : W →ₗ[K] V') (hf : Function.Injective f)
    (h : Module.rank K V ≤ Module.rank K V') :
    ∃ L : V →ₗ[K] V', Function.Injective L ∧ (∀ w : W, L w = f w) ∧
      (Module.rank K V = Module.rank K V' → Function.Surjective L) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let fW : W ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hrW : Module.rank K (LinearMap.range f) = Module.rank K W := fW.rank_eq.symm
  have hV : Module.rank K V = Module.rank K C + Module.rank K W := by
    rw [← (Submodule.prodEquivOfIsCompl W C hC).rank_eq, rank_prod', add_comm]
  have hV' : Module.rank K V' = Module.rank K C' + Module.rank K W := by
    rw [← (Submodule.prodEquivOfIsCompl _ C' hC').rank_eq, rank_prod', hrW, add_comm]
  obtain ⟨j, hj, hjs⟩ : ∃ j : C →ₗ[K] C', Function.Injective j ∧
      (Module.rank K V = Module.rank K V' → Function.Surjective j) := by
    by_cases heq : Module.rank K V = Module.rank K V'
    · rw [hV, hV'] at heq
      obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq
        ((Cardinal.add_right_inj_of_lt_aleph0 hW).1 heq)
      exact ⟨e.toLinearMap, e.injective, fun _ => e.surjective⟩
    · rw [hV, hV'] at h
      obtain ⟨j, hj⟩ := rank_le_iff_exists_linearMap.1
        ((Cardinal.add_le_add_iff_of_lt_aleph0 hW).1 h)
      exact ⟨j, hj, fun h' => absurd h' heq⟩
  let e := Submodule.prodEquivOfIsCompl W C hC
  let e' := Submodule.prodEquivOfIsCompl _ C' hC'
  let L : V →ₗ[K] V' := e'.toLinearMap ∘ₗ (fW.toLinearMap.prodMap j) ∘ₗ e.symm.toLinearMap
  have hL : ⇑L = e' ∘ Prod.map fW j ∘ e.symm := rfl
  refine ⟨L, ?_, fun w => ?_, fun heq => ?_⟩
  · rw [hL]
    exact e'.injective.comp ((Prod.map_injective.2 ⟨fW.injective, hj⟩).comp e.symm.injective)
  · rw [hL]
    simp only [Function.comp_apply, e, Submodule.prodEquivOfIsCompl_symm_apply_left,
      Prod.map_apply, map_zero, fW]
    rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero,
      LinearEquiv.ofInjective_apply]
  · rw [hL]
    exact e'.surjective.comp
      ((Prod.map_surjective.2 ⟨fW.surjective, hjs heq⟩).comp e.symm.surjective)

/-- The `AddMonoidHom` form of `exists_linearMap_extend_of_rank_le` for `ZMod p`-modules
(`p` prime), with a finite subgroup `W` in place of a finite-dimensional subspace. The module
structures are arguments, so the lemma applies to structures put on locally
(`AddCommGroup.zmodModule`). -/
theorem exists_addMonoidHom_extend_of_rank_le {p : ℕ} [Fact p.Prime] {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module (ZMod p) X] [Module (ZMod p) Y]
    (W : AddSubgroup X) [Finite W] (f : W →+ Y) (hf : Function.Injective f)
    (h : Module.rank (ZMod p) X ≤ Module.rank (ZMod p) Y) :
    ∃ L : X →+ Y, Function.Injective L ∧ (∀ w : W, L w = f w) ∧
      (Module.rank (ZMod p) X = Module.rank (ZMod p) Y → Function.Surjective L) := by
  let W' : Submodule (ZMod p) X := AddSubgroup.toZModSubmodule p W
  let f' : W' →ₗ[ZMod p] Y := AddMonoidHom.toZModLinearMap p (show W' →+ Y from f)
  have : Finite W' := ‹Finite W›
  have hW : Module.rank (ZMod p) W' < ℵ₀ :=
    (rank_le_card (ZMod p) W').trans_lt (Cardinal.lt_aleph0_of_finite W')
  obtain ⟨L, hLi, hLf, hLs⟩ := exists_linearMap_extend_of_rank_le W' hW f' hf h
  exact ⟨L.toAddMonoidHom, hLi, fun w => hLf w, hLs⟩

end General

/-! ### Independent sets spanning each step of a chain -/

section ChainSpan

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A decreasing chain of subspaces `W 0 ⊇ W 1 ⊇ ⋯` with `W n = 0` has a linearly independent
set `B` such that `B ∩ W j` spans `W j` for every `j`. -/
theorem exists_linearIndepOn_adapted (W : ℕ → Submodule K V) (hW : Antitone W) (n : ℕ)
    (hn : W n = ⊥) :
    ∃ B : Set V, LinearIndepOn K id B ∧ ∀ j, (W j : Set V) ⊆ Submodule.span K (B ∩ W j) := by
  have key : ∀ m, ∃ B : Set V, B ⊆ W (n - m) ∧ LinearIndepOn K id B ∧
      ∀ j, n - m ≤ j → (W j : Set V) ⊆ Submodule.span K (B ∩ W j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, Set.empty_subset _, linearIndepOn_empty K id, fun j hj => ?_⟩
      simp [le_bot_iff.1 (hn ▸ hW (by omega) : W j ≤ ⊥)]
    | succ m ih =>
      obtain ⟨B, hBW, hBi, hBs⟩ := ih
      have hsub : B ⊆ W (n - (m + 1)) := hBW.trans (hW (by omega))
      obtain ⟨B', hB'W, hBB', hspan, hB'i⟩ := exists_linearIndepOn_id_extension hBi hsub
      refine ⟨B', hB'W, hB'i, fun j hj => ?_⟩
      by_cases hj' : n - m ≤ j
      · exact (hBs j hj').trans (Submodule.span_mono (Set.inter_subset_inter_left _ hBB'))
      · obtain rfl : j = n - (m + 1) := by omega
        rwa [Set.inter_eq_left.2 hB'W]
  obtain ⟨B, -, hBi, hBs⟩ := key n
  exact ⟨B, hBi, fun j => hBs j (by omega)⟩

end ChainSpan

/-! ### Linear maps hitting prescribed values -/

section Hit

private theorem Iio_add_one_eq_insert (m : ℕ) : Set.Iio (m + 1) = insert m (Set.Iio m) := by
  ext i; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega

/-- A strictly growing independent sequence: if each `t m ∉ span (t '' Iio m)`, the family is
linearly independent. -/
theorem linearIndependent_of_notMem_span_Iio {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (t : ℕ → V) (h : ∀ m, t m ∉ Submodule.span K (t '' Set.Iio m)) :
    LinearIndependent K t := by
  have hm : ∀ m, LinearIndepOn K t (Set.Iio m) := by
    intro m
    induction m with
    | zero => simp [Set.Iio, LinearIndepOn]
    | succ m ih =>
      rw [Iio_add_one_eq_insert, linearIndepOn_insert (by simp)]
      exact ⟨ih, h m⟩
  have hd : Directed (· ⊆ ·) fun m : ℕ => Set.Iio m := fun a b =>
    ⟨max a b, Set.Iio_subset_Iio (le_max_left a b), Set.Iio_subset_Iio (le_max_right a b)⟩
  have := linearIndepOn_iUnion_of_directed hd hm
  rwa [Set.iUnion_Iio, linearIndepOn_univ_iff] at this

/-- Over a finite field, an infinite set is not contained in the span of a finite set. -/
theorem exists_mem_notMem_span_of_infinite {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] {W : Set V} (hW : W.Infinite) (s : Finset V) :
    ∃ v ∈ W, v ∉ Submodule.span K (s : Set V) := by
  by_contra! hcon
  have : Module.Finite K (Submodule.span K (s : Set V)) :=
    Module.Finite.span_of_finite _ s.finite_toSet
  have hfin : Finite (Submodule.span K (s : Set V)) := Module.finite_of_finite K
  exact hW ((Set.toFinite (Set.range ((↑) : Submodule.span K (s : Set V) → V))).subset
    fun v hv => ⟨⟨v, hcon v hv⟩, rfl⟩)

/-- **Hitting prescribed values from prescribed infinite sets.** In vector spaces over a finite
field, given infinite sets `W m` and targets `e m`, some linear map sends an element of each
`W m` to `e m`. -/
theorem exists_linearMap_hit {K V E : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] (W : ℕ → Set V) (hW : ∀ m, (W m).Infinite) (e : ℕ → E) :
    ∃ f : V →ₗ[K] E, ∀ m, ∃ v ∈ W m, f v = e m := by
  classical
  choose next hnext using fun m (s : Finset V) =>
    exists_mem_notMem_span_of_infinite (K := K) (hW m) s
  obtain ⟨aux, haux0, hauxS⟩ : ∃ aux : ℕ → Finset V, aux 0 = ∅ ∧
      ∀ m, aux (m + 1) = insert (next m (aux m)) (aux m) :=
    ⟨fun m => Nat.rec ∅ (fun m s => insert (next m s) s) m, rfl, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → V, ∀ m, t m = next m (aux m) := ⟨_, fun _ => rfl⟩
  have haux : ∀ m, ((aux m : Finset V) : Set V) = t '' Set.Iio m := by
    intro m
    induction m with
    | zero => simp [haux0]
    | succ m ih =>
      rw [hauxS, Finset.coe_insert, ih, Iio_add_one_eq_insert, Set.image_insert_eq, ht]
  have hli : LinearIndependent K t :=
    linearIndependent_of_notMem_span_Iio t fun m => by
      have h := (hnext m (aux m)).2
      rwa [haux m, ← ht] at h
  let f0 : Submodule.span K (Set.range t) →ₗ[K] E :=
    Finsupp.linearCombination K e ∘ₗ hli.repr
  obtain ⟨f1, hf1⟩ := LinearMap.exists_extend f0
  refine ⟨f1, fun m => ⟨t m, ht m ▸ (hnext m (aux m)).1, ?_⟩⟩
  let x : Submodule.span K (Set.range t) := ⟨t m, Submodule.subset_span ⟨m, rfl⟩⟩
  calc f1 (t m) = (f1 ∘ₗ (Submodule.span K (Set.range t)).subtype) x := rfl
    _ = f0 x := by rw [hf1]
    _ = e m := by
      simp only [f0, LinearMap.comp_apply, hli.repr_eq_single m x rfl,
        Finsupp.linearCombination_single, one_smul]

/-- `exists_linearMap_hit` for `ZMod p`-structures given as arguments (so it applies to
structures put on locally with `AddCommGroup.zmodModule`). -/
theorem exists_addMonoidHom_hit {p : ℕ} [Fact p.Prime] {V E : Type u} [AddCommGroup V]
    [AddCommGroup E]
    (_ : Module (ZMod p) V) (_ : Module (ZMod p) E) (W : ℕ → Set V) (hW : ∀ m, (W m).Infinite)
    (e : ℕ → E) : ∃ f : V →+ E, ∀ m, ∃ v ∈ W m, f v = e m := by
  obtain ⟨f, hf⟩ := exists_linearMap_hit (K := ZMod p) W hW e
  exact ⟨f.toAddMonoidHom, hf⟩

end Hit

end AbelianPGroups
