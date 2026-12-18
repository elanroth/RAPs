/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# One dimension function for every subquotient

Every invariant of the library (dimension of a socle `P_β`, Ulm invariant `P_β / P_{β+1}`, Hill
invariant, room, jump space, kernel of the induced map) is the `𝔽_p`-dimension of a subquotient
`A / B` of the ambient group `G` with `B ≤ A` and `pA ≤ B`. We define one function for all of them:

`fpDim p A B = dim_{𝔽_p} A / ((A ⊓ B) ⊔ pA)`,

a cardinal. When `pA ≤ B` this is `dim_{𝔽_p} A / (A ⊓ B)` (`fpDen_eq_of_mulP_le`), which is the
intended value; in general it is the dimension of `(A/(A ⊓ B)) ⊗ ℤ/p`, so the function is total
without a junk value. Each invariant proves its `pA ≤ B` once.

The quotient type is the plain `def` `FpQuot p A B` (not reducible) carrying its own
`Module (ZMod p)` instance built from `QuotientAddGroup.zmodModule`. No `Module (ZMod p)` instance
is ever put on `G`, on a subgroup of `G`, or on a quotient of `G` reached by unfolding, so no
`Module (ZMod p)` instance diamond can arise.

Values: `Cardinal.{u}` for `G : Type u`. Dimensions are never subtracted, and never coerced to `ℕ`
except under a finiteness hypothesis.

## Main definitions
* `AbelianPGroups.fpDen p A B : AddSubgroup A`, `AbelianPGroups.FpQuot p A B`
* `AbelianPGroups.fpDim p A B : Cardinal`

## Main results
* `fpDen_eq_of_mulP_le` : when `pA ≤ B` the denominator is `A ⊓ B` (read inside `A`).
* `fpDim_eq_zero_iff` : for `p` prime and `pA ≤ B`, `fpDim p A B = 0 ↔ A ≤ B`.
* `fpDim_of_le` : `A ≤ B → fpDim p A B = 0`.
* `fpDim_eq_rank_of_addEquiv` : any additive isomorphism `FpQuot p A B ≃+ V` onto a
  `ZMod p`-module computes `fpDim` (the universal transport tool; additive maps between
  `ZMod p`-modules are linear).
* `FpQuot.congr`, `FpQuot.equivOfEq` : additive isomorphisms of the quotients, typed at `FpQuot`
  (an un-ascribed `QuotientAddGroup.congr` does not find the `Module (ZMod p)` instance).
* `fpDim_eq_rank_quotient` : when `pA ≤ B`, `fpDim` is the rank of the honest quotient
  `A ⧸ B.addSubgroupOf A`.
* `fpDim_map_equiv` : invariance under additive isomorphisms of the ambient group.
* `mem_fpDen`, `mem_fpDen_of_mulP_le`, `mem_den_iff_of_mulP_le`, `FpQuot.mk_eq_mk_iff`;
  `FpQuot.map` (the map induced by `f : G →+ H` with `f(A) ≤ A'`, `f(A ⊓ B) ≤ B'`), with
  `FpQuot.map_mk`, `FpQuot.map_surjective`, `FpQuot.map_injective`, `map_den_le`.
* `Sufficiency.O2.FpQuot.smul_mk` (`k • [z] = [k.val • z]`), `Sufficiency.O2.mk_sum_zsmul`
  (`[∑ m_j • z_j] = ∑ m_j • [z_j]`).

Note: `fpDim p A B` is `Module.rank (ZMod p) (FpQuot p A B)` by definition; `exact` sees through
this, `rw` does not, so rewrite with `fpDim` (or `fpDim_eq_rank_of_addEquiv`) first.
-/

universe u

namespace AbelianPGroups

variable (p : ℕ) {G : Type u} [AddCommGroup G]

/-- The denominator `(A ⊓ B) ⊔ pA`, read as a subgroup of `A`. -/
def fpDen (A B : AddSubgroup G) : AddSubgroup A :=
  ((A ⊓ B) ⊔ mulP p G A).addSubgroupOf A

theorem nsmul_mem_fpDen (A B : AddSubgroup G) (x : A) : p • x ∈ fpDen p A B := by
  rw [fpDen, AddSubgroup.mem_addSubgroupOf]
  exact AddSubgroup.mem_sup_right (mem_mulP.2 ⟨x, x.2, rfl⟩)

/-- The `𝔽_p`-space `A / ((A ⊓ B) ⊔ pA)`. A plain `def`, so that instance search never sees
through it. -/
def FpQuot (A B : AddSubgroup G) : Type u := A ⧸ fpDen p A B

instance (A B : AddSubgroup G) : AddCommGroup (FpQuot p A B) :=
  inferInstanceAs (AddCommGroup (A ⧸ fpDen p A B))

/-- The `ZMod p`-module structure of `FpQuot p A B`: `p` kills it. -/
noncomputable instance (A B : AddSubgroup G) : Module (ZMod p) (FpQuot p A B) :=
  QuotientAddGroup.zmodModule (nsmul_mem_fpDen p A B)

/-- The quotient map `A → FpQuot p A B`. -/
def FpQuot.mk (A B : AddSubgroup G) : A →+ FpQuot p A B := QuotientAddGroup.mk' (fpDen p A B)

/-- **The dimension function.** `fpDim p A B = dim_{𝔽_p} A / ((A ⊓ B) ⊔ pA)`, a cardinal. When
`pA ≤ B` (the only case used) it is `dim A/(A ⊓ B)`. Infinite dimensions are cardinals `≥ ℵ₀`
(`ℵ₀` for countable `G`); nothing is truncated to `ℕ`. -/
noncomputable def fpDim (A B : AddSubgroup G) : Cardinal.{u} :=
  Module.rank (ZMod p) (FpQuot p A B)

variable {p}

/-- When `pA ≤ B`, the denominator is just `A ⊓ B`, read inside `A`. -/
theorem fpDen_eq_of_mulP_le {A B : AddSubgroup G} (h : mulP p G A ≤ B) :
    fpDen p A B = B.addSubgroupOf A := by
  have : (A ⊓ B) ⊔ mulP p G A = A ⊓ B := sup_eq_left.2 (le_inf (mulP_le_self A) h)
  rw [fpDen, this]
  ext x
  simp [AddSubgroup.mem_addSubgroupOf]

/-- Quotients by equal subgroups have equal `ZMod p`-rank, whatever proofs build their module
structures. -/
private theorem rank_zmodModule_congr {X : Type u} [AddCommGroup X] {H H' : AddSubgroup X}
    (hH : ∀ x : X, p • x ∈ H) (hH' : ∀ x : X, p • x ∈ H') (h : H = H') :
    @Module.rank (ZMod p) (X ⧸ H) _ _ (QuotientAddGroup.zmodModule hH) =
      @Module.rank (ZMod p) (X ⧸ H') _ _ (QuotientAddGroup.zmodModule hH') := by
  subst h
  rfl

/-- `fpDim p A B` depends on `B` only through the denominator. -/
theorem fpDim_congr_right {A B B' : AddSubgroup G} (h : fpDen p A B = fpDen p A B') :
    fpDim p A B = fpDim p A B' :=
  rank_zmodModule_congr (nsmul_mem_fpDen p A B) (nsmul_mem_fpDen p A B') h

/-- `fpDim p A B` depends on `B` only through `A ⊓ B`. -/
theorem fpDim_congr_inf {A B B' : AddSubgroup G} (h : A ⊓ B = A ⊓ B') :
    fpDim p A B = fpDim p A B' :=
  fpDim_congr_right (by rw [fpDen, fpDen, h])

theorem FpQuot.mk_surjective (A B : AddSubgroup G) : Function.Surjective (FpQuot.mk p A B) :=
  QuotientAddGroup.mk'_surjective _

theorem FpQuot.mk_eq_zero_iff {A B : AddSubgroup G} {x : A} :
    FpQuot.mk p A B x = 0 ↔ x ∈ fpDen p A B :=
  QuotientAddGroup.eq_zero_iff x

/-- `fpDim p A B = 0` iff `A ≤ (A ⊓ B) ⊔ pA` (for `p` prime). -/
theorem fpDim_eq_zero_iff' [Fact p.Prime] {A B : AddSubgroup G} :
    fpDim p A B = 0 ↔ A ≤ (A ⊓ B) ⊔ mulP p G A := by
  rw [fpDim, rank_zero_iff]
  refine ⟨fun h x hx =>
      FpQuot.mk_eq_zero_iff.1 (@Subsingleton.elim _ h (FpQuot.mk p A B ⟨x, hx⟩) 0),
    fun h => (subsingleton_iff_forall_eq (0 : FpQuot p A B)).2 fun q => ?_⟩
  obtain ⟨x, rfl⟩ := FpQuot.mk_surjective A B q
  exact FpQuot.mk_eq_zero_iff.2 (h x.2)

/-- **Sanity lemma.** For `p` prime and `pA ≤ B`: `fpDim p A B = 0 ↔ A ≤ B`. -/
theorem fpDim_eq_zero_iff [Fact p.Prime] {A B : AddSubgroup G} (h : mulP p G A ≤ B) :
    fpDim p A B = 0 ↔ A ≤ B := by
  rw [fpDim_eq_zero_iff', sup_eq_left.2 (le_inf (mulP_le_self A) h)]
  exact ⟨fun h' => h'.trans inf_le_right, fun h' => le_inf le_rfl h'⟩

theorem fpDim_of_le [Fact p.Prime] {A B : AddSubgroup G} (h : A ≤ B) : fpDim p A B = 0 :=
  fpDim_eq_zero_iff'.2 (le_sup_of_le_left (le_inf le_rfl h))

/-! ### Isomorphisms of the quotients, and transport -/

/-- The universal transport tool: an additive isomorphism from `FpQuot p A B` to any
`ZMod p`-module computes `fpDim` (additive maps between `ZMod p`-modules are linear). -/
theorem fpDim_eq_rank_of_addEquiv {A B : AddSubgroup G} {V : Type u} [AddCommGroup V]
    [Module (ZMod p) V] (e : FpQuot p A B ≃+ V) : fpDim p A B = Module.rank (ZMod p) V :=
  rank_eq_of_equiv_equiv id e Function.bijective_id fun r m => ZMod.map_smul e r m

/-- An additive isomorphism `A ≃+ A'` carrying the denominator onto the denominator induces an
isomorphism `FpQuot p A B ≃+ FpQuot p A' B'` (typed at `FpQuot`, so its instances are found). -/
def FpQuot.congr {G' : Type*} [AddCommGroup G'] {A B : AddSubgroup G} {A' B' : AddSubgroup G'}
    (eA : A ≃+ A') (h : (fpDen p A B).map eA.toAddMonoidHom = fpDen p A' B') :
    FpQuot p A B ≃+ FpQuot p A' B' :=
  QuotientAddGroup.congr _ _ eA h

theorem FpQuot.congr_mk {G' : Type*} [AddCommGroup G'] {A B : AddSubgroup G}
    {A' B' : AddSubgroup G'} (eA : A ≃+ A')
    (h : (fpDen p A B).map eA.toAddMonoidHom = fpDen p A' B') (x : A) :
    FpQuot.congr eA h (FpQuot.mk p A B x) = FpQuot.mk p A' B' (eA x) :=
  rfl

/-- Equal denominators give isomorphic quotients. -/
def FpQuot.equivOfEq {A B B' : AddSubgroup G} (h : fpDen p A B = fpDen p A B') :
    FpQuot p A B ≃+ FpQuot p A B' :=
  QuotientAddGroup.quotientAddEquivOfEq h

theorem nsmul_mem_addSubgroupOf_of_mulP_le {A B : AddSubgroup G} (h : mulP p G A ≤ B) (x : A) :
    p • x ∈ B.addSubgroupOf A := by
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul]
  exact h (mem_mulP.2 ⟨x, x.2, rfl⟩)

/-- When `pA ≤ B`, `fpDim p A B` is the rank of the honest quotient `A ⧸ (A ⊓ B)` (read inside
`A`), with its `ZMod p`-module structure from `QuotientAddGroup.zmodModule`. -/
theorem fpDim_eq_rank_quotient {A B : AddSubgroup G} (h : mulP p G A ≤ B) :
    fpDim p A B = @Module.rank (ZMod p) (A ⧸ B.addSubgroupOf A) _ _
      (QuotientAddGroup.zmodModule (nsmul_mem_addSubgroupOf_of_mulP_le h)) :=
  rank_zmodModule_congr (nsmul_mem_fpDen p A B) _ (fpDen_eq_of_mulP_le h)

/-- `fpDim` is invariant under additive isomorphisms of the ambient group. -/
theorem fpDim_map_equiv {H : Type u} [AddCommGroup H] (e : G ≃+ H) (A B : AddSubgroup G) :
    fpDim p (A.map e.toAddMonoidHom) (B.map e.toAddMonoidHom) = fpDim p A B := by
  set f := e.toAddMonoidHom
  have hf : Function.Injective f := e.injective
  have hbig : ((A ⊓ B) ⊔ mulP p G A).map f = (A.map f ⊓ B.map f) ⊔ mulP p H (A.map f) := by
    rw [AddSubgroup.map_sup, AddSubgroup.map_inf_eq _ _ _ hf, map_mulP]
  let eA : A ≃+ (A.map f) := A.equivMapOfInjective f hf
  have hden : (fpDen p A B).map eA.toAddMonoidHom = fpDen p (A.map f) (B.map f) := by
    ext ⟨y, hy⟩
    simp only [fpDen, AddSubgroup.mem_addSubgroupOf, ← hbig, AddSubgroup.mem_map]
    refine ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val hxy⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, (AddSubgroup.mem_map_iff_mem hf).1 hy⟩, hx, rfl⟩
  exact fpDim_eq_rank_of_addEquiv (FpQuot.congr eA hden).symm

/-! ### Membership in the denominator, and induced maps

The induced map asks only
`f(A ⊓ B) ≤ B'` of the denominator (not `f(B) ≤ B'`). -/

section Maps

variable {H : Type u} [AddCommGroup H]

/-- Membership in the denominator `fpDen p A B`, read in `G`: `x ∈ (A ⊓ B) ⊔ pA`. -/
theorem mem_fpDen {A B : AddSubgroup G} {x : A} :
    x ∈ fpDen p A B ↔ (x : G) ∈ (A ⊓ B) ⊔ mulP p G A :=
  AddSubgroup.mem_addSubgroupOf

/-- When `pA ≤ B`, an element of `A` lies in the denominator iff it lies in `B`. -/
theorem mem_fpDen_of_mulP_le {A B : AddSubgroup G} (h : mulP p G A ≤ B) {x : A} :
    x ∈ fpDen p A B ↔ (x : G) ∈ B := by
  rw [fpDen_eq_of_mulP_le h, AddSubgroup.mem_addSubgroupOf]

/-- When `pA ≤ B`, an element `x ∈ A` lies in `(A ⊓ B) + pA` iff it lies in `B`. -/
theorem mem_den_iff_of_mulP_le {A B : AddSubgroup G} (h : mulP p G A ≤ B) {x : G}
    (hx : x ∈ A) : x ∈ (A ⊓ B) ⊔ mulP p G A ↔ x ∈ B := by
  rw [← mem_fpDen_of_mulP_le h (x := ⟨x, hx⟩), mem_fpDen]

/-- A homomorphism with `f(A) ≤ A'`, `f(A ⊓ B) ≤ B'` carries the denominator
`(A ⊓ B) + pA` into `(A' ⊓ B') + pA'`. -/
theorem map_den_le (f : G →+ H) {A B : AddSubgroup G} {A' B' : AddSubgroup H}
    (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') :
    ((A ⊓ B) ⊔ mulP p G A).map f ≤ (A' ⊓ B') ⊔ mulP p H A' := by
  rw [AddSubgroup.map_sup, map_mulP]
  exact sup_le_sup (le_inf ((AddSubgroup.map_mono inf_le_left).trans hA) hB)
    ((mulP p H).monotone hA)

/-- The map `FpQuot p A B → FpQuot p A' B'` induced by `f : G →+ H` with `f(A) ≤ A'` and
`f(A ⊓ B) ≤ B'`. -/
def FpQuot.map (f : G →+ H) {A B : AddSubgroup G} {A' B' : AddSubgroup H}
    (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') : FpQuot p A B →+ FpQuot p A' B' :=
  QuotientAddGroup.map (fpDen p A B) (fpDen p A' B')
    ((f.comp A.subtype).codRestrict A' fun x => hA (AddSubgroup.mem_map_of_mem f x.2))
    (by
      intro x hx
      rw [AddSubgroup.mem_comap, mem_fpDen]
      exact map_den_le f hA hB (AddSubgroup.mem_map_of_mem f (mem_fpDen.1 hx)))

/-- `FpQuot.map` on a class: `[x] ↦ [f x]`. -/
theorem FpQuot.map_mk (f : G →+ H) {A B : AddSubgroup G} {A' B' : AddSubgroup H}
    (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') (x : A) :
    FpQuot.map (p := p) f hA hB (FpQuot.mk p A B x) =
      FpQuot.mk p A' B' ⟨f x, hA (AddSubgroup.mem_map_of_mem f x.2)⟩ :=
  rfl

/-- Two elements of `A` have the same class in `FpQuot p A B` iff their difference lies in
`(A ⊓ B) + pA`. -/
theorem FpQuot.mk_eq_mk_iff {A B : AddSubgroup G} {x y : A} :
    FpQuot.mk p A B x = FpQuot.mk p A B y ↔ (x : G) - y ∈ (A ⊓ B) ⊔ mulP p G A := by
  rw [← sub_eq_zero, ← map_sub, FpQuot.mk_eq_zero_iff, mem_fpDen]
  rfl

/-- The induced map is onto when every `y ∈ A'` is `f x` modulo `B'` for some `x ∈ A`. -/
theorem FpQuot.map_surjective (f : G →+ H) {A B : AddSubgroup G} {A' B' : AddSubgroup H}
    (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') (hs : ∀ y ∈ A', ∃ x ∈ A, y - f x ∈ B') :
    Function.Surjective (FpQuot.map (p := p) f hA hB) := by
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := FpQuot.mk_surjective A' B' q
  obtain ⟨x, hx, hxy⟩ := hs y hy
  have hfx : f x ∈ A' := hA (AddSubgroup.mem_map_of_mem f hx)
  refine ⟨FpQuot.mk p A B ⟨x, hx⟩, ?_⟩
  rw [FpQuot.map_mk, FpQuot.mk_eq_mk_iff]
  exact AddSubgroup.mem_sup_left ⟨A'.sub_mem hfx hy, B'.sub_mem_comm_iff.1 hxy⟩

/-- When `pA ≤ B` and `pA' ≤ B'`, the induced map is injective if `f x ∈ B'` forces `x ∈ B`
for `x ∈ A`. -/
theorem FpQuot.map_injective (f : G →+ H) {A B : AddSubgroup G} {A' B' : AddSubgroup H}
    (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') (hpA : mulP p G A ≤ B)
    (hpA' : mulP p H A' ≤ B') (hi : ∀ x ∈ A, f x ∈ B' → x ∈ B) :
    Function.Injective (FpQuot.map (p := p) f hA hB) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := FpQuot.mk_surjective A B q
  rw [FpQuot.map_mk, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA'] at hq
  rw [FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA]
  exact hi x hx hq

end Maps

/-! ### The `ZMod p`-action on classes (used by Theorem O2)

These lemmas live in the namespace `Sufficiency.O2`. -/

section ZModAction

variable [Fact p.Prime]

namespace Sufficiency.O2

variable (p) in
/-- The `ZMod p`-action on a class of `FpQuot` is the `ℕ`-action of `k.val`. -/
theorem FpQuot.smul_mk {S T : AddSubgroup G} (k : ZMod p) (z : S) :
    k • FpQuot.mk p S T z = FpQuot.mk p S T (k.val • z) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, Nat.cast_smul_eq_nsmul]
  rw [map_nsmul]

/-- The class of `∑ m_j • z_j` is `∑ m_j • [z_j]`. -/
theorem mk_sum_zsmul {s : Type u} [Fintype s] {S T : AddSubgroup G} (f : s → S) (m : s → ℤ) :
    FpQuot.mk p S T (∑ j, m j • f j) = ∑ j, (m j : ZMod p) • FpQuot.mk p S T (f j) := by
  rw [map_sum]
  simp only [map_zsmul, Int.cast_smul_eq_zsmul]

end Sufficiency.O2

end ZModAction

end AbelianPGroups
