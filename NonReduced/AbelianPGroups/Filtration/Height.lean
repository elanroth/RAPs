/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Divisible
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Heights in `WithTop Ordinal`

The height of `x ∈ G` is the supremum of the ordinals `β` with `x ∈ G_β`, taken in
`WithTop Ordinal.{u}` ([Sc, Section 2.2]; [M, Section 2]). The value
`⊤` plays the role of [Sc]'s `∞`: it is taken exactly on the divisible part (in particular at
`0`), and it is above every ordinal. With this definition `G_β = {x | β ≤ h(x)}` for every ordinal
`β` (`coe_le_ulmHeight_iff`), with no reducedness hypothesis and no junk value.

The name `ulmHeight` avoids Mathlib's `Order.height : α → ℕ∞`.

## Main definitions
* `AbelianPGroups.ulmHeight p G x : WithTop Ordinal.{u}`
* `AbelianPGroups.RowFour.IsIsotype p S` : `S ≤ G` preserves heights.

## Main results
* `coe_le_ulmHeight_iff` : `(β : WithTop Ordinal) ≤ h(x) ↔ x ∈ G_β` (the key lemma).
* `ulmHeight_eq_top_iff` : `h(x) = ⊤ ↔ x ∈ divisiblePart p G`; `ulmHeight_zero`.
* `ulmHeight_lt_iff`, `exists_ulmHeight_eq_of_ne_top` : a height that is not `⊤` is attained.
* `le_ulmHeight_iff`, `ulmHeight_le_ulmHeight_iff`, `coe_lt_ulmHeight_iff`.
* `min_ulmHeight_le_ulmHeight_add`, `ulmHeight_neg`, `ulmHeight_le_ulmHeight_nsmul`.
* `ulmHeight_le_ulmHeight_map` (homomorphisms do not lower heights), `ulmHeight_map_equiv`,
  `ulmHeight_le_ulmHeight_coe` (height in a subgroup `≤` height in the whole group).
* `RowFour.IsIsotype p S` (every element of `S` has the same height in `S` as in `G`),
  `RowFour.IsIsotype.mem_iff`, `isIsotype_top`, `isIsotype_range`, and
  `RowFour.ulmHeight_eq_of_forall_mem_iff`.
* `TheoremAChain.min_ulmHeight_eq_of_forall` : heights cut at `l` agree if the memberships at
  every level `β ≤ l` agree.
-/

universe u

open Order

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

variable (p G) in
/-- **Height** of `x` in `G` ([Sc, Section 2.2]): `h(x) = sup {β | x ∈ G_β}` in
`WithTop Ordinal.{u}`. Conventions: `h(x) = ⊤` ([Sc]'s `∞`) iff `x` lies in the divisible part,
in particular `h(0) = ⊤`; otherwise `h(x)` is an ordinal and is the largest `β` with `x ∈ G_β`.

The group is an **explicit** argument: `ulmHeight p G x`. [BF] reads heights in the whole group;
for `y : ↥F` with `F : AddSubgroup G`, `ulmHeight p G y` inserts the coercion `↑y` and gives the
height in `G`, while the height inside the subgroup must be spelled `ulmHeight p F y`
(`ulmHeight_le_ulmHeight_coe` compares them). -/
noncomputable def ulmHeight (x : G) : WithTop Ordinal.{u} :=
  ⨆ (β : Ordinal.{u}) (_ : x ∈ ulmSubgroup p G β), (β : WithTop Ordinal.{u})

/-- **Key lemma.** `β ≤ h(x)` iff `x ∈ G_β`, for every ordinal `β`. -/
theorem coe_le_ulmHeight_iff {β : Ordinal.{u}} {x : G} :
    (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x ↔ x ∈ ulmSubgroup p G β := by
  refine ⟨fun h => mem_ulmSubgroup_iff.2 fun γ hγ => ?_, fun hx => ?_⟩
  · obtain ⟨δ, hδ⟩ := lt_iSup_iff.1 ((WithTop.coe_lt_coe.2 hγ).trans_le h)
    obtain ⟨hxδ, hγδ⟩ := lt_iSup_iff.1 hδ
    exact mem_mulP.1 (mem_mulP_ulmSubgroup_of_lt (WithTop.coe_lt_coe.1 hγδ) hxδ)
  · exact le_iSup₂ (f := fun (β : Ordinal.{u}) (_ : x ∈ ulmSubgroup p G β) =>
      (β : WithTop Ordinal.{u})) β hx

/-- Strict form: `h(x) < β` iff `x ∉ G_β`. -/
theorem ulmHeight_lt_coe_iff {β : Ordinal.{u}} {x : G} :
    ulmHeight p G x < β ↔ x ∉ ulmSubgroup p G β := by
  rw [← coe_le_ulmHeight_iff, not_le]

/-- `h(x) = ⊤` iff `x ∈ G_β` for every ordinal `β`. -/
theorem ulmHeight_eq_top_iff_forall {x : G} :
    ulmHeight p G x = ⊤ ↔ ∀ β : Ordinal.{u}, x ∈ ulmSubgroup p G β := by
  simp_rw [← coe_le_ulmHeight_iff]
  exact WithTop.eq_top_iff_forall_ge

/-- Elements of height `⊤` are exactly the elements of the divisible part. -/
theorem ulmHeight_eq_top_iff {x : G} : ulmHeight p G x = ⊤ ↔ x ∈ divisiblePart p G := by
  rw [ulmHeight_eq_top_iff_forall, mem_divisiblePart_iff]

/-- `h(0) = ⊤`. -/
@[simp]
theorem ulmHeight_zero : ulmHeight p G (0 : G) = ⊤ :=
  ulmHeight_eq_top_iff.2 (AddSubgroup.zero_mem _)

/-- `β < h x` iff `x ∈ G_{β+1}`. -/
theorem coe_lt_ulmHeight_iff {β : Ordinal.{u}} {x : G} :
    (β : WithTop Ordinal.{u}) < ulmHeight p G x ↔ x ∈ ulmSubgroup p G (β + 1) := by
  rw [← coe_le_ulmHeight_iff]
  generalize ulmHeight p G x = a
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe γ => rw [WithTop.coe_lt_coe, WithTop.coe_le_coe, Order.add_one_le_iff]

/-- A height that is not `⊤` is an attained ordinal: if `h(x) = β` then `x ∈ G_β \ G_{β+1}`. -/
theorem ulmHeight_eq_coe_iff {β : Ordinal.{u}} {x : G} :
    ulmHeight p G x = β ↔ x ∈ ulmSubgroup p G β ∧ x ∉ ulmSubgroup p G (β + 1) := by
  rw [← coe_le_ulmHeight_iff, ← coe_lt_ulmHeight_iff, not_lt, le_antisymm_iff, and_comm]

/-- Every element outside the divisible part has an ordinal height. -/
theorem exists_ulmHeight_eq_coe {x : G} (hx : x ∉ divisiblePart p G) :
    ∃ β : Ordinal.{u}, ulmHeight p G x = β :=
  WithTop.ne_top_iff_exists.1 (mt ulmHeight_eq_top_iff.1 hx) |>.imp fun _ h => h.symm

/-- `a ≤ h x` iff `x ∈ G_β` for every ordinal `β ≤ a` (for any `a`, including `⊤`). -/
theorem le_ulmHeight_iff {a : WithTop Ordinal.{u}} {x : G} :
    a ≤ ulmHeight p G x ↔
      ∀ β : Ordinal.{u}, (β : WithTop Ordinal.{u}) ≤ a → x ∈ ulmSubgroup p G β := by
  refine ⟨fun h β hβ => coe_le_ulmHeight_iff.1 (hβ.trans h), fun h => ?_⟩
  induction a using WithTop.recTopCoe with
  | top => exact (ulmHeight_eq_top_iff_forall.2 fun β => h β le_top).ge
  | coe α => exact coe_le_ulmHeight_iff.2 (h α le_rfl)

/-- `h x ≤ h y` iff every level containing `x` contains `y`. -/
theorem ulmHeight_le_ulmHeight_iff {x y : G} :
    ulmHeight p G x ≤ ulmHeight p G y ↔
      ∀ β : Ordinal.{u}, x ∈ ulmSubgroup p G β → y ∈ ulmSubgroup p G β := by
  rw [le_ulmHeight_iff]
  exact forall_congr' fun β => by rw [coe_le_ulmHeight_iff]

theorem ulmHeight_neg (x : G) : ulmHeight p G (-x) = ulmHeight p G x := by
  refine le_antisymm ?_ ?_ <;>
  · refine iSup₂_le fun β hβ => coe_le_ulmHeight_iff.2 ?_
    simpa using hβ

/-- Ultrametric inequality: `min (h x) (h y) ≤ h (x + y)`. -/
theorem min_ulmHeight_le_ulmHeight_add (x y : G) :
    min (ulmHeight p G x) (ulmHeight p G y) ≤ ulmHeight p G (x + y) :=
  le_ulmHeight_iff.2 fun _ hβ => AddSubgroup.add_mem _
    (coe_le_ulmHeight_iff.1 (hβ.trans (min_le_left _ _)))
    (coe_le_ulmHeight_iff.1 (hβ.trans (min_le_right _ _)))

/-- Multiples do not lower heights. -/
theorem ulmHeight_le_ulmHeight_nsmul (n : ℕ) (x : G) : ulmHeight p G x ≤ ulmHeight p G (n • x) :=
  iSup₂_le fun _ hβ => coe_le_ulmHeight_iff.2 (AddSubgroup.nsmul_mem _ hβ n)

/-- `h(px) ≥ h(x) + 1` (read as `⊤` when `h(x) = ⊤`). -/
theorem ulmHeight_add_one_le_ulmHeight_nsmul (x : G) :
    ulmHeight p G x + 1 ≤ ulmHeight p G (p • x) := by
  by_cases h : ulmHeight p G x = ⊤
  · rw [h, WithTop.top_add, top_le_iff, ulmHeight_eq_top_iff]
    exact (divisiblePart p G).nsmul_mem (ulmHeight_eq_top_iff.1 h) p
  · obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hβ, ← WithTop.coe_one, ← WithTop.coe_add, coe_le_ulmHeight_iff]
    exact nsmul_mem_ulmSubgroup_add_one (coe_le_ulmHeight_iff.1 hβ.le)

section Maps

variable {H : Type u} [AddCommGroup H]

/-- Homomorphisms do not lower heights: `h_G(x) ≤ h_H(f x)`. -/
theorem ulmHeight_le_ulmHeight_map (f : G →+ H) (x : G) :
    ulmHeight p G x ≤ ulmHeight p H (f x) :=
  iSup₂_le fun β hβ => coe_le_ulmHeight_iff.2 (map_ulmSubgroup_le f β ⟨x, hβ, rfl⟩)

/-- Heights are invariant under additive isomorphisms. -/
theorem ulmHeight_map_equiv (e : G ≃+ H) (x : G) : ulmHeight p H (e x) = ulmHeight p G x := by
  refine le_antisymm ?_ (ulmHeight_le_ulmHeight_map e.toAddMonoidHom x)
  simpa using ulmHeight_le_ulmHeight_map (p := p) e.symm.toAddMonoidHom (e x)

/-- The height of `y` inside a subgroup `F` is at most its height in the whole group. (It can be
strictly smaller: `F` sees fewer roots.) -/
theorem ulmHeight_le_ulmHeight_coe {F : AddSubgroup G} (y : F) :
    ulmHeight p F y ≤ ulmHeight p G y :=
  ulmHeight_le_ulmHeight_map F.subtype y

end Maps

/-! ### Height-preserving (isotype) subgroups -/

namespace RowFour

section Isotype

variable {H : Type u} [AddCommGroup H]

/-- Heights agree if memberships in the Ulm subgroups agree at every level. -/
theorem ulmHeight_eq_of_forall_mem_iff {x : G} {y : H}
    (h : ∀ β, x ∈ ulmSubgroup p G β ↔ y ∈ ulmSubgroup p H β) :
    ulmHeight p G x = ulmHeight p H y :=
  WithTop.eq_of_forall_coe_le_iff fun β => by rw [coe_le_ulmHeight_iff, coe_le_ulmHeight_iff, h]

variable (p) in
/-- `S ≤ G` is **isotype**: every element has the same height in `S` as in `G`. -/
def IsIsotype (S : AddSubgroup G) : Prop :=
  ∀ y : S, ulmHeight p S y = ulmHeight p G (y : G)

theorem IsIsotype.mem_iff {S : AddSubgroup G} (hS : IsIsotype p S) (y : S) (β : Ordinal.{u}) :
    y ∈ ulmSubgroup p S β ↔ (y : G) ∈ ulmSubgroup p G β := by
  rw [← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff, hS y]

theorem isIsotype_top : IsIsotype p (⊤ : AddSubgroup G) := fun y => by
  rw [← ulmHeight_map_equiv (AddSubgroup.topEquiv (G := G)) y]
  rfl

/-- The range of a height-preserving injective homomorphism is isotype. -/
theorem isIsotype_range {f : H →+ G} (hf : Function.Injective f)
    (hh : ∀ x, ulmHeight p G (f x) = ulmHeight p H x) : IsIsotype p f.range := by
  intro y
  let e : H ≃+ f.range := AddMonoidHom.ofInjective hf
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [ulmHeight_map_equiv]
  exact (hh x).symm

end Isotype

end RowFour

/-! ### Heights cut at a level -/

namespace TheoremAChain

/-- Heights below `l` agree if memberships at every level `β ≤ l` agree. -/
theorem min_ulmHeight_eq_of_forall {A B : Type u} [AddCommGroup A] [AddCommGroup B] {x : A}
    {y : B} {l : Ordinal.{u}}
    (h : ∀ β ≤ l, x ∈ ulmSubgroup p A β ↔ y ∈ ulmSubgroup p B β) :
    min (ulmHeight p B y) (l : WithTop Ordinal.{u}) =
      min (ulmHeight p A x) (l : WithTop Ordinal.{u}) :=
  WithTop.eq_of_forall_coe_le_iff fun β => by
    simp only [le_min_iff, coe_le_ulmHeight_iff, WithTop.coe_le_coe]
    exact and_congr_left fun hβ => (h β hβ).symm

end TheoremAChain

end AbelianPGroups
