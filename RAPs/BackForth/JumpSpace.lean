/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Ulm.Pure

/-!
# The room, the jump space, and the root lemmas

Let `G` be an abelian group, `p` a prime, `G_β = p^β G` the Ulm subgroups and
`P_β = G[p] ∩ G_β`, and let `E ≤ G` be a subgroup (in the application, the subgroup generated
by a finite tuple). This file defines the two `ℤ/p`-vector spaces in which the paper states the
odd case of its characterization of the back-and-forth relations:

* the **room** `R_β(G,E) = P_β / (E ∩ P_β)`. A nonzero class is represented by an element of
  order `p` and height at least `β` that is not in `E`; so `R_β(G,E)` counts the directions of
  height at least `β` that `E` has not used yet.
* the **jump space** `S_β(G,E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`. A nonzero class is represented
  by some `y ∈ pE` of height at least `β + 1` none of whose `p`-th roots in `E` has height at
  least `β`. Every root `e ∈ E` of such a `y` jumps: `h(p e) ≥ β + 1 > h(e) + 1`.

It then proves the two root lemmas that tell when an element `y` has a `p`-th root with
prescribed height outside `E`. The **Relative Root Lemma** (a root of height at least `β`
outside `E`) is stated in terms of the room and the denominator of the jump space. The
**Proper Root Lemma** (a root of height exactly `β`, proper with respect to `E`) follows by
applying the Relative Root Lemma to `E + G_{β+1}`, whose room at `β` is the Hill space of `E`
at `β`, and using Fuchs' criterion for properness.

## Main definitions

* `room p E β`: the room `R_β(G,E) = P_β / (E ∩ P_β)`; `roomInvariant p E β` is its dimension.
* `jumpSpace p E β`: the jump space `S_β(G,E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`, with numerator
  `jumpNum p E β` and denominator `jumpDen p E β`; `jumpInvariant p E β` is its dimension.
* `jumpRestriction p E h`: the restriction map `S_γ(G,E) → S_β(G,E)` for `β ≤ γ`.

## Main statements

* `room_subsingleton_iff`: `R_β(G,E) = 0` if and only if `P_β ⊆ E`.
* `exists_root_notMem_iff`: **Relative Root Lemma**.
* `isProper_iff_notMem_sup`: **Fuchs' criterion**: an element `x` of height exactly `β` is
  proper with respect to `E` iff `x ∉ E + G_{β+1}`.
* `exists_proper_root_iff`: **Proper Root Lemma**.
* `jumpSpace_subsingleton_of_le`, `jumpSpace_subsingleton_of_ulmSubgroup_le`: the jump space
  at `β` vanishes when `E ≤ G_β` and when `G_β ≤ E`.

## Implementation notes

Heights are expressed through membership in the filtration: `h(x) ≥ β` is `x ∈ G_β`, and
`h(x) = β` is `x ∈ G_β ∧ x ∉ G_{β+1}`. The Hill space `hillQuotient p E β`, the Hill invariant
`hillInvariant p E β` and properness `IsProper p E x` are defined in the Ulm library
(`Ulm.PGroups.UlmInvariants` and `Ulm.Pure`).

## References

* L. Fuchs, *Abelian Groups*, Springer Monographs in Mathematics, 2015, Chapter 11, Section 1
  (proper elements and Hill invariants).
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G : Type u} [AddCommGroup G]

/-! ### The room -/

/-- The denominator `E ∩ P_β` of the room, viewed as a subgroup of `P_β`. -/
noncomputable def roomDen (E : AddSubgroup G) (β : Ordinal.{0}) :
    AddSubgroup (pSocleAt p β (G := G)) :=
  (E ⊓ pSocleAt p β).comap (pSocleAt p β).subtype

/-- The denominator `E ∩ P_β` of the room as a `ℤ/p`-subspace of `P_β`. -/
noncomputable def roomSubmodule (E : AddSubgroup G) (β : Ordinal.{0}) :
    Submodule (ZMod p) (pSocleAt p β (G := G)) :=
  AddSubgroup.toZModSubmodule p (roomDen p E β)

/-- The **room** of `E` at `β`: the `ℤ/p`-vector space `R_β(G,E) = P_β / (E ∩ P_β)`.
A nonzero class is represented by an element of order `p` and height at least `β` that is not
in `E`. For `E = 0` the room is `P_β` itself. -/
abbrev room (E : AddSubgroup G) (β : Ordinal.{0}) : Type u :=
  (pSocleAt p β (G := G)) ⧸ roomSubmodule p E β

/-- The dimension `dim R_β(G,E)` of the room, a cardinal. -/
noncomputable def roomInvariant (E : AddSubgroup G) (β : Ordinal.{0}) : Cardinal :=
  Module.rank (ZMod p) (room p E β)

/-- `E ∩ P_β` is all of `P_β` exactly when `P_β ⊆ E`. -/
theorem roomSubmodule_eq_top_iff (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomSubmodule p E β = ⊤ ↔ pSocleAt p β (G := G) ≤ E := by
  rw [eq_top_iff]
  exact ⟨fun h x hx => (h (Submodule.mem_top (x := ⟨x, hx⟩))).1,
    fun h x _ => ⟨h x.2, x.2⟩⟩

/-- The room vanishes, `R_β(G,E) = 0`, if and only if `P_β ⊆ E`. -/
theorem room_subsingleton_iff (E : AddSubgroup G) (β : Ordinal.{0}) :
    Subsingleton (room p E β) ↔ pSocleAt p β (G := G) ≤ E :=
  Submodule.Quotient.subsingleton_iff.trans (roomSubmodule_eq_top_iff p E β)

/-- The room is nonzero, `R_β(G,E) ≠ 0`, if and only if `P_β ⊄ E`: some element of order `p`
and height at least `β` lies outside `E`. -/
theorem room_nontrivial_iff (E : AddSubgroup G) (β : Ordinal.{0}) :
    Nontrivial (room p E β) ↔ ¬ (pSocleAt p β (G := G) ≤ E) :=
  Submodule.Quotient.nontrivial_iff.trans (roomSubmodule_eq_top_iff p E β).not

/-! ### The jump space -/

/-- The numerator `pE ∩ G_{β+1}` of the jump space. -/
noncomputable def jumpNum (E : AddSubgroup G) (β : Ordinal.{0}) : AddSubgroup G :=
  pImage p E ⊓ ulmSubgroup p (Order.succ β)

/-- The denominator `p(E ∩ G_β)` of the jump space. -/
noncomputable def jumpDen (E : AddSubgroup G) (β : Ordinal.{0}) : AddSubgroup G :=
  pImage p (E ⊓ ulmSubgroup p β)

omit hp in
/-- Every subgroup contains its multiples by `p`: `pH ≤ H`. -/
lemma pImage_le (H : AddSubgroup G) : pImage p H ≤ H := by
  rintro x ⟨y, hy, rfl⟩
  simpa using H.nsmul_mem hy p

omit hp in
/-- The denominator of the jump space lies in its numerator: `p(E ∩ G_β) ≤ pE ∩ G_{β+1}`,
because `p G_β = G_{β+1}`. -/
lemma jumpDen_le_jumpNum (E : AddSubgroup G) (β : Ordinal.{0}) :
    jumpDen p E β ≤ jumpNum p E β := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨⟨y, hy.1, rfl⟩, (mem_ulmSubgroup_succ_iff p β _).2 ⟨y, hy.2, rfl⟩⟩

/-- The denominator `p(E ∩ G_β)` viewed as a subgroup of the numerator `pE ∩ G_{β+1}`. -/
noncomputable def jumpDenIn (E : AddSubgroup G) (β : Ordinal.{0}) :
    AddSubgroup (jumpNum p E β) :=
  (jumpDen p E β).comap (jumpNum p E β).subtype

/-- The **jump space** of `E` at `β`: `S_β(G,E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`, a vector space
over `ℤ/p` (`jumpSpace_module`). A nonzero class is represented by some `y ∈ pE` with
`h(y) ≥ β + 1` that has no `p`-th root of height at least `β` inside `E`; every root `e ∈ E` of
`y` then has a height jump, `h(p e) > h(e) + 1`. If `E ≤ G_β` or `G_β ≤ E`, the jump space at
`β` is zero. -/
abbrev jumpSpace (E : AddSubgroup G) (β : Ordinal.{0}) : Type u :=
  (jumpNum p E β) ⧸ jumpDenIn p E β

omit hp in
/-- `p` kills the jump space. The numerator need not consist of elements of order `p`, but
`c ∈ pE ∩ G_{β+1}` lies in `E ∩ G_β`, so `p c ∈ p(E ∩ G_β)`. -/
lemma smul_mem_jumpDen (E : AddSubgroup G) (β : Ordinal.{0}) {c : G}
    (hc : c ∈ jumpNum p E β) : p • c ∈ jumpDen p E β :=
  ⟨c, ⟨pImage_le p E hc.1, ulmSubgroup_antitone p (Order.le_succ β) hc.2⟩, rfl⟩

/-- The jump space is a vector space over `ℤ/p`, since `p` kills every class
(`smul_mem_jumpDen`). -/
noncomputable instance jumpSpace_module (E : AddSubgroup G) (β : Ordinal.{0}) :
    Module (ZMod p) (jumpSpace p E β) := by
  refine QuotientAddGroup.zmodModule (n := p)
    (G := jumpNum p E β) (H := jumpDenIn p E β) fun x => ?_
  change ((p • x : jumpNum p E β) : G) ∈ jumpDen p E β
  simpa using smul_mem_jumpDen p E β x.property

/-- The dimension `dim S_β(G,E)` of the jump space, a cardinal. -/
noncomputable def jumpInvariant (E : AddSubgroup G) (β : Ordinal.{0}) : Cardinal :=
  Module.rank (ZMod p) (jumpSpace p E β)

/-! ### Restriction to an earlier height -/

/-- The inclusion of numerators `pE ∩ G_{γ+1} ≤ pE ∩ G_{β+1}` for `β ≤ γ`. -/
noncomputable def jumpNumRestriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    jumpNum p E γ →+ jumpNum p E β where
  toFun c :=
    ⟨(c : G), ⟨c.property.1,
      ulmSubgroup_antitone p (Order.succ_le_succ hβγ) c.property.2⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

omit hp in
/-- For `β ≤ γ` the inclusion of numerators carries `p(E ∩ G_γ)` into `p(E ∩ G_β)`. -/
lemma jumpDen_maps_restriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    jumpDenIn p E γ ≤
      (jumpDenIn p E β).comap (jumpNumRestriction p E hβγ) := by
  rintro x ⟨y, hy, hpy⟩
  exact ⟨y, ⟨hy.1, ulmSubgroup_antitone p hβγ hy.2⟩, hpy⟩

/-- The restriction map `S_γ(G,E) → S_β(G,E)` for `β ≤ γ`, induced by the inclusion of
numerators. -/
noncomputable def jumpRestriction (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) :
    jumpSpace p E γ →ₗ[ZMod p] jumpSpace p E β :=
  (QuotientAddGroup.map (jumpDenIn p E γ) (jumpDenIn p E β)
    (jumpNumRestriction p E hβγ) (jumpDen_maps_restriction p E hβγ)).toZModLinearMap p

@[simp] theorem jumpRestriction_mk (E : AddSubgroup G)
    {β γ : Ordinal.{0}} (hβγ : β ≤ γ) (c : jumpNum p E γ) :
    jumpRestriction p E hβγ (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (jumpNumRestriction p E hβγ c) :=
  rfl

/-! ### The Relative Root Lemma -/

omit hp in
/-- **Relative Root Lemma.** For `E ≤ G`, `y ∈ G` and an ordinal `β`, there is `w ∈ G` with
`p w = y`, `h(w) ≥ β` and `w ∉ E` if and only if `y ∈ G_{β+1}` and either `R_β(G,E) ≠ 0`
(that is, `P_β ⊄ E`) or `y ∉ p(E ∩ G_β)`. -/
theorem exists_root_notMem_iff (E : AddSubgroup G) (y : G) (β : Ordinal.{0}) :
    (∃ w : G, p • w = y ∧ w ∈ ulmSubgroup p β (G := G) ∧ w ∉ E) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := G) ∧
        (¬ (pSocleAt p β (G := G) ≤ E) ∨ y ∉ jumpDen p E β) := by
  constructor
  · rintro ⟨w, rfl, hwβ, hwE⟩
    refine ⟨(mem_ulmSubgroup_succ_iff p β _).2 ⟨w, hwβ, rfl⟩,
      or_iff_not_imp_left.2 fun hPE ⟨z, hz, hpz⟩ => hwE ?_⟩
    have hsub : w - z ∈ pSocleAt p β (G := G) :=
      (mem_pSocleAt p β _).2 ⟨by simp [smul_sub, hpz], (ulmSubgroup p β).sub_mem hwβ hz.2⟩
    simpa using E.add_mem (not_not.1 hPE hsub) hz.1
  · rintro ⟨hy, hdisj⟩
    obtain ⟨w, hwβ, rfl⟩ := (mem_ulmSubgroup_succ_iff p β y).1 hy
    by_cases hwE : w ∈ E
    · obtain ⟨z, hzP, hzE⟩ := IsConcreteLE.not_le_iff_exists.mp
        (hdisj.resolve_right (not_not.2 ⟨w, ⟨hwE, hwβ⟩, rfl⟩))
      refine ⟨w + z, ?_, (ulmSubgroup p β).add_mem hwβ hzP.2,
        fun h => hzE (by simpa using E.sub_mem h hwE)⟩
      rw [smul_add, show p • z = 0 from hzP.1, add_zero]
    · exact ⟨w, rfl, hwβ, hwE⟩

/-! ### Fuchs' criterion for properness -/

/-- An element of height greater than `β` lies in `G_{β+1}`. -/
lemma mem_ulmSubgroup_succ_of_lt_ulmHeight (x : G) (β : Ordinal.{0})
    (h : (β : WithTop Ordinal.{0}) < ulmHeight p x) :
    x ∈ ulmSubgroup p (Order.succ β) (G := G) :=
  of_not_not fun hx => (ulmHeight_le_of_not_mem_succ p x β hx).not_gt h

/-- **Fuchs' criterion.** Let `x` have height exactly `β`, that is, `x ∈ G_β` and
`x ∉ G_{β+1}`. Then `x` is proper with respect to `E` (`h(x) ≥ h(x + e)` for every `e ∈ E`) if
and only if `x ∉ E + G_{β+1}`. -/
theorem isProper_iff_notMem_sup (E : AddSubgroup G) (x : G) (β : Ordinal.{0})
    (hx : x ∈ ulmSubgroup p β (G := G))
    (hxs : x ∉ ulmSubgroup p (Order.succ β) (G := G)) :
    IsProper p E x ↔ x ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := G) := by
  have hβ := ulmHeight_eq_of_mem_not_mem_succ p x β hx hxs
  refine ⟨fun hprop hmem => ?_, fun hmem s => hβ ▸ le_of_not_gt fun hlt => hmem ?_⟩
  · obtain ⟨e, he, g, hg, hxeg⟩ := AddSubgroup.mem_sup.mp hmem
    have hle : ulmHeight p (x + -e) ≤ ulmHeight p x := hprop ⟨-e, E.neg_mem he⟩
    rw [show x + -e = g by rw [← hxeg]; abel, hβ] at hle
    exact (Order.lt_succ β).not_ge
      (WithTop.coe_le_coe.mp ((coe_le_ulmHeight_of_mem p g _ hg).trans hle))
  · exact AddSubgroup.mem_sup.mpr ⟨-(s : G), E.neg_mem s.property, x + s,
      mem_ulmSubgroup_succ_of_lt_ulmHeight p (x + s) β hlt, by abel⟩

/-! ### The Proper Root Lemma -/

/-- The room of `E + G_{β+1}` at `β` is the Hill space of `E` at `β`: both are `P_β` modulo
`(E + G_{β+1}) ∩ P_β`. -/
lemma roomSubmodule_sup_eq_hillSubmodule (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomSubmodule p (E ⊔ ulmSubgroup p (Order.succ β)) β = hillSubmodule p E β := by
  unfold roomSubmodule hillSubmodule roomDen hillDen
  rw [inf_comm]

/-- The Hill space `P_β / ((E + G_{β+1}) ∩ P_β)` is zero exactly when
`P_β ⊆ E + G_{β+1}`; this is `room_subsingleton_iff` for the subgroup `E + G_{β+1}`. -/
theorem hillSubmodule_eq_top_iff (E : AddSubgroup G) (β : Ordinal.{0}) :
    hillSubmodule p E β = ⊤ ↔
      pSocleAt p β (G := G) ≤ E ⊔ ulmSubgroup p (Order.succ β) := by
  rw [← roomSubmodule_sup_eq_hillSubmodule]
  exact roomSubmodule_eq_top_iff p _ β

/-- The Hill space of `E` at `β` is nonzero exactly when `P_β ⊄ E + G_{β+1}`, that is, when
some element of order `p` and height exactly `β` is proper with respect to `E`. -/
theorem hillQuotient_nontrivial_iff (E : AddSubgroup G) (β : Ordinal.{0}) :
    Nontrivial (hillQuotient p E β) ↔
      ¬ (pSocleAt p β (G := G) ≤ E ⊔ ulmSubgroup p (Order.succ β)) :=
  Submodule.Quotient.nontrivial_iff.trans (hillSubmodule_eq_top_iff p E β).not

omit hp in
/-- Multiplication by `p` commutes with sums of subgroups: `p(A + B) = pA + pB`. -/
lemma pImage_sup (A B : AddSubgroup G) :
    pImage p (A ⊔ B) = pImage p A ⊔ pImage p B := by
  refine le_antisymm ?_ (sup_le (fun x ⟨y, hy, h⟩ => ⟨y, AddSubgroup.mem_sup_left hy, h⟩)
    fun x ⟨y, hy, h⟩ => ⟨y, AddSubgroup.mem_sup_right hy, h⟩)
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hy
  rw [smul_add]
  exact add_mem (AddSubgroup.mem_sup_left ⟨a, ha, rfl⟩)
    (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)

omit hp in
/-- The jump-space denominator of `E + G_{β+1}` at `β`:
`p((E + G_{β+1}) ∩ G_β) = p(E ∩ G_β) + G_{β+2}`, by the Dedekind modular law and
`p G_{β+1} = G_{β+2}`. -/
lemma jumpDen_sup_eq (E : AddSubgroup G) (β : Ordinal.{0}) :
    jumpDen p (E ⊔ ulmSubgroup p (Order.succ β)) β =
      jumpDen p E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := G) := by
  unfold jumpDen
  rw [sup_comm E, sup_inf_assoc_of_le E (ulmSubgroup_antitone p (Order.le_succ β)),
    pImage_sup, ← ulmSubgroup_succ, sup_comm]

/-- **Proper Root Lemma.** For `E ≤ G`, `y ∈ G` and an ordinal `β`, there is `w ∈ G` with
`p w = y`, `h(w) = β` and `w` proper with respect to `E` if and only if `y ∈ G_{β+1}` and
either the Hill space of `E` at `β` is nonzero or `y ∉ p(E ∩ G_β) + G_{β+2}`. It is the
Relative Root Lemma for the subgroup `E + G_{β+1}`. -/
theorem exists_proper_root_iff (E : AddSubgroup G) (y : G) (β : Ordinal.{0}) :
    (∃ w : G, p • w = y ∧ w ∈ ulmSubgroup p β (G := G) ∧
        w ∉ ulmSubgroup p (Order.succ β) (G := G) ∧ IsProper p E w) ↔
      y ∈ ulmSubgroup p (Order.succ β) (G := G) ∧
        (Nontrivial (hillQuotient p E β) ∨
          y ∉ jumpDen p E β ⊔ ulmSubgroup p (Order.succ (Order.succ β)) (G := G)) := by
  rw [hillQuotient_nontrivial_iff, ← jumpDen_sup_eq, ← exists_root_notMem_iff]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hwβ =>
    ⟨fun ⟨hws, h⟩ => (isProper_iff_notMem_sup p E w β hwβ hws).1 h, fun h => ?_⟩
  have hws := fun h' => h (AddSubgroup.mem_sup_right h')
  exact ⟨hws, (isProper_iff_notMem_sup p E w β hwβ hws).2 h⟩

/-- If the Hill invariant of `E` at `β` is nonzero, then every `y ∈ G_{β+1}` has a `p`-th root
of height exactly `β` that is proper with respect to `E`. This is the first branch of the
Proper Root Lemma, used in the even case. -/
theorem exists_proper_root_of_hillInvariant_pos
    (E : AddSubgroup G) (y : G) (β : Ordinal.{0})
    (hy : y ∈ ulmSubgroup p (Order.succ β) (G := G))
    (hhill : 0 < hillInvariant p E β) :
    ∃ w : G, p • w = y ∧
      w ∈ ulmSubgroup p β (G := G) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := G) ∧
      IsProper p E w :=
  (exists_proper_root_iff p E y β).2
    ⟨hy, .inl ((rank_pos_iff_nontrivial (R := ZMod p)).1 hhill)⟩

/-! ### When the jump space collapses -/

omit hp in
/-- If `E ≤ G_β`, the jump space `S_β(G,E)` is zero: the denominator `p(E ∩ G_β)` is then all
of `pE`, which contains the numerator. This is how a target jump space collapses in the
examples of non-injective jump maps. -/
theorem jumpSpace_subsingleton_of_le (E : AddSubgroup G) (β : Ordinal.{0})
    (hE : E ≤ ulmSubgroup p β (G := G)) :
    Subsingleton (jumpSpace p E β) := by
  rw [QuotientAddGroup.subsingleton_iff, eq_top_iff]
  rintro c -
  obtain ⟨z, hz, hzc⟩ := c.2.1
  exact ⟨z, ⟨hz, hE hz⟩, hzc⟩

omit hp in
/-- If `G_β ≤ E`, the jump space `S_β(G,E)` is zero: every element of the numerator has a
`p`-th root in `G_β`, which then lies in `E ∩ G_β`. -/
theorem jumpSpace_subsingleton_of_ulmSubgroup_le (E : AddSubgroup G)
    (β : Ordinal.{0}) (hE : ulmSubgroup p β (G := G) ≤ E) :
    Subsingleton (jumpSpace p E β) := by
  rw [QuotientAddGroup.subsingleton_iff, eq_top_iff]
  rintro c -
  obtain ⟨z, hz, hzc⟩ := (mem_ulmSubgroup_succ_iff p β (c : G)).mp c.property.2
  exact ⟨z, ⟨hE hz, hz⟩, hzc⟩
