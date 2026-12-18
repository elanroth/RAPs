/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Tuples.Iso
import AbelianPGroups.Characterization.Clauses
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Data.Fintype.Lattice

/-!
# Proper elements, the normalizing lemma, and the two forms of the height conditions

This file is [M, Section 2] (the reduced case) read for groups
that need not be reduced: heights take values in `WithTop Ordinal` and are `⊤` exactly on the
divisible part ([BF], Conventions). Every statement below allows height `⊤`; none
assumes the group reduced.

* **Proper elements** ([M]). `x` is proper with respect to `E` if `h(x + e) ≤ h(x)` for
  every `e ∈ E`: its height is maximal in its coset `x + E`.
* **The characterization of proper elements in [M]** (`isProper_iff_not_mem_sup`): for
  `h(x) = β` an ordinal, `x` is proper iff `x ∉ E + G_{β+1}`. The form that also covers
  `h(x) = ⊤` is `isProper_iff_forall_mem_sup`.
* **The normalization lemma of [M]** (`exists_isProper_of_not_le`): for finite `F ≤ D` with
  `D ⊄ F` there is `x ∈ D \ F` with `px ∈ F` and `x` proper with respect to `F`.
* **The lemma of [M] on adjoining a proper element**: adjoining a proper `x` with `px ∈ E`:
  `⟨E, x⟩ ∩ G_β = (E ∩ G_β) + ⟨x⟩` when `β ≤ h(x)` (`sup_zmultiples_inf_ulmSubgroup_of_le`), and
  `⟨E, x⟩ ∩ G_β = E ∩ G_β` when `h(x) < β` (`IsProper.sup_zmultiples_inf_ulmSubgroup_of_lt`).
* **The proposition of [M] on the equivalent forms of height preservation**, for tuples and
  for maps: "height nondecreasing below `λ`" is
  `g(F ∩ B_γ) ⊆ E ∩ A_γ` for every `γ ≤ λ`, and "height preserving below `λ`" is
  `g(F ∩ B_γ) = E ∩ A_γ` for every `γ ≤ λ`.
* `exists_ulmHeight_eq_of_not_mem`: `x ∉ G_γ` gives an ordinal height `β < γ`.
* **The relative root lemma of [M]** (`exists_root_not_mem_iff`).

## Main definitions
* `IsProper p E x`

## Main results
* `isProper_iff_forall_mem_sup`, `isProper_iff_not_mem_sup` (the characterization of proper
  elements).
* `isProper_iff_ulmHeight_add_eq_min`, `IsProper.ulmHeight_add_eq_min`: for proper `x` and
  `e ∈ E`, `h(x + e) = min (h x) (h e)`.
* `IsProper.zsmul_of_not_dvd`, `IsProper.ulmHeight_add_zsmul` (the remark after the
  characterization of proper elements).
* `exists_isProper_add`, `exists_isProper_of_not_le` (the normalization lemma).
* `sup_zmultiples_inf_ulmSubgroup_of_le`, `IsProper.sup_zmultiples_inf_ulmSubgroup_of_lt`
  (the lemma on adjoining a proper element).
* `min_ulmHeight_le_min_iff`, `min_ulmHeight_eq_min_iff` (pointwise form of the
  proposition on height forms);
  `htNondecBelow_iff_forall_mem`, `htPresBelow_iff_forall_mem` (coefficient form);
  `htNondecBelow_iff_map_le`, `htPresBelow_iff_map_eq` (the subgroup form, through the isomorphism
  `QFEquiv.addEquiv : ⟨b̄⟩ ≃+ ⟨ā⟩`); `forall_min_ulmHeight_le_iff_htFloorAt`,
  `forall_min_ulmHeight_le_iff_map_le`, `forall_min_ulmHeight_eq_iff_map_eq` (for any map or
  isomorphism `F → E`).
* `exists_ulmHeight_eq_of_not_mem`, `exists_root_not_mem_iff`.
-/

universe u

open Order

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-! ### Exact heights below a level -/

/-- If `x ∉ G_γ`, then `x` has an ordinal height, and it is `< γ`. -/
theorem exists_ulmHeight_eq_of_not_mem {γ : Ordinal.{u}} {x : G}
    (hx : x ∉ ulmSubgroup p G γ) : ∃ β < γ, ulmHeight p G x = β := by
  have hlt := ulmHeight_lt_coe_iff.2 hx
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  exact ⟨β, WithTop.coe_lt_coe.1 (hβ ▸ hlt), hβ.symm⟩

/-! ### Proper elements -/

variable (p) in
/-- **Proper element** ([M]): `x` is proper with respect to the subgroup `E` if
`h(x + e) ≤ h(x)` for every `e ∈ E`, that is, `x` has the largest height in its coset `x + E`.
Heights are read in the whole group `G` (the group of `E`), in `WithTop Ordinal`.

Degenerate cases: every `x` is proper with respect to `⊥` (`isProper_bot`); an element of height
`⊤` (an element of the divisible part, for instance `0`) is proper with respect to every `E`
(`isProper_of_ulmHeight_eq_top`); an element of `E` is proper with respect to `E` only if it has
height `⊤` (`IsProper.ulmHeight_eq_top_of_mem`). -/
def IsProper (E : AddSubgroup G) (x : G) : Prop :=
  ∀ e ∈ E, ulmHeight p G (x + e) ≤ ulmHeight p G x

section Proper

variable {E F : AddSubgroup G} {x e : G}

theorem isProper_iff : IsProper p E x ↔ ∀ e ∈ E, ulmHeight p G (x + e) ≤ ulmHeight p G x :=
  Iff.rfl

/-- Every element is proper with respect to the zero subgroup. -/
theorem isProper_bot (x : G) : IsProper p (⊥ : AddSubgroup G) x := fun e he => by
  rw [AddSubgroup.mem_bot.1 he, add_zero]

/-- An element of height `⊤` is proper with respect to every subgroup. -/
theorem isProper_of_ulmHeight_eq_top (hx : ulmHeight p G x = ⊤) : IsProper p E x :=
  fun _ _ => hx ▸ le_top

/-- An element of the divisible part is proper with respect to every subgroup. -/
theorem isProper_of_mem_divisiblePart (hx : x ∈ divisiblePart p G) : IsProper p E x :=
  isProper_of_ulmHeight_eq_top (ulmHeight_eq_top_iff.2 hx)

/-- `0` is proper with respect to every subgroup. -/
theorem isProper_zero : IsProper p E (0 : G) :=
  isProper_of_ulmHeight_eq_top ulmHeight_zero

/-- Properness passes to smaller subgroups. -/
theorem IsProper.mono (hx : IsProper p E x) (hFE : F ≤ E) : IsProper p F x :=
  fun e he => hx e (hFE he)

/-- An element of `E` that is proper with respect to `E` has height `⊤` (take `e = -x`). -/
theorem IsProper.ulmHeight_eq_top_of_mem (hx : IsProper p E x) (hxE : x ∈ E) :
    ulmHeight p G x = ⊤ := by
  have := hx (-x) (E.neg_mem hxE)
  rwa [add_neg_cancel, ulmHeight_zero, top_le_iff] at this

/-- A proper element whose height is an ordinal is not in `E`. -/
theorem IsProper.not_mem (hx : IsProper p E x) (hxt : ulmHeight p G x ≠ ⊤) : x ∉ E :=
  fun hxE => hxt (hx.ulmHeight_eq_top_of_mem hxE)

/-- `-x` is proper iff `x` is. -/
theorem IsProper.neg (hx : IsProper p E x) : IsProper p E (-x) := fun e he => by
  rw [show -x + e = -(x + -e) by abel, ulmHeight_neg, ulmHeight_neg]
  exact hx (-e) (E.neg_mem he)

@[simp]
theorem isProper_neg_iff : IsProper p E (-x) ↔ IsProper p E x :=
  ⟨fun h => by simpa using h.neg, IsProper.neg⟩

/-- **Properness by the filtration.** `x` is proper with respect to `E` iff, for every ordinal
`β`, `x ∈ E + G_β` implies `x ∈ G_β`. This form needs no case split on `h(x) = ⊤`. -/
theorem isProper_iff_forall_mem_sup :
    IsProper p E x ↔ ∀ β : Ordinal.{u}, x ∈ E ⊔ ulmSubgroup p G β → x ∈ ulmSubgroup p G β := by
  constructor
  · intro hx β hβ
    obtain ⟨e, he, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hβ
    have h1 := hx (-e) (E.neg_mem he)
    rw [add_neg_cancel_comm] at h1
    exact coe_le_ulmHeight_iff.1 ((coe_le_ulmHeight_iff.2 hz).trans h1)
  · intro h e he
    refine ulmHeight_le_ulmHeight_iff.2 fun β hβ => h β ?_
    exact AddSubgroup.mem_sup.2 ⟨-e, E.neg_mem he, x + e, hβ, by abel⟩

/-- **Characterization of proper elements** ([M]). If `h(x) = β` is an ordinal, then `x` is
proper with respect to `E` iff `x ∉ E + G_{β+1}`. (The paper assumes `x ≠ 0`; here `h(x) = β`
already excludes the divisible part. For `h(x) = ⊤` see `isProper_of_ulmHeight_eq_top`.) -/
theorem isProper_iff_not_mem_sup {β : Ordinal.{u}} (hx : ulmHeight p G x = β) :
    IsProper p E x ↔ x ∉ E ⊔ ulmSubgroup p G (β + 1) := by
  have hmem := ulmHeight_eq_coe_iff.1 hx
  rw [isProper_iff_forall_mem_sup]
  refine ⟨fun h hsup => hmem.2 (h _ hsup), fun h γ hγ => ?_⟩
  rcases le_or_gt γ β with hγβ | hβγ
  · exact ulmSubgroup_le_of_le hγβ hmem.1
  · exact absurd (sup_le_sup_left (ulmSubgroup_le_of_le (Order.add_one_le_iff.2 hβγ)) E hγ) h

/-- **Heights in the coset of a proper element.** If `x` is proper with respect to `E` and
`e ∈ E`, then `h(x + e) = min (h x) (h e)`. -/
theorem IsProper.ulmHeight_add_eq_min (hx : IsProper p E x) (he : e ∈ E) :
    ulmHeight p G (x + e) = min (ulmHeight p G x) (ulmHeight p G e) := by
  rcases lt_or_ge (ulmHeight p G e) (ulmHeight p G x) with hlt | hge
  · rw [ulmHeight_add_eq_right_of_lt hlt, min_eq_right hlt.le]
  · rw [min_eq_left hge]
    exact le_antisymm (hx e he)
      ((min_eq_left hge).symm.trans_le (min_ulmHeight_le_ulmHeight_add x e))

/-- Properness as the ultrametric equality: `x` is proper with respect to `E` iff
`h(x + e) = min (h x) (h e)` for every `e ∈ E`. -/
theorem isProper_iff_ulmHeight_add_eq_min :
    IsProper p E x ↔
      ∀ e ∈ E, ulmHeight p G (x + e) = min (ulmHeight p G x) (ulmHeight p G e) :=
  ⟨fun hx _ he => hx.ulmHeight_add_eq_min he, fun h e he => (h e he).trans_le (min_le_left _ _)⟩

/-- Multiples prime to `p` of a proper element are proper (the remark after the characterization
of proper elements in [M]). -/
theorem IsProper.nsmul_of_coprime [IsPPrimary p G] (hx : IsProper p E x) {n : ℕ}
    (hn : n.Coprime p) : IsProper p E (n • x) := by
  intro e he
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  obtain ⟨m, hm⟩ := exists_zsmul_nsmul_eq_of_coprime hk hn
  rw [ulmHeight_nsmul_of_coprime hn]
  calc ulmHeight p G (n • x + e) ≤ ulmHeight p G (m • (n • x + e)) :=
        ulmHeight_le_ulmHeight_zsmul m _
    _ = ulmHeight p G (x + m • e) := by rw [zsmul_add, hm]
    _ ≤ ulmHeight p G x := hx _ (E.zsmul_mem he m)

/-- Integer multiples `n • x` with `|n|` prime to `p` of a proper element are proper. -/
theorem IsProper.zsmul_of_coprime [IsPPrimary p G] (hx : IsProper p E x) {n : ℤ}
    (hn : n.natAbs.Coprime p) : IsProper p E (n • x) := by
  rcases Int.natAbs_eq n with h | h <;> rw [h] <;>
    simpa only [neg_zsmul, natCast_zsmul, isProper_neg_iff] using hx.nsmul_of_coprime hn

/-- For `p` prime: `n • x` is proper whenever `x` is and `p ∤ n`. -/
theorem IsProper.zsmul_of_not_dvd [IsPPrimary p G] [hp : Fact p.Prime] (hx : IsProper p E x)
    {n : ℤ} (hn : ¬(p : ℤ) ∣ n) : IsProper p E (n • x) := by
  refine hx.zsmul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp.out).2 ?_).symm
  rwa [← Int.natCast_dvd]

/-- **Heights in `⟨E, x⟩` off `E`.** For `p` prime, `x` proper with respect to `E`, `e ∈ E` and
`p ∤ n`: `h(e + n x) = min (h e) (h x)`. -/
theorem IsProper.ulmHeight_add_zsmul [IsPPrimary p G] [Fact p.Prime] (hx : IsProper p E x)
    (he : e ∈ E) {n : ℤ} (hn : ¬(p : ℤ) ∣ n) :
    ulmHeight p G (e + n • x) = min (ulmHeight p G e) (ulmHeight p G x) := by
  rw [add_comm, (hx.zsmul_of_not_dvd hn).ulmHeight_add_eq_min he, ulmHeight_zsmul_of_coprime,
    min_comm]
  exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (by rwa [← Int.natCast_dvd])).symm

/-- For `p` prime, `x` proper with respect to `E`, `e ∈ E` and `0 < r < p`:
`h(e + r • x) = min (h e) (h x)` (natural-number form of `IsProper.ulmHeight_add_zsmul`). -/
theorem IsProper.ulmHeight_add_nsmul [IsPPrimary p G] [Fact p.Prime] (hx : IsProper p E x)
    (he : e ∈ E) {r : ℕ} (hr0 : r ≠ 0) (hrp : r < p) :
    ulmHeight p G (e + r • x) = min (ulmHeight p G e) (ulmHeight p G x) := by
  rw [← natCast_zsmul]
  exact hx.ulmHeight_add_zsmul he
    (Int.natCast_dvd_natCast.not.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hrp))

/-! ### The normalizing lemma ([M] Lemma 2.5) -/

/-- Every coset of a finite subgroup contains a proper element: for finite `F` and any `x`, some
`x + f` (`f ∈ F`) has the largest height in `x + F`. -/
theorem exists_isProper_add (F : AddSubgroup G) [Finite F] (x : G) :
    ∃ f ∈ F, IsProper p F (x + f) := by
  obtain ⟨f₀, hf₀⟩ := Finite.exists_max fun f : F => ulmHeight p G (x + f)
  refine ⟨f₀, f₀.2, fun e he => ?_⟩
  have := hf₀ (f₀ + ⟨e, he⟩)
  rwa [AddSubgroup.coe_add, ← add_assoc] at this

/-- **The normalization lemma** ([M]), from a given element: if `F ≤ D`, `F` is finite,
`d ∈ D` and `d ∉ F`, there is `x ∈ D \ F` with `p • x ∈ F` and `x` proper with respect to `F`.
In a `p`-primary group; `x = p^(j-1) d + f` with `j ≥ 1` least such that `p^j d ∈ F`. As in
`exists_isProper_of_not_le`, `x` may have height `⊤` in a non-reduced group. -/
theorem exists_isProper_of_mem_of_not_mem [IsPPrimary p G] {F D : AddSubgroup G} [Finite F]
    (hFD : F ≤ D) {d : G} (hd : d ∈ D) (hdF : d ∉ F) :
    ∃ x ∈ D, x ∉ F ∧ p • x ∈ F ∧ IsProper p F x := by
  classical
  have hex : ∃ j : ℕ, p ^ j • d ∈ F := by
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) d
    exact ⟨k, hk ▸ F.zero_mem⟩
  set j := Nat.find hex
  have hjF : p ^ j • d ∈ F := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h0 => hdF (by simpa [h0] using hjF)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hiF : p ^ i • d ∉ F := Nat.find_min hex (by omega)
  have hpi : p • p ^ i • d = p ^ j • d := by rw [smul_smul, ← pow_succ', hi]
  obtain ⟨f, hf, hprop⟩ := exists_isProper_add (p := p) F (p ^ i • d)
  refine ⟨p ^ i • d + f, D.add_mem (D.nsmul_mem hd _) (hFD hf), fun h => hiF ?_, ?_, hprop⟩
  · simpa using F.sub_mem h hf
  · rw [smul_add, hpi]
    exact F.add_mem hjF (F.nsmul_mem hf p)

/-- **The normalization lemma** ([M]): if `F ≤ D` with `F` finite and `D \ F` nonempty, there
is `x ∈ D \ F` with (i) `p • x ∈ F` and (ii) `x` proper with respect to `F`. In a non-reduced
group `x` may have height `⊤` (when `x + F` meets the divisible part; see
`ProperTests.isProper_top_not_mem` in `Examples/Tests.lean`); `h x` is an ordinal when `G` is
reduced. Consumers (Lemma M, the case `h(x) ≥ δ + ω`) must not assume an ordinal height. -/
theorem exists_isProper_of_not_le [IsPPrimary p G] {F D : AddSubgroup G} [Finite F]
    (hFD : F ≤ D) (hDF : ¬D ≤ F) : ∃ x ∈ D, x ∉ F ∧ p • x ∈ F ∧ IsProper p F x := by
  obtain ⟨d, hd, hdF⟩ := IsConcreteLE.not_le_iff_exists.1 hDF
  exact exists_isProper_of_mem_of_not_mem hFD hd hdF

/-! ### Adjoining a proper element ([M]) -/

/-- **Adjoining a proper element, first half.** If `β ≤ h(x)`, then
`⟨E, x⟩ ∩ G_β = (E ∩ G_β) + ⟨x⟩` (Dedekind's modular law; no properness needed). -/
theorem sup_zmultiples_inf_ulmSubgroup_of_le {β : Ordinal.{u}}
    (hβ : (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x) :
    (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p G β =
      (E ⊓ ulmSubgroup p G β) ⊔ AddSubgroup.zmultiples x := by
  have hle : AddSubgroup.zmultiples x ≤ ulmSubgroup p G β :=
    AddSubgroup.zmultiples_le.2 (coe_le_ulmHeight_iff.1 hβ)
  rw [sup_comm, sup_inf_assoc_of_le E hle, sup_comm]

/-- **Adjoining a proper element, second half.** For `p` prime, if `x` is proper with respect to
`E`, `p • x ∈ E` and `h(x) < β`, then `⟨E, x⟩ ∩ G_β = E ∩ G_β`. -/
theorem IsProper.sup_zmultiples_inf_ulmSubgroup_of_lt [IsPPrimary p G] [Fact p.Prime]
    (hx : IsProper p E x) (hpx : p • x ∈ E) {β : Ordinal.{u}}
    (hβ : ulmHeight p G x < β) :
    (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p G β = E ⊓ ulmSubgroup p G β := by
  refine le_antisymm (fun y hy => ?_) (inf_le_inf_right _ le_sup_left)
  obtain ⟨hy, hyβ⟩ := AddSubgroup.mem_inf.1 hy
  refine AddSubgroup.mem_inf.2 ⟨?_, hyβ⟩
  obtain ⟨e, he, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hy
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    refine E.add_mem he ?_
    rw [mul_comm, mul_zsmul, natCast_zsmul]
    exact E.zsmul_mem hpx k
  · have h1 := coe_le_ulmHeight_iff.2 hyβ
    rw [hx.ulmHeight_add_zsmul he hn] at h1
    exact absurd hβ (h1.trans (min_le_right _ _)).not_gt

/-- Adjoining a proper element, as a membership test: for `p` prime, `x` proper with respect to `E`,
`p • x ∈ E` and `h(x) < β`, an element `e + n • x` of `⟨E, x⟩` lies in `G_β` only if it lies in
`E`. -/
theorem IsProper.mem_of_mem_sup_zmultiples [IsPPrimary p G] [Fact p.Prime]
    (hx : IsProper p E x) (hpx : p • x ∈ E) {β : Ordinal.{u}} (hβ : ulmHeight p G x < β) {y : G}
    (hy : y ∈ E ⊔ AddSubgroup.zmultiples x) (hyβ : y ∈ ulmSubgroup p G β) : y ∈ E :=
  ((hx.sup_zmultiples_inf_ulmSubgroup_of_lt hpx hβ).le ⟨hy, hyβ⟩).1

/-! ### The relative root lemma -/

/-- **Relative root lemma** ([M]): `y` has a `p`-th root `w ∈ G_β` outside `E`
iff `y ∈ G_{β+1}` and either `P_β ⊄ E` or `y ∉ p(E ∩ G_β)`. -/
theorem exists_root_not_mem_iff (E : AddSubgroup G) (y : G) (β : Ordinal.{u}) :
    (∃ w : G, p • w = y ∧ w ∈ ulmSubgroup p G β ∧ w ∉ E) ↔
      y ∈ ulmSubgroup p G (β + 1) ∧ (¬socle p G β ≤ E ∨ y ∉ jumpDen p E β) := by
  constructor
  · rintro ⟨w, rfl, hwβ, hwE⟩
    refine ⟨mem_ulmSubgroup_add_one.2 ⟨w, hwβ, rfl⟩, or_iff_not_imp_left.2 fun hPE hy => ?_⟩
    obtain ⟨z, hz, hpz⟩ := mem_mulP.1 hy
    obtain ⟨hzE, hzβ⟩ := AddSubgroup.mem_inf.1 hz
    have hsub : w - z ∈ socle p G β :=
      mem_socle.2 ⟨(ulmSubgroup p G β).sub_mem hwβ hzβ, by rw [smul_sub, hpz, sub_self]⟩
    exact hwE (by simpa using E.add_mem (not_not.1 hPE hsub) hzE)
  · rintro ⟨hy, hdisj⟩
    obtain ⟨w, hwβ, rfl⟩ := mem_ulmSubgroup_add_one.1 hy
    by_cases hwE : w ∈ E
    · obtain ⟨z, hzP, hzE⟩ := IsConcreteLE.not_le_iff_exists.1 <| hdisj.resolve_right
        fun h => h (mem_mulP.2 ⟨w, AddSubgroup.mem_inf.2 ⟨hwE, hwβ⟩, rfl⟩)
      obtain ⟨hzβ, hz0⟩ := mem_socle.1 hzP
      refine ⟨w + z, by rw [smul_add, hz0, add_zero], (ulmSubgroup p G β).add_mem hwβ hzβ,
        fun h => hzE (by simpa using E.sub_mem h hwE)⟩
    · exact ⟨w, rfl, hwβ, hwE⟩

end Proper

/-! ### The two forms of the height conditions ([M]) -/

section HeightForms

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Height forms, part (1), pointwise.** For `x ∈ B`, `y ∈ A` and any bound `l`
(an ordinal or `⊤`): `min (h x) l ≤ min (h y) l` iff, for every ordinal `γ ≤ l`, `x ∈ B_γ`
implies `y ∈ A_γ`. -/
theorem min_ulmHeight_le_min_iff {x : B} {y : A} {l : WithTop Ordinal.{u}} :
    min (ulmHeight p B x) l ≤ min (ulmHeight p A y) l ↔
      ∀ γ : Ordinal.{u}, (γ : WithTop Ordinal.{u}) ≤ l →
        x ∈ ulmSubgroup p B γ → y ∈ ulmSubgroup p A γ := by
  rw [le_min_iff, and_iff_left (min_le_right _ _), le_ulmHeight_iff]
  refine forall_congr' fun γ => ?_
  rw [le_min_iff, coe_le_ulmHeight_iff]
  exact ⟨fun h hl hx => h ⟨hx, hl⟩, fun h hγ => h hγ.2 hγ.1⟩

/-- **Height forms, part (2), pointwise.** `min (h x) l = min (h y) l` iff, for every
ordinal `γ ≤ l`, `x ∈ B_γ ↔ y ∈ A_γ`. -/
theorem min_ulmHeight_eq_min_iff {x : B} {y : A} {l : WithTop Ordinal.{u}} :
    min (ulmHeight p B x) l = min (ulmHeight p A y) l ↔
      ∀ γ : Ordinal.{u}, (γ : WithTop Ordinal.{u}) ≤ l →
        (x ∈ ulmSubgroup p B γ ↔ y ∈ ulmSubgroup p A γ) := by
  rw [le_antisymm_iff, min_ulmHeight_le_min_iff, min_ulmHeight_le_min_iff]
  simp only [iff_def, imp_and, forall_and]

section Maps

variable {F : AddSubgroup B} {E : AddSubgroup A}

/-- **Height forms, part (1), for a map `g : F → E`, in `HtFloorAt` form.** `g` is height
nondecreasing below `l` iff it satisfies `HtFloorAt` (`g(F ∩ B_γ) ⊆ A_γ`) at every `γ ≤ l`. -/
theorem forall_min_ulmHeight_le_iff_htFloorAt (g : F →+ E) {l : Ordinal.{u}} :
    (∀ y : F, min (ulmHeight p B y) (l : WithTop Ordinal.{u}) ≤
        min (ulmHeight p A (g y)) (l : WithTop Ordinal.{u})) ↔
      ∀ γ ≤ l, HtFloorAt p g γ := by
  simp_rw [min_ulmHeight_le_min_iff, WithTop.coe_le_coe, HtFloorAt]
  exact ⟨fun h γ hγ y => h y γ hγ, fun h y γ hγ => h γ hγ y⟩

/-- **Height forms, part (1), subgroup form, for a map `g : F → E`.** `g` is height
nondecreasing below `l` iff `g(F ∩ B_γ) ⊆ E ∩ A_γ` for every `γ ≤ l` (both sides as subgroups of
`F` and `E`). -/
theorem forall_min_ulmHeight_le_iff_map_le (g : F →+ E) {l : Ordinal.{u}} :
    (∀ y : F, min (ulmHeight p B y) (l : WithTop Ordinal.{u}) ≤
        min (ulmHeight p A (g y)) (l : WithTop Ordinal.{u})) ↔
      ∀ γ ≤ l, ((ulmSubgroup p B γ).addSubgroupOf F).map g ≤
        (ulmSubgroup p A γ).addSubgroupOf E := by
  rw [forall_min_ulmHeight_le_iff_htFloorAt]
  exact forall₂_congr fun γ _ => by rw [AddSubgroup.map_le_iff_le_comap]; rfl

/-- **Height forms, part (2), subgroup form, for an isomorphism `g : F ≃ E`.** `g` is height
preserving below `l` iff `g(F ∩ B_γ) = E ∩ A_γ` for every `γ ≤ l`. -/
theorem forall_min_ulmHeight_eq_iff_map_eq (g : F ≃+ E) {l : Ordinal.{u}} :
    (∀ y : F, min (ulmHeight p B y) (l : WithTop Ordinal.{u}) =
        min (ulmHeight p A (g y)) (l : WithTop Ordinal.{u})) ↔
      ∀ γ ≤ l, ((ulmSubgroup p B γ).addSubgroupOf F).map g.toAddMonoidHom =
        (ulmSubgroup p A γ).addSubgroupOf E := by
  simp_rw [min_ulmHeight_eq_min_iff, WithTop.coe_le_coe]
  constructor
  · intro h γ hγ
    ext z
    rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf,
      h (g.symm z) γ hγ, AddEquiv.apply_symm_apply]
  · intro h y γ hγ
    have := SetLike.ext_iff.1 (h γ hγ) (g y)
    rwa [AddSubgroup.mem_map_equiv, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_addSubgroupOf, AddEquiv.symm_apply_apply] at this

end Maps

section Tuples

variable {n : ℕ} {a : Fin n → A} {b : Fin n → B} {l : Ordinal.{u}}

/-- **Height forms, part (1), coefficient form.** `g : ⟨b̄⟩ → ⟨ā⟩` is height nondecreasing
below `l` iff, for every `γ ≤ l` and every coefficient vector `c`, `∑ c • b ∈ B_γ` implies
`∑ c • a ∈ A_γ`. -/
theorem htNondecBelow_iff_forall_mem :
    HtNondecBelow p a b l ↔ ∀ γ ≤ l, ∀ c : Fin n → ℤ,
      tupleComb b c ∈ ulmSubgroup p B γ → tupleComb a c ∈ ulmSubgroup p A γ := by
  simp_rw [HtNondecBelow, min_ulmHeight_le_min_iff, WithTop.coe_le_coe]
  exact ⟨fun h γ hγ c => h c γ hγ, fun h c γ hγ => h γ hγ c⟩

/-- **Height forms, part (2), coefficient form.** `g : ⟨b̄⟩ → ⟨ā⟩` is height preserving
below `l` iff, for every `γ ≤ l` and every coefficient vector `c`, `∑ c • b ∈ B_γ ↔
∑ c • a ∈ A_γ`. -/
theorem htPresBelow_iff_forall_mem :
    HtPresBelow p a b l ↔ ∀ γ ≤ l, ∀ c : Fin n → ℤ,
      (tupleComb b c ∈ ulmSubgroup p B γ ↔ tupleComb a c ∈ ulmSubgroup p A γ) := by
  simp_rw [HtPresBelow, min_ulmHeight_eq_min_iff, WithTop.coe_le_coe]
  exact ⟨fun h γ hγ c => h c γ hγ, fun h c γ hγ => h γ hγ c⟩

/-- A condition on pairs `(∑ c • b, ∑ c • a)` over all coefficient vectors `c` is the same
condition on pairs `(y, g y)` over `y ∈ ⟨b̄⟩`, with `g = h.addEquiv` (both lemmas below). -/
private theorem forall_tupleComb_iff_forall_addEquiv (h : QFEquiv a b) (R : B → A → Prop) :
    (∀ c, R (tupleComb b c) (tupleComb a c)) ↔ ∀ y : tupleSpan b, R y (h.addEquiv y) := by
  refine ⟨fun hl ⟨y, hy⟩ => ?_, fun hl c => ?_⟩
  · obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hy
    rw [h.addEquiv_tupleComb]
    exact hl c
  · simpa only [h.addEquiv_tupleComb] using hl ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩

/-- Under (a), `HtNondecBelow` says that the isomorphism `g = h.addEquiv : ⟨b̄⟩ ≃+ ⟨ā⟩` is
height nondecreasing below `l` elementwise. -/
theorem htNondecBelow_iff_forall_addEquiv (h : QFEquiv a b) :
    HtNondecBelow p a b l ↔ ∀ y : tupleSpan b,
      min (ulmHeight p B y) (l : WithTop Ordinal.{u}) ≤
        min (ulmHeight p A (h.addEquiv y)) (l : WithTop Ordinal.{u}) :=
  forall_tupleComb_iff_forall_addEquiv h fun x z => min (ulmHeight p B x) (l : WithTop Ordinal.{u})
    ≤ min (ulmHeight p A z) (l : WithTop Ordinal.{u})

/-- Under (a), `HtPresBelow` says that the isomorphism `g = h.addEquiv : ⟨b̄⟩ ≃+ ⟨ā⟩` is height
preserving below `l` elementwise. -/
theorem htPresBelow_iff_forall_addEquiv (h : QFEquiv a b) :
    HtPresBelow p a b l ↔ ∀ y : tupleSpan b,
      min (ulmHeight p B y) (l : WithTop Ordinal.{u}) =
        min (ulmHeight p A (h.addEquiv y)) (l : WithTop Ordinal.{u}) :=
  forall_tupleComb_iff_forall_addEquiv h fun x z => min (ulmHeight p B x) (l : WithTop Ordinal.{u})
    = min (ulmHeight p A z) (l : WithTop Ordinal.{u})

/-- **Height forms, part (1), for tuples, subgroup form.** Under (a), with
`g = h.addEquiv : ⟨b̄⟩ ≃+ ⟨ā⟩`: `g` is height nondecreasing below `l` iff
`g(⟨b̄⟩ ∩ B_γ) ⊆ ⟨ā⟩ ∩ A_γ` for every `γ ≤ l`. -/
theorem htNondecBelow_iff_map_le (h : QFEquiv a b) :
    HtNondecBelow p a b l ↔ ∀ γ ≤ l,
      ((ulmSubgroup p B γ).addSubgroupOf (tupleSpan b)).map h.addEquiv.toAddMonoidHom ≤
        (ulmSubgroup p A γ).addSubgroupOf (tupleSpan a) := by
  rw [htNondecBelow_iff_forall_addEquiv h]
  exact forall_min_ulmHeight_le_iff_map_le h.addEquiv.toAddMonoidHom

/-- **Height forms, part (2), for tuples, subgroup form.** Under (a), with
`g = h.addEquiv : ⟨b̄⟩ ≃+ ⟨ā⟩`: `g` is height preserving below `l` iff
`g(⟨b̄⟩ ∩ B_γ) = ⟨ā⟩ ∩ A_γ` for every `γ ≤ l`. -/
theorem htPresBelow_iff_map_eq (h : QFEquiv a b) :
    HtPresBelow p a b l ↔ ∀ γ ≤ l,
      ((ulmSubgroup p B γ).addSubgroupOf (tupleSpan b)).map h.addEquiv.toAddMonoidHom =
        (ulmSubgroup p A γ).addSubgroupOf (tupleSpan a) := by
  rw [htPresBelow_iff_forall_addEquiv h]
  exact forall_min_ulmHeight_eq_iff_map_eq h.addEquiv

/-- Height preserving below `l` is height nondecreasing in both directions. -/
theorem htPresBelow_iff_htNondecBelow_and :
    HtPresBelow p a b l ↔ HtNondecBelow p a b l ∧ HtNondecBelow p b a l :=
  ⟨fun h => ⟨fun c => (h c).le, fun c => (h c).ge⟩, fun h c => le_antisymm (h.1 c) (h.2 c)⟩

/-- Smaller bounds: height preserving below `l` gives height preserving below every `l' ≤ l`. -/
theorem HtPresBelow.mono {l' : Ordinal.{u}} (h : HtPresBelow p a b l) (hl : l' ≤ l) :
    HtPresBelow p a b l' := by
  rw [htPresBelow_iff_forall_mem] at h ⊢
  exact fun γ hγ => h γ (hγ.trans hl)

/-- Smaller bounds: height nondecreasing below `l` gives it below every `l' ≤ l`. -/
theorem HtNondecBelow.mono {l' : Ordinal.{u}} (h : HtNondecBelow p a b l) (hl : l' ≤ l) :
    HtNondecBelow p a b l' := by
  rw [htNondecBelow_iff_forall_mem] at h ⊢
  exact fun γ hγ => h γ (hγ.trans hl)

end Tuples

end HeightForms

end AbelianPGroups
