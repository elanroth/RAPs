/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Basic
import AbelianPGroups.Basic.PPrimary
import Mathlib.Order.FixedPoints

/-!
# The divisible part, reduced groups, and the length of the reduced part

The Ulm filtration decreases and stabilizes; where it stabilizes it is the largest `p`-divisible
subgroup `D = ⋂_β G_β` ([Sc, Section 2.2]). For a `p`-group this is the largest
divisible subgroup. We define

* `divisiblePart p G := (mulP p G).gfp`, the largest subgroup `H` with `pH = H` (Knaster-Tarski);
* `IsReduced p G := divisiblePart p G = ⊥`;
* `reducedLength p G := sInf {β | G_β = G_{β+1}}`, the least ordinal where the filtration
  stabilizes. The set is nonempty for every `G` (`gfpApprox` stabilizes at
  `ord (succ #(AddSubgroup G))`), so there is no junk value. It equals the length `λ_G` of the
  reduced part `R` in any splitting `G = D ⊕ R` (Barwise-Eklof convention, [BF,
  Section 1]), because `G_β = D ⊕ R_β` ((F), [Sc, Lemma 2.2]); and on a reduced
  group it is the usual length, the least `β` with `G_β = 0`.

## Main results
* `divisiblePart_eq_iInf`, `mem_divisiblePart_iff` : `D = ⋂_β G_β`.
* `mulP_divisiblePart` : `pD = D`; `le_divisiblePart_of_le_mulP` : every `H ≤ pH` lies in `D`.
* `mem_divisiblePart_iff_exists_nsmul` : `x ∈ D ↔ ∃ y ∈ D, p • y = x`.
* `divisiblePart_eq_bot_of_finite` : a finite `p`-group has `D = 0`.
* `ulmSubgroup_reducedLength` : `G_λ = D`; `ulmSubgroup_eq_divisiblePart_of_le` : `G_β = D` for
  `β ≥ λ` (first clause of Fact T); `ulmSubgroup_eq_divisiblePart_iff`;
  `reducedLength_eq_zero_iff` (`λ = 0 ↔ D = G`).
* `isReduced_iff_exists_ulmSubgroup_eq_bot`.
* `ReducedScott.isReduced_punit`, `ReducedScott.reducedLength_punit` : the trivial group is
  reduced of length `0`.
-/

universe u

open Order Cardinal

namespace AbelianPGroups

variable (p : ℕ) (G : Type u) [AddCommGroup G]

/-- **The divisible part** `D_G` ([Sc, Section 2.2]): the largest subgroup `H` of
`G` with `pH = H`, i.e. the greatest fixed point of `H ↦ pH`. It equals `⋂_β G_β`
(`divisiblePart_eq_iInf`) and, for a `p`-primary group, it is the largest divisible subgroup. -/
noncomputable def divisiblePart : AddSubgroup G := (mulP p G).gfp

/-- `G` is **reduced**: it has no nonzero `p`-divisible subgroup (for a `p`-group: no nonzero
divisible subgroup). Mathlib's `IsReduced` is about rings; this one lives in our namespace. -/
def IsReduced : Prop := divisiblePart p G = ⊥

/-- **The length of the reduced part** `λ_G`: the least ordinal `β` with `G_β = G_{β+1}`.
Equivalently (`ulmSubgroup_eq_divisiblePart_iff`) the least `β` with `G_β = D_G`. For a divisible
group it is `0`; for a reduced group it is the least `β` with `G_β = 0`; in general it is the length
of any reduced complement of `D_G` (Barwise-Eklof). Used by Facts T and S, Lemma "short", and the
Scott classification; Theorem W itself does not mention it. -/
noncomputable def reducedLength : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | ulmSubgroup p G β = ulmSubgroup p G (β + 1)}

variable {p G}

theorem mulP_gfp_eq : mulP p G (divisiblePart p G) = divisiblePart p G :=
  (mulP p G).map_gfp

/-- `pD = D`. -/
theorem mulP_divisiblePart : mulP p G (divisiblePart p G) = divisiblePart p G := mulP_gfp_eq

/-- Every subgroup `H` with `H ≤ pH` (hence `pH = H`) lies in the divisible part. -/
theorem le_divisiblePart_of_le_mulP {H : AddSubgroup G} (h : H ≤ mulP p G H) :
    H ≤ divisiblePart p G :=
  (mulP p G).le_gfp h

/-- The divisible part lies in every `G_β`. -/
theorem divisiblePart_le_ulmSubgroup (β : Ordinal.{u}) : divisiblePart p G ≤ ulmSubgroup p G β :=
  OrdinalApprox.le_gfpApprox_of_mem_fixedPoints _ mulP_gfp_eq le_top β

/-- The filtration is constant from a level where it is a fixed point of `H ↦ pH`. -/
theorem ulmSubgroup_eq_of_mem_fixedPoints {β γ : Ordinal.{u}} (h : β ≤ γ)
    (hβ : mulP p G (ulmSubgroup p G β) = ulmSubgroup p G β) :
    ulmSubgroup p G γ = ulmSubgroup p G β :=
  OrdinalApprox.gfpApprox_eq_of_mem_fixedPoints _ h hβ

/-- `D = ⋂_β G_β`. -/
theorem divisiblePart_eq_iInf : divisiblePart p G = ⨅ β : Ordinal.{u}, ulmSubgroup p G β := by
  have hfix := OrdinalApprox.gfpApprox_ord_mem_fixedPoint (mulP p G) (x := ⊤) le_top
  change (mulP p G).gfp = ⨅ β : Ordinal.{u}, OrdinalApprox.gfpApprox (mulP p G) ⊤ β
  rw [OrdinalApprox.iInf_gfpApprox_eq_of_mem_fixedPoints _ hfix,
    OrdinalApprox.gfpApprox_ord_eq_gfp]

theorem mem_divisiblePart_iff {x : G} :
    x ∈ divisiblePart p G ↔ ∀ β : Ordinal.{u}, x ∈ ulmSubgroup p G β := by
  rw [divisiblePart_eq_iInf, AddSubgroup.mem_iInf]

/-- Some level of the filtration is a fixed point, so `reducedLength` is the infimum of a
nonempty set. -/
theorem nonempty_stabilization :
    {β : Ordinal.{u} | ulmSubgroup p G β = ulmSubgroup p G (β + 1)}.Nonempty :=
  ⟨ord (succ #(AddSubgroup G)),
    (OrdinalApprox.gfpApprox_ord_mem_fixedPoint (mulP p G) (x := ⊤) le_top).symm.trans
      (ulmSubgroup_add_one _).symm⟩

theorem ulmSubgroup_reducedLength_add_one :
    ulmSubgroup p G (reducedLength p G + 1) = ulmSubgroup p G (reducedLength p G) :=
  (csInf_mem (nonempty_stabilization (p := p) (G := G))).symm

theorem mulP_ulmSubgroup_reducedLength :
    mulP p G (ulmSubgroup p G (reducedLength p G)) = ulmSubgroup p G (reducedLength p G) := by
  rw [← ulmSubgroup_add_one, ulmSubgroup_reducedLength_add_one]

/-- `G_λ = D`, where `λ = reducedLength p G`. -/
theorem ulmSubgroup_reducedLength : ulmSubgroup p G (reducedLength p G) = divisiblePart p G :=
  le_antisymm (le_divisiblePart_of_le_mulP mulP_ulmSubgroup_reducedLength.ge)
    (divisiblePart_le_ulmSubgroup _)

/-- First clause of Fact T: `G_β = D` for every `β ≥ λ`. -/
theorem ulmSubgroup_eq_divisiblePart_of_le {β : Ordinal.{u}} (h : reducedLength p G ≤ β) :
    ulmSubgroup p G β = divisiblePart p G := by
  rw [ulmSubgroup_eq_of_mem_fixedPoints h mulP_ulmSubgroup_reducedLength,
    ulmSubgroup_reducedLength]

/-- `G_β = D` exactly from `λ` on. -/
theorem ulmSubgroup_eq_divisiblePart_iff {β : Ordinal.{u}} :
    ulmSubgroup p G β = divisiblePart p G ↔ reducedLength p G ≤ β := by
  refine ⟨fun h => csInf_le' ?_, ulmSubgroup_eq_divisiblePart_of_le⟩
  change ulmSubgroup p G β = ulmSubgroup p G (β + 1)
  rw [ulmSubgroup_add_one, h, mulP_divisiblePart]

/-- `λ_G = 0` iff `G` is `p`-divisible (`D_G = G`). -/
theorem reducedLength_eq_zero_iff : reducedLength p G = 0 ↔ divisiblePart p G = ⊤ := by
  rw [← nonpos_iff_eq_zero, ← ulmSubgroup_eq_divisiblePart_iff, ulmSubgroup_zero, eq_comm]

/-- Below `λ` the filtration strictly decreases at each step. -/
theorem ulmSubgroup_add_one_ne_of_lt {β : Ordinal.{u}} (h : β < reducedLength p G) :
    ulmSubgroup p G (β + 1) ≠ ulmSubgroup p G β :=
  fun h' => (not_le.2 h) (csInf_le' (Set.mem_ofPred.2 h'.symm))

/-- An element lies in `D` iff it is `p` times an element of `D` (this is `pD = D`). -/
theorem mem_divisiblePart_iff_exists_nsmul {x : G} :
    x ∈ divisiblePart p G ↔ ∃ y ∈ divisiblePart p G, p • y = x := by
  conv_lhs => rw [← mulP_divisiblePart]
  exact mem_mulP

/-- In a finite `p`-group the divisible part is `0`: multiplication by `p` maps `D` onto `D`,
so it is injective, and every element is killed by a power of `p`. -/
theorem divisiblePart_eq_bot_of_finite [Fact p.Prime] [IsPPrimary p G] [Finite G] :
    divisiblePart p G = ⊥ := by
  let D := divisiblePart p G
  let f : D → D := fun y => p • y
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz, hzy⟩ := mem_divisiblePart_iff_exists_nsmul.1 y.2
    exact ⟨⟨z, hz⟩, Subtype.ext (by simp [f, hzy])⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.2 hsurj
  have key (k : ℕ) : ∀ y : D, p ^ k • y = 0 → y = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact fun y hy => hinj (by simp [f, ih _ (by rwa [← mul_nsmul, ← pow_succ'])])
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := p) x
  simpa using congrArg Subtype.val (key k ⟨x, hx⟩ (Subtype.ext (by simpa using hk)))

/-- A group is reduced iff some level of its filtration is `0`. -/
theorem isReduced_iff_exists_ulmSubgroup_eq_bot :
    IsReduced p G ↔ ∃ β : Ordinal.{u}, ulmSubgroup p G β = ⊥ := by
  refine ⟨fun h => ⟨reducedLength p G, ulmSubgroup_reducedLength.trans h⟩, ?_⟩
  rintro ⟨β, hβ⟩
  exact le_bot_iff.1 (hβ ▸ divisiblePart_le_ulmSubgroup β)

/-- On a reduced group, `G_λ = 0`. -/
theorem IsReduced.ulmSubgroup_reducedLength (h : IsReduced p G) :
    ulmSubgroup p G (reducedLength p G) = ⊥ :=
  (AbelianPGroups.ulmSubgroup_reducedLength (p := p) (G := G)).trans h

/-! ### The trivial group -/

namespace ReducedScott

theorem isReduced_punit : IsReduced p PUnit.{u + 1} :=
  Subsingleton.elim _ _

theorem reducedLength_punit : reducedLength p PUnit.{u + 1} = 0 :=
  le_antisymm (csInf_le' (Subsingleton.elim _ _)) zero_le

end ReducedScott

end AbelianPGroups
