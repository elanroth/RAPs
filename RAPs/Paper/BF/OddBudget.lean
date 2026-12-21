/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.KernelRoom
import RAPs.Paper.InducedSpaces
import RAPs.Paper.BF.Statement
import RAPs.Paper.BF.OddReachHeights

/-!
# The odd middle case, Step 1: the counting inequality (Claims 3, 4 and 5)

This file follows the second half of Step 1 of the odd middle case in the sufficiency proof of
the main theorem: the part that turns clause 1(d) of the odd condition into the inequality
`dim T_β ≤ dim Z_β` that Rado's theorem needs. It builds on `RAPs.Paper.BF.OddReachHeights`
(the objects `Dhi`, `V`, `W`, `cls` of the first half of Step 1), on `RAPs.Paper.InducedSpaces`
(the jump map `jumpMapOf`) and on `RAPs.Paper.BF.Statement` (the remark that `g` is height
nondecreasing below `ω·α + ω`).

## The set-up

The challenger's group is `ℬ` and the responder's group is `𝒜`, both abelian `p`-groups (in the
library `ℬ` is the *source* and `𝒜` the *target*; in `AlgBFOddCondData` they are called `H` and
`G`). The tuples `b̄` in `ℬ` and `ā` in `𝒜` generate `B = ⟨b̄⟩` and `A = ⟨ā⟩`, and the odd
condition at `α` (`AlgBFOddCondData`) supplies the isomorphism `g : B → A` of clause 1(a), the
height clause 1(e) and the room–kernel inequality 1(d) on the window `[ω·α, ω·α + ω)`. The
challenge `d̄` generates, together with `b̄`, a subgroup `D` of `ℬ`; only the subgroup `D` enters
the claims below, and neither its finiteness nor the assumption of the middle case is used.

The objects of the first half of Step 1 are those of `RAPs.Paper.BF.OddReachHeights`, used here
as they are (argument order `p α b D`): the high part `D_hi = B + (D ∩ ℬ_{ω·α})` (`Dhi`), the
space `V = (D_hi ∩ P) / (B ∩ P)` to be matched, realized as the image of `D_hi ∩ P` in the room
`R_0(ℬ, B) = P / (B ∩ P)` (`V`, the library's `FiniteChallenge.challengeRoom`), its reach
filtration `W_β` (`W`, the library's `FiniteChallenge.challengeReach`) and the class map
`cls : D_hi ∩ P → V`. For an element `x ∈ D_hi` with `p x = 0`, `classOf p x hxD hxP` is `cls`
applied to `x`. A class lies in `W_β` iff it has a witness `b ∈ B` with `x + b ∈ ℬ_β`
(`cls_mem_W_iff`).

The subspaces `K_β` and `T_β` of `W_β` are stated as subspaces of the ambient room `R_0(ℬ, B)`
(images under the inclusion `incW : W_β → V → R_0(ℬ, B)`). This is the same set of classes; the
reason is technical (Lean's instance search does not find the quotient structure on a subspace of
a subspace of a subspace, which the first isomorphism theorem in Claim 5 needs).

## The maps `π_β` and `Δ_β`

For a class `[x] ∈ W_β` with witness `b`, the map `π_β : W_β → S_β(ℬ, B)` (`pi`) sends `[x]` to
the class of `p b` in the jump space `S_β(ℬ, B) = (pB ∩ ℬ_{β+1}) / p(B ∩ ℬ_β)`. It is a linear
map, and its value does not depend on the representative or the witness (`pi_cls`). Here `π_β`
is the library's map `reachableToJumpLinearMap` on the reachable space, restricted to `W_β`, and
**negated**: the library sends the class of `e + z` (with `e ∈ B`, `z ∈ ℬ_β`) to `[p e]`, which
for `x = (-b) + (x + b)` is `-[p b]`. With the negation, `pi` is the paper's map on the nose;
kernels and ranks are the same either way. Its kernel is `K_β` (`K`).

On the window, the jump map `ḡ_β : S_β(ℬ, B) → S_β(𝒜, A)` (`gbar`) is the jump map of
`RAPs.Paper.InducedSpaces` (`InducedSpaces.jumpMapOf`). It is defined because `g` is height
nondecreasing below `ω·α + ω` (the remark after the main theorem,
`Statement.odd_heights_nondecreasing`), hence below `β + 1` (`g_nondecreasing_below_succ`).
The map `Δ_β = ḡ_β ∘ π_β` (`Delta`) has kernel `T_β` (`T`). Since `ker π_β ≤ ker (ḡ_β ∘ π_β)`,
we have `K_β ≤ T_β ≤ W_β` (`K_le_T_le_W`). When `g` is height nondecreasing at every level,
`Δ_β` is the negative of the library's selector `FiniteChallenge.challengeSelectorMap`
(`Delta_eq_neg_challengeSelectorMap`), so both have the same kernel
(`ker_Delta_eq_ker_challengeSelectorMap`, `T_eq_map_ker_challengeSelectorMap`,
`mem_T_iff_challengeSelectorMap`): `T_β` is the kernel the library feeds to Rado's theorem.

## Claim 3: `K_β` is the set of classes of `D_hi ∩ P_β`

Let `[x] ∈ K_β` with witness `b`, so `x + b ∈ ℬ_β`. Then `π_β [x] = [p b]` vanishes exactly when
`p b = p b'` for some `b' ∈ B ∩ ℬ_β` (`pi_eq_zero_iff`). Put `x' = x + b - b'`. It lies in
`D_hi` (`shifted_mem_Dhi`), has order dividing `p` (`shifted_smul_eq_zero`), and lies in `ℬ_β`
(`shifted_mem_ulmSubgroup`); and `b - b' ∈ B ∩ P`, so `[x'] = [x]` (`cls_shifted_eq`).
Conversely, for `x ∈ D_hi ∩ P_β` the witness `0` puts `[x]` in `W_β` and gives
`π_β [x] = [p 0] = 0`, so `[x] ∈ K_β` (`cls_mem_K_of_mem_Dhi_of_mem_pSocleAt`). Together:
`claim3_K_eq_classes`.

## Claim 4: `dim K_β ≤ dim R_β(ℬ, B)`

By Claim 3 every class of `K_β` has a representative in `D_hi ∩ P_β` (`K_has_rep`). The map
`K_β → R_β(ℬ, B)`, `[x] ↦ x + (B ∩ P_β)` for such a representative (`kernelToRoom`,
characterized by `kernelToRoom_cls`), is well defined because two representatives differ by an
element of `B ∩ P_β` (`sub_mem_of_cls_eq`); it is linear, and injective because a
representative `x ∈ B ∩ P_β` has `[x] = 0` in `V` (`kernelToRoom_injective`), which gives
`claim4_rank_K_le_room`. In Lean the map is built as the inclusion of `K_β` into the kernel of
the library's `π_β` on the whole reachable space, followed by the library's isomorphism of that
kernel with the room (`roomEquivReachableKernel`); the formula `kernelToRoom_cls` shows that it
is the paper's map.

## Claim 5: `dim T_β ≤ dim Z_β` on the window

Since `K_β ≤ T_β`, the first isomorphism theorem for `π_β` on `T_β` gives
`T_β / K_β ≅ π_β(T_β)` (`T_quot_K_equiv_image`). As `π_β(T_β) ≤ ker ḡ_β`, this yields the demand
inequality `dim T_β ≤ dim K_β + dim ker ḡ_β` (`demand_inequality`). Then Claim 4, clause 1(d)
(`condition_1d`) and `dim R_β(𝒜, A) = dim Z_β` (`roomSubspace_rank`) give the chain
`supply_chain`, whose conclusion is `claim5_rank_T_le_Z`. Here `Z_β` is the image of the room
`R_β(𝒜, A)` in `R_0(𝒜, A) = P^𝒜 / (A ∩ P^𝒜)`, the library's `roomSubspace`.

## How the library argues instead

The library never bounds `K_β` or `T_β` on `W_β` directly. It works on the whole reachable space
`C_β(ℬ, B)`, where `π_β` is onto with kernel `R_β(ℬ, B)`, so that
`dim ker (ḡ_β ∘ π_β) = dim R_β(ℬ, B) + dim ker ḡ_β` exactly
(`KernelRoom.rank_selectorKernel_eq_room_add_jumpKernel`), and then injects `T_β` into that
global kernel (`FiniteChallenge.challengeResidueKernel_rank_le_global`); Claim 5 appears inside
the proof of `FiniteChallenge.hasInjectiveChallengeHeightCellSelection_of_reach_budget`, at the
reaches only. The theorems below follow the paper's route on `W_β` instead, using the library
for the reachable space and the room only where the paper's map factors through them.

## Claims that Lean checks by a different argument
- `thm:bf/proof-odd-step1-budget/c19`: the paper defines the map `K_β → R_β(ℬ, B)` by choosing a
  representative in `D_hi ∩ P_β` (Claim 3); Lean builds `kernelToRoom` as the inclusion into the
  kernel of the library's `π_β` on the reachable space followed by the inverse of
  `roomEquivReachableKernel`, and proves afterwards (`kernelToRoom_cls`) that it acts by
  `[x] ↦ x + (B ∩ P_β)` on every such representative.

## Claims of this part that Lean does not check

Every claim, case, appeal and conclusion of this part is checked. Three set-up sentences have no
Lean object and carry no tag: the announcement that Claims 3–5 prove `dim T_β ≤ dim Z_β`
(`…/c07`), the choice of `[x] ∈ K_β` with a witness at the start of Claim 3 (`…/c09`), and the
choice of `b'` with `x' = x + b - b'` (`…/c11`, made inside the proof of `claim3_K_eq_classes`).
-/

open Ordinal Module

universe u

namespace RAPs.Paper.BF.OddBudget

open RAPs.Paper.BF.OddReachHeights (Dhi V W cls)

/-! ### Standing assumptions -/

-- The prime `p`.
variable (p : ℕ) [hp : Fact p.Prime]
-- The responder's group `𝒜` and the challenger's group `ℬ`, reduced abelian `p`-groups (the
-- reducedness is needed only to state the odd condition).
variable {𝒜 ℬ : Type u} [AddCommGroup 𝒜] [AddCommGroup ℬ]
variable {h𝒜 : IsReducedPGroup p 𝒜} {hℬ : IsReducedPGroup p ℬ}
-- The ordinal `α` of the odd step `2α + 1`.
variable (α : Ordinal.{0})
-- The tuples `ā` in `𝒜` and `b̄` in `ℬ`; `A = ⟨ā⟩` is `tupleSubgroup a`, `B = ⟨b̄⟩` is
-- `tupleSubgroup b`.
variable {n : ℕ} {a : Fin n → 𝒜} (b : Fin n → ℬ)
-- The subgroup `D = ⟨b̄ d̄⟩` of `ℬ` generated by the tuple and the challenge `d̄`.
variable (D : AddSubgroup ℬ)
-- The odd condition at `α` (clauses 1(a)–(e)): the isomorphism `g = C.iso.equiv : B → A`, the
-- height clause `C.heights` (1(e)) and the room–kernel inequality `C.kernel_room` (1(d)).
variable (C : AlgBFOddCondData p h𝒜 hℬ α a b)
-- A height `β`, and (where `Δ_β` is concerned) the assumption that `β` lies in the window
-- `[ω·α, ω·α + ω)`.
variable (β : Ordinal.{0}) (hβ : KernelRoom.InWindow α β)

/-! ### Set-up: the objects of `OddReachHeights` -/

variable {α b D} in
/-- The class `[x] ∈ V` of an element `x ∈ D_hi` with `p x = 0`: the map `cls` of
`OddReachHeights`, defined on `D_hi ∩ P`, applied to `x`. -/
noncomputable def classOf (x : ℬ) (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0) : V p α b D :=
  cls p α b D ⟨⟨x, by simp [hxP, ulmSubgroup_zero]⟩, hxD⟩

/-- The inclusion `W_β → V → R_0(ℬ, B)`. -/
noncomputable def incW : W p α b D β →ₗ[ZMod p] room p (tupleSubgroup b) 0 :=
  (V p α b D).subtype ∘ₗ (W p α b D β).subtype

/-! ### Auxiliary lemmas -/

section Auxiliary

variable {α b D β}

/-- `[x] ∈ W_β` iff some `f ∈ B` has `x + f ∈ ℬ_β`. -/
lemma cls_mem_W_iff {x : ℬ} (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0) :
    classOf p x hxD hxP ∈ W p α b D β ↔ ∃ f ∈ tupleSubgroup b, x + f ∈ ulmSubgroup p β := by
  rw [classOf, cls, FiniteChallenge.mem_challengeReach_iff]
  exact ⟨fun ⟨e, he⟩ => ⟨-e, neg_mem e.2, by simpa [sub_eq_add_neg] using he⟩,
    fun ⟨f, hf, hxf⟩ => ⟨⟨-f, neg_mem hf⟩, by simpa using hxf⟩⟩

lemma incW_injective : Function.Injective (incW p α b D β) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

lemma mem_map_incW (Q : Submodule (ZMod p) (W p α b D β)) (w : W p α b D β) :
    incW p α b D β w ∈ Q.map (incW p α b D β) ↔ w ∈ Q := by
  rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective (incW_injective p)]

omit hp in
/-- If `p x = 0` and `x + f ∈ ℬ_β`, then `p f = p (x + f) ∈ ℬ_{β+1}`. -/
lemma smul_witness_mem {x f : ℬ} (hxP : p • x = 0) (hxf : x + f ∈ ulmSubgroup p β) :
    p • f ∈ ulmSubgroup p (Order.succ β) :=
  (mem_ulmSubgroup_succ_iff p β _).2 ⟨x + f, hxf, by simp [smul_add, hxP]⟩

/-- The class `[p f]` in the jump space `S_β(ℬ, B)` of an element `f ∈ B` with
`p f ∈ ℬ_{β+1}`. -/
noncomputable def jumpClassOf (f : ℬ) (hf : f ∈ tupleSubgroup b)
    (hpf : p • f ∈ ulmSubgroup p (Order.succ β)) : jumpSpace p (tupleSubgroup b) β :=
  QuotientAddGroup.mk ⟨p • f, ⟨f, hf, rfl⟩, hpf⟩

omit hp in
lemma mem_reachableNum_of {x f : ℬ} (hxP : p • x = 0) (hf : f ∈ tupleSubgroup b)
    (hxf : x + f ∈ ulmSubgroup p β) : x ∈ reachableNum p (tupleSubgroup b) 0 β :=
  ⟨by simp [hxP, ulmSubgroup_zero],
    AddSubgroup.mem_sup.2 ⟨-f, neg_mem hf, x + f, hxf, by abel⟩⟩

/-- The class `[x] ∈ W_β`, viewed in the library's reachable space `C_β(ℬ, B)`. -/
lemma toReachable_cls {x : ℬ} (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0)
    (hW : classOf p x hxD hxP ∈ W p α b D β) (hnum : x ∈ reachableNum p (tupleSubgroup b) 0 β) :
    (reachableEquivSubspace p (tupleSubgroup b) β).symm
        (FiniteChallenge.challengeReachToAmbient p β ⟨classOf p x hxD hxP, hW⟩) =
      (reachableDenSubmodule p (tupleSubgroup b) 0 β).mkQ ⟨x, hnum⟩ := by
  apply reachableToRoomZeroLinearMap_injective p (tupleSubgroup b) β
  rw [reachableEquivSubspace_symm_toRoomZero]
  rfl

end Auxiliary

/-! ### The map `π_β` and its kernel `K_β` -/

-- `…/c01`: the map `π_β : W_β → S_β(ℬ, B)`, `[x] ↦ [p b]` for a witness `b`.
/-- The map `π_β : W_β → S_β(ℬ, B)`, `[x] ↦ [p b]` for a witness `b ∈ B` with `x + b ∈ ℬ_β`.
It is the library's `reachableToJumpLinearMap` on the reachable space, restricted to `W_β` and
negated: the library's map sends `[x]` to `[p e]` for `e ∈ B` with `x - e ∈ ℬ_β`, that is to
`-[p b]`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c01"]
noncomputable def pi : W p α b D β →ₗ[ZMod p] jumpSpace p (tupleSubgroup b) β :=
  -((reachableToJumpLinearMap p (tupleSubgroup b) β).comp
    ((reachableEquivSubspace p (tupleSubgroup b) β).symm.toLinearMap.comp
      (FiniteChallenge.challengeReachToAmbient p β)))

variable {α b D β} in
/-- **`π_β` is well defined and linear.** For every representative `x` of a class of `W_β` and
every witness `f ∈ B` with `x + f ∈ ℬ_β`, the linear map `π_β` sends `[x]` to `[p f]`; so the
value does not depend on the choices.

The library's `reachableToJumpLinearMap_mk_of_anchor` computes `π_β` from any decomposition. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c02"]
theorem pi_cls {x : ℬ} (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0)
    (hW : classOf p x hxD hxP ∈ W p α b D β) {f : ℬ} (hf : f ∈ tupleSubgroup b)
    (hxf : x + f ∈ ulmSubgroup p β) :
    pi p α b D β ⟨classOf p x hxD hxP, hW⟩ = jumpClassOf p f hf (smul_witness_mem p hxP hxf) := by
  have hres : x - -f ∈ ulmSubgroup p β := by simpa using hxf
  simp only [pi, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [toReachable_cls p hxD hxP hW (mem_reachableNum_of p hxP hf hxf),
    reachableToJumpLinearMap_mk_of_anchor p _ β _ (-f) (neg_mem hf) hres, jumpClassOf,
    ← QuotientAddGroup.mk_neg]
  congr 1
  ext
  simp [reachableAnchorMultipleOf]

-- `…/c03`: `K_β = ker π_β`, as a subspace of `W_β ≤ V ≤ R_0(ℬ, B)`.
/-- The kernel `K_β = ker π_β`, viewed through the inclusion `W_β ≤ V ≤ R_0(ℬ, B)`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c03"]
noncomputable def K : Submodule (ZMod p) (room p (tupleSubgroup b) 0) :=
  (LinearMap.ker (pi p α b D β)).map (incW p α b D β)

/-! ### The map `Δ_β` and its kernel `T_β`, on the window -/

include hβ in
/-- For `β` in the window, `g` is height nondecreasing below `β + 1`: by the remark after the
main theorem (`Statement.odd_heights_nondecreasing`) it is height nondecreasing below
`ω·α + ω`, and `β + 1 ≤ ω·α + ω`. -/
theorem g_nondecreasing_below_succ :
    HillInvariants.HeightNondecreasingBelow p C.iso.equiv (Order.succ β) :=
  (HillInvariants.heightNondecreasingBelow_iff p _ _).2 fun γ hγ =>
    (HillInvariants.heightNondecreasingBelow_iff p _ _).1
      (fun x => Statement.odd_heights_nondecreasing p C.iso C.heights x) γ
      (hγ.trans (Order.succ_le_of_lt hβ.2))

/-- The jump map `ḡ_β : S_β(ℬ, B) → S_β(𝒜, A)` of `g`, for `β` in the window: the paper's jump
map `InducedSpaces.jumpMapOf`, defined because `g` is height nondecreasing below `β + 1`
(`g_nondecreasing_below_succ`). -/
noncomputable abbrev gbar :
    jumpSpace p (tupleSubgroup b) β →ₗ[ZMod p] jumpSpace p (tupleSubgroup a) β :=
  InducedSpaces.jumpMapOf p C.iso.equiv β (g_nondecreasing_below_succ p α b C β hβ)

-- `…/c04`: `Δ_β = ḡ_β ∘ π_β : W_β → S_β(𝒜, A)` for `β` in the window.
/-- The map `Δ_β = ḡ_β ∘ π_β : W_β → S_β(𝒜, A)`, for `β ∈ [ω·α, ω·α + ω)`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c04"]
noncomputable def Delta : W p α b D β →ₗ[ZMod p] jumpSpace p (tupleSubgroup a) β :=
  gbar p α b C β hβ ∘ₗ pi p α b D β

-- `…/c05`: `T_β = ker Δ_β`, as a subspace of `W_β ≤ V ≤ R_0(ℬ, B)`.
/-- The kernel `T_β = ker Δ_β`, viewed through the inclusion `W_β ≤ V ≤ R_0(ℬ, B)`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c05"]
noncomputable def T : Submodule (ZMod p) (room p (tupleSubgroup b) 0) :=
  (LinearMap.ker (Delta p α b D C β hβ)).map (incW p α b D β)

/-- **`K_β ≤ T_β ≤ W_β`**, because the kernel of `π_β` lies in the kernel of `ḡ_β ∘ π_β`.

Mathlib's `LinearMap.ker_le_ker_comp`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c06"]
theorem K_le_T_le_W :
    K p α b D β ≤ T p α b D C β hβ ∧ T p α b D C β hβ ≤ LinearMap.range (incW p α b D β) :=
  ⟨Submodule.map_mono (LinearMap.ker_le_ker_comp _ _), LinearMap.map_le_range⟩

/-! ### Claim 3 -/

section Claim3

variable {α b D β}

/-- **`π_β [x] = [p b]` vanishes iff `p b ∈ p(B ∩ ℬ_β)`.** For `[x] ∈ W_β` with witness `b`
(`x + b ∈ ℬ_β`), `π_β [x] = 0` iff `p b = p b'` for some `b' ∈ B ∩ ℬ_β`.

`pi_cls`, and the definition of the jump space. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c10"]
theorem pi_eq_zero_iff {x : ℬ} (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0)
    (hW : classOf p x hxD hxP ∈ W p α b D β) {f : ℬ} (hf : f ∈ tupleSubgroup b)
    (hxf : x + f ∈ ulmSubgroup p β) :
    pi p α b D β ⟨classOf p x hxD hxP, hW⟩ = 0 ↔
      ∃ f' ∈ tupleSubgroup b ⊓ ulmSubgroup p β, p • f = p • f' := by
  rw [pi_cls p hxD hxP hW hf hxf, jumpClassOf, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩

omit hp in
/-- **`x' = x + b - b'` lies in `D_hi`**, since `x ∈ D_hi` and `b, b' ∈ B ≤ D_hi`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c12"]
theorem shifted_mem_Dhi {x f f' : ℬ} (hxD : x ∈ Dhi p α b D)
    (hf : f ∈ tupleSubgroup b) (hf' : f' ∈ tupleSubgroup b) :
    x + f - f' ∈ Dhi p α b D :=
  sub_mem (add_mem hxD (AddSubgroup.mem_sup_left hf)) (AddSubgroup.mem_sup_left hf')

omit hp in
/-- **`x'` has order dividing `p`:** `p x' = p x + p (b - b') = 0` when `p x = 0` and
`p b = p b'`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c13"]
theorem shifted_smul_eq_zero {x f f' : ℬ} (hxP : p • x = 0) (h : p • f = p • f') :
    p • (x + f - f') = 0 := by
  simp [smul_sub, smul_add, hxP, h]

omit hp in
/-- **`h(x') ≥ β`:** `x' = (x + b) - b'` with `x + b ∈ ℬ_β` and `b' ∈ ℬ_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c14"]
theorem shifted_mem_ulmSubgroup {x f f' : ℬ} (hxf : x + f ∈ ulmSubgroup p β)
    (hf' : f' ∈ ulmSubgroup p β) : x + f - f' ∈ ulmSubgroup p β :=
  sub_mem hxf hf'

/-- **`[x'] = [x]` in `V`:** if `b, b' ∈ B` and `p b = p b'`, then `b - b' ∈ B ∩ P`, so the
class of `x' = x + b - b'` in `V` is the class of `x`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c15"]
theorem cls_shifted_eq {x f f' : ℬ} (hxD : x ∈ Dhi p α b D) (hxP : p • x = 0)
    (hf : f ∈ tupleSubgroup b) (hf' : f' ∈ tupleSubgroup b) (h : p • f = p • f') :
    f - f' ∈ tupleSubgroup b ⊓ pSocleAt p (0 : Ordinal.{0}) ∧
      classOf p (x + f - f') (shifted_mem_Dhi p hxD hf hf') (shifted_smul_eq_zero p hxP h) =
        classOf p x hxD hxP := by
  have hmem : f - f' ∈ tupleSubgroup b ⊓ pSocleAt p (0 : Ordinal.{0}) :=
    AddSubgroup.mem_inf.2 ⟨sub_mem hf hf', by simp [smul_sub, h, ulmSubgroup_zero]⟩
  refine ⟨hmem, Subtype.ext ((Submodule.Quotient.eq _).2 ?_)⟩
  have e : x + f - f' - x = f - f' := by abel
  change x + f - f' - x ∈ tupleSubgroup b ⊓ pSocleAt p (0 : Ordinal.{0})
  rw [e]
  exact hmem

/-- For `x ∈ D_hi ∩ P_β`, the witness `0` puts `[x]` in `W_β`, and `π_β [x] = [p 0] = 0`. -/
theorem cls_mem_W_and_pi_eq_zero {x : ℬ} (hxD : x ∈ Dhi p α b D) (hxβ : x ∈ pSocleAt p β) :
    ∃ hW : classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1 ∈ W p α b D β,
      pi p α b D β ⟨classOf p x hxD _, hW⟩ = 0 := by
  have hx0 : x + 0 ∈ ulmSubgroup p β := by simpa using ((mem_pSocleAt p β x).1 hxβ).2
  refine ⟨(cls_mem_W_iff p hxD _).2 ⟨0, zero_mem _, hx0⟩, ?_⟩
  rw [pi_cls p hxD _ _ (zero_mem _) hx0, jumpClassOf, QuotientAddGroup.eq_zero_iff]
  exact ⟨0, zero_mem _, by simp⟩

/-- **Claim 3, (⊇).** If `x ∈ D_hi ∩ P_β`, then `[x] ∈ K_β`: the witness `0` shows
`[x] ∈ W_β`, and `π_β [x] = [p 0] = 0`.

`cls_mem_W_and_pi_eq_zero`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c16"]
theorem cls_mem_K_of_mem_Dhi_of_mem_pSocleAt {x : ℬ} (hxD : x ∈ Dhi p α b D)
    (hxβ : x ∈ pSocleAt p β) :
    ((classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1 : V p α b D) :
      room p (tupleSubgroup b) 0) ∈ K p α b D β :=
  let ⟨hW, hK⟩ := cls_mem_W_and_pi_eq_zero p hxD hxβ
  ⟨⟨_, hW⟩, hK, rfl⟩

/-- **Claim 3.** For every `β`, `K_β = {[x] ∈ V : x ∈ D_hi ∩ P_β}`: a class lies in `K_β` iff
it is the class of an element of `D_hi ∩ P_β`.

(⊆) Given `[x] ∈ K_β` with witness `b`, `pi_eq_zero_iff` gives `b' ∈ B ∩ ℬ_β` with
`p b = p b'`, and `x' = x + b - b'` is the required representative (`shifted_mem_Dhi`,
`shifted_smul_eq_zero`, `shifted_mem_ulmSubgroup`, `cls_shifted_eq`). (⊇) is
`cls_mem_K_of_mem_Dhi_of_mem_pSocleAt`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c08"]
theorem claim3_K_eq_classes (v : room p (tupleSubgroup b) 0) :
    v ∈ K p α b D β ↔
      ∃ (x : ℬ) (hxD : x ∈ Dhi p α b D) (hxβ : x ∈ pSocleAt p β),
        v = classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1 := by
  constructor
  · rintro ⟨⟨v', hW⟩, hK, rfl⟩
    obtain ⟨⟨⟨x, hxP0⟩, hxD⟩, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ v'
    replace hxD : x ∈ Dhi p α b D := hxD
    have hxP : p • x = 0 := ((mem_pSocleAt p (0 : Ordinal.{0}) x).1 hxP0).1
    change classOf p _ hxD hxP ∈ W p α b D β at hW
    change pi p α b D β ⟨classOf p _ hxD hxP, hW⟩ = 0 at hK
    obtain ⟨f, hf, hxf⟩ := (cls_mem_W_iff p hxD hxP).1 hW
    obtain ⟨f', hf', hpf⟩ := (pi_eq_zero_iff p hxD hxP hW hf hxf).1 hK
    exact ⟨_, shifted_mem_Dhi p hxD hf hf'.1,
      (mem_pSocleAt p β _).2 ⟨shifted_smul_eq_zero p hxP hpf,
        shifted_mem_ulmSubgroup p hxf hf'.2⟩,
      congrArg Subtype.val (cls_shifted_eq p hxD hxP hf hf'.1 hpf).2.symm⟩
  · rintro ⟨x, hxD, hxβ, rfl⟩
    exact cls_mem_K_of_mem_Dhi_of_mem_pSocleAt p hxD hxβ

end Claim3

/-! ### Claim 4 -/

section Claim4

variable {α b D β}

/-- **Every class of `K_β` has a representative in `D_hi ∩ P_β`** (by Claim 3).

`claim3_K_eq_classes`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c18"]
theorem K_has_rep (v : room p (tupleSubgroup b) 0) (hv : v ∈ K p α b D β) :
    ∃ (x : ℬ) (hxD : x ∈ Dhi p α b D) (hxβ : x ∈ pSocleAt p β),
      v = classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1 :=
  (claim3_K_eq_classes p v).1 hv

/-- `K_β` lies in the library's reachable subspace `X_β` of `R_0(ℬ, B)`. -/
theorem K_le_reachableSubspace : K p α b D β ≤ reachableSubspace p (tupleSubgroup b) β := by
  rintro _ ⟨w, -, rfl⟩
  exact w.2

/-- The library's map `π_β` on the reachable space kills the classes of `K_β`. -/
lemma reachableToJump_K (v : K p α b D β) :
    reachableToJumpLinearMap p (tupleSubgroup b) β
      ((reachableEquivSubspace p (tupleSubgroup b) β).symm
        (Submodule.inclusion (K_le_reachableSubspace p) v)) = 0 := by
  obtain ⟨w, hw, hwv⟩ := v.2
  have : Submodule.inclusion (K_le_reachableSubspace p) v =
      FiniteChallenge.challengeReachToAmbient p β w := Subtype.ext hwv.symm
  rw [this]
  exact neg_eq_zero.1 hw

variable (α b D β) in
/-- The inclusion of `K_β` into the kernel of the library's `π_β` on the whole reachable space
`C_β(ℬ, B)`. -/
noncomputable def kernelToGlobal :
    K p α b D β →ₗ[ZMod p] LinearMap.ker (reachableToJumpLinearMap p (tupleSubgroup b) β) :=
  LinearMap.codRestrict _
    ((reachableEquivSubspace p (tupleSubgroup b) β).symm.toLinearMap ∘ₗ
      Submodule.inclusion (K_le_reachableSubspace p))
    (reachableToJump_K p)

-- `…/c19`: the natural map `K_β → R_β(ℬ, B)`, `[x] ↦ x + (B ∩ P_β)`.
variable (α b D β) in
/-- The natural map `K_β → R_β(ℬ, B)`, `[x] ↦ x + (B ∩ P_β)` for a representative
`x ∈ D_hi ∩ P_β` (`kernelToRoom_cls`). It is built as `kernelToGlobal` followed by the inverse
of the library's isomorphism `roomEquivReachableKernel` between the room and the kernel of `π_β`
on the reachable space. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c19"]
noncomputable def kernelToRoom : K p α b D β →ₗ[ZMod p] room p (tupleSubgroup b) β :=
  (roomEquivReachableKernel p (tupleSubgroup b) β).symm.toLinearMap ∘ₗ kernelToGlobal p α b D β

/-- `kernelToRoom` is the paper's map: it sends a class with representative `x ∈ D_hi ∩ P_β` to
`x + (B ∩ P_β)`. -/
theorem kernelToRoom_cls (v : K p α b D β) {x : ℬ} (hxD : x ∈ Dhi p α b D)
    (hxβ : x ∈ pSocleAt p β)
    (hv : (v : room p (tupleSubgroup b) 0) = classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1) :
    kernelToRoom p α b D β v = (roomSubmodule p (tupleSubgroup b) β).mkQ ⟨x, hxβ⟩ := by
  change (roomEquivReachableKernel p (tupleSubgroup b) β).symm (kernelToGlobal p α b D β v) = _
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  apply reachableToRoomZeroLinearMap_injective p (tupleSubgroup b) β
  change reachableToRoomZeroLinearMap p (tupleSubgroup b) β
    ((reachableEquivSubspace p (tupleSubgroup b) β).symm _) = _
  rw [reachableEquivSubspace_symm_toRoomZero]
  change (v : room p (tupleSubgroup b) 0) = _
  rw [hv]
  rfl

/-- **The map `K_β → R_β(ℬ, B)` is well defined.** If `x, x' ∈ D_hi ∩ P_β` represent the same
class of `V`, then `x - x' ∈ B ∩ P` and `x - x' ∈ ℬ_β`, so `x - x' ∈ B ∩ P_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c20"]
theorem sub_mem_of_cls_eq {x x' : ℬ} (hxD : x ∈ Dhi p α b D) (hxβ : x ∈ pSocleAt p β)
    (hxD' : x' ∈ Dhi p α b D) (hxβ' : x' ∈ pSocleAt p β)
    (h : classOf p x hxD ((mem_pSocleAt p β x).1 hxβ).1 =
      classOf p x' hxD' ((mem_pSocleAt p β x').1 hxβ').1) :
    x - x' ∈ tupleSubgroup b ⊓ pSocleAt p β :=
  AddSubgroup.mem_inf.2
    ⟨((Submodule.Quotient.eq _).1 (congrArg Subtype.val h)).1, sub_mem hxβ hxβ'⟩

/-- **The map `K_β → R_β(ℬ, B)` is linear and injective.** (It is linear by construction.)

Both factors of `kernelToRoom` are injective: the inclusion into the reachable space, and the
inverse of `roomEquivReachableKernel`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c21"]
theorem kernelToRoom_injective : Function.Injective (kernelToRoom p α b D β) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨x, hxD, hxβ, hvx⟩ := K_has_rep p (v : room p (tupleSubgroup b) 0) v.2
  rw [kernelToRoom_cls p v hxD hxβ hvx] at hv
  have hxB : x ∈ tupleSubgroup b := ((Submodule.Quotient.mk_eq_zero _).1 hv).1
  refine Subtype.ext (hvx.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨hxB, ?_⟩))
  exact pSocleAt_antitone p (zero_le : (0 : Ordinal.{0}) ≤ β) hxβ

/-- **Claim 4.** For every `β`, `dim K_β ≤ dim R_β(ℬ, B)`.

The injective linear map `kernelToRoom`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c17",
  paper_claim "thm:bf/proof-odd-step1-budget/c22"]
theorem claim4_rank_K_le_room :
    Module.rank (ZMod p) (K p α b D β) ≤ roomInvariant p (tupleSubgroup b) β :=
  LinearMap.rank_le_of_injective _ (kernelToRoom_injective p)

end Claim4

/-! ### Claim 5 -/

section Claim5

variable {α b D β}

/-- The map `T_β → W_β` (an inverse of the inclusion on `T_β`). -/
noncomputable def TtoW : T p α b D C β hβ →ₗ[ZMod p] W p α b D β :=
  (LinearEquiv.ofInjective _ (incW_injective p)).symm.toLinearMap ∘ₗ
    Submodule.inclusion (K_le_T_le_W p α b D C β hβ).2

lemma incW_TtoW (t : T p α b D C β hβ) : incW p α b D β (TtoW p C hβ t) = t :=
  LinearEquiv.ofInjective_symm_apply (incW p α b D β) (h := incW_injective p) _

/-- **`T_β / K_β ≅ π_β(T_β)`**, by the first isomorphism theorem for `π_β` on `T_β`, whose
kernel is `K_β` (as `K_β ≤ T_β`). Here `K_β` is viewed inside `T_β`, and `π_β(T_β)` is the image
under `π_β` of `T_β`, viewed inside `W_β`.

Mathlib's `LinearMap.quotKerEquivRange`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c24"]
theorem T_quot_K_equiv_image :
    Nonempty ((T p α b D C β hβ ⧸ (K p α b D β).comap (T p α b D C β hβ).subtype) ≃ₗ[ZMod p]
      ((T p α b D C β hβ).comap (incW p α b D β)).map (pi p α b D β)) := by
  let φ := pi p α b D β ∘ₗ TtoW p C hβ
  have hker : LinearMap.ker φ = (K p α b D β).comap (T p α b D C β hβ).subtype := by
    ext t
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, ← incW_TtoW p C hβ t]
    exact (mem_map_incW p (LinearMap.ker (pi p α b D β)) _).symm
  have hrange : LinearMap.range φ = ((T p α b D C β hβ).comap (incW p α b D β)).map
      (pi p α b D β) := by
    rw [LinearMap.range_comp]
    congr 1
    ext w
    rw [Submodule.mem_comap]
    constructor
    · rintro ⟨t, rfl⟩
      rw [incW_TtoW]
      exact t.2
    · intro hw
      refine ⟨⟨_, hw⟩, incW_injective p ?_⟩
      rw [incW_TtoW]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩

/-- **The demand inequality** (`eq:om-demand`). `π_β(T_β) ≤ ker ḡ_β`, and hence
`dim T_β ≤ dim K_β + dim ker ḡ_β`.

Rank–nullity for `T_β / K_β`, `T_quot_K_equiv_image`, and monotonicity of rank. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c25"]
theorem demand_inequality :
    ((T p α b D C β hβ).comap (incW p α b D β)).map (pi p α b D β) ≤
        LinearMap.ker (gbar p α b C β hβ) ∧
      Module.rank (ZMod p) (T p α b D C β hβ) ≤
        Module.rank (ZMod p) (K p α b D β) +
          Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) := by
  have hmap : ((T p α b D C β hβ).comap (incW p α b D β)).map (pi p α b D β) ≤
      LinearMap.ker (gbar p α b C β hβ) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_map_incW p _ w).1 hw
  refine ⟨hmap, ?_⟩
  obtain ⟨e⟩ := T_quot_K_equiv_image p C hβ (D := D)
  rw [← Submodule.rank_quotient_add_rank ((K p α b D β).comap (T p α b D C β hβ).subtype),
    e.rank_eq, (Submodule.comapSubtypeEquivOfLe (K_le_T_le_W p α b D C β hβ).1).rank_eq,
    add_comm]
  gcongr
  exact Submodule.rank_mono hmap

/-- **Condition 1(d)**, at a height `β` of the window:
`dim R_β(ℬ, B) + dim ker ḡ_β ≤ dim R_β(𝒜, A)`.

The field `kernel_room` of the odd condition. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c27"]
theorem condition_1d :
    roomInvariant p (tupleSubgroup b) β +
        Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) ≤
      roomInvariant p (tupleSubgroup a) β :=
  C.kernel_room β hβ.1 hβ.2

/-- **The chain of inequalities** (`eq:om-supply`). On the window,
`dim T_β ≤ dim K_β + dim ker ḡ_β ≤ dim R_β(ℬ, B) + dim ker ḡ_β ≤ dim R_β(𝒜, A) = dim Z_β`.

The steps are `demand_inequality`, Claim 4 (`claim4_rank_K_le_room`), condition 1(d)
(`condition_1d`) and `roomSubspace_rank`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c26"]
theorem supply_chain :
    Module.rank (ZMod p) (T p α b D C β hβ) ≤
        Module.rank (ZMod p) (K p α b D β) +
          Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) ∧
      Module.rank (ZMod p) (K p α b D β) +
          Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) ≤
        roomInvariant p (tupleSubgroup b) β +
          Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) ∧
      roomInvariant p (tupleSubgroup b) β +
          Module.rank (ZMod p) (LinearMap.ker (gbar p α b C β hβ)) ≤
        roomInvariant p (tupleSubgroup a) β ∧
      roomInvariant p (tupleSubgroup a) β =
        Module.rank (ZMod p) (roomSubspace p (tupleSubgroup a) β) :=
  ⟨(demand_inequality p C hβ).2, by gcongr; exact claim4_rank_K_le_room p,
    condition_1d p C hβ, (roomSubspace_rank p (tupleSubgroup a) β).symm⟩

/-- **Claim 5.** For every `β ∈ [ω·α, ω·α + ω)`, `dim T_β ≤ dim Z_β`.

The chain `supply_chain`. -/
@[paper_claim "thm:bf/proof-odd-step1-budget/c23"]
theorem claim5_rank_T_le_Z :
    Module.rank (ZMod p) (T p α b D C β hβ) ≤
      Module.rank (ZMod p) (roomSubspace p (tupleSubgroup a) β) := by
  obtain ⟨h1, h2, h3, h4⟩ := supply_chain p C hβ (D := D)
  exact h4 ▸ h1.trans (h2.trans h3)

/-! #### Bridge to the library's selector

When `g` is height nondecreasing at every level (`IsHeightFloorOn`, which holds in the bounded
case where the library uses it), the library's selector `FiniteChallenge.challengeSelectorMap`
is `ḡ_β ∘ π_β` with the library's sign of `π_β`: it is `-Δ_β`, so it has the same kernel. -/

/-- `Δ_β` is the negative of the library's selector `FiniteChallenge.challengeSelectorMap`. -/
theorem Delta_eq_neg_challengeSelectorMap
    (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom) :
    Delta p α b D C β hβ = -FiniteChallenge.challengeSelectorMap p
      C.iso.equiv.toAddMonoidHom hfloor (D := Dhi p α b D) β := by
  ext w
  simp [Delta, gbar, InducedSpaces.jumpMapOf, pi, FiniteChallenge.challengeSelectorMap,
    KernelRoom.selectorResidueMap]

/-- `ker Δ_β` is the kernel of the library's selector `FiniteChallenge.challengeSelectorMap`, as
subspaces of `W_β`. -/
theorem ker_Delta_eq_ker_challengeSelectorMap
    (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom) :
    LinearMap.ker (Delta p α b D C β hβ) = LinearMap.ker (FiniteChallenge.challengeSelectorMap p
      C.iso.equiv.toAddMonoidHom hfloor (D := Dhi p α b D) β) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Delta_eq_neg_challengeSelectorMap p C hβ hfloor,
    LinearMap.neg_apply, neg_eq_zero]

/-- `T_β` is the image in `R_0(ℬ, B)` of the kernel of the library's selector. -/
theorem T_eq_map_ker_challengeSelectorMap
    (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom) :
    T p α b D C β hβ = (LinearMap.ker (FiniteChallenge.challengeSelectorMap p
      C.iso.equiv.toAddMonoidHom hfloor (D := Dhi p α b D) β)).map (incW p α b D β) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (ker_Delta_eq_ker_challengeSelectorMap p C hβ hfloor ▸ hw :), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, ((ker_Delta_eq_ker_challengeSelectorMap p C hβ hfloor).symm ▸ hw :), rfl⟩

/-- A class of `W_β` lies in `T_β` iff the library's selector kills it. -/
theorem mem_T_iff_challengeSelectorMap (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom)
    (w : W p α b D β) :
    incW p α b D β w ∈ T p α b D C β hβ ↔
      FiniteChallenge.challengeSelectorMap p C.iso.equiv.toAddMonoidHom hfloor
        (D := Dhi p α b D) β w = 0 := by
  rw [T_eq_map_ker_challengeSelectorMap p C hβ hfloor, mem_map_incW]
  rfl

end Claim5

end RAPs.Paper.BF.OddBudget
