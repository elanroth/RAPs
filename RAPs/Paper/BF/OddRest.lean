/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs
import RAPs.Paper.Claim
import RAPs.Paper.RootLemmas
import RAPs.Paper.BF.OddReachHeights
import RAPs.Paper.BF.OddBudget

/-!
# The odd case of the main theorem, from the Rado argument to the end

This file follows the end of the sufficiency proof of the odd case `γ = 2α + 1` of the main
theorem: the Rado argument that ends Step 1 of the middle case (Claims 6, 7, 8 and the matching
of the elements of order `p`), Step 2 (the rest of `D_hi`), Step 3 (the elements below the
window), the long case (the countdown), and the assembly of the three cases.

It builds on `RAPs.Paper.HillInvariants` (the height conditions in min form, Lemma
`normalize`), `RAPs.Paper.RootLemmas` (Lemma `proper-image`, Lemma `adjoin`, Rado's theorem),
`RAPs.Paper.BF.BaseLimit`, `RAPs.Paper.BF.OddSetup` (the cases, the invariant `⋆`, the goals of
the odd case and the short case), `RAPs.Paper.BF.OddReachHeights` (the objects of Step 1, Claims
1 and 2, the map `g_1`) and `RAPs.Paper.BF.OddBudget` (`π_β`, `Δ_β`, `T_β`, Claim 5).

## Set-up and notation

`A` and `B` are the paper's groups `𝓐` and `𝓑`: abelian `p`-groups, reduced (`hA`, `hB`), with
tuples `a` and `b`. The paper's finite subgroups `A = ⟨ā⟩` and `B = ⟨b̄⟩` are
`tupleSubgroup a` and `tupleSubgroup b`, and conditions 1(a)–(e) are a term
`C : AlgBFOddCondData p hA hB α a b` of the library, whose isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` is `g p C`.
The cases are `OddSetup.OddMiddleCase` and `OddSetup.OddLongCase`. The challenge subgroup is any
finite `D ≤ 𝓑` containing `B` (in the paper `D = ⟨b̄d̄⟩`); `D_hi`, `V`, `W_β`, `B_1` are those of
`OddReachHeights`. A map `f` *respects* `[γ, δ)` (`Respects`) when it is height preserving below
`γ` and height nondecreasing below `δ`, in the filtration form of Proposition `height-forms`, for
a homomorphism; for an isomorphism it is `HillInvariants.Respects` (`respects_iff_hill`), at
`[ωα, ωα + ω)` it is `OddSetup.Star` (`star_iff_respects`), and `⋆_k` is `StarK α k f`. The
partial maps `g_i : B_i → 𝓐` are homomorphisms into `(⊤ : AddSubgroup A)`, as in the library;
`onto` makes an injective one an isomorphism onto its image `A_i`.

The choices of Step 1 (`Choices`: representatives `x_j`, witnesses `b_j`, elements `z_j`) are
those of `OddReachHeights.Step1Choice` without the images `w_j` (`Choices.ofStep1`,
`Choices.toStep1`). From them `w'_j = z_j - g(b_j)`, the map `Φ` with `Φ(v_j) = [w'_j]` and the
affine sets `L_j = Φ(v_j) + Z_{r_j}` are built as in the paper, in `Z = P(𝓐)/(A ∩ P(𝓐))` with
subspaces `Zs a β` (`Z_β`). The map `Δ β` is `ḡ_β ∘ π_β` with the paper's sign; on the window it
is `OddBudget.Delta` (`Δ_eq_Delta`), and `T β = ker Δ_β` is `OddBudget.T` inside `R_0(𝓑, B)`
(`T_eq_map`). Dimensions are cardinals (`Module.rank`), except for the finite-dimensional spaces
of Claim 7.

## Step 1: Rado's condition and the matching

Fix a nonempty `J`, `γ' = min_{j ∈ J} r_j` and `Y = ⟨v_j : j ∈ J⟩ ≤ W_{γ'}` (`Yspan_le_W`), and
let `Φ̂_{γ'}` be `phiHat`. *Claim 6* (`claim6`) is proved with representatives: for
`y = ∑ n_j v_j`, `b_y = ∑ n_j b_j`, `z_y = ∑ n_j z_j` (`Choices.bSum`, `Choices.zSum`),
`Φ(y) = [z_y - g(b_y)]` and `Δ_{γ'}(y) = [p g(b_y)]` (`phi_ySum_and_Δ_ySum`); then
`exists_decomp_of_phi_mem` and `Δ_eq_zero_of_decomp` give `ker_phiHat_le`, and `Δ_eq_zero_iff`,
`sub_mem_of_Δ_eq_zero` and `phi_mem_of_Δ_eq_zero` give `le_ker_phiHat`. *Claim 7* (`claim7`)
follows by rank–nullity (`range_phiHat`, `finrank_Yspan`). *Claim 8* (`claim8`): the span of the
`L_j` is `Φ(Y) + Z_{γ'}` (`familySpan_eq`, from `map_Yspan_le_familySpan`, `exists_reach_eq_γ'`,
`Zs_le_familySpan`), Claim 5 (`OddBudget.claim5_rank_T_le_Z`, through `rank_T_le`, at the reach
`γ'`, which lies in the window by `reach_mem_window`) bounds `dim (Y ∩ T_{γ'})`
(`claim8_bounds`), and the count is `claim8_count`. With the empty family
(`rado_condition_empty`) this is Rado's condition (`rado_condition`), and Rado's theorem
(`RootLemmas.rado`) gives linearly independent `ℓ_j ∈ L_j` (`exists_independent_transversal`).

Each `ℓ_j` has a representative `w_j ∈ w'_j + P_{r_j}(𝓐)` (`exists_rep_of_mem_L`). The map
`g_1(b + ∑ n_j x_j) = g(b) + ∑ n_j w_j` on `B_1` is an isomorphism onto its image once it is
injective (`exists_iso_onto_range`); every element of `B_1` has this form (`exists_rep_B₁`),
`g_1(t) = 0` gives `g(b) ∈ A ∩ P(𝓐)` (`g_eq_neg_of_g₁_eq_zero`), so all `n_j = 0`
(`coeffs_eq_zero`) and `b = 0` (`g₁_injective`). By Claim 2
(`OddReachHeights.Step1Choice.claim_two_star`), `g_1` satisfies `⋆` (`g₁_respects`); the preview
of this in the remark after Rado's theorem is `every_choice_keeps_heights`.

## One element at a time

Lemma `normalize` is `HillInvariants.exists_normalized`. Lemma `adjoin` is
`RootLemmas.AdjoinSetup`, set up for a stage map by `adjoinSetupOf`: it gives the extension
(`exists_adjoin_extension`), and every extension with `x ↦ w` is the map `ĝ` of the lemma
(`adjoin_hom_ext`), so it is injective and respects `[γ, δ)` in case (1) (`adjoin_one`) and in
case (2) (`adjoin_two`). Lemma `proper-image` is `RootLemmas.ProperImageSetup.proper_image`,
applied to a stage map by `proper_image_step`. `climb` is the iteration: an invariant kept by
every one-element extension holds on all of `D`, since `|D| - |B_i|` decreases
(`card_adjoinElem`).

## Step 2, Step 3 and the middle case

Step 2: for `x ∈ D_hi \ B_i` normalized of height `β`, `x = b + d` (`step2_decomp`), so
`ωα ≤ h(d) ≤ β` (`step2_height_d`, `step2_height_ge`) and `β < ωα + ω` (`step2_height_lt`);
`g_i(p x) ∈ 𝓐_{β+1}` (`step2_image_px`) has a root `w ∈ 𝓐_β` (`step2_exists_root`); the
extension has no element of order `p` in its kernel (`step2_ker_no_order_p`), so it is injective
(`subsingleton_of_no_order_p`, `step2_injective`), `w ∉ A_i` (`step2_w_not_mem`), and Lemma
`adjoin`(2) keeps `⋆`. Iterating, `step2_conclusion`. Step 3: `x ∈ D \ B_i` has `h(x) < ωα`
(`step3_height_lt`), `⋆` and 1(c) give the hypotheses of Lemma `proper-image`
(`pres_below_succ_succ`, `proper_image_step`), and Lemma `adjoin`(1) keeps `⋆`; iterating,
`step3_conclusion`. Steps 1–3 together are `step3_extension`. The response `c̄ = g_i(d̄)`
(`tuple_response`) meets the height goal (`height_goal`), so `(𝓑, b̄d̄) ≤_{2α} (𝓐, āc̄)`
(`OddSetup.bfRel_of_heightGoal`), and the odd middle case is done (`middle_case_done`).

## The long case: the countdown

`⋆_k` is `StarK`, and `⋆_{k+1}` implies `⋆_k` (`StarK.lower`). A high element costs a level
(`long_high_root`, `exists_root_of_floor`); in the middle case this does not happen
(`middle_heights_lt`, `middle_no_level_lost`). By 1(e) `g` respects `[ωα, ωα + ω)`
(`OddSetup.g_star`), so `g` satisfies
`⋆_n` (`g_starK`), with `n = log_p [D : B]` (`exists_pow_index`). One step of the countdown
(`countdown_step`) takes `⋆_{k+1}` to `⋆_k`: if `h(x) < ωα`, Lemma `proper-image` and Lemma
`adjoin`(1) with `[ωα, ωα + k + 1)` (`long_low_exists`, `long_low_case`); if `h(x) ≥ ωα`, with
`β' = min {h(x), ωα + k}`, the Relative Root Lemma (`exists_root_of_room`, from `long_px_mem`,
`long_y_mem`, `long_room_nontrivial`) gives `w` (`long_exists_w`) and Lemma `adjoin`(2) with
`[ωα, ωα + k)` gives `⋆_k` (`long_high_case`). So the `i`-th map satisfies `⋆_{n-i}` (`countdown`;
the bare counting is `countdown_chain`), after `n` steps the domain is `D` (`countdown_fills_D`),
and the last map satisfies `⋆_0` (`long_extension`), which is height preservation below `ωα`
(`starK_zero`). With `tuple_response` and `height_goal` the odd long case is done
(`long_case_done`), and with the short case (`OddSetup.short_case_answer`) the odd case of `(⇐)`
(`odd_case_done`).

## Claims that Lean checks by a different argument

- `thm:bf/proof-odd-long/c03`: a heuristic sentence ("each extension may lose one level"),
  tagged with its precise form, the countdown step `countdown_step`.
- `thm:bf/proof-odd-long/c04`: a heuristic sentence ("`⋆_{k+1}` only gives …"), tagged with the
  positive half of its precise form (`long_high_root`: the floor at `ωα + k + 1` and a root at
  `ωα + k`).
- `thm:bf/proof-odd-long/c05`: a heuristic sentence ("taking a root costs one level"), tagged with
  the positive half of its precise form (`exists_root_of_floor`).

## Claims of this part that Lean does not check

None.
-/

noncomputable section

open Module Ordinal AlgebraicBFConditions

universe u

namespace RAPs.Paper.BF.OddRest

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-! ## Set-up -/

open RAPs.Paper.BF.OddReachHeights (Dhi V W cls B₁)
open RAPs.Paper.BF.OddSetup (OddMiddleCase OddLongCase)

section Objects

variable {n : ℕ}

/-- The space `Z = P(𝓐) / (A ∩ P(𝓐))`, with `A = ⟨ā⟩`. -/
abbrev Z (a : Fin n → A) : Type u := room p (tupleSubgroup a) 0

/-- The subspace `Z_β = ((A ∩ P(𝓐)) + P_β(𝓐)) / (A ∩ P(𝓐))` of `Z`, the image of the room
`R_β(𝓐, A)` (`roomSubspace`). -/
abbrev Zs (a : Fin n → A) (β : Ordinal.{0}) : Submodule (ZMod p) (Z p a) :=
  roomSubspace p (tupleSubgroup a) β

end Objects

/-- The invariant "`f` respects `[γ, δ)`": `f` is height preserving below `γ`
(`f(F ∩ 𝓑_β) = E ∩ 𝓐_β`, here as `x ∈ 𝓑_β ↔ f x ∈ 𝓐_β`, for every `β ≤ γ`) and height
nondecreasing below `δ` (`f(F ∩ 𝓑_β) ⊆ 𝓐_β` for every `β ≤ δ`). This is the paper's definition,
in the form of Proposition `prop:height-forms`. -/
def Respects {F : AddSubgroup B} {E : AddSubgroup A} (f : F →+ E) (γ δ : Ordinal.{0}) : Prop :=
  (∀ β ≤ γ, ∀ x : F, (x : B) ∈ ulmSubgroup p β (G := B) ↔ (f x : A) ∈ ulmSubgroup p β (G := A)) ∧
    ∀ β ≤ δ, IsHeightFloorAt p f β

/-- For an isomorphism, `Respects` is the paper's `HillInvariants.Respects` (min form), through
Proposition `height-forms`. -/
theorem respects_iff_hill {F : AddSubgroup B} {E : AddSubgroup A} (e : F ≃+ E)
    (γ δ : Ordinal.{0}) :
    Respects p e.toAddMonoidHom γ δ ↔ HillInvariants.Respects p e γ δ := by
  unfold Respects HillInvariants.Respects HillInvariants.HeightPreservingBelow
    HillInvariants.HeightNondecreasingBelow IsHeightFloorAt
  simp only [le_antisymm_iff, HillInvariants.min_le_min_iff_forall,
    mem_ulmSubgroup_iff_le_ulmHeight, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro h
    exact ⟨fun x ↦ ⟨fun β hβ ↦ (h.1 β hβ x).1, fun β hβ ↦ (h.1 β hβ x).2⟩,
      fun x β hβ ↦ h.2 β hβ x⟩
  · intro h
    exact ⟨fun β hβ x ↦ ⟨(h.1 x).1 β hβ, (h.1 x).2 β hβ⟩, fun β hβ x ↦ h.2 x β hβ⟩

/-- The invariant `⋆` of `OddSetup` is `Respects` at `[ωα, ωα + ω)` (`OddSetup.star_iff`). -/
theorem star_iff_respects (α : Ordinal.{0}) {F : AddSubgroup B} {E : AddSubgroup A}
    (f : F →+ E) : OddSetup.Star p α f ↔ Respects p f (ω * α) (ω * α + ω) :=
  OddSetup.star_iff p α f

omit hp in
variable {p} in
/-- `Respects` depends only on the values of the map in `𝓐`. -/
theorem Respects.congr {F : AddSubgroup B} {E₁ E₂ : AddSubgroup A} {f₁ : F →+ E₁}
    {f₂ : F →+ E₂} (h : ∀ x, (f₁ x : A) = (f₂ x : A)) {γ δ : Ordinal.{0}} :
    Respects p f₁ γ δ ↔ Respects p f₂ γ δ := by
  unfold Respects IsHeightFloorAt
  simp only [h]

variable {hA : IsReducedPGroup p A} {hB : IsReducedPGroup p B}
variable {α : Ordinal.{0}} {n : ℕ} {a : Fin n → A} {b : Fin n → B}

/-- The isomorphism `g : B → A` of condition 1(a). -/
abbrev g (C : AlgBFOddCondData p hA hB α a b) : tupleSubgroup b →+ tupleSubgroup a :=
  C.iso.equiv.toAddMonoidHom

section MiddleBasics

variable (C : AlgBFOddCondData p hA hB α a b)

/-- In the middle case `𝓑_{ωα+ω} = 0`, so `g` is height nondecreasing at every level. -/
theorem floor_of_middle (hmid : OddMiddleCase p hA hB α) : IsHeightFloorOn p (g p C) :=
  AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hA hB C hmid.2.2

omit hp in
/-- In the middle case `𝓑_{ωα+ω} = 0`. -/
theorem tail_eq_bot_of_middle (hmid : OddMiddleCase p hA hB α) :
    ulmSubgroup p (ω * α + ω) (G := B) = ⊥ :=
  le_bot_iff.mp <| (ulmSubgroup_antitone p (hmid.2.1.trans hmid.2.2.le)).trans
    (ulmLength.at_ulmLength (p := p) (hred := hB)).le

end MiddleBasics

omit hp in
variable {p} in
/-- `[γ, δ')` is respected whenever `[γ, δ)` is and `δ' ≤ δ`. -/
theorem Respects.mono {F : AddSubgroup B} {E : AddSubgroup A} {f : F →+ E}
    {γ δ δ' : Ordinal.{0}} (h : Respects p f γ δ) (hδ : δ' ≤ δ) : Respects p f γ δ' :=
  ⟨h.1, fun β hβ ↦ h.2 β (hβ.trans hδ)⟩

-- By 1(e), `g` is height preserving below `ωα` and height nondecreasing below `ωα + ω`, so `g`
-- respects `[ωα, ωα + ω)`: this is `OddSetup.g_star`.
attribute [paper_claim "thm:bf/proof-odd-long/c18"] OddSetup.g_star

/-- `OddSetup.g_star` in the filtration form `Respects`. -/
theorem g_respects (C : AlgBFOddCondData p hA hB α a b) :
    Respects p (g p C) (ω * α) (ω * α + ω) :=
  (OddSetup.star_iff p α _).1 (OddSetup.g_star p hA hB C)


/-! ## Step 1: the data fixed before the Rado argument -/

section Step1

variable (C : AlgBFOddCondData p hA hB α a b) (D : AddSubgroup B)
variable {ι : Type} (v : Basis ι (ZMod p) (V p α b D)) (r : ι → Ordinal.{0})

/-- The choices of Step 1 for the basis vectors `v_j` of `V` with reaches `r_j`: a
representative `x_j ∈ D_hi ∩ P(𝓑)` of `v_j`, a witness `b_j ∈ B` with `x_j + b_j ∈ 𝓑_{r_j}`, and
`z_j ∈ 𝓐_{r_j}` with `p z_j = g(p b_j)`. The paper then sets `w'_j = z_j - g(b_j)` and
`Φ(v_j) = [w'_j]`. -/
structure Choices where
  /-- The representative `x_j ∈ D_hi ∩ P(𝓑)`. -/
  x : ι → FiniteChallenge.challengeSocle p (Dhi p α b D)
  /-- `x_j` represents `v_j`. -/
  cls_x : ∀ j, cls p α b D (x j) = v j
  /-- The witness `b_j ∈ B`. -/
  wit : ι → tupleSubgroup b
  /-- `x_j + b_j ∈ 𝓑_{r_j}`. -/
  wit_mem : ∀ j, ((x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) + (wit j : B) ∈ ulmSubgroup p (r j) (G := B)
  /-- The element `z_j`. -/
  z : ι → A
  /-- `z_j ∈ 𝓐_{r_j}`. -/
  z_mem : ∀ j, z j ∈ ulmSubgroup p (r j) (G := A)
  /-- `p z_j = g(p b_j)`. -/
  z_root : ∀ j, p • z j = (g p C (p • wit j) : A)

/-- The span `Y = ⟨v_j : j ∈ J⟩`. -/
abbrev Yspan (J : Finset ι) : Submodule (ZMod p) (V p α b D) :=
  Submodule.span (ZMod p) (v '' (J : Set ι))

/-- The least reach `γ' = min_{j ∈ J} r_j` of a nonempty `J`. -/
abbrev γ' (J : Finset ι) (hJ : J.Nonempty) : Ordinal.{0} := J.inf' hJ r

/-- The element `y = ∑_{j ∈ J} n_j v_j` of `V`. -/
abbrev ySum (J : Finset ι) (k : ι → ℕ) : V p α b D := ∑ j ∈ J, k j • v j

/-- The map `Δ_β = ḡ_β ∘ π_β : W_β → S_β(𝓐, A)`, with the paper's sign: `π_β([x]) = [p b]` for a
witness `b ∈ B` with `x + b ∈ 𝓑_β`. The library's `FiniteChallenge.challengeSelectorMap`
computes `π_β` from an anchor `e = -b`, so it is `-Δ_β`; the kernels agree. -/
def Δ (hmid : OddMiddleCase p hA hB α) (β : Ordinal.{0}) :
    W p α b D β →ₗ[ZMod p] jumpSpace p (tupleSubgroup a) β :=
  -(FiniteChallenge.challengeSelectorMap p (g p C) (floor_of_middle p C hmid)
    (D := Dhi p α b D) β)

/-- On the window, `Δ_β` is `OddBudget.Delta`, the owner's `ḡ_β ∘ π_β` (here defined at every
level through the library's selector, since in the middle case `g` is height nondecreasing at
every level). -/
theorem Δ_eq_Delta (hmid : OddMiddleCase p hA hB α) {β : Ordinal.{0}}
    (hβ : KernelRoom.InWindow α β) : Δ p C D hmid β = OddBudget.Delta p α b D C β hβ :=
  (OddBudget.Delta_eq_neg_challengeSelectorMap p C hβ (floor_of_middle p C hmid) (D := D)).symm

/-- The kernel `T_β = ker Δ_β`, a subspace of `W_β`. Its image in `R_0(𝓑, B)` is
`OddBudget.T` (`T_eq_map`). -/
abbrev T (hmid : OddMiddleCase p hA hB α) (β : Ordinal.{0}) : Submodule (ZMod p) (W p α b D β) :=
  LinearMap.ker (Δ p C D hmid β)

/-- `T_β`, carried into `R_0(𝓑, B)` by the inclusion `W_β ≤ V ≤ R_0(𝓑, B)`, is `OddBudget.T`. -/
theorem T_eq_map (hmid : OddMiddleCase p hA hB α) {β : Ordinal.{0}}
    (hβ : KernelRoom.InWindow α β) :
    (T p C D hmid β).map (OddBudget.incW p α b D β) = OddBudget.T p α b D C β hβ := by
  show (LinearMap.ker (Δ p C D hmid β)).map _ = _
  rw [Δ_eq_Delta p C D hmid hβ]
  rfl

namespace Choices

variable {p C D v r} (X : Choices p C D v r)

/-- `w'_j = z_j - g(b_j)`, an element of order `p` of `𝓐`. -/
def w' (j : ι) : pSocleAt p (0 : Ordinal.{0}) (G := A) :=
  ⟨X.z j - (g p C (X.wit j) : A), (mem_pSocleAt p 0 _).2
    ⟨by rw [smul_sub, X.z_root j, map_nsmul, AddSubgroup.coe_nsmul]; abel,
      by simp [ulmSubgroup_zero]⟩⟩

/-- The linear map `Φ : V → Z` with `Φ(v_j) = [w'_j]`. -/
def Φ : V p α b D →ₗ[ZMod p] Z p a :=
  v.constr (ZMod p) fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (X.w' j)

theorem Φ_basis (j : ι) :
    X.Φ (v j) = (roomSubmodule p (tupleSubgroup a) 0).mkQ (X.w' j) :=
  v.constr_basis (ZMod p) _ j

/-- The affine set `L_j = Φ(v_j) + Z_{r_j}` of admissible images of `v_j`. -/
abbrev L (j : ι) : Set (Z p a) := HeightRado.affineAccess X.Φ (Zs p a) v r j

/-- The map `Φ̂_γ : Y → Z / Z_γ`, `y ↦ Φ(y) + Z_γ`. -/
def phiHat (Y : Submodule (ZMod p) (V p α b D)) (γ : Ordinal.{0}) :=
  (Zs p a γ).mkQ.comp (X.Φ.domRestrict Y)

/-- `x_y = ∑_{j ∈ J} n_j x_j`, a representative of `y`. -/
def xSum (J : Finset ι) (k : ι → ℕ) : FiniteChallenge.challengeSocle p (Dhi p α b D) :=
  ∑ j ∈ J, k j • X.x j

/-- `b_y = ∑_{j ∈ J} n_j b_j ∈ B`. -/
def bSum (J : Finset ι) (k : ι → ℕ) : tupleSubgroup b := ∑ j ∈ J, k j • X.wit j

/-- `z_y = ∑_{j ∈ J} n_j z_j ∈ 𝓐`. -/
def zSum (J : Finset ι) (k : ι → ℕ) : A := ∑ j ∈ J, k j • X.z j

end Choices

end Step1

/-! ## Step 1: Claim 6 -/

section Claim6

variable {p}
variable {C : AlgBFOddCondData p hA hB α a b} {D : AddSubgroup B}
variable {ι : Type} {v : Basis ι (ZMod p) (V p α b D)} {r : ι → Ordinal.{0}}
variable (X : Choices p C D v r)

namespace Choices

theorem coe_xSum (J : Finset ι) (k : ι → ℕ) :
    (((X.xSum J k : FiniteChallenge.challengeSocle p (Dhi p α b D)) :
      pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) = ∑ j ∈ J, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) := by
  simp [xSum]

theorem coe_bSum (J : Finset ι) (k : ι → ℕ) :
    ((X.bSum J k : tupleSubgroup b) : B) = ∑ j ∈ J, k j • (X.wit j : B) := by
  simp [bSum]

theorem coe_g_bSum (J : Finset ι) (k : ι → ℕ) :
    ((g p C (X.bSum J k) : tupleSubgroup a) : A) = ∑ j ∈ J, k j • (g p C (X.wit j) : A) := by
  simp [bSum]

theorem cls_xSum (J : Finset ι) (k : ι → ℕ) :
    cls p α b D (X.xSum J k) = ySum p D v J k := by
  simp [xSum, X.cls_x]

theorem xSum_add_bSum_mem {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j)
    (k : ι → ℕ) :
    (((X.xSum J k : FiniteChallenge.challengeSocle p (Dhi p α b D)) :
      pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) + (X.bSum J k : B) ∈ ulmSubgroup p γ (G := B) := by
  rw [coe_xSum, coe_bSum, ← Finset.sum_add_distrib]
  refine sum_mem fun j hj ↦ ?_
  rw [← smul_add]
  exact nsmul_mem (ulmSubgroup_antitone p (hγ j hj) (X.wit_mem j)) _

include X in
theorem ySum_mem_W {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    ySum p D v J k ∈ W p α b D γ := by
  rw [← X.cls_xSum]
  exact (FiniteChallenge.mem_challengeReach_iff p _ γ).2
    ⟨-X.bSum J k, by simpa [sub_eq_add_neg] using X.xSum_add_bSum_mem hγ k⟩

theorem zSum_mem {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    X.zSum J k ∈ ulmSubgroup p γ (G := A) :=
  sum_mem fun j hj ↦ nsmul_mem (ulmSubgroup_antitone p (hγ j hj) (X.z_mem j)) _

theorem smul_zSum (J : Finset ι) (k : ι → ℕ) :
    p • X.zSum J k = (g p C (p • X.bSum J k) : A) := by
  rw [map_nsmul, AddSubgroup.coe_nsmul, coe_g_bSum, zSum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm, X.z_root j, map_nsmul, AddSubgroup.coe_nsmul, smul_comm]

theorem zSum_sub_mem (J : Finset ι) (k : ι → ℕ) :
    X.zSum J k - (g p C (X.bSum J k) : A) ∈ pSocleAt p (0 : Ordinal.{0}) (G := A) := by
  have h : ((∑ j ∈ J, k j • X.w' j : pSocleAt p (0 : Ordinal.{0}) (G := A)) : A) =
      X.zSum J k - (g p C (X.bSum J k) : A) := by
    simp [w', zSum, bSum, smul_sub, Finset.sum_sub_distrib]
  exact h ▸ (∑ j ∈ J, k j • X.w' j).2

theorem Φ_ySum (J : Finset ι) (k : ι → ℕ) :
    X.Φ (ySum p D v J k) =
      (roomSubmodule p (tupleSubgroup a) 0).mkQ ⟨_, X.zSum_sub_mem J k⟩ := by
  have h : (∑ j ∈ J, k j • X.w' j : pSocleAt p (0 : Ordinal.{0}) (G := A)) = ⟨_, X.zSum_sub_mem J k⟩ :=
    Subtype.ext (by simp [w', zSum, bSum, smul_sub, Finset.sum_sub_distrib])
  rw [← h, map_sum]
  simp only [map_sum, map_nsmul, Φ_basis]

theorem p_g_bSum_mem_jumpNum (hmid : OddMiddleCase p hA hB α) {J : Finset ι} {γ : Ordinal.{0}}
    (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    p • (g p C (X.bSum J k) : A) ∈ jumpNum p (tupleSubgroup a) γ := by
  refine ⟨⟨_, (g p C (X.bSum J k)).2, rfl⟩, ?_⟩
  have hx0 : p • (((X.xSum J k : FiniteChallenge.challengeSocle p (Dhi p α b D)) :
      pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) = 0 :=
    ((mem_pSocleAt p 0 _).1 (X.xSum J k : pSocleAt p (0 : Ordinal.{0}) (G := B)).2).1
  have hpb : ((p • X.bSum J k : tupleSubgroup b) : B) ∈ ulmSubgroup p (Order.succ γ) (G := B) := by
    refine (mem_ulmSubgroup_succ_iff p γ _).2 ⟨_, X.xSum_add_bSum_mem hγ k, ?_⟩
    rw [smul_add, hx0, zero_add, AddSubgroup.coe_nsmul]
  have := floor_of_middle p C hmid (Order.succ γ) (p • X.bSum J k) hpb
  rwa [map_nsmul, AddSubgroup.coe_nsmul] at this

/-- The class in `C_γ(𝓑, B)` of the representative `x_y` of `y = ∑ n_j v_j`, with `x_y + b_y ∈
𝓑_γ`, is the class that `W_γ → C_γ(𝓑, B)` assigns to `y`. -/
theorem reachable_symm_ySum {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j)
    (k : ι → ℕ) :
    (reachableEquivSubspace p (tupleSubgroup b) γ).symm
        (FiniteChallenge.challengeReachToAmbient p (D := Dhi p α b D) γ
          ⟨ySum p D v J k, X.ySum_mem_W hγ k⟩) =
      (reachableDenSubmodule p (tupleSubgroup b) 0 γ).mkQ
        ⟨(((X.xSum J k : FiniteChallenge.challengeSocle p (Dhi p α b D)) :
            pSocleAt p (0 : Ordinal.{0}) (G := B)) : B),
          (X.xSum J k : pSocleAt p (0 : Ordinal.{0}) (G := B)).2,
          AddSubgroup.mem_sup.2 ⟨-(X.bSum J k : B), (tupleSubgroup b).neg_mem (X.bSum J k).2,
            _, X.xSum_add_bSum_mem hγ k, by abel⟩⟩ := by
  apply reachableToRoomZeroLinearMap_injective p (tupleSubgroup b) γ
  rw [reachableEquivSubspace_symm_toRoomZero, reachableToRoomZeroLinearMap_mk]
  change ((ySum p D v J k : V p α b D) : room p (tupleSubgroup b) 0) = _
  rw [← X.cls_xSum]
  rfl

theorem Δ_ySum (hmid : OddMiddleCase p hA hB α) {J : Finset ι} {γ : Ordinal.{0}}
    (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    Δ p C D hmid γ ⟨ySum p D v J k, X.ySum_mem_W hγ k⟩ =
      QuotientAddGroup.mk ⟨_, X.p_g_bSum_mem_jumpNum hmid hγ k⟩ := by
  simp only [Δ, LinearMap.neg_apply, FiniteChallenge.challengeSelectorMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, X.reachable_symm_ySum hγ k, KernelRoom.selectorResidueMap]
  rw [reachableToJumpLinearMap_mk_of_anchor p _ γ _ (-(X.bSum J k : B))
    ((tupleSubgroup b).neg_mem (X.bSum J k).2)
    (by simpa [sub_neg_eq_add] using X.xSum_add_bSum_mem hγ k)]
  change -(QuotientAddGroup.mk (jumpNumMap p (g p C) _ _) : jumpSpace p (tupleSubgroup a) γ) = _
  rw [neg_eq_iff_eq_neg, ← QuotientAddGroup.mk_neg]
  congr 1
  apply Subtype.ext
  have key : ∀ y : tupleSubgroup b, (y : B) = p • -(X.bSum J k : B) →
      (g p C y : A) = -(p • (g p C (X.bSum J k) : A)) := by
    intro y hy
    rw [show y = -(p • X.bSum J k) from Subtype.ext (by simp [hy])]
    simp
  rw [jumpNumMap_coe]
  exact key _ rfl


/-- A class `[s] ∈ Z` lies in `Z_γ` iff `s - u ∈ A` for some `u ∈ P_γ(𝓐)`. -/
theorem mkQ_mem_Zs_iff (s : pSocleAt p (0 : Ordinal.{0}) (G := A)) (γ : Ordinal.{0}) :
    (roomSubmodule p (tupleSubgroup a) 0).mkQ s ∈ Zs p a γ ↔
      ∃ u ∈ pSocleAt p γ (G := A), (s : A) - u ∈ tupleSubgroup a := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := (roomSubmodule p (tupleSubgroup a) γ).mkQ_surjective q
    rw [roomToRoomZeroLinearMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at hq
    refine ⟨u, u.2, ?_⟩
    have h1 : (u : A) - (s : A) ∈ tupleSubgroup a := hq.1
    simpa using (tupleSubgroup a).neg_mem h1
  · rintro ⟨u, hu, hsu⟩
    refine ⟨(roomSubmodule p (tupleSubgroup a) γ).mkQ ⟨u, hu⟩, ?_⟩
    rw [roomToRoomZeroLinearMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    refine ⟨?_, (reachableNumToSocle p (tupleSubgroup a) γ
      (roomNumToReachable p (tupleSubgroup a) γ ⟨u, hu⟩) - s).2⟩
    change u - (s : A) ∈ tupleSubgroup a
    simpa using (tupleSubgroup a).neg_mem hsu

end Choices

/-! ### The claims of the proof of Claim 6 -/

namespace Choices

/-- **Proof of Claim 6, representatives.** For `y = ∑_{j ∈ J} n_j v_j` with
`b_y = ∑ n_j b_j` and `z_y = ∑ n_j z_j`, and any level `γ ≤ r_j` for all `j ∈ J` (in the paper
`γ = γ' = min_{j ∈ J} r_j`): `Φ(y) = [z_y - g(b_y)]`; `b_y` witnesses `y ∈ W_γ`, that is,
`x_y + b_y ∈ 𝓑_γ` for the representative `x_y = ∑ n_j x_j` of `y`; and `Δ_γ(y) = [p g(b_y)]`.
By linearity from the choices of `x_j, b_j, z_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c07"]
theorem phi_ySum_and_Δ_ySum (hmid : OddMiddleCase p hA hB α) {J : Finset ι} {γ : Ordinal.{0}}
    (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    X.Φ (ySum p D v J k) =
        (roomSubmodule p (tupleSubgroup a) 0).mkQ ⟨_, X.zSum_sub_mem J k⟩ ∧
      (cls p α b D (X.xSum J k) = ySum p D v J k ∧
        (((X.xSum J k : FiniteChallenge.challengeSocle p (Dhi p α b D)) :
          pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) + (X.bSum J k : B) ∈ ulmSubgroup p γ (G := B)) ∧
      Δ p C D hmid γ ⟨ySum p D v J k, X.ySum_mem_W hγ k⟩ =
        QuotientAddGroup.mk ⟨_, X.p_g_bSum_mem_jumpNum hmid hγ k⟩ :=
by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · exact X.Φ_ySum J k
  · exact X.cls_xSum J k
  · exact X.xSum_add_bSum_mem hγ k
  · exact X.Δ_ySum hmid hγ k

/-- **Proof of Claim 6, first direction, decomposition.** If `Φ̂_γ(y) = 0`, that is
`Φ(y) ∈ Z_γ`, then `z_y - g(b_y) = u + a` with `u ∈ P_γ(𝓐)` and `a ∈ A ∩ P(𝓐)`. By the
definition of `Z_γ` as the image of `P_γ(𝓐)` in `Z`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c08"]
theorem exists_decomp_of_phi_mem {J : Finset ι} {γ : Ordinal.{0}} (k : ι → ℕ)
    (h : X.Φ (ySum p D v J k) ∈ Zs p a γ) :
    ∃ u ∈ pSocleAt p γ (G := A), ∃ a' ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A),
      X.zSum J k - (g p C (X.bSum J k) : A) = u + a' := by
  rw [X.Φ_ySum, mkQ_mem_Zs_iff] at h
  obtain ⟨u, hu, hsu⟩ := h
  have hu0 : u ∈ pSocleAt p (0 : Ordinal.{0}) (G := A) := pSocleAt_antitone p zero_le hu
  exact ⟨u, hu, _, AddSubgroup.mem_inf.2 ⟨hsu, sub_mem (X.zSum_sub_mem J k) hu0⟩, by simp⟩

/-- **Proof of Claim 6, first direction.** If `z_y - g(b_y) = u + a` with `u ∈ P_γ(𝓐)` and
`a ∈ A ∩ P(𝓐)`, then `g(b_y) + a = z_y - u ∈ A ∩ 𝓐_γ` and `p(g(b_y) + a) = p g(b_y)`, so
`Δ_γ(y) = [p g(b_y)] = 0`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c09"]
theorem Δ_eq_zero_of_decomp (hmid : OddMiddleCase p hA hB α) {J : Finset ι} {γ : Ordinal.{0}}
    (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) {u a' : A} (hu : u ∈ pSocleAt p γ (G := A))
    (ha' : a' ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A))
    (heq : X.zSum J k - (g p C (X.bSum J k) : A) = u + a') :
    (g p C (X.bSum J k) : A) + a' ∈ tupleSubgroup a ⊓ ulmSubgroup p γ (G := A) ∧
      p • ((g p C (X.bSum J k) : A) + a') = p • (g p C (X.bSum J k) : A) ∧
      Δ p C D hmid γ ⟨ySum p D v J k, X.ySum_mem_W hγ k⟩ = 0 := by
  have e1 : (g p C (X.bSum J k) : A) + a' = X.zSum J k - u := by
    rw [sub_eq_iff_eq_add] at heq
    rw [heq]
    abel
  have hmem : (g p C (X.bSum J k) : A) + a' ∈ tupleSubgroup a ⊓ ulmSubgroup p γ (G := A) :=
    AddSubgroup.mem_inf.2 ⟨add_mem (g p C (X.bSum J k)).2 (AddSubgroup.mem_inf.1 ha').1,
      e1 ▸ sub_mem (X.zSum_mem hγ k) ((mem_pSocleAt p γ u).1 hu).2⟩
  have hpa : p • a' = 0 := ((mem_pSocleAt p 0 a').1 (AddSubgroup.mem_inf.1 ha').2).1
  have hp : p • ((g p C (X.bSum J k) : A) + a') = p • (g p C (X.bSum J k) : A) := by
    rw [smul_add, hpa, add_zero]
  refine ⟨hmem, hp, ?_⟩
  rw [X.Δ_ySum hmid hγ k, QuotientAddGroup.eq_zero_iff]
  exact ⟨_, hmem, hp⟩

/-- **Proof of Claim 6, second direction, hypothesis.** `Δ_γ(y) = 0` holds exactly when
`p g(b_y) = p a'` for some `a' ∈ A ∩ 𝓐_γ`: the class `[p g(b_y)]` vanishes in
`S_γ(𝓐, A) = (pA ∩ 𝓐_{γ+1}) / p(A ∩ 𝓐_γ)`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c10"]
theorem Δ_eq_zero_iff (hmid : OddMiddleCase p hA hB α) {J : Finset ι} {γ : Ordinal.{0}}
    (hγ : ∀ j ∈ J, γ ≤ r j) (k : ι → ℕ) :
    Δ p C D hmid γ ⟨ySum p D v J k, X.ySum_mem_W hγ k⟩ = 0 ↔
      ∃ a' ∈ tupleSubgroup a ⊓ ulmSubgroup p γ (G := A),
        p • (g p C (X.bSum J k) : A) = p • a' := by
  rw [X.Δ_ySum hmid hγ k, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨a', ha', h⟩ ↦ ⟨a', ha', h.symm⟩, fun ⟨a', ha', h⟩ ↦ ⟨a', ha', h.symm⟩⟩

/-- **Proof of Claim 6, second direction.** If `a' ∈ A ∩ 𝓐_γ` and `p g(b_y) = p a'`, then
`p z_y = g(p b_y) = p a'`, so `z_y - a' ∈ P_γ(𝓐)`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c11"]
theorem sub_mem_of_Δ_eq_zero {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j)
    (k : ι → ℕ) {a' : A} (ha' : a' ∈ tupleSubgroup a ⊓ ulmSubgroup p γ (G := A))
    (hpa : p • (g p C (X.bSum J k) : A) = p • a') :
    p • X.zSum J k = (g p C (p • X.bSum J k) : A) ∧ (g p C (p • X.bSum J k) : A) = p • a' ∧
      X.zSum J k - a' ∈ pSocleAt p γ (G := A) := by
  have h2 : (g p C (p • X.bSum J k) : A) = p • a' := by
    rw [map_nsmul, AddSubgroup.coe_nsmul, hpa]
  refine ⟨X.smul_zSum J k, h2,
    (mem_pSocleAt p γ _).2 ⟨?_, sub_mem (X.zSum_mem hγ k) (AddSubgroup.mem_inf.1 ha').2⟩⟩
  rw [smul_sub, X.smul_zSum, h2, _root_.sub_self]

/-- **Proof of Claim 6, second direction, conclusion.** With `a'` as above,
`a' - g(b_y) ∈ A ∩ P(𝓐)`, so `Φ(y) = [z_y - a']`, and this class lies in `Z_γ`: `Φ̂_γ(y) = 0`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c12"]
theorem phi_mem_of_Δ_eq_zero {J : Finset ι} {γ : Ordinal.{0}} (hγ : ∀ j ∈ J, γ ≤ r j)
    (k : ι → ℕ) {a' : A} (ha' : a' ∈ tupleSubgroup a ⊓ ulmSubgroup p γ (G := A))
    (hpa : p • (g p C (X.bSum J k) : A) = p • a') :
    a' - (g p C (X.bSum J k) : A) ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A) ∧
      (∃ s : pSocleAt p (0 : Ordinal.{0}) (G := A), (s : A) = X.zSum J k - a' ∧
        X.Φ (ySum p D v J k) = (roomSubmodule p (tupleSubgroup a) 0).mkQ s) ∧
      X.Φ (ySum p D v J k) ∈ Zs p a γ := by
  obtain ⟨-, -, hzP⟩ := X.sub_mem_of_Δ_eq_zero hγ k ha' hpa
  have hdiff : a' - (g p C (X.bSum J k) : A) ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A) :=
    AddSubgroup.mem_inf.2 ⟨sub_mem (AddSubgroup.mem_inf.1 ha').1 (g p C (X.bSum J k)).2,
      (mem_pSocleAt p 0 _).2 ⟨by rw [smul_sub, hpa, _root_.sub_self], by simp [ulmSubgroup_zero]⟩⟩
  have hzP0 : X.zSum J k - a' ∈ pSocleAt p (0 : Ordinal.{0}) (G := A) := pSocleAt_antitone p zero_le hzP
  refine ⟨hdiff, ⟨⟨_, hzP0⟩, rfl, ?_⟩, ?_⟩
  · rw [X.Φ_ySum, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨?_, ((⟨_, X.zSum_sub_mem J k⟩ : pSocleAt p (0 : Ordinal.{0}) (G := A)) -
      (⟨X.zSum J k - a', hzP0⟩ : pSocleAt p (0 : Ordinal.{0}) (G := A))).2⟩
    convert (AddSubgroup.mem_inf.1 hdiff).1 using 1
    simp
  · rw [X.Φ_ySum, mkQ_mem_Zs_iff]
    exact ⟨_, hzP, by simpa using (AddSubgroup.mem_inf.1 hdiff).1⟩

end Choices


/-! ### Claim 6 -/

variable [Fintype ι] (hv : HeightRado.CompatibleWithReach v r (W p α b D))

include hv in
/-- Every `y ∈ W_γ` is `∑_{j ∈ J} n_j v_j` with `0 ≤ n_j < p` and `r_j ≥ γ` for `j ∈ J`. -/
theorem exists_ySum {γ : Ordinal.{0}} {y : V p α b D} (hy : y ∈ W p α b D γ) :
    ∃ J : Finset ι, ∃ k : ι → ℕ, (∀ j ∈ J, γ ≤ r j) ∧ (∀ j, k j < p) ∧ ySum p D v J k = y := by
  classical
  refine ⟨Finset.univ.filter (fun j ↦ γ ≤ r j), fun j ↦ (v.repr y j).val,
    fun j hj ↦ (Finset.mem_filter.1 hj).2, fun j ↦ ZMod.val_lt _, ?_⟩
  rw [hv γ] at hy
  have hsupp := v.mem_span_image.1 hy
  conv_rhs => rw [← v.sum_repr y]
  rw [ySum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  · have h0 : v.repr y j = 0 := by
      by_contra hne
      exact h (hsupp (Finsupp.mem_support_iff.2 hne))
    simp [h0]

namespace Choices

include hv in
/-- For `y ∈ W_γ`: `Φ(y) ∈ Z_γ` iff `Δ_γ(y) = 0`. This combines the two directions of the proof
of Claim 6, after writing `y = ∑ n_j v_j`. -/
theorem Φ_mem_Zs_iff (hmid : OddMiddleCase p hA hB α) {γ : Ordinal.{0}} (y : V p α b D)
    (hy : y ∈ W p α b D γ) :
    X.Φ y ∈ Zs p a γ ↔ Δ p C D hmid γ ⟨y, hy⟩ = 0 := by
  obtain ⟨J, k, hγ, -, rfl⟩ := exists_ySum hv hy
  constructor
  · intro h
    obtain ⟨u, hu, a', ha', heq⟩ := X.exists_decomp_of_phi_mem k h
    exact (X.Δ_eq_zero_of_decomp hmid hγ k hu ha' heq).2.2
  · intro h
    obtain ⟨a', ha', hpa⟩ := (X.Δ_eq_zero_iff hmid hγ k).1 h
    exact (X.phi_mem_of_Δ_eq_zero hγ k ha' hpa).2.2

include hv in
/-- **Claim 6, first inclusion.** For a subspace `Y ≤ W_γ` (in the paper `Y = ⟨v_j : j ∈ J⟩`
and `γ = γ'`): `ker Φ̂_γ ⊆ Y ∩ T_γ`. From `exists_decomp_of_phi_mem` and
`Δ_eq_zero_of_decomp`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c09"]
theorem ker_phiHat_le (hmid : OddMiddleCase p hA hB α) {γ : Ordinal.{0}}
    {Y : Submodule (ZMod p) (V p α b D)} (hY : Y ≤ W p α b D γ) :
    (LinearMap.ker (X.phiHat Y γ)).map Y.subtype ≤
      Y ⊓ (T p C D hmid γ).map (W p α b D γ).subtype := by
  rintro _ ⟨y, hy0, rfl⟩
  refine ⟨y.2, ⟨y, hY y.2⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← X.Φ_mem_Zs_iff hv hmid]
  simpa [phiHat, Submodule.Quotient.mk_eq_zero] using hy0

include hv in
/-- **Claim 6, second inclusion.** For every `Y` (in the paper `Y = ⟨v_j : j ∈ J⟩ ≤ W_{γ'}`):
`Y ∩ T_γ ⊆ ker Φ̂_γ`. From `Δ_eq_zero_iff`,
`sub_mem_of_Δ_eq_zero` and `phi_mem_of_Δ_eq_zero`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c12"]
theorem le_ker_phiHat (hmid : OddMiddleCase p hA hB α) {γ : Ordinal.{0}}
    {Y : Submodule (ZMod p) (V p α b D)} :
    Y ⊓ (T p C D hmid γ).map (W p α b D γ).subtype ≤
      (LinearMap.ker (X.phiHat Y γ)).map Y.subtype := by
  rintro y ⟨hyY, ⟨q, hq, rfl⟩⟩
  refine ⟨⟨_, hyY⟩, ?_, rfl⟩
  have hΦ : X.Φ (q : V p α b D) ∈ Zs p a γ := (X.Φ_mem_Zs_iff hv hmid _ q.2).2 hq
  simpa [phiHat, Submodule.Quotient.mk_eq_zero] using hΦ

end Choices

omit [Fintype ι] in
include hv in
/-- `Y = ⟨v_j : j ∈ J⟩ ≤ W_{γ'}` for `γ' = min_{j ∈ J} r_j` (the set-up of the Rado argument):
each `v_j` with `j ∈ J` has reach `r_j ≥ γ'`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c03"]
theorem Yspan_le_W (J : Finset ι) (hJ : J.Nonempty) :
    Yspan p D v J ≤ W p α b D (γ' r J hJ) := by
  rw [hv]
  exact Submodule.span_mono (Set.image_mono fun j hj ↦ Finset.inf'_le r hj)

-- The map `Φ̂_{γ'} : Y → Z / Z_{γ'}`, `y ↦ Φ(y) + Z_{γ'}`.
attribute [paper_claim "thm:bf/proof-odd-step1-rado/c04"] Choices.phiHat

-- `b_y = ∑ n_j b_j` and `z_y = ∑ n_j z_j` for `y = ∑ n_j v_j`.
attribute [paper_claim "thm:bf/proof-odd-step1-rado/c06"] Choices.bSum Choices.zSum

namespace Choices

include hv in
/-- **Claim 6.** `ker Φ̂_{γ'} = Y ∩ T_{γ'}`, as subspaces of `V`. From `ker_phiHat_le` and
`le_ker_phiHat`. The paper's argument with representatives is carried out in
`phi_ySum_and_Δ_ySum` through `phi_mem_of_Δ_eq_zero`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c05"]
theorem claim6 (hmid : OddMiddleCase p hA hB α) (J : Finset ι) (hJ : J.Nonempty) :
    (LinearMap.ker (X.phiHat (Yspan p D v J) (γ' r J hJ))).map (Yspan p D v J).subtype =
      Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :=
  le_antisymm (X.ker_phiHat_le hv hmid (Yspan_le_W hv J hJ))
    (X.le_ker_phiHat hv hmid)

end Choices


/-! ### Claims 7 and 8 -/

omit [Fintype ι] in
include hv in
/-- Every reach lies in the window: `ωα ≤ r_j < ωα + ω`. Every class of `V` has a translate in
`D ∩ 𝓑_{ωα}`, and a nonzero class cannot reach `ωα + ω` since `𝓑_{ωα+ω} = 0`. -/
theorem reach_mem_window (hmid : OddMiddleCase p hA hB α) (j : ι) :
    ω * α ≤ r j ∧ r j < ω * α + ω := by
  constructor
  · have hall : ∀ q : V p α b D, q ∈ W p α b D (ω * α) := by
      intro q
      obtain ⟨x, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ q
      obtain ⟨e, he, y, hy, hey⟩ := AddSubgroup.mem_sup.mp x.property
      refine (FiniteChallenge.mem_challengeReach_iff p _ _).mpr ⟨⟨e, he⟩, ?_⟩
      rw [show ((x : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) = e + y from hey.symm]
      simpa using (AddSubgroup.mem_inf.1 hy).2
    have := hall (v j)
    rw [hv] at this
    exact v.self_mem_span_image.1 this
  · by_contra hcap
    have hmem := FiniteChallenge.challengeBasis_mem_reach p v r hv j
    obtain ⟨x, hx⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ (v j)
    rw [← hx] at hmem
    obtain ⟨e, he⟩ := (FiniteChallenge.mem_challengeReach_iff p x (r j)).1 hmem
    have hbot : ulmSubgroup p (r j) (G := B) = ⊥ :=
      le_bot_iff.mp ((ulmSubgroup_antitone p (not_lt.mp hcap)).trans
        (tail_eq_bot_of_middle p hmid).le)
    rw [hbot, AddSubgroup.mem_bot, sub_eq_zero] at he
    refine v.ne_zero j (hx ▸ (LocalSocleLift.challengeQuotientMap_eq_zero_iff p x).2 ?_)
    refine AddSubgroup.mem_inf.2 ⟨?_, (x : pSocleAt p (0 : Ordinal.{0}) (G := B)).2⟩
    change ((x : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) ∈ tupleSubgroup b
    rw [he]
    exact e.2

omit [Fintype ι] in
/-- **Claim 5** at a level of the window, for `T_β ≤ W_β`: `dim T_β ≤ dim Z_β`. This is
`OddBudget.claim5_rank_T_le_Z`, through the injective inclusion `W_β → R_0(𝓑, B)`
(`T_eq_map`). -/
theorem rank_T_le (hmid : OddMiddleCase p hA hB α) {β : Ordinal.{0}} (hβ : ω * α ≤ β)
    (hβ' : β < ω * α + ω) :
    Module.rank (ZMod p) (T p C D hmid β) ≤ Module.rank (ZMod p) (Zs p a β) := by
  have hw : KernelRoom.InWindow α β := ⟨hβ, hβ'⟩
  have hinj : Function.Injective (OddBudget.incW p α b D β) :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [(Submodule.equivMapOfInjective _ hinj (T p C D hmid β)).rank_eq, T_eq_map p C D hmid hw]
  exact OddBudget.claim5_rank_T_le_Z p C hw (D := D)

namespace Choices

omit [Fintype ι] in
/-- **Proof of Claim 7, the image.** The image of `Φ̂_γ` is `(Φ(Y) + Z_γ) / Z_γ`, as a subspace
of `Z / Z_γ`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c14"]
theorem range_phiHat (Y : Submodule (ZMod p) (V p α b D)) (γ : Ordinal.{0}) :
    (Zs p a γ ⊔ Y.map X.Φ).map (Zs p a γ).mkQ = LinearMap.range (X.phiHat Y γ) := by
  simp [phiHat, Submodule.map_sup, LinearMap.range_comp, LinearMap.range_domRestrict]

end Choices

omit [Fintype ι] in
/-- **Proof of Claim 7, the dimension of `Y`.** `dim Y = |J|`, since `Y` is spanned by the `|J|`
basis vectors `v_j`, `j ∈ J`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c15"]
theorem finrank_Yspan (J : Finset ι) : finrank (ZMod p) (Yspan p D v J) = J.card := by
  rw [Yspan, Set.image_eq_range]
  exact (finrank_span_eq_card (v.linearIndependent.comp _ Subtype.val_injective)).trans (by simp)

namespace Choices

include hv in
/-- **Claim 7.** `dim ((Φ(Y) + Z_{γ'}) / Z_{γ'}) = |J| - dim (Y ∩ T_{γ'})`. By rank–nullity for
`Φ̂_{γ'}`, whose image is `range_phiHat`, whose kernel is Claim 6, and `dim Y = |J|`. The
quotient is the image of `Φ(Y) + Z_{γ'}` in `Z / Z_{γ'}`; `Y` is finite-dimensional, so all three
dimensions are finite. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c13",
  paper_claim "thm:bf/proof-odd-step1-rado/c16"]
theorem claim7 (hmid : OddMiddleCase p hA hB α) (J : Finset ι) (hJ : J.Nonempty) :
    finrank (ZMod p) ((Zs p a (γ' r J hJ) ⊔ (Yspan p D v J).map X.Φ).map
        (Zs p a (γ' r J hJ)).mkQ) =
      J.card - finrank (ZMod p)
        ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
          Submodule (ZMod p) (V p α b D)) := by
  have : FiniteDimensional (ZMod p) (V p α b D) := Module.Finite.of_basis v
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := Yspan p D v J)
    (X.phiHat (Yspan p D v J) (γ' r J hJ))
  have hker : finrank (ZMod p) (LinearMap.ker (X.phiHat (Yspan p D v J) (γ' r J hJ))) =
      finrank (ZMod p)
        ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
          Submodule (ZMod p) (V p α b D)) := by
    rw [← X.claim6 hv hmid J hJ, Submodule.finrank_map_subtype_eq]
  rw [X.range_phiHat, ← hker, ← finrank_Yspan (v := v) J, ← hrn, Nat.add_sub_cancel]

end Choices


namespace Choices

omit [Fintype ι] in
/-- **Proof of Claim 8.** Each `Φ(v_j) ∈ L_j`, so `Φ(Y) ⊆ span ⋃_{j ∈ J} L_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c19"]
theorem map_Yspan_le_familySpan (J : Finset ι) :
    (∀ j, X.Φ (v j) ∈ X.L j) ∧
      (Yspan p D v J).map X.Φ ≤ FiniteRado.familySpan (K := ZMod p) X.L J := by
  have hbasis : ∀ j, X.Φ (v j) ∈ X.L j := fun j ↦ by simp [L, HeightRado.affineAccess]
  refine ⟨hbasis, Submodule.map_le_iff_le_comap.2 <| Submodule.span_le.2 ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.subset_span (FiniteRado.mem_familyUnion_of_mem hj (hbasis j))

end Choices

omit [Fintype ι] in
/-- **Proof of Claim 8.** Some `j_0 ∈ J` has `r_{j_0} = γ'`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c20"]
theorem exists_reach_eq_γ' (J : Finset ι) (hJ : J.Nonempty) : ∃ j₀ ∈ J, r j₀ = γ' r J hJ := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' hJ r
  exact ⟨j, hj, h.symm⟩

namespace Choices

omit [Fintype ι] in
/-- **Proof of Claim 8.** If `r_{j_0} = γ'`, every `z' ∈ Z_{γ'}` is the difference
`(Φ(v_{j_0}) + z') - Φ(v_{j_0})` of two elements of `L_{j_0}`; so
`Z_{γ'} ⊆ span ⋃_{j ∈ J} L_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c21"]
theorem Zs_le_familySpan (J : Finset ι) (hJ : J.Nonempty) :
    (∀ j₀ ∈ J, r j₀ = γ' r J hJ → ∀ z' ∈ Zs p a (γ' r J hJ),
      X.Φ (v j₀) + z' ∈ X.L j₀ ∧ X.Φ (v j₀) ∈ X.L j₀ ∧ z' = (X.Φ (v j₀) + z') - X.Φ (v j₀)) ∧
      Zs p a (γ' r J hJ) ≤ FiniteRado.familySpan (K := ZMod p) X.L J := by
  have key : ∀ j₀ ∈ J, r j₀ = γ' r J hJ → ∀ z' ∈ Zs p a (γ' r J hJ),
      X.Φ (v j₀) + z' ∈ X.L j₀ ∧ X.Φ (v j₀) ∈ X.L j₀ ∧
        z' = (X.Φ (v j₀) + z') - X.Φ (v j₀) := by
    intro j₀ _ hr z' hz
    refine ⟨?_, (X.map_Yspan_le_familySpan J).1 j₀, by abel⟩
    simpa [L, HeightRado.affineAccess, hr] using hz
  refine ⟨key, fun z' hz ↦ ?_⟩
  obtain ⟨j₀, hj₀, hr⟩ := exists_reach_eq_γ' (r := r) J hJ
  obtain ⟨h1, h2, h3⟩ := key j₀ hj₀ hr z' hz
  rw [h3]
  exact Submodule.sub_mem _ (Submodule.subset_span (FiniteRado.mem_familyUnion_of_mem hj₀ h1))
    (Submodule.subset_span (FiniteRado.mem_familyUnion_of_mem hj₀ h2))

omit [Fintype ι] in
/-- **Proof of Claim 8.** `span ⋃_{j ∈ J} L_j = Φ(Y) + Z_{γ'}`: each `L_j = Φ(v_j) + Z_{r_j}`
with `r_j ≥ γ'` lies in `Φ(Y) + Z_{γ'}`, and conversely by `map_Yspan_le_familySpan` and
`Zs_le_familySpan`. The library proves only `⊇`, which is all the inequality needs. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c18"]
theorem familySpan_eq (J : Finset ι) (hJ : J.Nonempty) :
    FiniteRado.familySpan (K := ZMod p) X.L J = (Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (sup_le (X.map_Yspan_le_familySpan J).2 (X.Zs_le_familySpan J hJ).2)
  intro z hz
  simp only [FiniteRado.familyUnion, Set.mem_iUnion, Finset.mem_coe] at hz
  obtain ⟨j, hj, hz⟩ := hz
  have hdir : z - X.Φ (v j) ∈ Zs p a (γ' r J hJ) :=
    roomSubspace_antitone p (tupleSubgroup a) (Finset.inf'_le r hj) hz
  have hΦ : X.Φ (v j) ∈ (Yspan p D v J).map X.Φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩)
  simpa using Submodule.add_mem _ (Submodule.mem_sup_left hΦ) (Submodule.mem_sup_right hdir)

include hv in
/-- **Proof of Claim 8, the bound on the kernel.** By Claim 7 the quotient
`(Φ(Y) + Z_{γ'}) / Z_{γ'}` has dimension `|J| - dim (Y ∩ T_{γ'})`, and by Claim 5
`dim (Y ∩ T_{γ'}) ≤ dim T_{γ'} ≤ dim Z_{γ'}` (`rank_T_le`, at the reach `γ' = r_{j_0}`, which
lies in the window). -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c22"]
theorem claim8_bounds (hmid : OddMiddleCase p hA hB α) (J : Finset ι) (hJ : J.Nonempty) :
    finrank (ZMod p) ((Zs p a (γ' r J hJ) ⊔ (Yspan p D v J).map X.Φ).map
        (Zs p a (γ' r J hJ)).mkQ) =
      J.card - finrank (ZMod p)
        ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
          Submodule (ZMod p) (V p α b D)) ∧
    Module.rank (ZMod p)
        ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
          Submodule (ZMod p) (V p α b D)) ≤
      Module.rank (ZMod p) (T p C D hmid (γ' r J hJ)) ∧
    Module.rank (ZMod p) (T p C D hmid (γ' r J hJ)) ≤
      Module.rank (ZMod p) (Zs p a (γ' r J hJ)) := by
  refine ⟨X.claim7 hv hmid J hJ, ?_, ?_⟩
  · exact (Submodule.rank_mono inf_le_right).trans
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).rank_eq.symm.le
  · obtain ⟨j₀, -, hr⟩ := exists_reach_eq_γ' (r := r) J hJ
    obtain ⟨h1, h2⟩ := reach_mem_window hv hmid j₀
    rw [hr] at h1 h2
    exact rank_T_le hmid h1 h2

end Choices


namespace Choices

include hv in
/-- **Proof of Claim 8, the count.** `dim (Φ(Y) + Z_{γ'}) = dim Z_{γ'} + |J| - dim (Y ∩ T_{γ'})`,
which is at least `|J|`. Dimensions are cardinals, and `Z_{γ'}` may be infinite-dimensional; the
subtraction is written as an addition on the left, which is the same statement since
`dim (Y ∩ T_{γ'}) ≤ |J|` is finite. By rank–nullity for `Φ(Y) + Z_{γ'} → Z / Z_{γ'}`, Claim 7,
and `claim8_bounds`. The library never computes this cardinal: it first replaces `Z_{γ'}` by a
finite-dimensional subspace (`HeightRado.hasInjectiveRealization_affineAccess_of_rank_reach_budget`). -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c23"]
theorem claim8_count (hmid : OddMiddleCase p hA hB α) (J : Finset ι) (hJ : J.Nonempty) :
    Module.rank (ZMod p) ↥((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)) +
        Module.rank (ZMod p)
          ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
            Submodule (ZMod p) (V p α b D)) =
      Module.rank (ZMod p) (Zs p a (γ' r J hJ)) + J.card ∧
    (J.card : Cardinal) ≤ Module.rank (ZMod p) ↥((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)) := by
  have : FiniteDimensional (ZMod p) (V p α b D) := Module.Finite.of_basis v
  obtain ⟨h7, -, hTZ⟩ := X.claim8_bounds hv hmid J hJ
  have hSc : (Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ) =
      Zs p a (γ' r J hJ) ⊔ (Yspan p D v J).map X.Φ := sup_comm _ _
  have hA : Module.rank (ZMod p) ↥((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)) =
      Module.rank (ZMod p) ↥(((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)).map
        (Zs p a (γ' r J hJ)).mkQ) + Module.rank (ZMod p) (Zs p a (γ' r J hJ)) := by
    have h := LinearMap.rank_range_add_rank_ker
      ((Zs p a (γ' r J hJ)).mkQ.domRestrict ((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe le_sup_right).rank_eq] at h
    exact h.symm
  have hfin : FiniteDimensional (ZMod p) ↥(((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)).map
      (Zs p a (γ' r J hJ)).mkQ) := by
    rw [hSc, X.range_phiHat]
    infer_instance
  have hB : Module.rank (ZMod p) ↥(((Yspan p D v J).map X.Φ ⊔ Zs p a (γ' r J hJ)).map
      (Zs p a (γ' r J hJ)).mkQ) =
      ((J.card - finrank (ZMod p)
        ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
          Submodule (ZMod p) (V p α b D)) : ℕ) : Cardinal) := by
    rw [← Module.finrank_eq_rank, ← h7, hSc]
  have hk : finrank (ZMod p)
      ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
        Submodule (ZMod p) (V p α b D)) ≤ J.card :=
    (Submodule.finrank_mono inf_le_left).trans (finrank_Yspan (v := v) J).le
  rw [hA, hB, ← Module.finrank_eq_rank (R := ZMod p)
    (M := ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
      Submodule (ZMod p) (V p α b D)))]
  constructor
  · rw [add_comm (((J.card - _ : ℕ) : Cardinal)), add_assoc, ← Nat.cast_add,
      Nat.sub_add_cancel hk]
  · have hkZ := (Module.finrank_eq_rank (R := ZMod p)
      (M := ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
        Submodule (ZMod p) (V p α b D)))) ▸
      ((Submodule.rank_mono inf_le_right).trans
        ((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).rank_eq.symm.le.trans
          hTZ))
    calc (J.card : Cardinal)
        = ((J.card - finrank (ZMod p)
            ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
              Submodule (ZMod p) (V p α b D)) : ℕ) : Cardinal) +
          (finrank (ZMod p)
            ↥(Yspan p D v J ⊓ (T p C D hmid (γ' r J hJ)).map (W p α b D (γ' r J hJ)).subtype :
              Submodule (ZMod p) (V p α b D)) : Cardinal) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hk]
      _ ≤ _ := add_le_add le_rfl hkZ

include hv in
/-- **Claim 8.** `dim span ⋃_{j ∈ J} L_j ≥ |J|` (dimension as a cardinal). From
`familySpan_eq` and `claim8_count`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c17",
  paper_claim "thm:bf/proof-odd-step1-rado/c24"]
theorem claim8 (hmid : OddMiddleCase p hA hB α) (J : Finset ι) (hJ : J.Nonempty) :
    (J.card : Cardinal) ≤ Module.rank (ZMod p) (FiniteRado.familySpan (K := ZMod p) X.L J) := by
  rw [X.familySpan_eq J hJ]
  exact (X.claim8_count hv hmid J hJ).2

omit [Fintype ι] in
/-- **Rado's condition, empty family.** For `J = ∅` the inequality `dim span ∅ ≥ 0` is
trivial. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c02"]
theorem rado_condition_empty :
    (((∅ : Finset ι).card : ℕ) : Cardinal) ≤
      Module.rank (ZMod p) (FiniteRado.familySpan (K := ZMod p) X.L ∅) := by
  simp

include hv in
/-- **Rado's condition for the affine sets `L_j = Φ(v_j) + Z_{r_j}`:** for every
`J ⊆ {1, …, m}`, `dim span ⋃_{j ∈ J} L_j ≥ |J|`, with dimensions as cardinals. The empty family
is `rado_condition_empty`, a nonempty one is Claim 8. The library's `FiniteRado.Condition`
measures dimensions with `finrank` and is only used inside a finite-dimensional space. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c01", paper_claim "thm:rado/c05"]
theorem rado_condition (hmid : OddMiddleCase p hA hB α) (J : Finset ι) :
    (J.card : Cardinal) ≤ Module.rank (ZMod p) (FiniteRado.familySpan (K := ZMod p) X.L J) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact X.rado_condition_empty
  · exact X.claim8 hv hmid J hJ

end Choices


/-! ### The map `g_1` -/

namespace Choices

omit [Fintype ι] in
/-- **Representatives of the chosen classes.** Every class in `L_j = Φ(v_j) + Z_{r_j}` is the
class of some `w_j ∈ w'_j + P_{r_j}(𝓐)`, since every class of `Z_{r_j}` has a representative in
`P_{r_j}(𝓐)`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c26"]
theorem exists_rep_of_mem_L (j : ι) {c : Z p a} (hc : c ∈ X.L j) :
    ∃ w : pSocleAt p (0 : Ordinal.{0}) (G := A),
      (w : A) - (X.w' j : A) ∈ pSocleAt p (r j) (G := A) ∧
        (roomSubmodule p (tupleSubgroup a) 0).mkQ w = c := by
  obtain ⟨q, hq⟩ := hc
  obtain ⟨u, rfl⟩ := (roomSubmodule p (tupleSubgroup a) (r j)).mkQ_surjective q
  refine ⟨X.w' j + reachableNumToSocle p (tupleSubgroup a) (r j)
    (roomNumToReachable p (tupleSubgroup a) (r j) u), ?_, ?_⟩
  · rw [AddSubgroup.coe_add, add_sub_cancel_left]
    exact u.2
  · rw [map_add, ← X.Φ_basis, ← roomToRoomZeroLinearMap_mk, hq]
    abel

/-- Every element of `B_1 = B + (D_hi ∩ P(𝓑))` is `b + ∑_j n_j x_j` with `b ∈ B` and
`0 ≤ n_j < p`: its part in `D_hi ∩ P(𝓑)` is a combination of the `x_j` modulo `B ∩ P(𝓑)`. -/
theorem exists_rep_B₁ (t : B₁ p α b D) :
    ∃ e : tupleSubgroup b, ∃ k : ι → ℕ, (∀ j, k j < p) ∧
      (t : B) = e + ∑ j, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) := by
  obtain ⟨e₀, he₀, s, hs, hes⟩ := AddSubgroup.mem_sup.mp t.2
  let sx := LocalFiniteEmbedding.toChallengeSocle p ⟨s, hs⟩
  let k : ι → ℕ := fun j ↦ (v.repr (cls p α b D sx) j).val
  have hcls : cls p α b D (sx - ∑ j, k j • X.x j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    conv_lhs => rw [← v.sum_repr (cls p α b D sx)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, X.cls_x, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hden := (AddSubgroup.mem_inf.1
    ((LocalSocleLift.challengeQuotientMap_eq_zero_iff p _).1 hcls)).1
  refine ⟨⟨e₀, he₀⟩ + ⟨_, hden⟩, k, fun j ↦ ZMod.val_lt _, ?_⟩
  rw [← hes]
  simp [sx]
  abel

end Choices

/-- **An injective map is an isomorphism onto its image.** To see that `g_1` is an isomorphism
onto a subgroup of `𝓐` it suffices to show that it is injective. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c27"]
theorem exists_iso_onto_range {F : AddSubgroup B} (f : F →+ A) (hf : Function.Injective f) :
    ∃ e : F ≃+ f.range, ∀ x, (e x : A) = f x :=
  ⟨AddMonoidHom.ofInjective hf, fun _ ↦ rfl⟩

namespace Choices

variable {X}

omit [Fintype ι] in
/-- **Injectivity of `g_1`, first step.** Let `g_1(b + ∑ n_j x_j) = g(b) + ∑ n_j w_j` with
`w_j ∈ P(𝓐)`. If `g_1(b + ∑ n_j x_j) = 0`, then `g(b) = -∑ n_j w_j ∈ A ∩ P(𝓐)`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c28"]
theorem g_eq_neg_of_g₁_eq_zero [Fintype ι] (w : ι → pSocleAt p (0 : Ordinal.{0}) (G := A))
    (g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A))
    (hg₁ : ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : ι → ℕ), (∀ j, k j < p) →
      (t : B) = e + ∑ j, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) →
        (g₁ t : A) = (g p C e : A) + ∑ j, k j • (w j : A))
    (t : B₁ p α b D) (e : tupleSubgroup b) (k : ι → ℕ) (hk : ∀ j, k j < p)
    (ht : (t : B) = e + ∑ j, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B))
    (h0 : (g₁ t : A) = 0) :
    (g p C e : A) = -∑ j, k j • (w j : A) ∧
      (g p C e : A) ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A) := by
  have h := (hg₁ t e k hk ht).symm.trans h0
  have hge : (g p C e : A) = -∑ j, k j • (w j : A) := eq_neg_of_add_eq_zero_left h
  refine ⟨hge, AddSubgroup.mem_inf.2 ⟨(g p C e).2, ?_⟩⟩
  rw [hge]
  exact neg_mem (sum_mem fun j _ ↦ nsmul_mem (w j).2 _)

omit [Fintype ι] in
/-- **Injectivity of `g_1`, second step.** Then `∑ n_j [w_j] = 0` in `Z`, and if the `[w_j]`
are linearly independent, every `n_j = 0` (as `0 ≤ n_j < p`). -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c29"]
theorem coeffs_eq_zero [Fintype ι] (w : ι → pSocleAt p (0 : Ordinal.{0}) (G := A))
    (hw : LinearIndependent (ZMod p) fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j))
    (e : tupleSubgroup b) (k : ι → ℕ) (hk : ∀ j, k j < p)
    (hge : (g p C e : A) = -∑ j, k j • (w j : A))
    (hgeP : (g p C e : A) ∈ tupleSubgroup a ⊓ pSocleAt p (0 : Ordinal.{0}) (G := A)) :
    ∑ j, k j • (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j) = 0 ∧ ∀ j, k j = 0 := by
  have hsum : ∑ j, k j • (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j) = 0 := by
    rw [show ∑ j, k j • (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j) =
      (roomSubmodule p (tupleSubgroup a) 0).mkQ (∑ j, k j • w j) by simp [map_sum]]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨?_, SetLike.coe_mem _⟩
    have : ((∑ j, k j • w j : pSocleAt p (0 : Ordinal.{0}) (G := A)) : A) = -(g p C e : A) := by
      rw [hge, neg_neg]
      simp
    change ((∑ j, k j • w j : pSocleAt p (0 : Ordinal.{0}) (G := A)) : A) ∈ tupleSubgroup a
    rw [this]
    exact neg_mem (AddSubgroup.mem_inf.1 hgeP).1
  refine ⟨hsum, fun j ↦ ?_⟩
  have hz := Fintype.linearIndependent_iff.1 hw (fun j ↦ (k j : ZMod p)) (by
    simpa only [Nat.cast_smul_eq_nsmul] using hsum) j
  rw [ZMod.natCast_eq_zero_iff] at hz
  exact Nat.eq_zero_of_dvd_of_lt hz (hk j)

/-- **`g_1` is injective.** If `g_1(b + ∑ n_j x_j) = g(b) + ∑ n_j w_j` with `w_j ∈ P(𝓐)` and the
classes `[w_j]` linearly independent, then `g_1(t) = 0` forces every `n_j = 0`, so `g(b) = 0`,
so `b = 0` since `g` is injective. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c30"]
theorem g₁_injective (X : Choices p C D v r) (w : ι → pSocleAt p (0 : Ordinal.{0}) (G := A))
    (hw : LinearIndependent (ZMod p) fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j))
    (g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A))
    (hg₁ : ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : ι → ℕ), (∀ j, k j < p) →
      (t : B) = e + ∑ j, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) →
        (g₁ t : A) = (g p C e : A) + ∑ j, k j • (w j : A)) :
    Function.Injective g₁ := by
  refine (injective_iff_map_eq_zero g₁).2 fun t ht0 ↦ ?_
  obtain ⟨e, k, hk, ht⟩ := X.exists_rep_B₁ t
  have h0 : (g₁ t : A) = 0 := by simp [ht0]
  obtain ⟨hge, hgeP⟩ := g_eq_neg_of_g₁_eq_zero w g₁ hg₁ t e k hk ht h0
  obtain ⟨-, hk0⟩ := coeffs_eq_zero w hw e k hk hge hgeP
  have he : e = 0 := C.iso.equiv.injective <| Subtype.ext <| by
    simpa [hk0] using hge
  apply Subtype.ext
  simp [ht, he, hk0]

end Choices


/-! ### Step 1 with the basis `v_1, …, v_m` of `OddReachHeights`

The paper's basis is indexed by `{1, …, m}`; from here on `ι = Fin m`, and the choices of this
file are those of `OddReachHeights.Step1Choice` without the images `w_j` (`Choices.ofStep1`,
`Choices.toStep1`). -/

section FinBasis

variable {m : ℕ} {v' : Basis (Fin m) (ZMod p) (V p α b D)} {r' : Fin m → Ordinal.{0}}

/-- The choices of a `Step1Choice`, forgetting the images `w_j`. -/
def Choices.ofStep1 (c : OddReachHeights.Step1Choice p α C.iso D) : Choices p C D c.v c.r :=
  ⟨c.x, c.x_cls, c.wit, c.wit_mem, c.z, c.z_mem, c.z_smul⟩

/-- The choices together with images `w_j ∈ w'_j + P_{r_j}(𝓐)` are a `Step1Choice`. -/
def Choices.toStep1 (X : Choices p C D v' r') (hv : HeightRado.CompatibleWithReach v' r' (W p α b D))
    (w : Fin m → A) (hw : ∀ j, w j - (X.z j - (C.iso.equiv (X.wit j) : A)) ∈
      pSocleAt p (r' j) (G := A)) :
    OddReachHeights.Step1Choice p α C.iso D :=
  ⟨m, v', r', hv, X.x, X.cls_x, X.wit, X.wit_mem, X.z, X.z_mem, X.z_root, w, hw⟩

namespace Choices

variable (X' : Choices p C D v' r') (hv' : HeightRado.CompatibleWithReach v' r' (W p α b D))

include hv' in
/-- **Applying Rado's theorem.** There are linearly independent classes `ℓ_j ∈ L_j`, one for each
`j`: Rado's theorem (`RootLemmas.rado`, which allows infinite `L_j` and an infinite-dimensional
`Z`) with the condition `rado_condition`. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c25"]
theorem exists_independent_transversal (hmid : OddMiddleCase p hA hB α) :
    ∃ ℓ : Fin m → Z p a, (∀ j, ℓ j ∈ X'.L j) ∧ LinearIndependent (ZMod p) ℓ :=
  (RootLemmas.rado p m X'.L).2 fun J ↦ by
    rw [show (⋃ j ∈ J, X'.L j) = ⋃ i ∈ (↑J : Set (Fin m)), X'.L i by ext; simp]
    exact X'.rado_condition hv' hmid J

include hv' in
/-- **By Claim 2, `g_1` satisfies `⋆`.** For every choice of `w_j ∈ w'_j + P_{r_j}(𝓐)`, the map
`g_1(b + ∑ n_j x_j) = g(b) + ∑ n_j w_j` satisfies `⋆`. This is
`OddReachHeights.Step1Choice.claim_two_star` for the `Step1Choice` made of these choices. -/
@[paper_claim "thm:bf/proof-odd-step1-rado/c31"]
theorem g₁_respects (w : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := A))
    (hw : ∀ j, (w j : A) - (X'.w' j : A) ∈ pSocleAt p (r' j) (G := A))
    (g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A))
    (hg₁ : ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin m → ℕ), (∀ j, k j < p) →
      (t : B) = e + ∑ j, k j • ((X'.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) →
        (g₁ t : A) = (g p C e : A) + ∑ j, k j • (w j : A)) :
    OddSetup.Star p α g₁ := by
  let c := X'.toStep1 hv' (fun j ↦ (w j : A)) hw
  let g₁' : B₁ p α b D →+ A := (⊤ : AddSubgroup A).subtype.comp g₁
  have h1 : ∀ e : tupleSubgroup b, g₁' (OddReachHeights.ofTuple e) = (C.iso.equiv e : A) :=
    fun e ↦ (hg₁ (OddReachHeights.ofTuple e) e 0 (fun _ ↦ hp.out.pos) (by simp)).trans (by simp)
  have hsum : ∀ {M : Type u} [AddCommGroup M] (j : Fin m) (y : Fin m → M),
      ∑ i, (Pi.single j 1 : Fin m → ℕ) i • y i = y j := fun j y ↦ by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, zero_smul])
      (by simp)]
    simp
  have h2 : ∀ j : Fin m, g₁' (c.x₁ j) = c.w j := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin m → ℕ) i < p := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same]
        exact hp.out.one_lt
      · rw [Pi.single_eq_of_ne hij]
        exact hp.out.pos
    have := hg₁ (c.x₁ j) 0 (Pi.single j 1) hk (by rw [hsum]; simp [c, toStep1])
    rw [hsum] at this
    simp only [map_zero, ZeroMemClass.coe_zero, zero_add] at this
    exact this
  have hstar := c.claim_two_star g₁' h1 h2
  have heq : g₁'.codRestrict ⊤ (fun _ ↦ AddSubgroup.mem_top _) = g₁ :=
    AddMonoidHom.ext fun _ ↦ rfl
  rwa [heq] at hstar

include hv' in
/-- **The preview of Step 1 in the remark after Rado's theorem.** Every choice from the `L_j`
keeps the heights needed (`g₁_respects`), so it suffices to choose linearly independent classes:
then `g_1` is injective (`g₁_injective`). -/
@[paper_claim "thm:rado/c04"]
theorem every_choice_keeps_heights (w : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := A))
    (hw : ∀ j, (w j : A) - (X'.w' j : A) ∈ pSocleAt p (r' j) (G := A))
    (g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A))
    (hg₁ : ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin m → ℕ), (∀ j, k j < p) →
      (t : B) = e + ∑ j, k j • ((X'.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) →
        (g₁ t : A) = (g p C e : A) + ∑ j, k j • (w j : A)) :
    OddSetup.Star p α g₁ ∧
      (LinearIndependent (ZMod p) (fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j)) →
        Function.Injective g₁) :=
  ⟨X'.g₁_respects hv' w hw g₁ hg₁, fun hind ↦ g₁_injective X' w hind g₁ hg₁⟩

end Choices

end FinBasis

end Claim6


/-! ## Extending one element at a time -/

section OneStep

omit hp in
/-- Two homomorphisms on `⟨F, x⟩` that agree on `F` and at `x` agree everywhere. -/
theorem adjoin_hom_ext {F : AddSubgroup B} {x : B} {E₁ E₂ : AddSubgroup A}
    (φ₁ : adjoinElem F x →+ E₁) (φ₂ : adjoinElem F x →+ E₂)
    (hF : ∀ a : F, (φ₁ ⟨a, le_adjoinElem F x a.2⟩ : A) = (φ₂ ⟨a, le_adjoinElem F x a.2⟩ : A))
    (hx : (φ₁ ⟨x, mem_adjoinElem_right F x⟩ : A) = (φ₂ ⟨x, mem_adjoinElem_right F x⟩ : A))
    (z : adjoinElem F x) : (φ₁ z : A) = (φ₂ z : A) := by
  obtain ⟨a, ha, k, hrepr⟩ := mem_adjoinElem_iff.1 z.property
  obtain rfl : z = ⟨a, le_adjoinElem F x ha⟩ + k • ⟨x, mem_adjoinElem_right F x⟩ :=
    Subtype.ext (by simpa using hrepr.symm)
  simp only [map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hF ⟨a, ha⟩, hx]

/-- An injective `f : F → 𝓐` (into `⊤`, as the library's stage maps) as an isomorphism of `F`
onto its image `A_i`. -/
noncomputable def onto {F : AddSubgroup B} (f : F →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f) :
    F ≃+ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) :=
  AddMonoidHom.ofInjective (f := (⊤ : AddSubgroup A).subtype.comp f)
    (Subtype.val_injective.comp hf)

omit hp in
/-- Every map respects `[0, 0)`. -/
theorem respects_zero {F : AddSubgroup B} {E : AddSubgroup A} (f : F →+ E) : Respects p f 0 0 := by
  have h0 : ∀ β : Ordinal.{0}, β ≤ 0 → β = 0 := fun β hβ ↦ nonpos_iff_eq_zero.1 hβ
  refine ⟨fun β hβ x ↦ ?_, fun β hβ x _ ↦ ?_⟩ <;> rw [h0 β hβ] <;> simp [ulmSubgroup_zero]

/-- The hypotheses of Lemma `adjoin` (`RootLemmas.AdjoinSetup`) for an injective stage map
`f : F → 𝓐` respecting `[γ, δ)`, with `E = f(F)`. -/
noncomputable def adjoinSetupOf (hB : IsReducedPGroup p B) {F : AddSubgroup B}
    (f : F →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {γ δ : Ordinal.{0}}
    (hγδ : γ ≤ δ) (hresp : Respects p f γ δ) {x : B} (hx : x ∉ F)
    (hxProper : IsProper p F x) (hpx : p • x ∈ F) {w : A}
    (hpw : p • w = (f ⟨p • x, hpx⟩ : A)) : RootLemmas.AdjoinSetup p A B where
  hB := hB
  E := AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)
  F := F
  g := onto f hf
  γ := γ
  δ := δ
  hγδ := hγδ
  hg := (respects_iff_hill p (onto f hf) γ δ).1 ((Respects.congr fun _ ↦ rfl).1 hresp)
  x := x
  hxF := hx
  hxProper := hxProper
  hpx := hpx
  w := w
  hpw := hpw

/-- **Lemma `adjoin`, existence of the extension.** If `f : F → 𝓐` is injective, `x ∉ F` is
proper with respect to `F`, `p x ∈ F` and `p w = f(p x)`, then `f` extends to a homomorphism `f'`
on `⟨F, x⟩` with `f'(x) = w`, whose image lies in `⟨f(F), w⟩`: the map `ĝ` of
`RootLemmas.AdjoinSetup` (with the trivial interval `[0, 0)`, which every map respects). -/
@[paper_claim "thm:bf/proof-odd-step2/c10", paper_claim "thm:bf/proof-odd-step3/c07",
  paper_claim "thm:bf/proof-odd-long/c24", paper_claim "thm:bf/proof-odd-long/c34"]
theorem exists_adjoin_extension (hB : IsReducedPGroup p B) {F : AddSubgroup B}
    (f : F →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {x : B}
    (hx : x ∉ F) (hxProper : IsProper p F x) (hpx : p • x ∈ F) {w : A}
    (hpw : p • w = (f ⟨p • x, hpx⟩ : A)) :
    ∃ f' : adjoinElem F x →+ (⊤ : AddSubgroup A),
      (∀ a : F, (f' ⟨a, le_adjoinElem F x a.2⟩ : A) = (f a : A)) ∧
      (f' ⟨x, mem_adjoinElem_right F x⟩ : A) = w ∧
      ∀ z, (f' z : A) ∈ adjoinElem (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) w := by
  let S := adjoinSetupOf p hB f hf le_rfl (respects_zero p f) hx hxProper hpx hpw
  refine ⟨(S.E'.subtype.comp S.ghat).codRestrict ⊤ fun _ ↦ AddSubgroup.mem_top _,
    fun a ↦ S.ghat_extends a, S.ghat_x, fun z ↦ (S.ghat z).2⟩

/-- **Lemma `adjoin`(1).** Let `f` be injective and respect `[γ, δ)`, `γ ≤ δ`, let `x ∉ F` be
proper with respect to `F` with `p x ∈ F` and `h(x) = β`, and let `w` be proper with respect to
`f(F)` with `h(w) = β` and `p w = f(p x)`. Then every extension `f'` of `f` to `⟨F, x⟩` with
`f'(x) = w` is injective and respects `[γ, δ)`: it is the map `ĝ` of case (1) of
`RootLemmas.AdjoinSetup` (`ghat_injective`, `ghat_respects`). -/
@[paper_claim "thm:bf/proof-odd-step3/c08", paper_claim "thm:bf/proof-odd-long/c24"]
theorem adjoin_one (hB : IsReducedPGroup p B) {F : AddSubgroup B} (f : F →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f) {γ δ : Ordinal.{0}} (hγδ : γ ≤ δ)
    (hresp : Respects p f γ δ) {x : B} {w : A} {β : Ordinal.{0}} (hx : x ∉ F) (hpx : p • x ∈ F)
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B))
    (hwβ : w ∈ ulmSubgroup p β (G := A))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ β) (G := A)) (hxProper : IsProper p F x)
    (hwProper : IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) w)
    (hpw : p • w = (f ⟨p • x, hpx⟩ : A)) (f' : adjoinElem F x →+ (⊤ : AddSubgroup A))
    (hf'F : ∀ a : F, (f' ⟨a, le_adjoinElem F x a.2⟩ : A) = (f a : A))
    (hf'x : (f' ⟨x, mem_adjoinElem_right F x⟩ : A) = w) :
    Function.Injective f' ∧ Respects p f' γ δ := by
  let S := adjoinSetupOf p hB f hf hγδ hresp hx hxProper hpx hpw
  have h1 : S.Case1 := ⟨hwProper, by
    change ulmHeight p w = ulmHeight p x
    rw [ulmHeight_eq_of_mem_not_mem_succ p w β hwβ hwSucc,
      ulmHeight_eq_of_mem_not_mem_succ p x β hxβ hxSucc]⟩
  have heq : ∀ z, (f' z : A) = (S.ghat z : A) :=
    adjoin_hom_ext f' S.ghat (fun a ↦ (hf'F a).trans (S.ghat_extends a).symm)
      (hf'x.trans S.ghat_x.symm)
  refine ⟨fun z₁ z₂ h ↦ S.ghat_injective (.inl h1) (Subtype.ext (by rw [← heq, ← heq, h])), ?_⟩
  refine (Respects.congr fun z ↦ ?_).1
    ((respects_iff_hill p (S.ghatEquiv (.inl h1)) γ δ).2 (S.ghat_respects (.inl h1)))
  rw [S.ghatEquiv_toAddMonoidHom]
  exact (heq z).symm

/-- **Lemma `adjoin`(2).** Let `f` be injective and respect `[γ, δ)` with `γ ≤ δ`, let `x ∉ F` be
proper with respect to `F` with `p x ∈ F` and `h(x) = β ≥ γ`, and let `w ∉ f(F)` with
`h(w) ≥ min {β, δ}` and `p w = f(p x)`. Then every extension `f'` of `f` to `⟨F, x⟩` with
`f'(x) = w` is injective and respects `[γ, δ)`: it is the map `ĝ` of case (2) of
`RootLemmas.AdjoinSetup`. -/
@[paper_claim "thm:bf/proof-odd-step2/c15", paper_claim "thm:bf/proof-odd-long/c34"]
theorem adjoin_two (hB : IsReducedPGroup p B) {F : AddSubgroup B} (f : F →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f) {γ δ : Ordinal.{0}} (hγδ : γ ≤ δ)
    (hresp : Respects p f γ δ) {x : B} {w : A} {β : Ordinal.{0}} (hx : x ∉ F) (hpx : p • x ∈ F)
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B))
    (hβ : γ ≤ β) (hxProper : IsProper p F x) (hw : w ∈ ulmSubgroup p (min β δ) (G := A))
    (hwout : w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f))
    (hpw : p • w = (f ⟨p • x, hpx⟩ : A)) (f' : adjoinElem F x →+ (⊤ : AddSubgroup A))
    (hf'F : ∀ a : F, (f' ⟨a, le_adjoinElem F x a.2⟩ : A) = (f a : A))
    (hf'x : (f' ⟨x, mem_adjoinElem_right F x⟩ : A) = w) :
    Function.Injective f' ∧ Respects p f' γ δ := by
  let S := adjoinSetupOf p hB f hf hγδ hresp hx hxProper hpx hpw
  have hxh := ulmHeight_eq_of_mem_not_mem_succ p x β hxβ hxSucc
  have h2 : S.Case2 := by
    refine ⟨?_, ?_, hwout⟩
    · change ((γ : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p x
      rw [hxh]
      exact_mod_cast hβ
    · change min (ulmHeight p x) ((δ : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p w
      rw [hxh, ← WithTop.coe_min]
      exact coe_le_ulmHeight_of_mem p w _ hw
  have heq : ∀ z, (f' z : A) = (S.ghat z : A) :=
    adjoin_hom_ext f' S.ghat (fun a ↦ (hf'F a).trans (S.ghat_extends a).symm)
      (hf'x.trans S.ghat_x.symm)
  refine ⟨fun z₁ z₂ h ↦ S.ghat_injective (.inr h2) (Subtype.ext (by rw [← heq, ← heq, h])), ?_⟩
  refine (Respects.congr fun z ↦ ?_).1
    ((respects_iff_hill p (S.ghatEquiv (.inr h2)) γ δ).2 (S.ghat_respects (.inr h2)))
  rw [S.ghatEquiv_toAddMonoidHom]
  exact (heq z).symm

-- Lemma `normalize`, as applied in Steps 2 and 3: the owner's `HillInvariants.exists_normalized`.
attribute [paper_claim "thm:bf/proof-odd-step2/c02", paper_claim "thm:bf/proof-odd-step3/c02"]
  HillInvariants.exists_normalized

omit hp in
/-- **The only `p`-group with no element of order `p` is the trivial group.** If every `x` with
`p x = 0` is `0`, then `p^k x = 0` forces `x = 0` by induction on `k`. -/
@[paper_claim "thm:bf/proof-odd-step2/c12"]
theorem subsingleton_of_no_order_p {K : Type*} [AddCommGroup K] (hK : IsPrimaryPGroup p K)
    (h : ∀ x : K, p • x = 0 → x = 0) : Subsingleton K := by
  have key : ∀ k : ℕ, ∀ x : K, p ^ k • x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        intro x hx
        exact h x (ih (p • x) (by rwa [smul_smul, ← pow_succ]))
  exact ⟨fun x y ↦ by
    obtain ⟨k, hk⟩ := hK (x - y)
    exact sub_eq_zero.1 (key k _ hk)⟩

end OneStep


/-! ## Step 2: the rest of `D_hi` -/

section Step2

variable {D : AddSubgroup B} {Bi : AddSubgroup B}

omit hp in
/-- **Step 2, the decomposition.** An element `x ∈ D_hi` is `b + d` with `b ∈ B` and
`d ∈ D ∩ 𝓑_{ωα}`. -/
@[paper_claim "thm:bf/proof-odd-step2/c05"]
theorem step2_decomp {x : B} (hxD : x ∈ Dhi p α b D) :
    ∃ e ∈ tupleSubgroup b, ∃ d ∈ D ⊓ ulmSubgroup p (ω * α) (G := B), x = e + d := by
  obtain ⟨e, he, d, hd, rfl⟩ := AddSubgroup.mem_sup.mp hxD
  exact ⟨e, he, d, hd, rfl⟩

/-- **Step 2, the height of `d`.** With `B_1 ≤ B_i`, `x ∈ D_hi` proper with respect to `B_i` of
height `β`, and `x = b + d` as in `step2_decomp`: `d = x - b ∈ x + B_i`, so
`β ≥ h(d) ≥ ωα`. -/
@[paper_claim "thm:bf/proof-odd-step2/c06"]
theorem step2_height_d (hB1 : B₁ p α b D ≤ Bi) {x e d : B} (he : e ∈ tupleSubgroup b)
    (hd : d ∈ D ⊓ ulmSubgroup p (ω * α) (G := B)) (hxed : x = e + d)
    (hxProper : IsProper p Bi x) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)) :
    ulmHeight p d ≤ β ∧ ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p d := by
  have heBi : -e ∈ Bi := hB1 (AddSubgroup.mem_sup_left (neg_mem he))
  have h1 := hxProper ⟨-e, heBi⟩
  rw [ulmHeight_eq_of_mem_not_mem_succ p x β hxβ hxSucc] at h1
  refine ⟨?_, coe_le_ulmHeight_of_mem p d _ (AddSubgroup.mem_inf.1 hd).2⟩
  simpa [hxed] using h1

/-- **Step 2, the new element is high.** If `B_1 ≤ B_i`, `x ∈ D_hi` is proper with respect to
`B_i` and `h(x) = β`, then `β ≥ ωα`. From `step2_decomp` and `step2_height_d`. -/
@[paper_claim "thm:bf/proof-odd-step2/c04"]
theorem step2_height_ge (hB1 : B₁ p α b D ≤ Bi) {x : B} (hxD : x ∈ Dhi p α b D)
    (hxProper : IsProper p Bi x) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)) : ω * α ≤ β := by
  obtain ⟨e, he, d, hd, hxed⟩ := step2_decomp p hxD
  obtain ⟨h1, h2⟩ := step2_height_d p hB1 he hd hxed hxProper hxβ hxSucc
  exact WithTop.coe_le_coe.1 (h2.trans h1)

omit hp in
/-- **Step 2, the new element is below the cap.** In the middle case, a nonzero `x` (here
`x ∉ B_i`) of height `β` has `β < ωα + ω`, since `λ_𝓑 < ωα + ω`. -/
@[paper_claim "thm:bf/proof-odd-step2/c07"]
theorem step2_height_lt (hmid : OddMiddleCase p hA hB α) {x : B} (hx : x ∉ Bi)
    {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B)) : β < ω * α + ω := by
  by_contra hcap
  have hbot : ulmSubgroup p β (G := B) = ⊥ :=
    le_bot_iff.mp ((ulmSubgroup_antitone p (not_lt.mp hcap)).trans (tail_eq_bot_of_middle p hmid).le)
  rw [hbot, AddSubgroup.mem_bot] at hxβ
  exact hx (hxβ ▸ Bi.zero_mem)

/-- **Step 2, the image of `p x`.** `p x ∈ B_i ∩ 𝓑_{β+1}`, and since `g_i` is height
nondecreasing below `ωα + ω` and `β + 1 ≤ ωα + ω`, `g_i(p x) ∈ 𝓐_{β+1}`. -/
@[paper_claim "thm:bf/proof-odd-step2/c08"]
theorem step2_image_px (hmid : OddMiddleCase p hA hB α) (gi : Bi →+ (⊤ : AddSubgroup A))
    (hstar : OddSetup.Star p α gi) {x : B} (hx : x ∉ Bi) (hpx : p • x ∈ Bi)
    {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B)) :
    p • x ∈ ulmSubgroup p (Order.succ β) (G := B) ∧
      (gi ⟨p • x, hpx⟩ : A) ∈ ulmSubgroup p (Order.succ β) (G := A) := by
  replace hstar : Respects p gi (ω * α) (ω * α + ω) := (OddSetup.star_iff p α gi).1 hstar
  have hpxβ : p • x ∈ ulmSubgroup p (Order.succ β) (G := B) :=
    (mem_ulmSubgroup_succ_iff p β _).2 ⟨x, hxβ, rfl⟩
  exact ⟨hpxβ, hstar.2 _ (Order.succ_le_of_lt (step2_height_lt p hmid hx hxβ)) _ hpxβ⟩

/-- **Step 2, the root.** There is `w ∈ 𝓐_β` with `p w = g_i(p x)`, since
`𝓐_{β+1} = p 𝓐_β`. -/
@[paper_claim "thm:bf/proof-odd-step2/c09"]
theorem step2_exists_root (hmid : OddMiddleCase p hA hB α) (gi : Bi →+ (⊤ : AddSubgroup A))
    (hstar : OddSetup.Star p α gi) {x : B} (hx : x ∉ Bi) (hpx : p • x ∈ Bi)
    {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B)) :
    ∃ w ∈ ulmSubgroup p β (G := A), p • w = (gi ⟨p • x, hpx⟩ : A) :=
  (mem_ulmSubgroup_succ_iff p β _).1 (step2_image_px p hmid gi hstar hx hpx hxβ).2

omit hp in
/-- **Step 2, no element of order `p` in the kernel.** Let `B_1 ≤ B_i ≤ D_hi`, `g_i` injective,
`x ∈ D_hi` with `p x ∈ B_i`, and `g_{i+1}` an extension of `g_i` to `⟨B_i, x⟩`. Every element of
order `p` of `⟨B_i, x⟩` lies in `D_hi ∩ P(𝓑) ⊆ B_i`, so the kernel of `g_{i+1}` has no element of
order `p`. -/
@[paper_claim "thm:bf/proof-odd-step2/c11"]
theorem step2_ker_no_order_p (hB1 : B₁ p α b D ≤ Bi) (hBiD : Bi ≤ Dhi p α b D)
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi) {x : B}
    (hxD : x ∈ Dhi p α b D) (g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A))
    (hg'F : ∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) :
    (∀ z : adjoinElem Bi x, p • (z : B) = 0 → (z : B) ∈ Bi) ∧
      ∀ z : adjoinElem Bi x, g' z = 0 → p • z = 0 → z = 0 := by
  have hsocle : ∀ z : adjoinElem Bi x, p • (z : B) = 0 → (z : B) ∈ Bi := by
    intro z hz
    obtain ⟨a', ha', k, hrepr⟩ := mem_adjoinElem_iff.1 z.2
    have hzD : (z : B) ∈ Dhi p α b D := hrepr ▸ add_mem (hBiD ha') (zsmul_mem hxD k)
    exact hB1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_inf.2 ⟨hzD, (mem_pSocleAt p 0 _).2
      ⟨hz, by simp [ulmSubgroup_zero]⟩⟩))
  refine ⟨hsocle, fun z hz0 hpz ↦ ?_⟩
  have hzB := hsocle z (by simpa using congrArg Subtype.val hpz)
  have h0 : gi ⟨z, hzB⟩ = 0 := Subtype.ext ((hg'F ⟨z, hzB⟩).symm.trans (by simp [hz0]))
  have := hgi (h0.trans (map_zero gi).symm)
  exact Subtype.ext (congrArg Subtype.val this :)

omit hp in
/-- **Step 2, `g_{i+1}` is injective.** Its kernel is a `p`-group with no element of order `p`
(`step2_ker_no_order_p`), hence trivial (`subsingleton_of_no_order_p`). -/
@[paper_claim "thm:bf/proof-odd-step2/c13"]
theorem step2_injective (hBp : IsPrimaryPGroup p B) (hB1 : B₁ p α b D ≤ Bi) (hBiD : Bi ≤ Dhi p α b D)
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi) {x : B}
    (hxD : x ∈ Dhi p α b D) (g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A))
    (hg'F : ∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) :
    Function.Injective g' := by
  have hker := (step2_ker_no_order_p p hB1 hBiD gi hgi hxD g' hg'F).2
  have hsub : Subsingleton g'.ker := subsingleton_of_no_order_p p
    (fun z ↦ let ⟨m, hm⟩ := hBp ((z : adjoinElem Bi x) : B)
      ⟨m, Subtype.ext (Subtype.ext hm)⟩)
    (fun z hz ↦ Subtype.ext (hker z z.2 (congrArg Subtype.val hz)))
  refine (injective_iff_map_eq_zero g').2 fun z hz ↦ ?_
  exact congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : g'.ker) 0)

/-- **Step 2, `w` is new.** If the extension `g_{i+1}` of `g_i` with `g_{i+1}(x) = w` is
injective, then `w ∉ A_i = g_i(B_i)`: by Lemma `adjoin`, the extension is injective exactly when
`w ∉ A_i` (`RootLemmas.AdjoinSetup.ghat_injective_iff`). -/
@[paper_claim "thm:bf/proof-odd-step2/c14"]
theorem step2_w_not_mem (hB : IsReducedPGroup p B) (gi : Bi →+ (⊤ : AddSubgroup A))
    (hgi : Function.Injective gi) {x : B} (hx : x ∉ Bi) (hxProper : IsProper p Bi x)
    (hpx : p • x ∈ Bi) {w : A} (hpw : p • w = (gi ⟨p • x, hpx⟩ : A))
    (g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A))
    (hg'F : ∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A))
    (hg'x : (g' ⟨x, mem_adjoinElem_right Bi x⟩ : A) = w) (hg' : Function.Injective g') :
    w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi) := by
  let S := adjoinSetupOf p hB gi hgi le_rfl (respects_zero p gi) hx hxProper hpx hpw
  have heq : ∀ z, (g' z : A) = (S.ghat z : A) :=
    adjoin_hom_ext g' S.ghat (fun a ↦ (hg'F a).trans (S.ghat_extends a).symm)
      (hg'x.trans S.ghat_x.symm)
  exact S.ghat_injective_iff.1 fun z₁ z₂ h ↦
    hg' (Subtype.ext ((heq z₁).trans ((congrArg Subtype.val h).trans (heq z₂).symm)))

end Step2


omit hp in
theorem B₁_le_Dhi (D : AddSubgroup B) : B₁ p α b D ≤ Dhi p α b D :=
  sup_le le_sup_left inf_le_left

/-- Adjoining `x ∉ S` with `p x ∈ S` multiplies the order by `p`: the elements of `⟨S, x⟩` are
the `a + j x` with `a ∈ S` and `0 ≤ j < p`, each once. -/
theorem card_adjoinElem {S : AddSubgroup B} {x : B} (hx : x ∉ S) (hpx : p • x ∈ S) :
    Nat.card (adjoinElem S x) = Nat.card S * p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  let f : S × Fin p → adjoinElem S x := fun q ↦
    ⟨(q.1 : B) + (q.2 : ℕ) • x, mem_adjoinElem_iff.2 ⟨q.1, q.1.2, ((q.2 : ℕ) : ℤ), by simp⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, i⟩ ⟨a', i'⟩ h
      have h' : (a : B) + (i : ℕ) • x = a' + (i' : ℕ) • x := congrArg Subtype.val h
      have hdiff : (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)) • x ∈ S := by
        have : (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)) • x = (a' : B) - a := by
          rw [sub_zsmul, natCast_zsmul, natCast_zsmul,
            show (a' : B) = a + (i : ℕ) • x - (i' : ℕ) • x by rw [h']; abel]
          abel
        rw [this]
        exact S.sub_mem a'.2 a.2
      have hdvd := dvd_of_zsmul_mem_of_not_mem (p := p) hx hpx _ hdiff
      have hmod : ((i' : ℕ) : ℤ) % p = ((i : ℕ) : ℤ) % p := (Int.modEq_iff_dvd.2 hdvd)
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i'.2),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)] at hmod
      have hii : i = i' := Fin.ext (by exact_mod_cast hmod.symm)
      subst hii
      have : a = a' := Subtype.ext (by simpa using h')
      rw [this]
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha, k, hrepr⟩ := mem_adjoinElem_iff.1 hz
      have h0 : 0 ≤ k % p := Int.emod_nonneg _ hp0.ne'
      have hlt : k % p < p := Int.emod_lt_of_pos _ hp0
      refine ⟨(⟨a + (k / p) • (p • x), S.add_mem ha (S.zsmul_mem hpx _)⟩,
        ⟨(k % p).toNat, by omega⟩), Subtype.ext ?_⟩
      change a + (k / p) • (p • x) + (k % p).toNat • x = z
      rw [← hrepr, add_assoc]
      congr 1
      have e : ((k % p).toNat : ℤ) = k % p := Int.toNat_of_nonneg h0
      simp only [← natCast_zsmul, e, smul_smul, ← add_smul]
      rw [Int.ediv_mul_add_emod]
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin p),
    Fintype.card_fin]

/-- **Extending one element at a time until the domain is `D`.** Let `P` be an invariant of
injective maps `g_i : B_i → 𝓐` with `B_i ≤ D`, `D` finite, such that every `g_i` with `P` extends,
for every `x ∈ D \ B_i` as in Lemma `normalize`, to an injective `g_{i+1}` on `⟨B_i, x⟩` with
`P`. Then every `g_i` with `P` extends to an injective map on `D` with `P`. By induction on
`|D| - |B_i|`, which each extension decreases (`card_adjoinElem`); this is the "since `D` is
finite, after finitely many extensions `B_i = D`" of Steps 2 and 3. -/
theorem climb (hBp : IsPrimaryPGroup p B) {D : AddSubgroup B} (hD : Set.Finite (D : Set B))
    (P : (Bi : AddSubgroup B) → (Bi →+ (⊤ : AddSubgroup A)) → Prop)
    (hstep : ∀ (Bi : AddSubgroup B), Bi ≤ D → ∀ gi : Bi →+ (⊤ : AddSubgroup A),
      Function.Injective gi → P Bi gi → ∀ x ∈ D, x ∉ Bi → p • x ∈ Bi → IsProper p Bi x →
      ∃ g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A),
        (∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) ∧
        Function.Injective g' ∧ P (adjoinElem Bi x) g') :
    ∀ (k : ℕ) (Bi : AddSubgroup B) (hBiD : Bi ≤ D) (gi : Bi →+ (⊤ : AddSubgroup A)),
      Nat.card D - Nat.card Bi ≤ k → Function.Injective gi → P Bi gi →
      ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧ P D f ∧
        ∀ y : Bi, (f ⟨y, hBiD y.2⟩ : A) = (gi y : A) := by
  have : Finite D := hD.to_subtype
  have hp2 := hp.out.two_le
  have hdone : ∀ (Bi : AddSubgroup B) (hBiD : Bi ≤ D) (gi : Bi →+ (⊤ : AddSubgroup A)),
      D ≤ Bi → Function.Injective gi → P Bi gi →
      ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧ P D f ∧
        ∀ y : Bi, (f ⟨y, hBiD y.2⟩ : A) = (gi y : A) := by
    intro Bi hBiD gi hDB hgi hP
    obtain rfl := le_antisymm hBiD hDB
    exact ⟨gi, hgi, hP, fun _ ↦ rfl⟩
  intro k
  induction k with
  | zero =>
      intro Bi hBiD gi hk hgi hP
      exact hdone Bi hBiD gi (AddSubgroup.eq_of_le_of_card_ge hBiD (by omega)).ge hgi hP
  | succ k ih =>
      intro Bi hBiD gi hk hgi hP
      by_cases hne : ((D : Set B) \ Bi).Nonempty
      · obtain ⟨x, ⟨hxD, hxBi⟩, hpx, hprop⟩ :=
          HillInvariants.exists_normalized p hBp hBiD (hD.subset hBiD) hne
        obtain ⟨g', hg'F, hinj', hP'⟩ := hstep Bi hBiD gi hgi hP x hxD hxBi hpx hprop
        have hadj : adjoinElem Bi x ≤ D :=
          sup_le hBiD ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
        have hc := card_adjoinElem p hxBi hpx
        have : Finite Bi := (hD.subset hBiD).to_subtype
        have hpos : 0 < Nat.card Bi := Nat.card_pos
        have hle := AddSubgroup.card_le_of_le hadj
        have h2 : 2 * Nat.card Bi ≤ Nat.card Bi * p := by nlinarith
        obtain ⟨f, hf, hfP, hfe⟩ := ih (adjoinElem Bi x) hadj g' (by omega) hinj' hP'
        exact ⟨f, hf, hfP, fun y ↦ (hfe ⟨y, le_adjoinElem Bi x y.2⟩).trans (hg'F y)⟩
      · exact hdone Bi hBiD gi (fun y hy ↦ by_contra fun hy' ↦ hne ⟨y, hy, hy'⟩) hgi hP

section Step2Conclusion

variable {D : AddSubgroup B}

/-- **Step 2, conclusion.** In the middle case, an injective `g_1 : B_1 → 𝓐` satisfying `⋆`
extends, after finitely many one-element extensions inside `D_hi`, to an injective map on all of
`D_hi` satisfying `⋆` (`climb`). The step: Lemma `normalize` gives `x ∈ D_hi \ B_i` of height
`β` with `ωα ≤ β < ωα + ω` (`step2_height_ge`, `step2_height_lt`), a root `w ∈ 𝓐_β` of
`g_i(p x)` (`step2_exists_root`), and Lemma `adjoin` the extension (`exists_adjoin_extension`),
injective (`step2_injective`), so `w ∉ A_i` (`step2_w_not_mem`), and satisfying `⋆` by its
case (2) (`adjoin_two`). -/
@[paper_claim "thm:bf/proof-odd-step2/c16"]
theorem step2_conclusion (hmid : OddMiddleCase p hA hB α) (hD : Set.Finite (D : Set B))
    (hBD : tupleSubgroup b ≤ D) (g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A))
    (hg₁ : Function.Injective g₁) (hstar : OddSetup.Star p α g₁) :
    ∃ f : Dhi p α b D →+ (⊤ : AddSubgroup A), Function.Injective f ∧
      OddSetup.Star p α f ∧
      ∀ y : B₁ p α b D, (f ⟨y, B₁_le_Dhi p D y.2⟩ : A) = (g₁ y : A) := by
  obtain ⟨f, hf, ⟨-, hfstar⟩, hfe⟩ := climb p hB.primary (D := Dhi p α b D)
    (hD.subset (sup_le hBD inf_le_left))
    (fun Bj gj ↦ B₁ p α b D ≤ Bj ∧ OddSetup.Star p α gj)
    (fun Bj hBjD gj hgj ⟨hB1j, hstarj⟩ x hxD hx hpx hxProper ↦ by
      obtain ⟨β, hxβ, hxSucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hB
        fun h0 : x = 0 ↦ hx (h0 ▸ Bj.zero_mem)
      have hβge := step2_height_ge p hB1j hxD hxProper hxβ hxSucc
      have hβlt := step2_height_lt p hmid hx hxβ
      obtain ⟨w, hwβ, hpw⟩ := step2_exists_root p hmid gj hstarj hx hpx hxβ
      obtain ⟨g', hg'F, hg'x, -⟩ := exists_adjoin_extension p hB gj hgj hx hxProper hpx hpw
      have hinj := step2_injective p hB.primary hB1j hBjD gj hgj hxD g' hg'F
      have hwout := step2_w_not_mem p hB gj hgj hx hxProper hpx hpw g' hg'F hg'x hinj
      obtain ⟨-, hresp⟩ := adjoin_two p hB gj hgj le_self_add
        ((OddSetup.star_iff p α gj).1 hstarj) hx hpx hxβ hxSucc hβge hxProper
        (by rwa [min_eq_left hβlt.le]) hwout hpw g' hg'F hg'x
      exact ⟨g', hg'F, hinj, hB1j.trans (le_adjoinElem Bj x),
        (OddSetup.star_iff p α g').2 hresp⟩)
    _ (B₁ p α b D) (B₁_le_Dhi p D) g₁ le_rfl hg₁ ⟨le_rfl, hstar⟩
  exact ⟨f, hf, hfstar, hfe⟩

end Step2Conclusion

/-! ## Step 3: the elements below the window -/

section Step3

variable {D : AddSubgroup B} {Bi : AddSubgroup B}

omit hp in
/-- **Step 3, the new element is low.** If `D_hi ≤ B_i` and `x ∈ D \ B_i`, then `h(x) < ωα`:
otherwise `x ∈ D ∩ 𝓑_{ωα} ⊆ D_hi ⊆ B_i`. -/
@[paper_claim "thm:bf/proof-odd-step3/c03"]
theorem step3_height_lt [Fact p.Prime] (hDhi : Dhi p α b D ≤ Bi) {x : B} (hxD : x ∈ D)
    (hx : x ∉ Bi) : ulmHeight p x < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  by_contra h
  rw [not_lt, ← mem_ulmSubgroup_iff_le_ulmHeight] at h
  exact hx (hDhi (AddSubgroup.mem_sup_right (AddSubgroup.mem_inf.2 ⟨hxD, h⟩)))

/-- **Below the window.** If `f` respects `[ωα, δ)` and `β < ωα`, then `β + 2 < ωα`, `f` is height
preserving below `β + 2`, and `dim U_β(𝓑) = dim U_β(𝓐)` by condition 1(c). -/
@[paper_claim "thm:bf/proof-odd-step3/c05", paper_claim "thm:bf/proof-odd-long/c22"]
theorem pres_below_succ_succ (C : AlgBFOddCondData p hA hB α a b) {F : AddSubgroup B}
    {E : AddSubgroup A} (f : F →+ E) {δ : Ordinal.{0}} (h : Respects p f (ω * α) δ)
    {β : Ordinal.{0}} (hβ : β < ω * α) :
    (Order.succ (Order.succ β) < ω * α ∧
      ∀ γ ≤ Order.succ (Order.succ β), ∀ z : F,
        (z : B) ∈ ulmSubgroup p γ (G := B) ↔ (f z : A) ∈ ulmSubgroup p γ (G := A)) ∧
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  have hlim := Ordinal.isSuccPrelimit_mul_left (b := α) Ordinal.isSuccLimit_omega0
  have h2 : Order.succ (Order.succ β) < ω * α := hlim.succ_lt (hlim.succ_lt hβ)
  exact ⟨⟨h2, fun γ hγ ↦ h.1 γ (hγ.trans h2.le)⟩, C.ulm_below β hβ⟩

/-- **Lemma `proper-image`, as used in Step 3 and in the low case of the countdown.** Let `g_i` be
injective on a finite `B_i` and respect `[ωα, δ)`, and let `x` be proper with respect to `B_i`,
with `p x ∈ B_i` and `h(x) = β < ωα`. Then some `w`, proper with respect to `A_i = g_i(B_i)`, has
`p w = g_i(p x)` and `h(w) = β`. This is `RootLemmas.ProperImageSetup.proper_image`: `g_i` is
height preserving below `β + 2` and `dim U_β(𝓑) = dim U_β(𝓐)` (`pres_below_succ_succ`). -/
@[paper_claim "thm:bf/proof-odd-step3/c06", paper_claim "thm:bf/proof-odd-long/c23"]
theorem proper_image_step (C : AlgBFOddCondData p hA hB α a b) (hBi : Set.Finite (Bi : Set B))
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi) {δ : Ordinal.{0}}
    (h : Respects p gi (ω * α) δ) {x : B} (hpx : p • x ∈ Bi) (hxProper : IsProper p Bi x)
    {β : Ordinal.{0}} (hβ : β < ω * α) (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)) :
    ∃ w : A, IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi)) w ∧
      p • w = (gi ⟨p • x, hpx⟩ : A) ∧ w ∈ ulmSubgroup p β (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := A) := by
  obtain ⟨⟨-, hiff⟩, hulm⟩ := pres_below_succ_succ p C gi h hβ
  have hres : Respects p (onto gi hgi).toAddMonoidHom (Order.succ (Order.succ β))
      (Order.succ (Order.succ β)) :=
    (Respects.congr fun _ ↦ rfl).1 (⟨hiff, fun γ hγ z hz ↦ (hiff γ hγ z).1 hz⟩ :
      Respects p gi (Order.succ (Order.succ β)) (Order.succ (Order.succ β)))
  have hE : ((AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi) : AddSubgroup A) :
      Set A).Finite := by
    have : Finite Bi := hBi.to_subtype
    rw [AddMonoidHom.coe_range]
    exact Set.finite_range _
  let S : RootLemmas.ProperImageSetup p A B β :=
    { E := _, F := Bi, hE := hE, hF := hBi, g := onto gi hgi,
      hg := ((respects_iff_hill p _ _ _).1 hres).1, x := x, hxProper := hxProper, hpx := hpx,
      hxβ := hxβ, hxSucc := hxSucc, hulm := hulm.le }
  exact S.proper_image

/-- **Step 3, conclusion.** An injective `g_i : B_i → 𝓐` with `D_hi ≤ B_i ≤ D` satisfying `⋆`
extends, after finitely many one-element extensions, to an injective map on all of `D`
satisfying `⋆` (`climb`). The step: Lemma `normalize` gives `x ∈ D \ B_i`, of height
`β < ωα` (`step3_height_lt`); Lemma `proper-image` gives `w` (`proper_image_step`); Lemma
`adjoin` gives the extension (`exists_adjoin_extension`), injective and satisfying `⋆` by its
case (1) (`adjoin_one`). -/
@[paper_claim "thm:bf/proof-odd-step3/c09"]
theorem step3_conclusion (C : AlgBFOddCondData p hA hB α a b)
    (hD : Set.Finite (D : Set B)) (hDhi : Dhi p α b D ≤ Bi) (hBiD : Bi ≤ D)
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi)
    (hstar : OddSetup.Star p α gi) :
    ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧
      OddSetup.Star p α f ∧ ∀ y : Bi, (f ⟨y, hBiD y.2⟩ : A) = (gi y : A) := by
  obtain ⟨f, hf, ⟨-, hfstar⟩, hfe⟩ := climb p hB.primary hD
    (fun Bj gj ↦ Dhi p α b D ≤ Bj ∧ OddSetup.Star p α gj)
    (fun Bj hBjD gj hgj ⟨hDhij, hstarj⟩ x hxD hx hpx hxProper ↦ by
      have hresp : Respects p gj (ω * α) (ω * α + ω) := (OddSetup.star_iff p α gj).1 hstarj
      obtain ⟨β, hxβ, hxSucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hB
        fun h0 : x = 0 ↦ hx (h0 ▸ Bj.zero_mem)
      have hβ : β < ω * α := by
        have := step3_height_lt p hDhij hxD hx
        rwa [ulmHeight_eq_of_mem_not_mem_succ p x β hxβ hxSucc, WithTop.coe_lt_coe] at this
      obtain ⟨w, hwProper, hpw, hwβ, hwSucc⟩ :=
        proper_image_step p C (hD.subset hBjD) gj hgj hresp hpx hxProper hβ hxβ hxSucc
      obtain ⟨g', hg'F, hg'x, -⟩ := exists_adjoin_extension p hB gj hgj hx hxProper hpx hpw
      obtain ⟨hinj, hresp'⟩ := adjoin_one p hB gj hgj le_self_add hresp hx hpx hxβ hxSucc hwβ
        hwSucc hxProper hwProper hpw g' hg'F hg'x
      exact ⟨g', hg'F, hinj, hDhij.trans (le_adjoinElem Bj x),
        (OddSetup.star_iff p α g').2 hresp'⟩)
    _ Bi hBiD gi le_rfl hgi ⟨hDhi, hstar⟩
  exact ⟨f, hf, hfstar, hfe⟩

/-- **Steps 1–3 together.** In the middle case, `g` extends to an injective map `D → 𝓐`
satisfying `⋆`, for every finite `D ⊇ B`, by the paper's three steps. Step 1: the basis and the
choices (`OddReachHeights.exists_step1Choice`), linearly independent `[w_j] ∈ L_j` by Rado's
theorem (`Choices.exists_independent_transversal`), representatives `w_j ∈ w'_j + P_{r_j}`
(`Choices.exists_rep_of_mem_L`), the map `g_1` (`OddReachHeights.Step1Choice.exists_g₁`), injective
(`Choices.g₁_injective`) and satisfying `⋆` (`Choices.g₁_respects`). Step 2: `step2_conclusion`.
Step 3: `step3_conclusion`. -/
@[paper_claim "thm:bf/proof-odd-step3/c10"]
theorem step3_extension (C : AlgBFOddCondData p hA hB α a b) (hmid : OddMiddleCase p hA hB α)
    (hD : Set.Finite (D : Set B)) (hBD : tupleSubgroup b ≤ D) :
    ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧
      OddSetup.Star p α f ∧
      ∀ y : tupleSubgroup b, (f ⟨y, hBD y.2⟩ : A) = (g p C y : A) := by
  obtain ⟨c₀⟩ := OddReachHeights.exists_step1Choice p C hmid hBD hD
  let X := Choices.ofStep1 c₀
  obtain ⟨ℓ, hℓ, hind⟩ := X.exists_independent_transversal c₀.compat hmid
  choose w hw hwℓ using fun j ↦ X.exists_rep_of_mem_L j (hℓ j)
  let c := X.toStep1 c₀.compat (fun j ↦ (w j : A)) hw
  obtain ⟨g₁', h1, -, hform⟩ := c.exists_g₁
  let g₁ : B₁ p α b D →+ (⊤ : AddSubgroup A) :=
    g₁'.codRestrict ⊤ fun _ ↦ AddSubgroup.mem_top _
  have hg₁ : ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin c₀.m → ℕ), (∀ j, k j < p) →
      (t : B) = e + ∑ j, k j • ((X.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)) : B) →
        (g₁ t : A) = (g p C e : A) + ∑ j, k j • (w j : A) :=
    fun t e k _ ht ↦ hform t e k ht
  have hindw : LinearIndependent (ZMod p)
      fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j) := by
    rwa [show (fun j ↦ (roomSubmodule p (tupleSubgroup a) 0).mkQ (w j)) = ℓ from funext hwℓ]
  obtain ⟨f₂, hinj₂, hstar₂, hext₂⟩ := step2_conclusion p hmid hD hBD g₁
    (Choices.g₁_injective X w hindw g₁ hg₁) (X.g₁_respects c₀.compat w hw g₁ hg₁)
  obtain ⟨f, hinj, hstar, hext⟩ :=
    step3_conclusion p C hD le_rfl (sup_le hBD inf_le_left) f₂ hinj₂ hstar₂
  refine ⟨f, hinj, hstar, fun y ↦ ?_⟩
  exact (hext ⟨y, AddSubgroup.mem_sup_left y.2⟩).trans
    ((hext₂ ⟨y, AddSubgroup.mem_sup_left y.2⟩).trans (h1 y))

end Step3

/-! ## The response -/

section Response

/-- **The response `c̄`.** An injective `f : ⟨b̄d̄⟩ → 𝓐` extending `g` gives `c̄ = f(d̄)`, with
`⟨āc̄⟩ = f(⟨b̄d̄⟩)`, and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` that agrees with `f`.
(The library's private `tupleResponse`, with the image added.) -/
@[paper_claim "thm:bf/proof-odd-step3/c11", paper_claim "thm:bf/proof-odd-long/c15"]
theorem tuple_response (C : AlgBFOddCondData p hA hB α a b) {m : ℕ} (d : Fin m → B)
    (f : tupleSubgroup (Fin.append b d) →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f)
    (hmark : ∀ x : tupleSubgroup b,
      (f ⟨x, tupleSubgroup_le_append_left b d x.2⟩ : A) = (g p C x : A)) :
    ∃ c : Fin m → A,
      (∀ i, c i = (f ⟨d i, AddSubgroup.subset_closure ⟨Fin.natAdd n i, by simp⟩⟩ : A)) ∧
      AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) = tupleSubgroup (Fin.append a c) ∧
      ∃ C' : TupleIsoMap (Fin.append a c) (Fin.append b d),
        ∀ x, (C'.equiv x : A) = (f x : A) := by
  let fG := (⊤ : AddSubgroup A).subtype.comp f
  let c : Fin m → A := fun i ↦ fG ⟨d i, AddSubgroup.subset_closure ⟨Fin.natAdd n i, by simp⟩⟩
  let C' : TupleIsoMap (Fin.append a c) (Fin.append b d) :=
    .ofInjectiveOnGenerators fG (fun x y h ↦ hf (Subtype.ext h)) fun i ↦ by
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [fG, hmark ⟨b j, AddSubgroup.subset_closure (Set.mem_range_self j)⟩] using
          congrArg Subtype.val (C.iso.map_gen j)
      · simp only [Fin.append_right, c]
  have hC' : ∀ x, (C'.equiv x : A) = (f x : A) := fun _ ↦ rfl
  refine ⟨c, fun _ ↦ rfl, ?_, C', hC'⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change (f x : A) ∈ _
    rw [← hC' x]
    exact (C'.equiv x).2
  · intro hy
    refine ⟨C'.equiv.symm ⟨y, hy⟩, ?_⟩
    change (f _ : A) = y
    rw [← hC', AddEquiv.apply_symm_apply]

/-- **The height goal.** If the isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` is height preserving below `ωα`, then
every `x` has `h(x) = h(g x) < ωα` or `h(x), h(g x) ≥ ωα`, since `ωα` is a limit or zero. The
library's `heightsMatchBelow_of_heightPresBelowOn`. -/
@[paper_claim "thm:bf/proof-odd-step3/c12", paper_claim "thm:bf/proof-odd-long/c16"]
theorem height_goal (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B) {m : ℕ}
    {c : Fin m → A} {d : Fin m → B} (C' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hpres : ∀ β ≤ ω * α, ∀ x : tupleSubgroup (Fin.append b d),
      (x : B) ∈ ulmSubgroup p β (G := B) ↔ (C'.equiv x : A) ∈ ulmSubgroup p β (G := A)) :
    OddSetup.HeightGoal p (ω * α) C' :=
  heightsMatchBelow_of_heightPresBelowOn p hA hB
    (Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0) C'
    fun β hβ x ↦ hpres β hβ.le x

/-- **The odd middle case is done:** in the middle case, `(𝓐, ā) ≤_{2α+1} (𝓑, b̄)`. For a
challenge `d̄` and `D = ⟨b̄d̄⟩`, Steps 1–3 extend `g` to `D` (`step3_extension`), the response
`c̄` and the isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` come from `tuple_response`, `⋆` gives the height goal
(`height_goal`), and the height goal gives `(𝓑, b̄d̄) ≤_{2α} (𝓐, āc̄)`
(`OddSetup.bfRel_of_heightGoal`, which uses the induction hypothesis through the library's
characterization at `2α`). -/
@[paper_claim "thm:bf/proof-odd-step3/c13"]
theorem middle_case_done [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hmid : OddMiddleCase p hA hB α) : BFRel (2 * α + 1) n a b := by
  refine (OddSetup.bf_odd_iff_forall_challenge α a b).2 fun m d ↦ ?_
  obtain ⟨f, hf, hstar, hext⟩ := step3_extension p C hmid
    (tupleSubgroup_finite p hB.primary _) (tupleSubgroup_le_append_left b d)
  obtain ⟨c, -, -, C', hC'⟩ := tuple_response p C d f hf hext
  refine ⟨c, OddSetup.bfRel_of_heightGoal p hA hB C C' (height_goal p hA hB C' fun β hβ x ↦ ?_)⟩
  rw [hC']
  exact ((star_iff_respects p α f).1 hstar).1 β hβ x

end Response


/-! ## The odd long case: the countdown -/

section OddLong

variable {Bi : AddSubgroup B}

/-- The invariant `⋆_k`: the map respects `[ωα, ωα + k)`. -/
abbrev StarK (α : Ordinal.{0}) (k : ℕ) {F : AddSubgroup B} {E : AddSubgroup A} (f : F →+ E) :
    Prop :=
  Respects p f (ω * α) (ω * α + k)

-- `⋆_k` is the invariant that the map respects `[ωα, ωα + k)`. The library's
-- `AlgebraicBFConditions.OddLongCountdown.Stage` with fuel `k` carries it, as
-- preservation below `ωα` and floors at every `β ≤ ωα + k`.
attribute [paper_claim "thm:bf/proof-odd-long/c01"] StarK

omit hp in
/-- `⋆_{k+1}` implies `⋆_k`. -/
@[paper_claim "thm:bf/proof-odd-long/c02", paper_claim "thm:bf/proof-odd-long/c33"]
theorem StarK.lower {F : AddSubgroup B} {E : AddSubgroup A} {f : F →+ E} {k : ℕ}
    (h : StarK p α (k + 1) f) : StarK p α k f :=
  h.mono (add_le_add le_rfl (by exact_mod_cast Nat.le_succ k))

omit hp in
/-- **Taking a root costs one level.** If `f` is height nondecreasing at `γ + 1` and
`y ∈ F ∩ 𝓑_{γ+1}` (in the countdown `y = p x`), then `f(y) ∈ 𝓐_{γ+1}`, which only guarantees a
root of `f(y)` in `𝓐_γ`. -/
@[paper_claim "thm:bf/proof-odd-long/c05"]
theorem exists_root_of_floor {F : AddSubgroup B} (f : F →+ (⊤ : AddSubgroup A))
    {γ : Ordinal.{0}} (hfl : IsHeightFloorAt p f (Order.succ γ)) (y : F)
    (hy : (y : B) ∈ ulmSubgroup p (Order.succ γ) (G := B)) :
    (f y : A) ∈ ulmSubgroup p (Order.succ γ) (G := A) ∧
      ∃ w ∈ ulmSubgroup p γ (G := A), p • w = (f y : A) :=
  ⟨hfl y hy, (mem_ulmSubgroup_succ_iff p γ _).1 (hfl y hy)⟩

omit hp in
/-- **A high element loses a level.** If `h(x) > ωα + k` and `g_i` satisfies `⋆_{k+1}`, then
`⋆_{k+1}` gives only `h(g_i(p x)) ≥ ωα + k + 1`, so there is a root `w` of `g_i(p x)` with
`h(w) ≥ ωα + k`. -/
@[paper_claim "thm:bf/proof-odd-long/c04"]
theorem long_high_root (gi : Bi →+ (⊤ : AddSubgroup A)) {k : ℕ} (h : StarK p α (k + 1) gi)
    {x : B} (hpx : p • x ∈ Bi) (hx : x ∈ ulmSubgroup p (Order.succ (ω * α + k)) (G := B)) :
    (gi ⟨p • x, hpx⟩ : A) ∈ ulmSubgroup p (Order.succ (ω * α + k)) (G := A) ∧
      ∃ w ∈ ulmSubgroup p (ω * α + k) (G := A), p • w = (gi ⟨p • x, hpx⟩ : A) := by
  have hsucc : Order.succ (ω * α + k) = ω * α + ((k + 1 : ℕ) : Ordinal.{0}) := by
    simp [Order.succ_eq_add_one, add_assoc]
  refine exists_root_of_floor p gi (h.2 _ hsucc.le) ⟨p • x, hpx⟩ ?_
  exact (mem_ulmSubgroup_succ_iff p _ _).2
    ⟨x, ulmSubgroup_antitone p (Order.le_succ _) hx, rfl⟩

/-- **In the middle case no level is lost:** every nonzero element of `𝓑` (so of `D`) has height
below `λ_𝓑 < ωα + ω`. -/
@[paper_claim "thm:bf/proof-odd-long/c06"]
theorem middle_heights_lt (hmid : OddMiddleCase p hA hB α) :
    (∀ y : B, y ≠ 0 → ulmHeight p y < ((ulmLength p hB : Ordinal.{0}) : WithTop Ordinal.{0})) ∧
      (ulmLength p hB : Ordinal.{0}) < ω * α + ω :=
  ⟨fun _ hy ↦ BaseLimit.ulmHeight_lt_ulmLength p hB hy, hmid.2.1.trans_lt hmid.2.2⟩

/-- **In the middle case no level is lost (the conclusion).** In the middle case
`𝓑_{ωα+ω} = 0`, so a map that is height nondecreasing below `ωα + ω` is height nondecreasing at
every level; in particular `g` is (`floor_of_middle`). So the root `w` of a step never has to be
taken lower than the height of `x`. -/
@[paper_claim "thm:bf/proof-odd-long/c06"]
theorem middle_no_level_lost (C : AlgBFOddCondData p hA hB α a b)
    (hmid : OddMiddleCase p hA hB α) :
    IsHeightFloorOn p (g p C) ∧ ∀ {F : AddSubgroup B} {E : AddSubgroup A} (f : F →+ E),
      (∀ β ≤ ω * α + ω, IsHeightFloorAt p f β) → IsHeightFloorOn p f := by
  refine ⟨floor_of_middle p C hmid, fun f h γ z hz ↦ ?_⟩
  by_cases hγ : γ ≤ ω * α + ω
  · exact h γ hγ z hz
  · obtain rfl : z = 0 := Subtype.ext (by
      simpa [tail_eq_bot_of_middle p hmid] using ulmSubgroup_antitone p (le_of_not_ge hγ) hz)
    simp

/-- **`g_0 = g` satisfies `⋆_n`** for every `n < ω`, since `ωα + n ≤ ωα + ω`. In the paper
`n = log_p [D : B]`. -/
@[paper_claim "thm:bf/proof-odd-long/c09", paper_claim "thm:bf/proof-odd-long/c19"]
theorem g_starK (C : AlgBFOddCondData p hA hB α a b) (k : ℕ) : StarK p α k (g p C) :=
  (g_respects p C).mono (add_le_add le_rfl (Ordinal.natCast_lt_omega0 k).le)

omit hp in
/-- **`⋆_0` is height preservation below `ωα`.** -/
@[paper_claim "thm:bf/proof-odd-long/c14"]
theorem starK_zero {F : AddSubgroup B} {E : AddSubgroup A} {f : F →+ E}
    (h : StarK p α 0 f) : ∀ β ≤ ω * α, ∀ x : F,
      (x : B) ∈ ulmSubgroup p β (G := B) ↔ (f x : A) ∈ ulmSubgroup p β (G := A) :=
  h.1

/-- **The low case keeps `⋆_{k+1}`.** In the case `β < ωα`, with `w` from Lemma `proper-image`,
Lemma `adjoin`(1) with `[ωα, ωα + k + 1)` gives `g_{i+1}` injective satisfying `⋆_{k+1}`, hence
`⋆_k`. -/
@[paper_claim "thm:bf/proof-odd-long/c25"]
theorem long_low_case (hB : IsReducedPGroup p B) (gi : Bi →+ (⊤ : AddSubgroup A))
    (hgi : Function.Injective gi) {k : ℕ}
    (h : StarK p α (k + 1) gi) {x : B} {w : A} {β : Ordinal.{0}} (hx : x ∉ Bi) (hpx : p • x ∈ Bi)
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B))
    (hwβ : w ∈ ulmSubgroup p β (G := A))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ β) (G := A)) (hxProper : IsProper p Bi x)
    (hwProper : IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi)) w)
    (hpw : p • w = (gi ⟨p • x, hpx⟩ : A)) (g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A))
    (hg'F : ∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A))
    (hg'x : (g' ⟨x, mem_adjoinElem_right Bi x⟩ : A) = w) :
    Function.Injective g' ∧ StarK p α (k + 1) g' ∧ StarK p α k g' := by
  obtain ⟨hinj, hresp⟩ := adjoin_one p hB gi hgi le_self_add h hx hpx hxβ hxSucc hwβ hwSucc
    hxProper hwProper hpw g' hg'F hg'x
  exact ⟨hinj, hresp, StarK.lower p hresp⟩

/-- **The Relative Root Lemma, as used here.** To find `w` with `p w = y`, `h(w) ≥ β'` and
`w ∉ E`, it suffices that `y ∈ 𝓐_{β'+1}` and `R_{β'}(𝓐, E) ≠ 0`
(`RootLemmas.relative_root_lemma`). -/
@[paper_claim "thm:bf/proof-odd-long/c28"]
theorem exists_root_of_room {E : AddSubgroup A} {y : A} {β' : Ordinal.{0}}
    (h : y ∈ ulmSubgroup p (Order.succ β') (G := A) ∧ Nontrivial (room p E β')) :
    ∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p β' (G := A) ∧ w ∉ E :=
  (RootLemmas.relative_root_lemma p E y β').2 ⟨h.1, Or.inl h.2⟩

omit hp in
/-- **The high case, the source.** With `β' = min {β, ωα + k}` and `h(x) = β`,
`p x ∈ B_i ∩ 𝓑_{β'+1}`. -/
@[paper_claim "thm:bf/proof-odd-long/c29"]
theorem long_px_mem {x : B} (hpx : p • x ∈ Bi) {β : Ordinal.{0}}
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (k : ℕ) :
    p • x ∈ Bi ⊓ ulmSubgroup p (Order.succ (min β (ω * α + k))) (G := B) :=
  AddSubgroup.mem_inf.2 ⟨hpx, (mem_ulmSubgroup_succ_iff p _ _).2
    ⟨x, ulmSubgroup_antitone p (min_le_left _ _) hxβ, rfl⟩⟩

omit hp in
/-- **The high case, the target.** Since `β' + 1 ≤ ωα + k + 1`, `⋆_{k+1}` gives
`y = g_i(p x) ∈ 𝓐_{β'+1}`. -/
@[paper_claim "thm:bf/proof-odd-long/c30"]
theorem long_y_mem (gi : Bi →+ (⊤ : AddSubgroup A)) {k : ℕ} (h : StarK p α (k + 1) gi)
    {x : B} (hpx : p • x ∈ Bi) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B)) :
    Order.succ (min β (ω * α + k)) ≤ ω * α + ((k + 1 : ℕ) : Ordinal.{0}) ∧
      (gi ⟨p • x, hpx⟩ : A) ∈ ulmSubgroup p (Order.succ (min β (ω * α + k))) (G := A) := by
  have hle : Order.succ (min β (ω * α + k)) ≤ ω * α + ((k + 1 : ℕ) : Ordinal.{0}) := by
    refine (Order.succ_le_succ (min_le_right _ _)).trans_eq ?_
    simp [Order.succ_eq_add_one, add_assoc]
  exact ⟨hle, h.2 _ hle _ (AddSubgroup.mem_inf.1 (long_px_mem p hpx hxβ k)).2⟩

/-- **The high case, room.** In the long case, for `ωα ≤ β' < ωα + ω`, `P_{β'}(𝓐)` is infinite
(Proposition `inf-room`, `InducedSpaces.rank_pSocleAt_eq_aleph0`: `β' + ω = ωα + ω ≤ λ_𝓐`, for
countable `𝓐`), so the room `R_{β'}(𝓐, E)` of a finite `E`
(here `A_i`) is nonzero. -/
@[paper_claim "thm:bf/proof-odd-long/c31"]
theorem long_room_nontrivial [Countable A] (hlong : OddLongCase p hA hB α)
    {E : AddSubgroup A}
    (hE : Set.Finite (E : Set A)) {β' : Ordinal.{0}} (h1 : ω * α ≤ β') (h2 : β' < ω * α + ω) :
    Set.Infinite (pSocleAt p β' (G := A) : Set A) ∧ Nontrivial (room p E β') := by
  have hrank : Module.rank (ZMod p) (pSocleAt p β' (G := A)) = Cardinal.aleph0 :=
    InducedSpaces.rank_pSocleAt_eq_aleph0 p hA β'
      ((AlgBFEvenStrongCondData.add_omega_eq_of_mem_window h1 h2).trans_le hlong.2)
  have hinf : Set.Infinite (pSocleAt p β' (G := A) : Set A) := fun hfin ↦ by
    have : Finite (pSocleAt p β' (G := A)) := hfin.to_subtype
    have : Module.Finite (ZMod p) (pSocleAt p β' (G := A)) := Module.Finite.of_finite
    exact (Module.rank_lt_aleph0 (ZMod p) _).ne hrank
  refine ⟨hinf, (room_nontrivial_iff p E β').2 fun hle ↦ ?_⟩
  exact hinf (hE.subset hle)

/-- **The high case, the root.** In the long case, if `g_i` satisfies `⋆_{k+1}` on a finite
`B_i` and `h(x) = β ≥ ωα`, there is `w` with `p w = g_i(p x)`, `h(w) ≥ β'` and `w ∉ A_i`. From
`long_y_mem`, `long_room_nontrivial` and `exists_root_of_room`. -/
@[paper_claim "thm:bf/proof-odd-long/c32"]
theorem long_exists_w [Countable A] (hlong : OddLongCase p hA hB α)
    (hBi : Set.Finite (Bi : Set B))
    (gi : Bi →+ (⊤ : AddSubgroup A)) {k : ℕ} (h : StarK p α (k + 1) gi) {x : B}
    (hpx : p • x ∈ Bi) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hβ : ω * α ≤ β) :
    ∃ w : A, p • w = (gi ⟨p • x, hpx⟩ : A) ∧
      w ∈ ulmSubgroup p (min β (ω * α + k)) (G := A) ∧
      w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi) := by
  have hfin : Set.Finite
      ((AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp gi) : AddSubgroup A) : Set A) := by
    have : Finite Bi := hBi.to_subtype
    exact Set.finite_range _
  have h1 : ω * α ≤ min β (ω * α + k) := le_min hβ le_self_add
  have h2 : min β (ω * α + k) < ω * α + ω :=
    (min_le_right _ _).trans_lt ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 k))
  exact exists_root_of_room p
    ⟨(long_y_mem p gi h hpx hxβ).2, (long_room_nontrivial p hlong hfin h1 h2).2⟩

/-- **Case `β ≥ ωα` of the countdown.** In the long case, if `g_i` is injective on a finite
`B_i` and satisfies `⋆_{k+1}`, and `x ∉ B_i` is proper with respect to `B_i`, `p x ∈ B_i`,
`h(x) = β ≥ ωα`, then `g_i` extends to an injective `g_{i+1}` on `⟨B_i, x⟩` satisfying `⋆_k`. From
`long_exists_w`, `exists_adjoin_extension` and Lemma `adjoin`(2) (`adjoin_two`). -/
@[paper_claim "thm:bf/proof-odd-long/c26"]
theorem long_high_case [Countable A] (hlong : OddLongCase p hA hB α)
    (hBi : Set.Finite (Bi : Set B))
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi) {k : ℕ}
    (h : StarK p α (k + 1) gi) {x : B} (hx : x ∉ Bi) (hpx : p • x ∈ Bi)
    (hxProper : IsProper p Bi x) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)) (hβ : ω * α ≤ β) :
    ∃ g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A),
      (∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) ∧
      Function.Injective g' ∧ StarK p α k g' := by
  obtain ⟨w, hpw, hw, hwout⟩ := long_exists_w p hlong hBi gi h hpx hxβ hβ
  obtain ⟨g', hg'F, hg'x, -⟩ := exists_adjoin_extension p hB gi hgi hx hxProper hpx hpw
  obtain ⟨hinj, hresp⟩ := adjoin_two p hB gi hgi le_self_add (StarK.lower p h)
    hx hpx hxβ hxSucc hβ hxProper hw hwout hpw g' hg'F hg'x
  exact ⟨g', hg'F, hinj, hresp⟩

/-- **Case `β < ωα` of the countdown.** If `g_i` is injective on a finite `B_i` and satisfies
`⋆_{k+1}`, and `x ∉ B_i` is proper with respect to `B_i`, `p x ∈ B_i`, `h(x) = β < ωα`, then
`g_i` extends to an injective `g_{i+1}` on `⟨B_i, x⟩` satisfying `⋆_k`: Lemma `proper-image`
(`proper_image_step`) gives `w`, and Lemma `adjoin`(1) keeps `⋆_{k+1}` (`long_low_case`). -/
@[paper_claim "thm:bf/proof-odd-long/c21"]
theorem long_low_exists (C : AlgBFOddCondData p hA hB α a b) (hBi : Set.Finite (Bi : Set B))
    (gi : Bi →+ (⊤ : AddSubgroup A)) (hgi : Function.Injective gi) {k : ℕ}
    (h : StarK p α (k + 1) gi) {x : B} (hx : x ∉ Bi) (hpx : p • x ∈ Bi)
    (hxProper : IsProper p Bi x) {β : Ordinal.{0}} (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ β) (G := B)) (hβ : β < ω * α) :
    ∃ g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A),
      (∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) ∧
      Function.Injective g' ∧ StarK p α k g' := by
  obtain ⟨w, hwProper, hpw, hwβ, hwSucc⟩ :=
    proper_image_step p C hBi gi hgi h hpx hxProper hβ hxβ hxSucc
  obtain ⟨g', hg'F, hg'x, -⟩ := exists_adjoin_extension p hB gi hgi hx hxProper hpx hpw
  obtain ⟨hinj, -, hk⟩ := long_low_case p hB gi hgi h hx hpx hxβ hxSucc hwβ hwSucc hxProper
    hwProper hpw g' hg'F hg'x
  exact ⟨g', hg'F, hinj, hk⟩

/-- **One step of the countdown.** In the long case, if `g_i` is injective on a finite `B_i` and
satisfies `⋆_{k+1}`, and `x ∉ B_i` is as in Lemma `normalize` (`p x ∈ B_i`, `x` proper with
respect to `B_i`), then its extension `g_{i+1}` to `⟨B_i, x⟩` satisfies `⋆_k`: the two cases
`h(x) < ωα` (`long_low_exists`) and `h(x) ≥ ωα` (`long_high_case`). In the second case the step
may lose one level, which is the precise form of the remark `thm:bf/proof-odd-long/c03`. -/
@[paper_claim "thm:bf/proof-odd-long/c11", paper_claim "thm:bf/proof-odd-long/c03"]
theorem countdown_step [Countable A] (C : AlgBFOddCondData p hA hB α a b)
    (hlong : OddLongCase p hA hB α)
    (hBi : Set.Finite (Bi : Set B)) (gi : Bi →+ (⊤ : AddSubgroup A))
    (hgi : Function.Injective gi) {k : ℕ} (h : StarK p α (k + 1) gi) {x : B} (hx : x ∉ Bi)
    (hpx : p • x ∈ Bi) (hxProper : IsProper p Bi x) :
    ∃ g' : adjoinElem Bi x →+ (⊤ : AddSubgroup A),
      (∀ a : Bi, (g' ⟨a, le_adjoinElem Bi x a.2⟩ : A) = (gi a : A)) ∧
      Function.Injective g' ∧ StarK p α k g' := by
  obtain ⟨β, hxβ, hxSucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hB
    fun h0 : x = 0 ↦ hx (h0 ▸ Bi.zero_mem)
  rcases lt_or_ge β (ω * α) with hβ | hβ
  · exact long_low_exists p C hBi gi hgi h hx hpx hxProper hxβ hxSucc hβ
  · exact long_high_case p hlong hBi gi hgi h hx hpx hxProper hxβ hxSucc hβ

omit hp in
/-- **The count of the countdown.** Let `g_0, g_1, …, g_n` be the maps of the countdown, `g_0`
satisfying `⋆_n` and each step taking `⋆_{k+1}` to `⋆_k` (the induction step, checked in the two
cases by `long_low_case` and `long_high_case`). Then `g_i` satisfies `⋆_{n-i}` for every
`i ≤ n`. The library counts differently: its fuel is `k · |D|`, spent one unit per attempted
adjunction (`OddLongCountdown.finite_countdown_within`). -/
@[paper_claim "thm:bf/proof-odd-long/c12"]
theorem countdown_chain {Bs : ℕ → AddSubgroup B} (gs : ∀ i, Bs i →+ (⊤ : AddSubgroup A))
    (N : ℕ) (h0 : StarK p α N (gs 0))
    (hstep : ∀ i < N, ∀ k : ℕ, StarK p α (k + 1) (gs i) → StarK p α k (gs (i + 1))) :
    ∀ i ≤ N, StarK p α (N - i) (gs i) := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      rw [show N - i = (N - (i + 1)) + 1 by omega] at h1
      exact hstep i (by omega) _ h1

omit hp in
/-- **The countdown suffices** (conditional form, untagged; the construction is
`long_extension`). With `n` extensions, `g_n` satisfies `⋆_0`, which is height
preservation below `ωα`, all that the height goal needs. From `countdown_chain`. -/
theorem countdown_suffices {Bs : ℕ → AddSubgroup B} (gs : ∀ i, Bs i →+ (⊤ : AddSubgroup A))
    (N : ℕ) (h0 : StarK p α N (gs 0))
    (hstep : ∀ i < N, ∀ k : ℕ, StarK p α (k + 1) (gs i) → StarK p α k (gs (i + 1))) :
    StarK p α 0 (gs N) ∧ ∀ β ≤ ω * α, ∀ x : Bs N,
      (x : B) ∈ ulmSubgroup p β (G := B) ↔ (gs N x : A) ∈ ulmSubgroup p β (G := A) := by
  have h := countdown_chain p gs N h0 hstep N le_rfl
  rw [Nat.sub_self] at h
  exact ⟨h, h.1⟩

/-- **After `n` extensions, `B_n = D`.** If `[D : B] = p^n` and `B = B_0 ⊆ B_1 ⊆ … ⊆ B_n ⊆ D`
with `B_{i+1} = ⟨B_i, x_i⟩`, `x_i ∉ B_i` and `p x_i ∈ B_i`, then `B_n = D`: each step multiplies
the order by `p` (`card_adjoinElem`). -/
@[paper_claim "thm:bf/proof-odd-long/c13"]
theorem countdown_fills_D {D : AddSubgroup B} (hD : Set.Finite (D : Set B)) (N : ℕ)
    (hN : Nat.card D = p ^ N * Nat.card (tupleSubgroup b)) (Bs : ℕ → AddSubgroup B)
    (xs : ℕ → B) (h0 : Bs 0 = tupleSubgroup b)
    (hsucc : ∀ i < N, Bs (i + 1) = adjoinElem (Bs i) (xs i))
    (hx : ∀ i < N, xs i ∉ Bs i) (hpx : ∀ i < N, p • xs i ∈ Bs i) (hle : Bs N ≤ D) :
    Bs N = D := by
  have hcard : ∀ i ≤ N, Nat.card (Bs i) = p ^ i * Nat.card (tupleSubgroup b) := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
        intro hi
        rw [hsucc i (by omega), card_adjoinElem p (hx i (by omega)) (hpx i (by omega)),
          ih (by omega), pow_succ]
        ring
  have : Finite D := hD.to_subtype
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hN, hcard N le_rfl])

/-- `exists_pow_index` by induction on `|D| - |B_i| ≤ k`. -/
theorem exists_pow_index_aux (hBp : IsPrimaryPGroup p B) {D : AddSubgroup B}
    (hD : Set.Finite (D : Set B)) :
    ∀ (k : ℕ) (Bi : AddSubgroup B), Bi ≤ D → Nat.card D - Nat.card Bi ≤ k →
      ∃ N : ℕ, Nat.card D = p ^ N * Nat.card Bi := by
  have : Finite D := hD.to_subtype
  have hp2 := hp.out.two_le
  intro k
  induction k with
  | zero =>
      intro Bi hBiD hk
      have := AddSubgroup.eq_of_le_of_card_ge hBiD (by omega)
      subst this
      exact ⟨0, by simp⟩
  | succ k ih =>
      intro Bi hBiD hk
      by_cases hne : ((D : Set B) \ Bi).Nonempty
      · obtain ⟨x, ⟨hxD, hxBi⟩, hpx, -⟩ :=
          HillInvariants.exists_normalized p hBp hBiD (hD.subset hBiD) hne
        have hadj : adjoinElem Bi x ≤ D :=
          sup_le hBiD ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
        have hc := card_adjoinElem p hxBi hpx
        have : Finite Bi := (hD.subset hBiD).to_subtype
        have hpos : 0 < Nat.card Bi := Nat.card_pos
        have hle := AddSubgroup.card_le_of_le hadj
        have h2 : 2 * Nat.card Bi ≤ Nat.card Bi * p := by nlinarith
        obtain ⟨N, hN⟩ := ih (adjoinElem Bi x) hadj (by omega)
        exact ⟨N + 1, by rw [hN, hc, pow_succ]; ring⟩
      · have hDB : D ≤ Bi := fun y hy ↦ by
          by_contra hy'
          exact hne ⟨y, hy, hy'⟩
        obtain rfl := le_antisymm hBiD hDB
        exact ⟨0, by simp⟩

/-- **`[D : B_i]` is a power of `p`.** For `B_i ≤ D` with `D` finite, `|D| = p^N |B_i|` for some
`N`: adjoining a normalized element multiplies the order by `p` (`card_adjoinElem`), until the
domain is `D` (`exists_pow_index_aux`). With `B_i = B` this is the paper's `n = log_p [D : B]`,
the number of extensions. -/
@[paper_claim "thm:bf/proof-odd-long/c08"]
theorem exists_pow_index (hBp : IsPrimaryPGroup p B) {D : AddSubgroup B}
    (hD : Set.Finite (D : Set B)) {Bi : AddSubgroup B} (hBiD : Bi ≤ D) :
    ∃ N : ℕ, Nat.card D = p ^ N * Nat.card Bi :=
  exists_pow_index_aux p hBp hD _ Bi hBiD le_rfl

/-- **The countdown, induction step by step.** In the long case, let `g_i` be injective on
`B_i ≤ D` with `[D : B_i] = p^N` and satisfy `⋆_N`. Then `g_i` extends to an injective map on `D`
satisfying `⋆_0`. By induction on `N`: if `N = 0` then `B_i = D`; otherwise Lemma `normalize`
gives the next `x` and `countdown_step` an extension to `⟨B_i, x⟩` with `⋆_{N-1}` and
`[D : ⟨B_i, x⟩] = p^{N-1}`. So the map after `i` steps satisfies `⋆_{n-i}`. -/
@[paper_claim "thm:bf/proof-odd-long/c12"]
theorem countdown [Countable A] (C : AlgBFOddCondData p hA hB α a b)
    (hlong : OddLongCase p hA hB α)
    {D : AddSubgroup B} (hD : Set.Finite (D : Set B)) :
    ∀ (N : ℕ) (Bi : AddSubgroup B) (hBiD : Bi ≤ D) (gi : Bi →+ (⊤ : AddSubgroup A)),
      Function.Injective gi → StarK p α N gi → Nat.card D = p ^ N * Nat.card Bi →
      ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧ StarK p α 0 f ∧
        ∀ y : Bi, (f ⟨y, hBiD y.2⟩ : A) = (gi y : A) := by
  have : Finite D := hD.to_subtype
  intro N
  induction N with
  | zero =>
      intro Bi hBiD gi hgi h hc
      have := AddSubgroup.eq_of_le_of_card_ge hBiD (by simp at hc; omega)
      subst this
      exact ⟨gi, hgi, h, fun _ ↦ rfl⟩
  | succ N ih =>
      intro Bi hBiD gi hgi h hc
      have : Finite Bi := (hD.subset hBiD).to_subtype
      have hpos : 0 < Nat.card Bi := Nat.card_pos
      have hne : ((D : Set B) \ Bi).Nonempty := by
        by_contra hne
        have hDB : D ≤ Bi := fun y hy ↦ by
          by_contra hy'
          exact hne ⟨y, hy, hy'⟩
        have hle := AddSubgroup.card_le_of_le hDB
        have hp1 : 1 < p ^ (N + 1) := Nat.one_lt_pow (Nat.succ_ne_zero N) hp.out.one_lt
        nlinarith
      obtain ⟨x, ⟨hxD, hxBi⟩, hpx, hprop⟩ :=
        HillInvariants.exists_normalized p hB.primary hBiD (hD.subset hBiD) hne
      obtain ⟨g', hg'F, hinj', hk'⟩ :=
        countdown_step p C hlong (hD.subset hBiD) gi hgi h hxBi hpx hprop
      have hadj : adjoinElem Bi x ≤ D :=
        sup_le hBiD ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
      have hcard : Nat.card D = p ^ N * Nat.card (adjoinElem Bi x) := by
        rw [card_adjoinElem p hxBi hpx, hc, pow_succ]
        ring
      obtain ⟨f, hf, hf0, hfe⟩ := ih (adjoinElem Bi x) hadj g' hinj' hk' hcard
      exact ⟨f, hf, hf0, fun y ↦ (hfe ⟨y, le_adjoinElem Bi x y.2⟩).trans (hg'F y)⟩

/-- **The countdown suffices.** In the long case, for a finite `D ⊇ B` with `[D : B] = p^n`,
`g_0 = g` satisfies `⋆_n` (`g_starK`), there are `n` extensions, and the last map, defined on
`D`, satisfies `⋆_0`, which is all the height goal needs (`countdown`). -/
@[paper_claim "thm:bf/proof-odd-long/c10"]
theorem long_extension [Countable A] (C : AlgBFOddCondData p hA hB α a b)
    (hlong : OddLongCase p hA hB α)
    {D : AddSubgroup B} (hD : Set.Finite (D : Set B)) (hBD : tupleSubgroup b ≤ D) :
    ∃ f : D →+ (⊤ : AddSubgroup A), Function.Injective f ∧ StarK p α 0 f ∧
      ∀ y : tupleSubgroup b, (f ⟨y, hBD y.2⟩ : A) = (g p C y : A) := by
  obtain ⟨N, hN⟩ := exists_pow_index p hB.primary hD hBD
  let g0 : tupleSubgroup b →+ (⊤ : AddSubgroup A) :=
    ((tupleSubgroup a).subtype.comp (g p C)).codRestrict ⊤ fun _ ↦ AddSubgroup.mem_top _
  have hg0 : Function.Injective g0 := fun x y hxy ↦
    C.iso.equiv.injective (Subtype.ext (congrArg Subtype.val hxy :))
  have hs : StarK p α N g0 := (Respects.congr fun _ ↦ rfl).1 (g_starK p C N)
  exact countdown p C hlong hD N _ hBD g0 hg0 hs hN

/-- **The odd long case, and with it the odd case of `(⇐)`, is done:** in the long case
`(𝓐, ā) ≤_{2α+1} (𝓑, b̄)`. For a challenge `d̄` and `D = ⟨b̄d̄⟩`, the countdown extends `g` to `D`
with `⋆_0` (`long_extension`), which is height preservation below `ωα` (`starK_zero`); then
`tuple_response`, `height_goal` and `OddSetup.bfRel_of_heightGoal`. -/
@[paper_claim "thm:bf/proof-odd-long/c35"]
theorem long_case_done [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hlong : OddLongCase p hA hB α) : BFRel (2 * α + 1) n a b := by
  refine (OddSetup.bf_odd_iff_forall_challenge α a b).2 fun m d ↦ ?_
  obtain ⟨f, hf, hstar, hext⟩ := long_extension p C hlong
    (tupleSubgroup_finite p hB.primary _) (tupleSubgroup_le_append_left b d)
  obtain ⟨c, -, -, C', hC'⟩ := tuple_response p C d f hf hext
  refine ⟨c, OddSetup.bfRel_of_heightGoal p hA hB C C' (height_goal p hA hB C' fun β hβ x ↦ ?_)⟩
  rw [hC']
  exact starK_zero p hstar β hβ x

/-- **The odd case of `(⇐)`:** for countable groups, conditions 1(a)–(e) give
`(𝓐, ā) ≤_{2α+1} (𝓑, b̄)`. By the three cases (`OddSetup.odd_cases`): the short case
(`OddSetup.short_case_answer`), the middle case (`middle_case_done`) and the long case
(`long_case_done`). -/
@[paper_claim "thm:bf/proof-odd-long/c35"]
theorem odd_case_done [Countable A] [Countable B] (hA : IsReducedPGroup p A)
    (hB : IsReducedPGroup p B) (h : AlgBFOddCond p hA hB α a b) : BFRel (2 * α + 1) n a b := by
  obtain ⟨C⟩ := h
  rcases (OddSetup.odd_cases p hA hB C).1 with hs | hm | hl
  · exact (OddSetup.bf_odd_iff_forall_challenge α a b).2 fun m d ↦
      OddSetup.short_case_answer p hA hB C hs d
  · exact middle_case_done p C hm
  · exact long_case_done p C hl

end OddLong

end RAPs.Paper.BF.OddRest
