/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.ExactStageTransfer
import RAPs.Paper.Claim
import Ulm.Theorem

/-!
# The paper, Sections 2 (end) and 3: height conditions, proper elements, Hill invariants

This file follows the paper from the proposition on the two forms of a height condition at the
end of Section 2 through Section 3 (proper elements, the modular law, adjoining a proper
element, the normalizing lemma, the Hill invariant, the correction lemma and the Ulm–Hill
transfer lemma). Each claim of the paper is a theorem tagged `@[paper_claim "<id>"]`.

## Standing assumptions

`p` is a prime and `A`, `B` are abelian groups (`variable`s below). The paper's `A` and `B`
are countable reduced abelian `p`-groups; almost nothing here needs that, so each theorem
assumes only what its proof uses, which makes it more general than the paper's statement:
`IsPrimaryPGroup p A` (every element has `p`-power order) appears where the paper uses that
elements have `p`-power order, and countability appears only in `invariants_le_aleph0` and
`ulm`. Heights are the Ulm library's `ulmHeight p x : WithTop Ordinal`, with `h(0) = ⊤`, and
`A_γ` is `ulmSubgroup p γ`, so `x ∈ A_γ ↔ γ ≤ h(x)` (`mem_ulmSubgroup_iff_le_ulmHeight`). The
filtered socle `P_β = A[p] ∩ A_β` is `pSocleAt p β`. As in the library, an isomorphism goes from
a subgroup `F ≤ B` to a subgroup `E ≤ A`, `g : F ≃+ E`; the paper's `λ` is written `θ`.

## Height conditions (end of Section 2)

An isomorphism `g : F → E` is height nondecreasing below `θ` if
`min (h x) θ ≤ min (h (g x)) θ` for all `x ∈ F` (`HeightNondecreasingBelow`), and height
preserving below `θ` if equality holds (`HeightPreservingBelow`). The proposition on the two
forms says that these are the same as `g(F ∩ B_γ) ⊆ E ∩ A_γ`, respectively
`g(F ∩ B_γ) = E ∩ A_γ`, for all `γ ≤ θ` (`heightForms`). The paper gives no proof; here it is
proved in general. The key remark (`min_le_min_iff_forall`) is that `min u θ ≤ min v θ` holds
exactly when every ordinal `γ ≤ θ` below `u` is below `v`, so the truncated comparison is the
conjunction of the membership comparisons at all `γ ≤ θ`. Part (1) follows at once
(`heightNondecreasingBelow_iff`); for part (2) the inclusion `⊇` is part (1) for `g⁻¹`
(`heightPreservingBelow_iff`). The statement is literally true: there is no exceptional case at
`0` or `∞`, since the truncation at `θ` absorbs `h(0) = ∞`.

`g` respects `[γ, δ)` (`Respects`) when it is height preserving below `γ` and height
nondecreasing below `δ`; by the proposition this is the filtration condition of
`respects_iff`, from which monotonicity in both ends is immediate (`Respects.mono`).

## Proper elements

`x` is proper with respect to `E` if no element of `x + E` is higher than `x` (the library's
`IsProper`; `isProper_iff_forall`). For `x` of height `β`, `x` is proper iff
`x ∉ E + A_{β+1}` (`isProper_iff_not_mem_sup`, Fuchs' criterion). One direction: an element of
`E + A_{β+1}` is `e + z`, so `x - e ∈ A_{β+1}` (`exists_sub_mem_of_mem_sup`) is higher than `x`
(`not_isProper_of_sub_mem`). The other: if `x` is not proper, some `x + e` is higher than `β`
(`exists_lt_ulmHeight_of_not_isProper`), hence lies in `A_{β+1}`, and `x` lies in
`E + A_{β+1}` (`mem_sup_of_lt_ulmHeight`).

The remark after the proposition: for `0 < n < p`, the multiple `n x` carries the same height
information as `x`. In a `p`-group, Bézout gives `n'` with `n' n x = x` and `n' n e = e`
(`exists_inv_mul_smul`); multiplying by `n` and by `n'` cannot lower heights, so
`h(n x) = h(x)` and `h(n x + e) = h(x + n' e)` (`ulmHeight_smul_eq`); properness of `x` bounds
`h(x + n' e)` by `h(x)` (`ulmHeight_add_zsmul_le`); so `n x` is proper when `x` is
(`isProper_zsmul`, summarized in `ulmHeight_zsmul_eq_and_isProper`).

## Adjoining a proper element

Dedekind's modular law `(K + H) ∩ L = (K ∩ L) + H` for `H ≤ L` is `modular_law`. Let `x` be
proper with respect to `E`, with `p x ∈ E` and `h(x) = γ`; write `⟨E, x⟩ = E ⊔ ℤ x`. For
`β ≤ γ`, `x ∈ A_β`, and the modular law gives `⟨E, x⟩ ∩ A_β = (E ∩ A_β) + ⟨x⟩`
(`adjoin_inf_of_le`). For `β > γ`, every element of `⟨E, x⟩` is `e + n x` with `0 ≤ n < p`
(`mem_adjoin_iff_of_smul_mem`); when `n ≠ 0`, `n x` is proper of height `γ`
(`isProper_zsmul_and_ulmHeight`), so `h(e + n x) ≤ γ < β` (`ulmHeight_add_zsmul_le_of_proper`);
hence `⟨E, x⟩ ∩ A_β = E ∩ A_β` (`adjoin_inf_of_lt`). Both halves together are
`proper_adjoin`. (The bound `h(e + n x) ≤ γ` is proved with the library's Bézout argument
modulo `p`, which needs `p x ∈ E` but not that `A` is a `p`-group.)

## The normalizing lemma

Let `F ≤ D ≤ B` with `F` finite and `D \ F` nonempty (`exists_normalized`). Take `d ∈ D \ F`.
Some power `p^j d` lies in `F`, since `p^k d = 0` (`exists_pow_smul_mem`); for the least such
`j`, `j ≥ 1` and `x' = p^(j-1) d` has `x' ∉ F` and `p x' ∈ F` (`least_pow_smul_mem`). The
coset `x' + F` is finite, so it has a proper representative `x = x' + b`
(`exists_add_isProper`), which still has `p x ∈ F` (`smul_add_mem`) and lies in `D \ F`
(`add_mem_diff`).

## The Hill invariant

The Hill invariant `H_β(A, E) = P_β / ((E + A_{β+1}) ∩ P_β)` is the library's `hillQuotient`,
with dimension `hillInvariant`. A nonzero class is represented by an element of order `p` and
height exactly `β` that is proper with respect to `E` (`hill_rep_of_ne_zero`), and relative to
the trivial subgroup the Hill invariant is the Ulm invariant `U_β(A) = P_β / P_{β+1}`
(`hill_bot`).

## The correction lemma

Let `E'_β = {e ∈ E ∩ A_β : p e ∈ A_{β+2}}` (the library's `kaplanskyStar p E β`). The lemma
(`correction`) says `dim U_β(A) = dim H_β(A, E) + dim (E'_β / (E ∩ A_{β+1}))`. Since
`P_{β+1} ≤ (E + A_{β+1}) ∩ P_β`, the Ulm invariant splits as the Hill invariant plus the
dimension of `((E + A_{β+1}) ∩ P_β) / P_{β+1}` (`ulm_eq_hill_add_occupied`), and
`E ∩ A_{β+1} ≤ E'_β` (`stageAt_succ_le_correctionNum`); so it suffices to identify the two
correction spaces (`correction_of_equiv`). Every `e ∈ E'_β` has a correction `t ∈ A_{β+1}` with
`p t = -p e` (`exists_correction`), and then `e + t ∈ (E + A_{β+1}) ∩ P_β`
(`add_correction_mem`). The map `ι(e) = (e + t) + P_{β+1}` is the library's `kaplanskyPreMap`
(which fixes `t` by choice); its value does not depend on `t` (`iota_well_defined`), it is
additive (`iota_add`), it is onto (`iota_onto`, through `mem_correctionNum_of_add` and
`iota_eq_of_add`), and its kernel is `E ∩ A_{β+1}` (`iota_eq_zero_iff`, `add_mem_succ_iff`,
`ker_iota`). So `ι` induces the required isomorphism (`iota_induces_equiv`).

## The Ulm–Hill transfer lemma

Let `E ≤ A`, `F ≤ B` be finite and `g : F → E` height preserving below `β + 2`. Then
`dim H_β(B, F) ≤ dim H_β(A, E) ↔ dim U_β(B) ≤ dim U_β(A)` (`hill_transfer`). By the correction
lemma it suffices that the two correction terms agree (`transfer_of_correction_eq`). The
height-forms proposition turns the hypothesis on `g` into `g(F ∩ B_γ) = E ∩ A_γ` for
`γ = β, β + 1, β + 2` (`image_eq_of_heightPreservingBelow`), so `g(F'_β) = E'_β`
(`image_correctionNum_eq`), and `g` carries the correction term of `F` onto that of `E`
(`correction_rank_eq`; the library's `kaplanskyDomain_rank_eq` for the stage
`stageOfHeightPreservingBelow`). The correction terms are finite (`correction_rank_lt_aleph0`),
and a finite cardinal cancels (`add_le_add_iff_of_finite`, `cancel_correction`). The paper
also uses that the invariants of countable groups are at most `ℵ₀` (`invariants_le_aleph0`),
but cancellation of a finite cardinal holds for all cardinals, so `hill_transfer` does not
assume `A` and `B` countable. Section 4 then opens with Ulm's theorem (`ulm`).

## Claims that Lean checks by a different argument
- `lemma:proper-adjoin/c06`: the paper bounds `h(e + n x) ≤ γ` by the properness of `n x`
  (the remark, `lemma:proper-adjoin/c05`, which needs `A` to be a `p`-group); Lean uses the
  library's `not_mem_succ_add_zsmul_of_proper` instead (Bézout modulo `p`, using `p x ∈ E`), so
  `lemma:proper-adjoin/c07` and `lemma:proper-adjoin/c01`, which are assembled from it the
  paper's way, rest on this route too.
- `def:hill/c04`: a heuristic preview (the transfer works below `β + 2` because the correction
  term sees `A_β`, `A_{β+1}`, `A_{β+2}`), tagged with its precise form, the transfer lemma
  `hill_transfer`.
- `lemma:hill-transfer/c01`: the paper cancels the finite correction term inside
  `ℕ ∪ {ℵ₀}`, using countability (`lemma:hill-transfer/c09`); Lean cancels it in all cardinals
  (`lemma:hill-transfer/c10`) and does not use countability or `lemma:hill-transfer/c09`.

## Claims of this part that Lean does not check

None: every claim of kind claim, case, appeal or conclusion in this slice is a tagged theorem
above. The four setup sentences `prop:proper/c02`, `prop:proper/c08`,
`lemma:proper-adjoin/c04` and `lemma:normalize/c02` (fixing an element or assuming the
negation for a contradiction) introduce no Lean object.
-/

open Cardinal

universe u

namespace RAPs.Paper.HillInvariants

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-! ### Auxiliary: truncated heights -/

section Auxiliary

/-- Comparing heights truncated at `θ` is the same as comparing them at every ordinal `γ ≤ θ`:
`min u θ ≤ min v θ` iff every `γ ≤ θ` with `γ ≤ u` has `γ ≤ v`. -/
theorem min_le_min_iff_forall (u v : WithTop Ordinal.{0}) (θ : Ordinal.{0}) :
    min u (θ : WithTop Ordinal.{0}) ≤ min v (θ : WithTop Ordinal.{0}) ↔
      ∀ γ : Ordinal.{0}, γ ≤ θ → (γ : WithTop Ordinal.{0}) ≤ u →
        (γ : WithTop Ordinal.{0}) ≤ v := by
  constructor
  · intro h γ hγθ hγu
    exact ((le_min hγu (WithTop.coe_le_coe.mpr hγθ)).trans h).trans (min_le_left _ _)
  · intro h
    have hne : min u (θ : WithTop Ordinal.{0}) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.mp hne
    have hμθ : (μ : WithTop Ordinal.{0}) ≤ θ := hμ ▸ min_le_right _ _
    have hμu : (μ : WithTop Ordinal.{0}) ≤ u := hμ ▸ min_le_left _ _
    rw [← hμ]
    exact le_min (h μ (WithTop.coe_le_coe.mp hμθ) hμu) hμθ

/-- An element of height exactly `β` lies in `A_β` and not in `A_{β+1}`. -/
theorem mem_and_not_mem_succ_of_ulmHeight_eq {x : A} {β : Ordinal.{0}}
    (h : ulmHeight p x = β) :
    x ∈ ulmSubgroup p β (G := A) ∧ x ∉ ulmSubgroup p (Order.succ β) (G := A) := by
  refine ⟨mem_ulmSubgroup_of_le_ulmHeight p x β h.ge, fun hs => ?_⟩
  have := coe_le_ulmHeight_of_mem p x _ hs
  rw [h] at this
  exact (Order.lt_succ β).not_ge (WithTop.coe_le_coe.mp this)

omit [Fact p.Prime] in
/-- Multiplying by an integer does not lower the height. -/
theorem ulmHeight_le_zsmul (k : ℤ) (y : A) : ulmHeight p y ≤ ulmHeight p (k • y) :=
  ulmHeight_le_of_mem_imp p _ _ fun γ h => (ulmSubgroup p γ).zsmul_mem h k

end Auxiliary

/-! ### Section 2: the two forms of a height condition -/

section HeightForms

variable {E : AddSubgroup A} {F : AddSubgroup B}

/-- `g : F → E` is *height nondecreasing below* `θ`: `min (h x) θ ≤ min (h (g x)) θ` for every
`x ∈ F`, heights computed in `B` and in `A`. (The paper writes `λ` for `θ`.) -/
def HeightNondecreasingBelow (g : F ≃+ E) (θ : Ordinal.{0}) : Prop :=
  ∀ x : F, min (ulmHeight p (x : B)) (θ : WithTop Ordinal.{0}) ≤
    min (ulmHeight p (g x : A)) (θ : WithTop Ordinal.{0})

/-- `g : F → E` is *height preserving below* `θ`: `min (h x) θ = min (h (g x)) θ` for every
`x ∈ F`. -/
def HeightPreservingBelow (g : F ≃+ E) (θ : Ordinal.{0}) : Prop :=
  ∀ x : F, min (ulmHeight p (x : B)) (θ : WithTop Ordinal.{0}) =
    min (ulmHeight p (g x : A)) (θ : WithTop Ordinal.{0})

/-- **Proposition (height forms), part (1).** An isomorphism `g : F → E` is height
nondecreasing below `θ` if and only if `g(F ∩ B_γ) ⊆ E ∩ A_γ` for every `γ ≤ θ`.

Each truncated comparison `min (h x) θ ≤ min (h (g x)) θ` unfolds to the memberships at the
ordinals `γ ≤ θ` (`min_le_min_iff_forall`, `mem_ulmSubgroup_iff_le_ulmHeight`). -/
@[paper_claim "prop:height-forms/c02"]
theorem heightNondecreasingBelow_iff (g : F ≃+ E) (θ : Ordinal.{0}) :
    HeightNondecreasingBelow p g θ ↔
      ∀ γ ≤ θ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} ⊆
        (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A) := by
  simp only [HeightNondecreasingBelow, min_le_min_iff_forall,
    ← mem_ulmSubgroup_iff_le_ulmHeight]
  constructor
  · rintro h γ hγ _ ⟨x, hx, rfl⟩
    exact ⟨(g x).2, h x γ hγ hx⟩
  · intro h x γ hγ hx
    exact (h γ hγ ⟨x, hx, rfl⟩).2

/-- **Proposition (height forms), part (2).** An isomorphism `g : F → E` is height preserving
below `θ` if and only if `g(F ∩ B_γ) = E ∩ A_γ` for every `γ ≤ θ`.

The inclusion `⊆` is part (1); the reverse inclusion is part (1) for `g⁻¹`, written out with
the surjectivity and injectivity of `g`. -/
@[paper_claim "prop:height-forms/c03"]
theorem heightPreservingBelow_iff (g : F ≃+ E) (θ : Ordinal.{0}) :
    HeightPreservingBelow p g θ ↔
      ∀ γ ≤ θ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} =
        (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A) := by
  constructor
  · intro h γ hγ
    apply Set.Subset.antisymm
    · exact (heightNondecreasingBelow_iff p g θ).1 (fun x => (h x).le) γ hγ
    · rintro y ⟨hyE, hyγ⟩
      refine ⟨g.symm ⟨y, hyE⟩, ?_, by simp⟩
      have hmin := (h (g.symm ⟨y, hyE⟩)).ge
      simp only [AddEquiv.apply_symm_apply] at hmin
      have hyγ' : (γ : WithTop Ordinal.{0}) ≤ ulmHeight p y :=
        (mem_ulmSubgroup_iff_le_ulmHeight p y γ).1 hyγ
      exact (mem_ulmSubgroup_iff_le_ulmHeight p _ γ).2
        ((min_le_min_iff_forall _ _ θ).1 hmin γ hγ hyγ')
  · intro h x
    apply le_antisymm
    · exact (heightNondecreasingBelow_iff p g θ).2 (fun γ hγ => (h γ hγ).subset) x
    · rw [min_le_min_iff_forall]
      intro γ hγ hgx
      rw [← mem_ulmSubgroup_iff_le_ulmHeight] at hgx ⊢
      obtain ⟨x', hx', hx'eq⟩ := (h γ hγ).symm.subset ⟨(g x).2, hgx⟩
      have : x' = x := g.injective (Subtype.ext hx'eq)
      exact this ▸ hx'

/-- **Proposition (height forms).** For an isomorphism `g : F → E` and an ordinal `θ`:
(1) `g` is height nondecreasing below `θ` iff `g(F ∩ B_γ) ⊆ E ∩ A_γ` for all `γ ≤ θ`, and
(2) `g` is height preserving below `θ` iff `g(F ∩ B_γ) = E ∩ A_γ` for all `γ ≤ θ`.

The paper states this without proof; it holds as stated, for any abelian groups `A`, `B` and
any ordinal `θ` (no boundary case is excluded: `h(0) = ∞` is handled by the truncation). The two
parts are `heightNondecreasingBelow_iff` and `heightPreservingBelow_iff`. -/
@[paper_claim "prop:height-forms/c01"]
theorem heightForms (g : F ≃+ E) (θ : Ordinal.{0}) :
    (HeightNondecreasingBelow p g θ ↔
      ∀ γ ≤ θ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} ⊆
        (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A)) ∧
    (HeightPreservingBelow p g θ ↔
      ∀ γ ≤ θ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} =
        (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A)) :=
  ⟨heightNondecreasingBelow_iff p g θ, heightPreservingBelow_iff p g θ⟩

/-- `g` *respects* the interval `[γ, δ)`: it is height preserving below `γ` and height
nondecreasing below `δ`. (The paper uses this for `γ ≤ δ`.) -/
@[paper_claim "prop:height-forms/c04"]
def Respects (g : F ≃+ E) (γ δ : Ordinal.{0}) : Prop :=
  HeightPreservingBelow p g γ ∧ HeightNondecreasingBelow p g δ

/-- By the height-forms proposition, `g` respects `[γ, δ)` iff `g(F ∩ B_β) = E ∩ A_β` for every
`β ≤ γ` and `g(F ∩ B_β) ⊆ E ∩ A_β` for every `β ≤ δ`. -/
@[paper_claim "prop:height-forms/c05"]
theorem respects_iff (g : F ≃+ E) (γ δ : Ordinal.{0}) :
    Respects p g γ δ ↔
      (∀ β ≤ γ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p β} =
        (E : Set A) ∩ (ulmSubgroup p β (G := A) : Set A)) ∧
      (∀ β ≤ δ, (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p β} ⊆
        (E : Set A) ∩ (ulmSubgroup p β (G := A) : Set A)) :=
  and_congr (heightPreservingBelow_iff p g γ) (heightNondecreasingBelow_iff p g δ)

/-- If `g` respects `[γ, δ)`, then it respects `[γ', δ')` whenever `γ' ≤ γ`, `δ' ≤ δ` and
`γ' ≤ δ'`. Immediate from the filtration form `respects_iff`; the hypothesis `γ' ≤ δ'` only
makes `[γ', δ')` an interval and is not used. -/
@[paper_claim "prop:height-forms/c06"]
theorem Respects.mono {g : F ≃+ E} {γ δ γ' δ' : Ordinal.{0}} (h : Respects p g γ δ)
    (hγ : γ' ≤ γ) (hδ : δ' ≤ δ) (_hγδ : γ' ≤ δ') : Respects p g γ' δ' := by
  rw [respects_iff] at h ⊢
  exact ⟨fun β hβ => h.1 β (hβ.trans hγ), fun β hβ => h.2 β (hβ.trans hδ)⟩

end HeightForms

/-! ### Section 3: proper elements -/

section Proper

variable (E : AddSubgroup A)

-- Definition (proper element): `x` is proper with respect to `E` when `h(x) ≥ h(x + e)` for
-- every `e ∈ E`. This is the Ulm library's `IsProper`.
attribute [paper_claim "def:proper/c01"] IsProper

omit [Fact p.Prime] in
/-- `x` is proper with respect to `E` iff `h(x + e) ≤ h(x)` for every `e ∈ E`: the library's
`IsProper`, quantified over the elements of `E` rather than over the subtype. -/
@[paper_claim "def:proper/c01"]
theorem isProper_iff_forall (x : A) :
    IsProper p E x ↔ ∀ e ∈ E, ulmHeight p (x + e) ≤ ulmHeight p x :=
  ⟨fun h e he => h ⟨e, he⟩, fun h e => h e e.2⟩

/-- **Proposition (proper elements).** Let `x ≠ 0` have height `h(x) = β`. Then `x` is proper
with respect to `E` iff `x ∉ E + A_{β+1}`.

This is the library's `isProper_iff_notMem_sup` (Fuchs' criterion). The hypothesis `x ≠ 0` is
not used: `h(x) = β` with `β` an ordinal already rules out `x = 0`, whose height is `∞`. -/
@[paper_claim "prop:proper/c01"]
theorem isProper_iff_not_mem_sup {x : A} (_hx0 : x ≠ 0) {β : Ordinal.{0}}
    (hxβ : ulmHeight p x = β) :
    IsProper p E x ↔ x ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A) :=
  isProper_iff_notMem_sup p E x β (mem_and_not_mem_succ_of_ulmHeight_eq p hxβ).1
    (mem_and_not_mem_succ_of_ulmHeight_eq p hxβ).2

omit [Fact p.Prime] in
/-- (`⇒` of the proposition.) If `x ∈ E + A_{β+1}`, write `x = e + z` with `e ∈ E` and
`z ∈ A_{β+1}`; then `x - e = z ∈ A_{β+1}`. -/
@[paper_claim "prop:proper/c03"]
theorem exists_sub_mem_of_mem_sup {x : A} {β : Ordinal.{0}}
    (hx : x ∈ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) :
    ∃ e ∈ E, x - e ∈ ulmSubgroup p (Order.succ β) (G := A) := by
  obtain ⟨e, he, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨e, he, by simpa using hz⟩

omit [Fact p.Prime] in
/-- (`⇒` of the proposition, continued.) If `h(x) = β`, `e ∈ E` and `x - e ∈ A_{β+1}`, then
`h(x - e) ≥ β + 1 > β = h(x)`, so `x` is not proper with respect to `E` (use `-e ∈ E`). -/
@[paper_claim "prop:proper/c04"]
theorem not_isProper_of_sub_mem {x e : A} {β : Ordinal.{0}} (hxβ : ulmHeight p x = β)
    (he : e ∈ E) (hxe : x - e ∈ ulmSubgroup p (Order.succ β) (G := A)) :
    ((Order.succ β : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x - e) ∧
      ulmHeight p x < ulmHeight p (x - e) ∧ ¬ IsProper p E x := by
  have h1 := coe_le_ulmHeight_of_mem p _ _ hxe
  have h2 : ulmHeight p x < ulmHeight p (x - e) :=
    hxβ ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Order.lt_succ β)) h1
  refine ⟨h1, h2, fun hprop => ?_⟩
  have := hprop ⟨-e, E.neg_mem he⟩
  rw [← sub_eq_add_neg] at this
  exact this.not_gt h2

omit [Fact p.Prime] in
/-- (`⇐` of the proposition.) If `h(x) = β` and `x` is not proper with respect to `E`, there
is `e ∈ E` with `β = h(x) < h(x + e)`. -/
@[paper_claim "prop:proper/c05"]
theorem exists_lt_ulmHeight_of_not_isProper {x : A} {β : Ordinal.{0}}
    (hxβ : ulmHeight p x = β) (hnp : ¬ IsProper p E x) :
    ∃ e ∈ E, (β : WithTop Ordinal.{0}) < ulmHeight p (x + e) := by
  simp only [IsProper, not_forall, not_le] at hnp
  obtain ⟨⟨e, he⟩, hlt⟩ := hnp
  exact ⟨e, he, hxβ ▸ hlt⟩

/-- (`⇐` of the proposition, continued.) If `e ∈ E` and `h(x + e) > β`, then
`x + e ∈ A_{β+1}`, so `x = -e + (x + e) ∈ E + A_{β+1}`. -/
@[paper_claim "prop:proper/c06"]
theorem mem_sup_of_lt_ulmHeight {x e : A} {β : Ordinal.{0}} (he : e ∈ E)
    (hlt : (β : WithTop Ordinal.{0}) < ulmHeight p (x + e)) :
    x + e ∈ ulmSubgroup p (Order.succ β) (G := A) ∧
      x ∈ E ⊔ ulmSubgroup p (Order.succ β) (G := A) := by
  have h1 := mem_ulmSubgroup_succ_of_lt_ulmHeight p (x + e) β hlt
  exact ⟨h1, AddSubgroup.mem_sup.mpr ⟨-e, E.neg_mem he, x + e, h1, by abel⟩⟩

omit [Fact p.Prime] in
/-- An integer `n` with `0 < n < p` is not divisible by `p`. -/
theorem not_dvd_of_pos_of_lt {n : ℤ} (hn0 : 0 < n) (hnp : n < p) : ¬ (p : ℤ) ∣ n := by
  rintro ⟨c, rfl⟩
  rcases le_or_gt c 0 with hc | hc
  · nlinarith
  · nlinarith

/-- (Remark after the proposition.) Let `0 < n < p` and `e ∈ A`. Since `x` and `e` have order a
power of `p`, there is an integer `n'` with `n' n x = x` and `n' n e = e`.

Bézout: `n` is prime to `p^k` for a `p^k` killing both `x` and `e`. -/
@[paper_claim "prop:proper/c09"]
theorem exists_inv_mul_smul (hprim : IsPrimaryPGroup p A) {n : ℤ} (hn0 : 0 < n)
    (hnp : n < p) (x e : A) :
    ∃ n' : ℤ, (n' * n) • x = x ∧ (n' * n) • e = e := by
  obtain ⟨k, hk⟩ := hprim x
  obtain ⟨l, hl⟩ := hprim e
  have hn := not_dvd_of_pos_of_lt p hn0 hnp
  have hcop : IsCoprime n ((p : ℤ) ^ (k + l)) := by
    refine (Int.isCoprime_iff_gcd_eq_one.mpr ?_).pow_right
    show n.natAbs.gcd p = 1
    rw [Nat.gcd_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (fun h ↦ hn (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 h)))
  obtain ⟨a, b, hab⟩ := hcop
  have key : ∀ y : A, ∀ m : ℕ, m ≤ k + l → p ^ m • y = 0 → (a * n) • y = y := by
    intro y m hm hy
    have hy' : ((p : ℤ) ^ (k + l)) • y = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
      rw [← Int.natCast_pow, natCast_zsmul, hr, pow_add, mul_comm, mul_smul, hy, smul_zero]
    have : a * n = 1 - b * (p : ℤ) ^ (k + l) := by linear_combination hab
    rw [this, sub_smul, one_smul, mul_smul, hy']
    simp
  exact ⟨a, key x k (by omega) hk, key e l (by omega) hl⟩

omit [Fact p.Prime] in
/-- (Remark after the proposition.) If `n' n x = x` and `n' n e = e`, then `h(n x) = h(x)` and
`h(n x + e) = h(x + n' e)`: `n x + e = n (x + n' e)` and `x + n' e = n' (n x + e)`, and
multiplying by an integer does not lower heights. -/
@[paper_claim "prop:proper/c10"]
theorem ulmHeight_smul_eq {n n' : ℤ} {x e : A} (hx : (n' * n) • x = x)
    (he : (n' * n) • e = e) :
    ulmHeight p (n • x) = ulmHeight p x ∧
      ulmHeight p (n • x + e) = ulmHeight p (x + n' • e) := by
  refine ⟨le_antisymm ?_ (ulmHeight_le_zsmul p n x), le_antisymm ?_ ?_⟩
  · calc ulmHeight p (n • x) ≤ ulmHeight p (n' • n • x) := ulmHeight_le_zsmul p n' _
      _ = ulmHeight p x := by rw [smul_smul, hx]
  · calc ulmHeight p (n • x + e) ≤ ulmHeight p (n' • (n • x + e)) := ulmHeight_le_zsmul p n' _
      _ = ulmHeight p (x + n' • e) := by rw [smul_add, smul_smul, hx]
  · calc ulmHeight p (x + n' • e) ≤ ulmHeight p (n • (x + n' • e)) := ulmHeight_le_zsmul p n _
      _ = ulmHeight p (n • x + e) := by rw [smul_add, smul_smul, mul_comm, he]

omit [Fact p.Prime] in
/-- (Remark after the proposition.) If `x` is proper with respect to `E`, then
`h(x + n' e) ≤ h(x)` for `e ∈ E`, since `n' e ∈ E`. -/
@[paper_claim "prop:proper/c11"]
theorem ulmHeight_add_zsmul_le {x e : A} (hx : IsProper p E x) (he : e ∈ E) (n' : ℤ) :
    ulmHeight p (x + n' • e) ≤ ulmHeight p x :=
  hx ⟨n' • e, E.zsmul_mem he n'⟩

/-- (Remark after the proposition.) For `0 < n < p`, `n x` is proper with respect to `E`
whenever `x` is: for `e ∈ E`, `h(n x + e) = h(x + n' e) ≤ h(x) = h(n x)`. -/
@[paper_claim "prop:proper/c12"]
theorem isProper_zsmul (hprim : IsPrimaryPGroup p A) {n : ℤ} (hn0 : 0 < n) (hnp : n < p)
    {x : A} (hx : IsProper p E x) : IsProper p E (n • x) := by
  rintro ⟨e, he⟩
  obtain ⟨n', hx', he'⟩ := exists_inv_mul_smul p hprim hn0 hnp x e
  obtain ⟨h1, h2⟩ := ulmHeight_smul_eq p hx' he'
  show ulmHeight p (n • x + e) ≤ ulmHeight p (n • x)
  rw [h2, h1]
  exact ulmHeight_add_zsmul_le p E hx he n'

/-- (Remark after the proposition.) For `0 < n < p`, adjoining `n x` instead of `x` gives the
same height information: `h(n x) = h(x)`, and `n x` is proper with respect to `E` whenever `x`
is. From `exists_inv_mul_smul`, `ulmHeight_smul_eq` and `isProper_zsmul`. -/
@[paper_claim "prop:proper/c07"]
theorem ulmHeight_zsmul_eq_and_isProper (hprim : IsPrimaryPGroup p A) {n : ℤ} (hn0 : 0 < n)
    (hnp : n < p) (x : A) :
    ulmHeight p (n • x) = ulmHeight p x ∧ (IsProper p E x → IsProper p E (n • x)) := by
  obtain ⟨n', hx', he'⟩ := exists_inv_mul_smul p hprim hn0 hnp x 0
  exact ⟨(ulmHeight_smul_eq p hx' he').1, isProper_zsmul p E hprim hn0 hnp⟩

end Proper

/-! ### Section 3: the modular law and adjoining a proper element -/

section Adjoin

/-- **Lemma (Dedekind's modular law).** For subgroups `H`, `K`, `L` of an abelian group with
`H ≤ L`: `(K + H) ∩ L = (K ∩ L) + H`. Mathlib's `sup_inf_assoc_of_le` (subgroups of an abelian
group form a modular lattice). -/
@[paper_claim "lemma:dedekind/c01"]
theorem modular_law {M : Type*} [AddCommGroup M] {H K L : AddSubgroup M} (hHL : H ≤ L) :
    (K ⊔ H) ⊓ L = (K ⊓ L) ⊔ H := by
  rw [sup_comm, sup_inf_assoc_of_le K hHL, sup_comm]

variable (E : AddSubgroup A)

/-- (Proper adjoin, `β ≤ γ`.) If `h(x) = γ` and `β ≤ γ`, then `x ∈ A_β`, so `⟨x⟩ ≤ A_β`, and the
modular law gives `⟨E, x⟩ ∩ A_β = (E ∩ A_β) + ⟨x⟩`. -/
@[paper_claim "lemma:proper-adjoin/c02"]
theorem adjoin_inf_of_le {x : A} {β γ : Ordinal.{0}} (hxγ : ulmHeight p x = γ) (hβ : β ≤ γ) :
    (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p β (G := A) =
      (E ⊓ ulmSubgroup p β (G := A)) ⊔ AddSubgroup.zmultiples x := by
  have hxβ : x ∈ ulmSubgroup p β (G := A) :=
    ulmSubgroup_antitone p hβ (mem_and_not_mem_succ_of_ulmHeight_eq p hxγ).1
  exact modular_law ((AddSubgroup.zmultiples_le (G := A)).mpr hxβ)

omit [Fact p.Prime] in
/-- (Proper adjoin, `β > γ`.) Since `p x ∈ E`, every element of `⟨E, x⟩` is `e + n x` with
`e ∈ E` and `0 ≤ n < p`: reduce the coefficient of `x` modulo `p`. -/
@[paper_claim "lemma:proper-adjoin/c03"]
theorem mem_adjoin_iff_of_smul_mem [NeZero p] {x : A} (hpx : p • x ∈ E) {z : A} :
    z ∈ E ⊔ AddSubgroup.zmultiples x ↔
      ∃ e ∈ E, ∃ n : ℤ, 0 ≤ n ∧ n < p ∧ z = e + n • x := by
  constructor
  · intro hz
    obtain ⟨e, he, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
    refine ⟨e + (m / p) • (p • x), E.add_mem he (E.zsmul_mem hpx _), m % p,
      Int.emod_nonneg _ hp0, Int.emod_lt_of_pos _ (by have := NeZero.pos p; omega), ?_⟩
    conv_lhs => rw [← Int.emod_add_mul_ediv m p]
    rw [add_smul, mul_comm (p : ℤ), mul_smul, natCast_zsmul]
    abel
  · rintro ⟨e, he, n, -, -, rfl⟩
    exact AddSubgroup.add_mem_sup he (AddSubgroup.zsmul_mem_zmultiples x n)

/-- (Proper adjoin, appeal to the remark.) If `x` is proper with respect to `E` with
`h(x) = γ` and `0 < n < p`, then `n x` is proper with respect to `E` and `h(n x) = γ`
(`ulmHeight_zsmul_eq_and_isProper`). -/
@[paper_claim "lemma:proper-adjoin/c05"]
theorem isProper_zsmul_and_ulmHeight (hprim : IsPrimaryPGroup p A) {x : A} {γ : Ordinal.{0}}
    (hx : IsProper p E x) (hxγ : ulmHeight p x = γ) {n : ℤ} (hn0 : 0 < n) (hnp : n < p) :
    IsProper p E (n • x) ∧ ulmHeight p (n • x) = γ :=
  ⟨(ulmHeight_zsmul_eq_and_isProper p E hprim hn0 hnp x).2 hx,
    (ulmHeight_zsmul_eq_and_isProper p E hprim hn0 hnp x).1.trans hxγ⟩

/-- (Proper adjoin, `β > γ`.) If `x` is proper with respect to `E`, `p x ∈ E`, `h(x) = γ < β`,
`e ∈ E` and `0 < n < p`, then `h(e + n x) ≤ γ < β`, so `e + n x ∉ A_β`.

The paper gets `h(e + n x) ≤ γ` from the properness of `n x` (`isProper_zsmul_and_ulmHeight`,
which uses that `A` is a `p`-group). The library's `not_mem_succ_add_zsmul_of_proper` proves it
without that hypothesis (Bézout modulo `p`, using `p x ∈ E`), so it is not assumed here. -/
@[paper_claim "lemma:proper-adjoin/c06"]
theorem ulmHeight_add_zsmul_le_of_proper {x : A} {γ β : Ordinal.{0}} (hx : IsProper p E x)
    (hpx : p • x ∈ E) (hxγ : ulmHeight p x = γ) (hγβ : γ < β) {e : A} (he : e ∈ E)
    {n : ℤ} (hn0 : 0 < n) (hnp : n < p) :
    ulmHeight p (e + n • x) ≤ γ ∧ e + n • x ∉ ulmSubgroup p β (G := A) := by
  have hγ := mem_and_not_mem_succ_of_ulmHeight_eq p hxγ
  have hns : e + n • x ∉ ulmSubgroup p (Order.succ γ) (G := A) :=
    not_mem_succ_add_zsmul_of_proper p hγ.1 hγ.2 hx hpx ⟨e, he⟩ n
      (not_dvd_of_pos_of_lt p hn0 hnp)
  exact ⟨ulmHeight_le_of_not_mem_succ p _ γ hns,
    fun hmem => hns (ulmSubgroup_antitone p (Order.succ_le_of_lt hγβ) hmem)⟩

/-- (Proper adjoin, `β > γ`, conclusion.) If `x` is proper with respect to `E`, `p x ∈ E` and
`h(x) = γ < β`, then `⟨E, x⟩ ∩ A_β = E ∩ A_β`: write an element as `e + n x` with `0 ≤ n < p`
(`mem_adjoin_iff_of_smul_mem`); `n ≠ 0` is impossible by `ulmHeight_add_zsmul_le_of_proper`. -/
@[paper_claim "lemma:proper-adjoin/c07"]
theorem adjoin_inf_of_lt {x : A} {β γ : Ordinal.{0}} (hx : IsProper p E x) (hpx : p • x ∈ E)
    (hxγ : ulmHeight p x = γ) (hγβ : γ < β) :
    (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p β (G := A) =
      E ⊓ ulmSubgroup p β (G := A) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
  rintro z ⟨hz, hzβ⟩
  obtain ⟨e, he, n, hn0, hnp, rfl⟩ := (mem_adjoin_iff_of_smul_mem p E hpx).1 hz
  rcases hn0.lt_or_eq with hn0 | rfl
  · exact absurd hzβ (ulmHeight_add_zsmul_le_of_proper p E hx hpx hxγ hγβ he hn0 hnp).2
  · simp only [zero_smul, add_zero] at hzβ ⊢
    exact ⟨he, hzβ⟩

/-- **Lemma (adjoining a proper element).** Let `x` be proper with respect to `E`, with
`p x ∈ E` and `h(x) = γ`. Then `⟨E, x⟩ ∩ A_β = (E ∩ A_β) + ⟨x⟩` for every `β ≤ γ`, and
`⟨E, x⟩ ∩ A_β = E ∩ A_β` for every `β > γ` (`adjoin_inf_of_le`, `adjoin_inf_of_lt`). The
subgroup `⟨E, x⟩` is `E ⊔ zmultiples x`. -/
@[paper_claim "lemma:proper-adjoin/c01"]
theorem proper_adjoin {x : A} {γ : Ordinal.{0}} (hx : IsProper p E x) (hpx : p • x ∈ E)
    (hxγ : ulmHeight p x = γ) :
    (∀ β ≤ γ, (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p β (G := A) =
      (E ⊓ ulmSubgroup p β (G := A)) ⊔ AddSubgroup.zmultiples x) ∧
    (∀ β, γ < β → (E ⊔ AddSubgroup.zmultiples x) ⊓ ulmSubgroup p β (G := A) =
      E ⊓ ulmSubgroup p β (G := A)) :=
  ⟨fun _ hβ => adjoin_inf_of_le p E hxγ hβ, fun _ hγβ => adjoin_inf_of_lt p E hx hpx hxγ hγβ⟩

end Adjoin

/-! ### Section 3: the normalizing lemma -/

section Normalize

variable {F : AddSubgroup B}

omit [Fact p.Prime] in
/-- (Normalizing lemma.) Since `p^k d = 0 ∈ F` for some `k`, some `0 ≤ j ≤ k` has
`p^j d ∈ F`. -/
@[paper_claim "lemma:normalize/c03"]
theorem exists_pow_smul_mem (hprim : IsPrimaryPGroup p B) (d : B) :
    ∃ k : ℕ, p ^ k • d = 0 ∧ ∃ j ≤ k, p ^ j • d ∈ F := by
  obtain ⟨k, hk⟩ := hprim d
  exact ⟨k, hk, k, le_rfl, hk ▸ F.zero_mem⟩

omit [Fact p.Prime] in
/-- (Normalizing lemma.) If `d ∉ F` and `j` is least with `p^j d ∈ F`, then `j ≥ 1`, and
`x' = p^(j-1) d` has `x' ∉ F` and `p x' ∈ F`. -/
@[paper_claim "lemma:normalize/c04"]
theorem least_pow_smul_mem {d : B} (hdF : d ∉ F) {j : ℕ} (hj : p ^ j • d ∈ F)
    (hmin : ∀ i < j, p ^ i • d ∉ F) :
    1 ≤ j ∧ p ^ (j - 1) • d ∉ F ∧ p • (p ^ (j - 1) • d) ∈ F := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hdF (by simpa using hj)
  refine ⟨Nat.one_le_iff_ne_zero.mpr hj0, hmin _ (by omega), ?_⟩
  rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)]
  exact hj

omit [Fact p.Prime] in
/-- (Normalizing lemma.) Since `F` is finite, so is the coset `x' + F`, and some `x = x' + b`
with `b ∈ F` has `h(x) ≥ h(x + b')` for every `b' ∈ F`: `x` is proper with respect to `F`.
The library's `exists_kaplanskyNormalized` (a representative of maximal height). -/
@[paper_claim "lemma:normalize/c05"]
theorem exists_add_isProper (hF : (F : Set B).Finite) (x' : B) :
    ∃ b ∈ F, IsProper p F (x' + b) := by
  obtain ⟨x, hxF, hxp, -⟩ := exists_kaplanskyNormalized p hF x'
  exact ⟨x - x', hxF, by simpa using hxp⟩

omit [Fact p.Prime] in
/-- (Normalizing lemma.) If `p x' ∈ F` and `b ∈ F`, then `p (x' + b) = p x' + p b ∈ F`. -/
@[paper_claim "lemma:normalize/c06"]
theorem smul_add_mem {x' b : B} (hpx' : p • x' ∈ F) (hb : b ∈ F) : p • (x' + b) ∈ F := by
  rw [smul_add]
  exact F.add_mem hpx' (F.nsmul_mem hb p)

/-- (Normalizing lemma.) If `x' ∈ D \ F` and `b ∈ F ≤ D`, then `x' + b ∈ D \ F`. -/
@[paper_claim "lemma:normalize/c07"]
theorem add_mem_diff {D : AddSubgroup B} (hFD : F ≤ D) {x' b : B}
    (hx' : x' ∈ (D : Set B) \ F) (hb : b ∈ F) : x' + b ∈ (D : Set B) \ F :=
  ⟨D.add_mem hx'.1 (hFD hb), fun h => hx'.2 (by simpa using F.sub_mem h hb)⟩

omit [Fact p.Prime] in
/-- **Lemma (normalizing).** Let `F ≤ D` be subgroups of `B` with `F` finite. If `D \ F` is
nonempty, there is `x ∈ D \ F` with (i) `p x ∈ F` and (ii) `x` proper with respect to `F`.

As in the paper: take `d ∈ D \ F`, the least `j` with `p^j d ∈ F` (`Nat.find`), so
`x' = p^(j-1) d` meets (i) (`least_pow_smul_mem`); then move `x'` inside `x' + F` to a proper
representative (`exists_add_isProper`, `smul_add_mem`, `add_mem_diff`). -/
@[paper_claim "lemma:normalize/c01"]
theorem exists_normalized (hprim : IsPrimaryPGroup p B) {D : AddSubgroup B} (hFD : F ≤ D)
    (hF : (F : Set B).Finite) (hne : ((D : Set B) \ F).Nonempty) :
    ∃ x ∈ (D : Set B) \ F, p • x ∈ F ∧ IsProper p F x := by
  classical
  obtain ⟨d, hdD, hdF⟩ := hne
  have hex : ∃ j, p ^ j • d ∈ F := by
    obtain ⟨_, _, j, _, hj⟩ := exists_pow_smul_mem p (F := F) hprim d
    exact ⟨j, hj⟩
  obtain ⟨-, hx'F, hpx'⟩ := least_pow_smul_mem p hdF (Nat.find_spec hex)
    (fun i hi => Nat.find_min hex hi)
  set x' := p ^ (Nat.find hex - 1) • d
  have hx' : x' ∈ (D : Set B) \ F := ⟨D.nsmul_mem hdD _, hx'F⟩
  obtain ⟨b, hb, hprop⟩ := exists_add_isProper p hF x'
  exact ⟨x' + b, add_mem_diff hFD hx' hb, smul_add_mem p hpx' hb, hprop⟩

end Normalize

/-! ### Section 3: the Hill invariant -/

section Hill

variable (E : AddSubgroup A)

-- Definition (Hill invariant): `H_β(A, E) = P_β / ((E + A_{β+1}) ∩ P_β)` is the library's
-- `hillQuotient`, and its dimension over `ℤ/p` is `hillInvariant`.
attribute [paper_claim "def:hill/c01"] hillQuotient hillInvariant

/-- A nonzero class `[x]` of `H_β(A, E)` has `x ∈ P_β` and `x ∉ E + A_{β+1}`, so `x` has height
exactly `β`, order `p`, and is proper with respect to `E` (Fuchs' criterion,
`isProper_iff_notMem_sup`). -/
@[paper_claim "def:hill/c02"]
theorem hill_rep_of_ne_zero (β : Ordinal.{0}) (v : pSocleAt p β (G := A))
    (hv : (Submodule.Quotient.mk v : hillQuotient p E β) ≠ 0) :
    (v : A) ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A) ∧
      ulmHeight p (v : A) = β ∧ addOrderOf (v : A) = p ∧ IsProper p E (v : A) := by
  have hnot : (v : A) ∉ E ⊔ ulmSubgroup p (Order.succ β) (G := A) := fun h =>
    hv ((Submodule.Quotient.mk_eq_zero _).2 (show (v : A) ∈ pSocleAt p β ⊓
      (E ⊔ ulmSubgroup p (Order.succ β)) from ⟨v.2, h⟩))
  have hvs : (v : A) ∉ ulmSubgroup p (Order.succ β) (G := A) :=
    fun h => hnot (AddSubgroup.mem_sup_right h)
  have hvβ : (v : A) ∈ ulmSubgroup p β (G := A) := ((mem_pSocleAt p β _).1 v.2).2
  refine ⟨hnot, ulmHeight_eq_of_mem_not_mem_succ p _ β hvβ hvs,
    addOrderOf_eq_prime ((mem_pSocleAt p β _).1 v.2).1
      (fun h => hnot (h ▸ zero_mem _)),
    (isProper_iff_notMem_sup p E _ β hvβ hvs).2 hnot⟩

/-- The Hill invariant relative to the trivial subgroup is the Ulm invariant:
`A_{β+1} ∩ P_β = P_{β+1}`, so `H_β(A, 0) = P_β / P_{β+1} = U_β(A)`. The dimension statement is
the library's `hillInvariant_bot`. -/
@[paper_claim "def:hill/c03"]
theorem hill_bot (β : Ordinal.{0}) :
    ulmSubgroup p (Order.succ β) (G := A) ⊓ pSocleAt p β = pSocleAt p (Order.succ β) ∧
      hillInvariant p (⊥ : AddSubgroup A) β = ulmInvariant p β (G := A) := by
  refine ⟨?_, hillInvariant_bot p β⟩
  ext x
  simp only [AddSubgroup.mem_inf, mem_pSocleAt]
  exact ⟨fun h => ⟨h.2.1, h.1⟩,
    fun h => ⟨h.2, h.1, ulmSubgroup_antitone p (Order.le_succ β) h.2⟩⟩

end Hill

/-! ### Section 3: the correction lemma

The correction term is `E'_β / (E ∩ A_{β+1})` with `E'_β = {e ∈ E ∩ A_β : p e ∈ A_{β+2}}`. In
the library `E'_β` is `kaplanskyStar p E β`, `E ∩ A_{β+1}` is `stageAt p E (β+1)` (inside
`E'_β` it is `stageAtSuccInStar`), and the quotient is `kaplanskyDomainQuotient p E β`. The
paper's map `ι` is the library's `kaplanskyPreMap`; the library picks the correction by choice,
as `y ∈ A_{β+1}` with `p y = p e`, so the paper's `t` is `-y`. -/

section Correction

variable (E : AddSubgroup A) (β : Ordinal.{0})

/-- (Correction lemma.) Since `P_{β+1} ≤ (E + A_{β+1}) ∩ P_β ≤ P_β`,
`dim U_β(A) = dim H_β(A, E) + dim ((E + A_{β+1}) ∩ P_β) / P_{β+1}`. The library's
`relativeUlmInvariant_add_occupiedInvariant`; `relativeOccupiedSubmodule p E β` is the image of
`(E + A_{β+1}) ∩ P_β` in `P_β / P_{β+1}`. -/
@[paper_claim "lemma:correction/c02"]
theorem ulm_eq_hill_add_occupied :
    ulmDenSubmodule p β ≤ hillSubmodule p E β ∧
      ulmInvariant p β (G := A) =
        hillInvariant p E β + Module.rank (ZMod p) (relativeOccupiedSubmodule p E β) :=
  ⟨ulmDenSubmodule_le_hillSubmodule p E β, (relativeUlmInvariant_add_occupiedInvariant p E β).symm⟩

omit [Fact p.Prime] in
/-- (Correction lemma.) `E ∩ A_{β+1} ≤ E'_β`, since `p A_{β+1} = A_{β+2}`. The library's
`stageAt_succ_le_kaplanskyStar`. -/
@[paper_claim "lemma:correction/c03"]
theorem stageAt_succ_le_correctionNum :
    E ⊓ ulmSubgroup p (Order.succ β) (G := A) ≤ kaplanskyStar p E β :=
  stageAt_succ_le_kaplanskyStar p E β

omit [Fact p.Prime] in
/-- (Correction lemma.) For `e ∈ E'_β`, since `p e ∈ A_{β+2} = p A_{β+1}`, there is
`t ∈ A_{β+1}` with `p t = -p e`. (The library's `exists_kaplanskyCorrection` gives `y` with
`p y = p e`; take `t = -y`.) -/
@[paper_claim "lemma:correction/c05"]
theorem exists_correction {e : A} (he : e ∈ kaplanskyStar p E β) :
    ∃ t ∈ ulmSubgroup p (Order.succ β) (G := A), p • t = -(p • e) := by
  obtain ⟨y, hy, hpy⟩ := exists_kaplanskyCorrection p E β ⟨e, he⟩
  exact ⟨-y, (ulmSubgroup p _).neg_mem hy, by rw [smul_neg, hpy]⟩

omit [Fact p.Prime] in
/-- (Correction lemma.) If `e ∈ E'_β`, `t ∈ A_{β+1}` and `p t = -p e`, then `e + t ∈ A_β` and
`p (e + t) = 0`, so `e + t ∈ (E + A_{β+1}) ∩ P_β`. -/
@[paper_claim "lemma:correction/c06"]
theorem add_correction_mem {e t : A} (he : e ∈ kaplanskyStar p E β)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt : p • t = -(p • e)) :
    e + t ∈ ulmSubgroup p β (G := A) ∧ p • (e + t) = 0 ∧
      e + t ∈ (E ⊔ ulmSubgroup p (Order.succ β) (G := A)) ⊓ pSocleAt p β := by
  obtain ⟨heE, heβ, -⟩ := he
  have h1 : e + t ∈ ulmSubgroup p β (G := A) :=
    (ulmSubgroup p β).add_mem heβ (ulmSubgroup_antitone p (Order.le_succ β) ht)
  have h2 : p • (e + t) = 0 := by rw [smul_add, hpt, add_neg_cancel]
  exact ⟨h1, h2, AddSubgroup.add_mem_sup heE ht, (mem_pSocleAt p β _).2 ⟨h2, h1⟩⟩

omit [Fact p.Prime] in
/-- The element `e + t` of `P_β`, for `e ∈ E'_β` and a correction `t` (`add_correction_mem`). -/
def correctedRep {e t : A} (he : e ∈ kaplanskyStar p E β)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt : p • t = -(p • e)) :
    pSocleAt p β (G := A) :=
  ⟨e + t, (add_correction_mem p E β he ht hpt).2.2.2⟩

-- Setup of the correction lemma: the map `ι(e) = (e + t) + P_{β+1}` on `E'_β`. It is the
-- library's `kaplanskyPreMap`, built from a chosen correction (`kaplanskyCorrection`).
attribute [paper_claim "lemma:correction/c07"] kaplanskyPreMap

/-- Two corrections give the same class: if `t, t' ∈ A_{β+1}` both have `p t = p t' = -p e`,
then `t - t' ∈ P_{β+1}`, and `e + t`, `e + t'` have the same class in `P_β / P_{β+1}`. -/
theorem mk_correctedRep_eq {e t t' : A} (he : e ∈ kaplanskyStar p E β)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt : p • t = -(p • e))
    (ht' : t' ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt' : p • t' = -(p • e)) :
    t - t' ∈ pSocleAt p (Order.succ β) (G := A) ∧
      (ulmDenSubmodule p β).mkQ (correctedRep p E β he ht hpt) =
        (ulmDenSubmodule p β).mkQ (correctedRep p E β he ht' hpt') := by
  have hdiff : t - t' ∈ pSocleAt p (Order.succ β) (G := A) :=
    (mem_pSocleAt p _ _).2 ⟨by rw [smul_sub, hpt, hpt', sub_self], (ulmSubgroup p _).sub_mem ht ht'⟩
  refine ⟨hdiff, (Submodule.Quotient.eq _).2 ?_⟩
  change ((e + t) - (e + t') : A) ∈ pSocleAt p (Order.succ β) (G := A)
  rwa [add_sub_add_left_eq_sub]

/-- (Correction lemma.) `ι` is well defined: if `t, t' ∈ A_{β+1}` both have `p t = p t' = -p e`,
then `t - t' ∈ P_{β+1}`, so the class of `e + t` does not depend on `t`; in particular the
library's `ι(e)`, built from a correction fixed by choice, is the class of `e + t` for every
correction `t`. -/
@[paper_claim "lemma:correction/c08"]
theorem iota_well_defined {e t t' : A} (he : e ∈ kaplanskyStar p E β)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt : p • t = -(p • e))
    (ht' : t' ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt' : p • t' = -(p • e)) :
    t - t' ∈ pSocleAt p (Order.succ β) (G := A) ∧
      (ulmDenSubmodule p β).mkQ (correctedRep p E β he ht hpt) =
        (ulmDenSubmodule p β).mkQ (correctedRep p E β he ht' hpt') ∧
      kaplanskyPreMap p E β ⟨e, he⟩ =
        (ulmDenSubmodule p β).mkQ (correctedRep p E β he ht hpt) := by
  refine ⟨(mk_correctedRep_eq p E β he ht hpt ht' hpt').1,
    (mk_correctedRep_eq p E β he ht hpt ht' hpt').2, ?_⟩
  have hy := kaplanskyCorrection_mem p E β ⟨e, he⟩
  have hpy := kaplanskyCorrection_smul p E β ⟨e, he⟩
  have hny : -kaplanskyCorrection p E β ⟨e, he⟩ ∈ ulmSubgroup p (Order.succ β) (G := A) :=
    (ulmSubgroup p _).neg_mem hy
  have hpny : p • -kaplanskyCorrection p E β ⟨e, he⟩ = -(p • e) := by rw [smul_neg, hpy]
  have hrep : kaplanskySocleRep p E β ⟨e, he⟩ = correctedRep p E β he hny hpny :=
    Subtype.ext (sub_eq_add_neg _ _)
  change (ulmDenSubmodule p β).mkQ (kaplanskySocleRep p E β ⟨e, he⟩) = _
  rw [hrep]
  exact (mk_correctedRep_eq p E β he hny hpny ht hpt).2

/-- (Correction lemma.) `ι` is a homomorphism: for `e₁, e₂ ∈ E'_β` with corrections `t₁, t₂`,
`p (t₁ + t₂) = -p (e₁ + e₂)`, so `t₁ + t₂` is a correction of `e₁ + e₂` and
`ι(e₁ + e₂) = [(e₁ + t₁) + (e₂ + t₂)] = ι(e₁) + ι(e₂)` (computed through
`iota_well_defined`). -/
@[paper_claim "lemma:correction/c09"]
theorem iota_add {e₁ e₂ t₁ t₂ : A} (he₁ : e₁ ∈ kaplanskyStar p E β)
    (he₂ : e₂ ∈ kaplanskyStar p E β)
    (ht₁ : t₁ ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt₁ : p • t₁ = -(p • e₁))
    (ht₂ : t₂ ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt₂ : p • t₂ = -(p • e₂)) :
    p • (t₁ + t₂) = -(p • (e₁ + e₂)) ∧
      kaplanskyPreMap p E β ⟨e₁ + e₂, (kaplanskyStar p E β).add_mem he₁ he₂⟩ =
        kaplanskyPreMap p E β ⟨e₁, he₁⟩ + kaplanskyPreMap p E β ⟨e₂, he₂⟩ := by
  have hpt : p • (t₁ + t₂) = -(p • (e₁ + e₂)) := by rw [smul_add, smul_add, hpt₁, hpt₂, neg_add]
  refine ⟨hpt, ?_⟩
  rw [(iota_well_defined p E β _ ((ulmSubgroup p _).add_mem ht₁ ht₂) hpt
      ((ulmSubgroup p _).add_mem ht₁ ht₂) hpt).2.2,
    (iota_well_defined p E β he₁ ht₁ hpt₁ ht₁ hpt₁).2.2,
    (iota_well_defined p E β he₂ ht₂ hpt₂ ht₂ hpt₂).2.2, ← map_add]
  congr 1
  exact Subtype.ext (by simp only [correctedRep, AddSubgroup.coe_add]; abel)

omit [Fact p.Prime] in
/-- (Correction lemma, surjectivity.) If `u ∈ P_β` is `e + t` with `e ∈ E` and `t ∈ A_{β+1}`,
then `e = u - t ∈ E ∩ A_β` and `p e = -p t ∈ p A_{β+1} = A_{β+2}`, so `e ∈ E'_β`. -/
@[paper_claim "lemma:correction/c11"]
theorem mem_correctionNum_of_add {u e t : A} (hu : u ∈ pSocleAt p β (G := A)) (heE : e ∈ E)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (heu : e + t = u) :
    e ∈ kaplanskyStar p E β := by
  have hu' := (mem_pSocleAt p β u).1 hu
  have he_eq : e = u - t := by rw [← heu, add_sub_cancel_right]
  refine ⟨heE, he_eq ▸ (ulmSubgroup p β).sub_mem hu'.2
    (ulmSubgroup_antitone p (Order.le_succ β) ht), ?_⟩
  have : p • e = -(p • t) := by rw [he_eq, smul_sub, hu'.1, zero_sub]
  rw [this, ulmSubgroup_succ p (Order.succ β)]
  exact (pImage p _).neg_mem ⟨t, ht, rfl⟩

/-- (Correction lemma, surjectivity.) In the situation of `mem_correctionNum_of_add`, `p t = -p e`
(as `p u = 0`), so `ι(e) = (e + t) + P_{β+1} = u + P_{β+1}` (`iota_well_defined`). -/
@[paper_claim "lemma:correction/c12"]
theorem iota_eq_of_add {e t : A} (u : pSocleAt p β (G := A)) (heE : e ∈ E)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (heu : e + t = u) :
    kaplanskyPreMap p E β ⟨e, mem_correctionNum_of_add p E β u.2 heE ht heu⟩ =
      (ulmDenSubmodule p β).mkQ u := by
  have hpt : p • t = -(p • e) := by
    have hpu : p • (u : A) = 0 := ((mem_pSocleAt p β _).1 u.2).1
    rw [← heu, smul_add] at hpu
    exact eq_neg_of_add_eq_zero_right hpu
  rw [(iota_well_defined p E β (mem_correctionNum_of_add p E β u.2 heE ht heu) ht hpt ht
    hpt).2.2]
  congr 1
  exact Subtype.ext heu

/-- (Correction lemma.) `ι` maps onto `((E + A_{β+1}) ∩ P_β) / P_{β+1}`: every `u ∈ P_β` with
`u ∈ E + A_{β+1}` is `e + t` with `e ∈ E`, `t ∈ A_{β+1}`, and then `e ∈ E'_β` with
`ι(e) = u + P_{β+1}` (`mem_correctionNum_of_add`, `iota_eq_of_add`). -/
@[paper_claim "lemma:correction/c10"]
theorem iota_onto (u : pSocleAt p β (G := A))
    (hu : (u : A) ∈ E ⊔ ulmSubgroup p (Order.succ β) (G := A)) :
    ∃ e : kaplanskyStar p E β, kaplanskyPreMap p E β e = (ulmDenSubmodule p β).mkQ u := by
  obtain ⟨e, heE, t, ht, heu⟩ := AddSubgroup.mem_sup.mp hu
  exact ⟨_, iota_eq_of_add p E β u heE ht heu⟩

omit [Fact p.Prime] in
/-- (Correction lemma, kernel.) Since `t ∈ A_{β+1}`, `e + t ∈ A_{β+1}` iff `e ∈ A_{β+1}`. -/
@[paper_claim "lemma:correction/c14"]
theorem add_mem_succ_iff {e t : A} (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) :
    e + t ∈ ulmSubgroup p (Order.succ β) (G := A) ↔ e ∈ ulmSubgroup p (Order.succ β) (G := A) :=
  (ulmSubgroup p _).add_mem_cancel_right ht

/-- (Correction lemma, kernel.) Since `e + t ∈ P_β`, `ι(e)` is the zero class iff
`e + t ∈ A_{β+1}`. -/
@[paper_claim "lemma:correction/c13"]
theorem iota_eq_zero_iff {e t : A} (he : e ∈ kaplanskyStar p E β)
    (ht : t ∈ ulmSubgroup p (Order.succ β) (G := A)) (hpt : p • t = -(p • e)) :
    kaplanskyPreMap p E β ⟨e, he⟩ = 0 ↔ e + t ∈ ulmSubgroup p (Order.succ β) (G := A) := by
  rw [(iota_well_defined p E β he ht hpt ht hpt).2.2, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change e + t ∈ pSocleAt p (Order.succ β) (G := A) ↔ _
  rw [mem_pSocleAt]
  exact and_iff_right (add_correction_mem p E β he ht hpt).2.1

/-- (Correction lemma, kernel.) `ker ι = E ∩ A_{β+1}` (as a subgroup of `E'_β`): combine
`iota_eq_zero_iff` with `add_mem_succ_iff`. -/
@[paper_claim "lemma:correction/c13"]
theorem ker_iota :
    (kaplanskyPreMap p E β).ker = stageAtSuccInStar p E β := by
  ext ⟨e, he⟩
  obtain ⟨t, ht, hpt⟩ := exists_correction p E β he
  rw [AddMonoidHom.mem_ker, iota_eq_zero_iff p E β he ht hpt, add_mem_succ_iff p β ht]
  change _ ↔ e ∈ E ⊓ ulmSubgroup p (Order.succ β) (G := A)
  exact ⟨fun h => ⟨he.1, h⟩, fun h => h.2⟩

/-- The isomorphism `E'_β / (E ∩ A_{β+1}) ≅ ((E + A_{β+1}) ∩ P_β) / P_{β+1}` induced by `ι`, as
in the paper: the map induced by `ι` on `E'_β / (E ∩ A_{β+1})` (the library's `kaplanskyMap`) is
injective because `ker ι = E ∩ A_{β+1}` (`ker_iota`), and its image is the occupied part
because `ι` is onto it (`iota_onto`) and `ι(e)` is the class of `e + t ∈ (E + A_{β+1}) ∩ P_β`
(`iota_well_defined`, `add_correction_mem`). -/
theorem correction_equiv :
    Nonempty (kaplanskyDomainQuotient p E β ≃ₗ[ZMod p] relativeOccupiedSubmodule p E β) := by
  have hinj : Function.Injective (kaplanskyMap p E β) := by
    rw [injective_iff_map_eq_zero]
    refine fun q => Quotient.inductionOn' q fun a ha => ?_
    have hker : a ∈ (kaplanskyPreMap p E β).ker := ha
    rw [ker_iota] at hker
    exact (QuotientAddGroup.eq_zero_iff a).2 hker
  have hrange : LinearMap.range (kaplanskyLinearMap p E β (kaplanskyMap p E β)) =
      relativeOccupiedSubmodule p E β := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        obtain ⟨t, ht, hpt⟩ := exists_correction p E β a.2
        refine Submodule.mem_map.2 ⟨correctedRep p E β a.2 ht hpt, ?_, ?_⟩
        · show ((correctedRep p E β a.2 ht hpt : pSocleAt p β (G := A)) : A) ∈
            pSocleAt p β ⊓ (E ⊔ ulmSubgroup p (Order.succ β))
          exact ⟨(correctedRep p E β a.2 ht hpt).2,
            (add_correction_mem p E β a.2 ht hpt).2.2.1⟩
        · exact ((iota_well_defined p E β a.2 ht hpt ht hpt).2.2).symm
    · intro hz
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hz
      have hv' : (v : A) ∈ pSocleAt p β ⊓ (E ⊔ ulmSubgroup p (Order.succ β)) := hv
      obtain ⟨e, he⟩ := iota_onto p E β v hv'.2
      exact ⟨QuotientAddGroup.mk e, he⟩
  exact ⟨(LinearEquiv.ofInjective (kaplanskyLinearMap p E β (kaplanskyMap p E β)) hinj).trans
    (LinearEquiv.ofEq _ _ hrange)⟩

/-- (Correction lemma.) It suffices to show
`((E + A_{β+1}) ∩ P_β) / P_{β+1} ≅ E'_β / (E ∩ A_{β+1})`: such an isomorphism turns
`ulm_eq_hill_add_occupied` into the dimension formula. -/
@[paper_claim "lemma:correction/c04"]
theorem correction_of_equiv
    (h : Nonempty (kaplanskyDomainQuotient p E β ≃ₗ[ZMod p] relativeOccupiedSubmodule p E β)) :
    ulmInvariant p β (G := A) =
      hillInvariant p E β + Module.rank (ZMod p) (kaplanskyDomainQuotient p E β) := by
  rw [(ulm_eq_hill_add_occupied p E β).2, h.some.rank_eq]

/-- (Correction lemma.) `ι` induces an isomorphism
`E'_β / (E ∩ A_{β+1}) ≅ ((E + A_{β+1}) ∩ P_β) / P_{β+1}` (`correction_equiv`), and the dimension
formula follows (`correction_of_equiv`). -/
@[paper_claim "lemma:correction/c15"]
theorem iota_induces_equiv :
    Nonempty (kaplanskyDomainQuotient p E β ≃ₗ[ZMod p] relativeOccupiedSubmodule p E β) ∧
      ulmInvariant p β (G := A) =
        hillInvariant p E β + Module.rank (ZMod p) (kaplanskyDomainQuotient p E β) :=
  ⟨correction_equiv p E β, correction_of_equiv p E β (correction_equiv p E β)⟩

/-- **Lemma (correction).** For a subgroup `E ≤ A` and every `β`,
`dim U_β(A) = dim H_β(A, E) + dim (E'_β / (E ∩ A_{β+1}))`, where
`E'_β = {e ∈ E ∩ A_β : p e ∈ A_{β+2}}` (`kaplanskyStar p E β`). From `iota_induces_equiv`. -/
@[paper_claim "lemma:correction/c01"]
theorem correction :
    ulmInvariant p β (G := A) =
      hillInvariant p E β + Module.rank (ZMod p) (kaplanskyDomainQuotient p E β) :=
  (iota_induces_equiv p E β).2

end Correction

/-! ### Section 3: the Ulm–Hill transfer lemma -/

section Transfer

variable {E : AddSubgroup A} {F : AddSubgroup B}

omit [Fact p.Prime] in
/-- If `g(F ∩ B_γ) = E ∩ A_γ`, then `x ∈ B_γ ↔ g x ∈ A_γ` for every `x ∈ F`. -/
theorem mem_iff_of_image_eq {g : F ≃+ E} {γ : Ordinal.{0}}
    (h : (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} =
      (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A)) (x : F) :
    (x : B) ∈ ulmSubgroup p γ (G := B) ↔ (g x : A) ∈ ulmSubgroup p γ (G := A) := by
  refine ⟨fun hx => (h.subset ⟨x, hx, rfl⟩).2, fun hgx => ?_⟩
  obtain ⟨x', hx', hx'eq⟩ := h.symm.subset ⟨(g x).2, hgx⟩
  have : x' = x := g.injective (Subtype.ext hx'eq)
  exact this ▸ hx'

/-- (Transfer lemma.) If `g` is height preserving below `β + 2`, the height-forms proposition
gives `g(F ∩ B_γ) = E ∩ A_γ` for `γ = β, β + 1, β + 2` (`heightPreservingBelow_iff`). -/
@[paper_claim "lemma:hill-transfer/c04"]
theorem image_eq_of_heightPreservingBelow {g : F ≃+ E} {β : Ordinal.{0}}
    (hg : HeightPreservingBelow p g (Order.succ (Order.succ β))) :
    ∀ γ ∈ ({β, Order.succ β, Order.succ (Order.succ β)} : Set Ordinal.{0}),
      (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ ulmSubgroup p γ} =
        (E : Set A) ∩ (ulmSubgroup p γ (G := A) : Set A) := by
  intro γ hγ
  refine (heightPreservingBelow_iff p g _).1 hg γ ?_
  rcases hγ with rfl | rfl | rfl
  · exact (Order.le_succ _).trans (Order.le_succ _)
  · exact Order.le_succ _
  · exact le_rfl

/-- The isomorphism `g : F → E`, height preserving below `β + 2`, as a stage at height `β` of the
Ulm library (`UlmStageAt`, from `B` to `A`): it preserves membership in `B_β`, `B_{β+1}` and
`B_{β+2}` (`image_eq_of_heightPreservingBelow`, `mem_iff_of_image_eq`). -/
def stageOfHeightPreservingBelow (hE : (E : Set A).Finite) (hF : (F : Set B).Finite)
    (g : F ≃+ E) {β : Ordinal.{0}}
    (hg : HeightPreservingBelow p g (Order.succ (Order.succ β))) :
    UlmStageAt p (G := B) (H := A) β where
  A := F
  B := E
  hAfinite := hF
  hBfinite := hE
  e := g
  hφ_at := mem_iff_of_image_eq p (image_eq_of_heightPreservingBelow p hg β (by simp))
  hφ_succ := mem_iff_of_image_eq p (image_eq_of_heightPreservingBelow p hg _ (by simp))
  hφ_succSucc := mem_iff_of_image_eq p (image_eq_of_heightPreservingBelow p hg _ (by simp))

/-- (Transfer lemma.) For `x ∈ F ∩ B_β`: `p x ∈ B_{β+2}` iff `g(p x) = p g(x) ∈ A_{β+2}`; hence
`g(F'_β) = E'_β`, where `F'_β = kaplanskyStar p F β` and `E'_β = kaplanskyStar p E β`. -/
@[paper_claim "lemma:hill-transfer/c05"]
theorem image_correctionNum_eq {g : F ≃+ E} {β : Ordinal.{0}}
    (hg : HeightPreservingBelow p g (Order.succ (Order.succ β))) :
    (∀ x : F, (x : B) ∈ ulmSubgroup p β (G := B) →
      (p • (x : B) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := B) ↔
        p • (g x : A) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := A))) ∧
    (fun x : F => (g x : A)) '' {x : F | (x : B) ∈ kaplanskyStar p F β} =
      (kaplanskyStar p E β : Set A) := by
  have hβ := mem_iff_of_image_eq p (image_eq_of_heightPreservingBelow p hg β (by simp))
  have hβ2 := mem_iff_of_image_eq p (image_eq_of_heightPreservingBelow p hg
    (Order.succ (Order.succ β)) (by simp))
  have hp : ∀ x : F, p • (x : B) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := B) ↔
      p • (g x : A) ∈ ulmSubgroup p (Order.succ (Order.succ β)) (G := A) := by
    intro x
    have := hβ2 (p • x)
    simpa only [map_nsmul, AddSubgroup.coe_nsmul] using this
  refine ⟨fun x _ => hp x, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨-, hxβ, hpx⟩, rfl⟩
    exact ⟨(g x).2, (hβ x).1 hxβ, (hp x).1 hpx⟩
  · rintro ⟨hyE, hyβ, hpy⟩
    refine ⟨g.symm ⟨y, hyE⟩, ?_, by simp⟩
    have hgx : (g (g.symm ⟨y, hyE⟩) : A) = y := by simp
    refine ⟨(g.symm ⟨y, hyE⟩).2, (hβ _).2 ?_, (hp _).2 ?_⟩
    · rwa [hgx]
    · rwa [hgx]

/-- (Transfer lemma.) `g` maps the numerator `F'_β` and the denominator `F ∩ B_{β+1}` of the
correction term for `F` onto those for `E`, so the correction terms are equal:
`dim (F'_β / (F ∩ B_{β+1})) = dim (E'_β / (E ∩ A_{β+1}))`. The library's
`kaplanskyDomain_rank_eq` for the stage `stageOfHeightPreservingBelow` (its
`kaplanskyStarEquiv` is `g` on `F'_β`, and `kaplanskyStarEquiv_map_stageAtSucc` is the
denominator). -/
@[paper_claim "lemma:hill-transfer/c06", paper_claim "lemma:hill-transfer/c07"]
theorem correction_rank_eq (hE : (E : Set A).Finite) (hF : (F : Set B).Finite) (g : F ≃+ E)
    {β : Ordinal.{0}} (hg : HeightPreservingBelow p g (Order.succ (Order.succ β))) :
    Module.rank (ZMod p) (kaplanskyDomainQuotient p F β) =
      Module.rank (ZMod p) (kaplanskyDomainQuotient p E β) :=
  kaplanskyDomain_rank_eq p (stageOfHeightPreservingBelow p hE hF g hg)

-- Setup of the transfer lemma: the correction terms `c_A`, `c_B` are the dimensions of the
-- library's `kaplanskyDomainQuotient` (of `E'_β / (E ∩ A_{β+1})` and `F'_β / (F ∩ B_{β+1})`).
attribute [paper_claim "lemma:hill-transfer/c03"] kaplanskyDomainQuotient

/-- (Transfer lemma.) Since `E` and `F` are finite, the correction terms are finite. The
library's `kaplanskyDomain_module_finite`. -/
@[paper_claim "lemma:hill-transfer/c08"]
theorem correction_rank_lt_aleph0 (hE : (E : Set A).Finite) (hF : (F : Set B).Finite)
    (β : Ordinal.{0}) :
    Module.rank (ZMod p) (kaplanskyDomainQuotient p E β) < ℵ₀ ∧
      Module.rank (ZMod p) (kaplanskyDomainQuotient p F β) < ℵ₀ := by
  have := kaplanskyDomain_module_finite p E hE β
  have := kaplanskyDomain_module_finite p F hF β
  exact ⟨Module.rank_lt_aleph0 _ _, Module.rank_lt_aleph0 _ _⟩

/-- (Transfer lemma.) If `A` is countable, each Ulm invariant and each Hill invariant of `A` is
finite or `ℵ₀`, that is, at most `ℵ₀` (a quotient of a subgroup of `A` is countable). -/
@[paper_claim "lemma:hill-transfer/c09"]
theorem invariants_le_aleph0 [Countable A] (E : AddSubgroup A) (β : Ordinal.{0}) :
    ulmInvariant p β (G := A) ≤ ℵ₀ ∧ hillInvariant p E β ≤ ℵ₀ := by
  have hU : Countable (ulmQuotient p β (G := A)) :=
    (Submodule.Quotient.mk_surjective _).countable
  have hH : Countable (hillQuotient p E β) :=
    (Submodule.Quotient.mk_surjective _).countable
  exact ⟨(rank_le_card _ _).trans (Cardinal.mk_le_aleph0),
    (rank_le_card _ _).trans (Cardinal.mk_le_aleph0)⟩

omit [Fact p.Prime] in
/-- (Transfer lemma.) For a finite cardinal `c`, `m + c ≤ n + c ↔ m ≤ n`. The paper needs this
for `m, n ∈ ℕ ∪ {ℵ₀}`; it holds for all cardinals `m`, `n` (Mathlib's
`Cardinal.add_le_add_iff_of_lt_aleph0`). -/
@[paper_claim "lemma:hill-transfer/c10"]
theorem add_le_add_iff_of_finite {m n c : Cardinal} (hc : c < ℵ₀) :
    m + c ≤ n + c ↔ m ≤ n :=
  Cardinal.add_le_add_iff_of_lt_aleph0 hc

omit [Fact p.Prime] in
/-- (Transfer lemma.) Cancelling the finite correction term: if `u_A = h_A + c` and
`u_B = h_B + c` with `c` finite, then `h_B ≤ h_A ↔ u_B ≤ u_A`. -/
@[paper_claim "lemma:hill-transfer/c11"]
theorem cancel_correction {hA hB uA uB c : Cardinal} (hc : c < ℵ₀) (huA : uA = hA + c)
    (huB : uB = hB + c) : hB ≤ hA ↔ uB ≤ uA := by
  rw [huA, huB, add_le_add_iff_of_finite hc]

/-- (Transfer lemma.) By the correction lemma it suffices that the correction terms agree: for
finite `E ≤ A` and `F ≤ B`, if `dim (F'_β / (F ∩ B_{β+1})) = dim (E'_β / (E ∩ A_{β+1}))`, then
`dim H_β(B, F) ≤ dim H_β(A, E) ↔ dim U_β(B) ≤ dim U_β(A)` (`correction`,
`correction_rank_lt_aleph0`, `cancel_correction`). -/
@[paper_claim "lemma:hill-transfer/c02"]
theorem transfer_of_correction_eq (hE : (E : Set A).Finite) (hF : (F : Set B).Finite)
    {β : Ordinal.{0}}
    (hc : Module.rank (ZMod p) (kaplanskyDomainQuotient p F β) =
      Module.rank (ZMod p) (kaplanskyDomainQuotient p E β)) :
    hillInvariant p F β ≤ hillInvariant p E β ↔
      ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A) :=
  cancel_correction (correction_rank_lt_aleph0 p hE hF β).1 (correction p E β)
    (hc ▸ correction p F β)

/-- **Lemma (Ulm–Hill transfer).** Let `E ≤ A` and `F ≤ B` be finite subgroups and
`g : F → E` an isomorphism that is height preserving below `β + 2`. Then
`dim H_β(B, F) ≤ dim H_β(A, E) ↔ dim U_β(B) ≤ dim U_β(A)`.

As in the paper: the correction terms agree (`correction_rank_eq`) and are finite, so they
cancel (`transfer_of_correction_eq`). The paper assumes `A` and `B` countable and cancels in
`ℕ ∪ {ℵ₀}`; that hypothesis is not needed, since a finite cardinal cancels from any cardinal
inequality. The library has the two directions as
`ExactStageTransfer.ulmInvariant_le_of_hillInvariant_le` and
`ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le`. -/
@[paper_claim "lemma:hill-transfer/c01", paper_claim "def:hill/c04"]
theorem hill_transfer (hE : (E : Set A).Finite) (hF : (F : Set B).Finite) (g : F ≃+ E)
    {β : Ordinal.{0}} (hg : HeightPreservingBelow p g (Order.succ (Order.succ β))) :
    hillInvariant p F β ≤ hillInvariant p E β ↔
      ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A) :=
  transfer_of_correction_eq p hE hF (correction_rank_eq p hE hF g hg)

/-- **Ulm's theorem** (opening of Section 4). Two countable reduced abelian `p`-groups are
isomorphic iff their Ulm invariants agree at every ordinal. The Ulm library's `ulm_theorem`. -/
@[paper_claim "lemma:hill-transfer/c12"]
theorem ulm [Countable A] [Countable B] (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B) :
    Nonempty (A ≃+ B) ↔ ∀ α : Ordinal.{0}, ulmInvariant p α (G := A) = ulmInvariant p α (G := B) :=
  ulm_theorem p hA hB

end Transfer

end RAPs.Paper.HillInvariants
