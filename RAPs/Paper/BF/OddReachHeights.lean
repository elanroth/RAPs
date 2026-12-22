/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.OddFiniteExtension
import RAPs.Paper.Claim
import RAPs.Paper.HillInvariants
import RAPs.Paper.BF.BaseLimit
import RAPs.Paper.BF.OddSetup

/-!
# Odd middle case, Step 1: reaches and heights

This file follows the first half of Step 1 of the odd middle case in the sufficiency direction of
the main theorem: the space `V` of new elements of order `p`, their reaches, the filtration
`W_β` and Claim 1, then the candidate images of a basis of `V`, the map `g_1` they define on
`B_1 = ⟨b̄⟩ + (D_hi ∩ P(B))`, and Claim 2. The choice of images that makes `g_1` injective (the
Rado step, Claims 3 to 5) is the next part.

## Set-up

`A` is the responder's group and `B` the challenger's (the library's `G` and `H` in
`RAPs.BackForth.Algebraic`; the files `FiniteChallenge`, `LocalSocleLift` and
`LocalFiniteEmbedding` already call them `A` and `B`, with `F = ⟨b̄⟩` and `E = ⟨ā⟩`). The odd
condition at `α` is the library's `C : AlgBFOddCondData p hA hB α a b`; its isomorphism
`C.iso : ⟨b̄⟩ → ⟨ā⟩` is the paper's `g`, and its height clause (e), `C.heights`, says that `g`
respects `[ω·α, ω·α + ω)`, which is the invariant `⋆` for `g_0 = g`. The middle case
`ω·α ≤ λ_B ≤ λ_A < ω·α + ω` is `MiddleCase`, an abbreviation of `OddSetup.OddMiddleCase`
(`middleCase_iff`). The challenge is a finite subgroup `D ⊇ ⟨b̄⟩` of `B` (the paper's `⟨b̄d̄⟩`),
and `D_hi = ⟨b̄⟩ + (D ∩ B_{ω·α})` is `Dhi`; for `D = ⟨b̄d̄⟩` these are `OddSetup.highPart` and
`OddSetup.stepOneDomain` (`Dhi_eq_highPart`, `B₁_eq_stepOneDomain`).

This file builds on `RAPs.Paper.BF.OddSetup` (the case split, `highPart`, `stepOneDomain` and the
invariant `Star`), on `RAPs.Paper.BF.BaseLimit` (`BaseLimit.ulmHeight_lt_ulmLength`) and on
`RAPs.Paper.HillInvariants` (`HillInvariants.min_le_min_iff_forall`, which turns the min form
of a height condition into membership in the filtration). These standing
assumptions appear as hypotheses of the theorems, each theorem taking those it uses. The space
`V`, its filtration and the domain `B_1` are the library's `FiniteChallenge.challengeRoom`,
`FiniteChallenge.challengeReach` and `LocalFiniteEmbedding.challengeSocleDomain`, specialized
to `F = ⟨b̄⟩` and the challenge `D_hi` (`V`, `W`, `B₁`), so this file can be joined with the
continuation, which uses the same library objects. The choices the paper makes for each basis
vector (representative, witness, `z_j`, image `w_j`) are bundled in the structure
`Step1Choice`, with one docstring per choice; `exists_step1Choice` shows that they can be made.

## The reach and Claim 1

The new elements of order `p` are those of `D_hi ∩ P(B)`, counted modulo `⟨b̄⟩ ∩ P(B)`: this is
`V` (`V_equiv_quotient`), a vector space over `ℤ/p` (`quotient_isVectorSpace`). The reach of `x` is the
largest height in the coset `x + ⟨b̄⟩` (`reach`). Two representatives of a class have the same
reach and the maximum is attained (`reach_eq_of_sub_mem`, `exists_reach_eq`), so the reach of a
class is defined (`classReach`). Every class has reach at least `ω·α`
(`omega_mul_le_classReach`) and, in the middle case, every nonzero class has reach below
`ω·α + ω` (`classReach_lt_cap`). The set `W_β` of classes of reach at least `β` is the library's
filtration (`mem_W_iff_le_classReach`); a class lies in it exactly when some `x + b`, `b ∈ ⟨b̄⟩`,
lies in `B_β` (`mem_W_iff_exists_witness`), it is a subspace (`W_isSubspace`), and it decreases
in `β` (`W_antitone`). In the middle case the filtration is a finite chain from `W_{ω·α} = V` to
`W_{λ_B} = 0` (`W_chain`). A finite chain of subspaces has a basis adapted to all its members
(`exists_basis_adapted_to_chain`), which gives Claim 1 (`claim_one`) and then a basis with
`W_β = span {v_j : r(v_j) ≥ β}` (`exists_basis_reach_spans`). For such a basis given with
ordinal reaches `r_j`, as the library and `Step1Choice` give it, `r_j` is the reach of `v_j`
(`classReach_basis_eq`).

## Candidate images and Claim 2

For a basis vector `v_j` with reach `r_j`, pick a representative `x_j` and a witness
`b_j ∈ ⟨b̄⟩` with `x_j + b_j ∈ B_{r_j}` (`exists_representative_witness`). Since `p x_j = 0`,
`p b_j = p (x_j + b_j) ∈ B_{r_j + 1}` (`smul_witness_mem`), so `g(p b_j) ∈ A_{r_j + 1}`
(`g_smul_witness_mem`) and `g(p b_j) = p z_j` for some `z_j ∈ A_{r_j}` (`exists_z`). Then
`w'_j = z_j - g(b_j)` has order `p` (`smul_w'_eq_zero`) and is an admissible image of `x_j`
(`w'_admissible`), and so is every element of `w'_j + P_{r_j}(A)` (`w_admissible`). On the
target side `Z = P(A) / (⟨ā⟩ ∩ P(A))` is the room `R_0(A, ⟨ā⟩)`, and `Z_β`, the classes of
`P_β(A)` (`mem_roomSubspace_iff`), is isomorphic to the room `R_β(A, ⟨ā⟩)`
(`room_equiv_roomSubspace`, `rank_roomSubspace`). The library's base map `Φ : V → Z` sends `v_j`
to such a class `[w'_j]` (`baseMap_basis_eq`), and `L_j = Φ(v_j) + Z_{r_j}` is the set of
classes of admissible images (`affineAccess_eq`).

Fix the choices (`Step1Choice`). Every element of `B_1` is uniquely `b + Σ_j n_j x_j` with
`b ∈ ⟨b̄⟩` and `0 ≤ n_j < p` (`Step1Choice.normal_form`), and
`g_1(b + Σ_j n_j x_j) = g(b) + Σ_j n_j w_j` is a well-defined homomorphism
(`Step1Choice.exists_g₁`). For Claim 2 write `t = b' + s` and `g_1(t) = g(b') + s'`
(`Step1Choice.decomposition`), where every piece of `s` and `s'` is high
(`Step1Choice.pieces_mem`). Below `ω·α` only `b'` matters (`Step1Choice.min_eq_bPrime`), so
`g_1` is height preserving below `ω·α` (`Step1Choice.g₁_min_eq`). If `t ∈ B_β`, the coefficients
of the basis vectors of reach below `β` vanish (`Step1Choice.coeff_eq_zero`), so `s`, `s'` and
`b'` lie at level `β` (`Step1Choice.high_parts_mem`) and `g_1(t) ∈ A_β` for `β ≤ ω·α + ω`
(`Step1Choice.g₁_mem`). This is Claim 2 (`Step1Choice.claim_two`; with the invariant of
`OddSetup`, `Step1Choice.claim_two_star`; in the library's vocabulary
`Step1Choice.claim_two_library`).

## How this differs from the library

* The library has no reach function: it defines `W_β` directly on classes, so "the reach is well
  defined" has no library counterpart; `reach_eq_of_sub_mem` proves the paper's version for the
  reach defined here. The library never states the upper bound `r(x) < ω·α + ω`, and it starts
  its filtration at `W_0 = V` rather than `W_{ω·α} = V`.
* The library glues `g_1` with `LocalFiniteEmbedding.exists_challengeSocleExtension` instead of
  the normal form `b + Σ_j n_j x_j`; `Step1Choice.exists_g₁` uses that gluing too, but states the
  paper's formula, and `Step1Choice.normal_form` proves the normal form.
* For the glued map the library proves only that it does not lower heights, and only for an
  injective `g_1`: `LocalFiniteEmbedding.exists_injective_heightFloor_challengeSocleExtension`
  assumes the socle map injective although the height part of its proof does not use this.
  Preservation of heights below `ω·α` it proves only for the final map on `D_hi` (the private
  `presBelow_hi` of `RAPs.BackForth.OddFiniteExtension`). Claim 2 is proved here for every
  choice of the images and without injectivity.
* Sign convention: the library's jump residue `π_β` sends the class of `e + z` (`e ∈ ⟨b̄⟩`,
  `z ∈ B_β`) to `[p e]`, the negative of the paper's convention, and its anchors are the paper's
  witnesses with the opposite sign (`LocalSocleLift.sourceBasisAnchor` is `-b_j`). Kernels and
  ranks agree, and no statement of this file depends on the sign.

## The wording of Claim 2

The paper says that `g_1` "respects `[ω·α, ω·α + ω)`" for every choice of the `w_j`, but defines
"respects" for isomorphisms between subgroups, and `g_1` need not be injective before the Rado
step. What the proof shows, and what `Step1Choice.claim_two` states, is the pair of conditions
that "respects" abbreviates, read for a homomorphism: `min {h(t), ω·α} = min {h(g_1 t), ω·α}`
and `min {h(t), ω·α + ω} ≤ min {h(g_1 t), ω·α + ω}` for every `t ∈ B_1`. Once the `w_j` are
chosen so that `g_1` is injective, this is the paper's "respects".

## Setup sentences with no Lean statement

* `thm:bf/proof-odd-step1-reach/c01` and `c04`: motivation for looking at elements of order `p`
  and at the reach.
* `thm:bf/proof-odd-step1-heights/c13`: the quotient map `Z → Z / Z_β` (the library uses
  `Submodule.mkQ` inside `HeightRado.residueMap`).
* `thm:bf/proof-odd-step1-heights/c14`: the interpretation of `Z` and `Z_β`.
* `thm:bf/proof-odd-step1-heights/c17` and `c30`: the plan to choose the images by Rado's
  theorem so that `g_1` is injective (done in the continuation).

## Claims that Lean checks by a different argument

- `thm:bf/proof-odd-step1-heights/c15`: the paper defines `Φ(v_j) = [w'_j]` from its own `z_j`;
  Lean's `Φ` (`FiniteChallenge.challengeHeightCellBaseMap`) is chosen through the jump residue of
  `v_j`, and `baseMap_basis_eq` shows it has the paper's form by reading a representative off
  `LocalSocleLift.targetBasisSocle_spec`, not by the paper's construction of `z_j`.
- `thm:bf/proof-odd-step1-heights/c18`, `thm:bf/proof-odd-step1-heights/c20`: the paper defines
  `g_1` on the normal form `b + Σ_j n_j x_j` and checks it is a homomorphism using
  `p x_j = p w_j = 0`; Lean (`Step1Choice.exists_g₁`) extends `g` from `⟨b̄⟩ ∩ P(B)` to a linear
  map on `D_hi ∩ P(B)`, corrects it to send `x_j` to `w_j`, and glues it with `g` by
  `LocalFiniteEmbedding.exists_challengeSocleExtension`, without the normal form.
- `thm:bf/proof-odd-step1-reach/c10`: the paper derives the witness form of `W_β` from the
  definition of `W_β` through the reach; in Lean the witness form is the library's definition of
  `W_β` (`FiniteChallenge.mem_challengeReach_iff`), and its equivalence with the reach is c09
  (`mem_W_iff_le_classReach`).
- `thm:bf/proof-odd-step1-reach/c12`, `thm:bf/proof-odd-step1-reach/c15`: the paper gets the
  adapted basis from the finite chain `V = W_{ω·α} ≥ … ≥ W_{λ_B} = 0` (finite because
  `λ_B = ω·α + k`, `W_chain`); Lean (`claim_one`, `exists_basis_adapted_to_chain`) uses only that
  `V` is finite-dimensional, through `FiniteChallenge.exists_basis_spans_antitone`, which
  reindexes any decreasing chain by the dimensions of its members, and never uses `W_chain` or
  the middle case.

## Claims of this part that Lean does not check

None: every claim of this part is checked by a tagged declaration.
-/

noncomputable section

open Module Ordinal AlgebraicBFConditions

universe u

namespace RAPs.Paper.BF.OddReachHeights

variable (p : ℕ)
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-! ### The objects of Step 1 -/

section Objects

variable [Fact p.Prime] {n : ℕ}

/-- The high part `D_hi = ⟨b̄⟩ + (D ∩ B_{ω·α})` of the challenge subgroup `D`. -/
abbrev Dhi (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) : AddSubgroup B :=
  tupleSubgroup b ⊔ (D ⊓ ulmSubgroup p (ω * α) (G := B))

/-- The space `V = (D_hi ∩ P(B)) / (⟨b̄⟩ ∩ P(B))` of Step 1, realized as the image of
`D_hi ∩ P(B)` in `P(B) / (⟨b̄⟩ ∩ P(B))` (`FiniteChallenge.challengeRoom`). -/
abbrev V (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) :
    Submodule (ZMod p) (room p (tupleSubgroup b) 0) :=
  FiniteChallenge.challengeRoom p (tupleSubgroup b) (Dhi p α b D)

/-- The filtration `W_β` of `V` (`FiniteChallenge.challengeReach`). -/
abbrev W (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) (β : Ordinal.{0}) :
    Submodule (ZMod p) (V p α b D) :=
  FiniteChallenge.challengeReach p (tupleSubgroup b) (Dhi p α b D) β

/-- The class in `V` of an element of `D_hi ∩ P(B)`. -/
abbrev cls (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) :
    FiniteChallenge.challengeSocle p (Dhi p α b D) →ₗ[ZMod p] V p α b D :=
  FiniteChallenge.challengeQuotientMap p (tupleSubgroup b) (Dhi p α b D)

/-- The domain `B_1 = ⟨b̄⟩ + (D_hi ∩ P(B))` of the extension `g_1`. -/
abbrev B₁ (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) : AddSubgroup B :=
  LocalFiniteEmbedding.challengeSocleDomain p (tupleSubgroup b) (Dhi p α b D)

omit [Fact p.Prime] in
/-- For the challenge `D = ⟨b̄d̄⟩`, `D_hi` is `OddSetup.highPart`. -/
theorem Dhi_eq_highPart (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    Dhi p α b (tupleSubgroup (Fin.append b d)) = OddSetup.highPart p α b d :=
  rfl

omit [Fact p.Prime] in
/-- For the challenge `D = ⟨b̄d̄⟩`, `B_1` is `OddSetup.stepOneDomain`. -/
theorem B₁_eq_stepOneDomain (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    B₁ p α b (tupleSubgroup (Fin.append b d)) = OddSetup.stepOneDomain p α b d :=
  rfl

end Objects

/-! ### The reach of an element -/

section ReachDef

/-- **The reach.** For a subgroup `F ≤ B` (in Step 1, `F = ⟨b̄⟩`) and `x ∈ B`, the reach
`r(x) = sup_{e ∈ F} h(x + e)`, the largest height in the coset `x + F`. When `F` is finite the
supremum is a maximum (`exists_reach_eq`). If `x ∈ F` the coset contains `0`, so `r(x) = ∞`
(`⊤`); this is the paper's convention `r(0) = ∞`. The library has no reach function: it works
with the filtration `W_β` directly (`FiniteChallenge.challengeReach`). -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c05"]
def reach (F : AddSubgroup B) (x : B) : WithTop Ordinal.{0} :=
  ⨆ e : F, ulmHeight p (x + (e : B))

/-- **The reach is well defined.** Two representatives of the same class have the same reach:
if `x - x' ∈ F` then `r(x) = r(x')`. The coset `x + F` is the coset `x' + F`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c06"]
theorem reach_eq_of_sub_mem (F : AddSubgroup B) {x x' : B} (h : x - x' ∈ F) :
    reach p F x = reach p F x' := by
  have key : ∀ {x x' : B}, x - x' ∈ F → reach p F x ≤ reach p F x' := by
    intro x x' h
    refine iSup_le fun e ↦ le_iSup_of_le ⟨x - x' + e, F.add_mem h e.2⟩ (le_of_eq ?_)
    show ulmHeight p (x + (e : B)) = ulmHeight p (x' + (x - x' + e))
    congr 1
    abel
  refine le_antisymm (key h) (key ?_)
  rw [← neg_sub]
  exact F.neg_mem h

/-- **The maximum defining the reach exists.** If `F` is finite, some `e ∈ F` has
`r(x) = h(x + e)`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c06"]
theorem exists_reach_eq (F : AddSubgroup B) (hF : Set.Finite (F : Set B)) (x : B) :
    ∃ e ∈ F, reach p F x = ulmHeight p (x + e) := by
  have : Finite F := hF.to_subtype
  obtain ⟨e, he⟩ := exists_eq_ciSup_of_finite (f := fun e : F ↦ ulmHeight p (x + (e : B)))
  exact ⟨e, e.2, he.symm⟩

/-- `β ≤ r(x)` if and only if some `x + e` with `e ∈ F` lies in `B_β`. -/
theorem le_reach_iff [Fact p.Prime] (F : AddSubgroup B) (hF : Set.Finite (F : Set B)) (x : B)
    (β : Ordinal.{0}) :
    (β : WithTop Ordinal.{0}) ≤ reach p F x ↔ ∃ e ∈ F, x + e ∈ ulmSubgroup p β (G := B) := by
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := exists_reach_eq p F hF x
    exact ⟨e, he, (mem_ulmSubgroup_iff_le_ulmHeight p _ β).mpr (heq ▸ h)⟩
  · rintro ⟨e, he, hmem⟩
    exact ((mem_ulmSubgroup_iff_le_ulmHeight p _ β).mp hmem).trans
      (le_iSup (fun e : F ↦ ulmHeight p (x + (e : B))) ⟨e, he⟩)

variable [Fact p.Prime]

/-- An element of `F ∩ P(B)`, the denominator of `R_0(B, F)`, lies in `F`. -/
theorem mem_of_mem_roomSubmodule (F : AddSubgroup B) {x : pSocleAt p (0 : Ordinal.{0}) (G := B)}
    (h : x ∈ roomSubmodule p F 0) : (x : B) ∈ F :=
  h.1

/-- The reach of a class of `R_0(B, F) = P(B) / (F ∩ P(B))`: the reach of any representative,
which does not depend on the representative by `reach_eq_of_sub_mem`. The zero class has
reach `∞`. -/
def classReach (F : AddSubgroup B) (q : room p F 0) : WithTop Ordinal.{0} :=
  Quotient.liftOn' q (fun x ↦ reach p F (x : B)) fun _ _ h ↦
    reach_eq_of_sub_mem p F (mem_of_mem_roomSubmodule p F ((Submodule.quotientRel_def _).mp h))

theorem classReach_mk (F : AddSubgroup B) (x : pSocleAt p (0 : Ordinal.{0}) (G := B)) :
    classReach p F ((roomSubmodule p F 0).mkQ x) = reach p F (x : B) :=
  rfl

end ReachDef

/-! ### The space `V`, the filtration `W_β` and Claim 1 -/

section Filtration

variable [Fact p.Prime] {n : ℕ} {α : Ordinal.{0}} {b : Fin n → B} {D : AddSubgroup B}

/-- The odd middle case of the main theorem, `ω·α ≤ λ_B ≤ λ_A < ω·α + ω`: this is
`OddSetup.OddMiddleCase`, under the name used in this file and the files below it. -/
abbrev MiddleCase (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B) (α : Ordinal.{0}) : Prop :=
  OddSetup.OddMiddleCase p hA hB α

omit [Fact p.Prime] in
/-- `MiddleCase` is `OddSetup.OddMiddleCase`. -/
theorem middleCase_iff (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B) (α : Ordinal.{0}) :
    MiddleCase p hA hB α ↔ OddSetup.OddMiddleCase p hA hB α :=
  Iff.rfl

-- The paper's space `V` of Step 1 is the library's challenge space, with `F = ⟨b̄⟩` and the
-- challenge `D_hi`.
attribute [paper_claim "thm:bf/proof-odd-step1-reach/c02"] FiniteChallenge.challengeRoom

/-- **The space `V`.** The library's `V`, the image of `D_hi ∩ P(B)` in `P(B) / (⟨b̄⟩ ∩ P(B))`,
is the paper's quotient `(D_hi ∩ P(B)) / (⟨b̄⟩ ∩ P(B))`. Here the denominator
`LocalSocleLift.challengeDenominator` is the set of elements of `D_hi ∩ P(B)` that lie in `⟨b̄⟩`,
which is `⟨b̄⟩ ∩ P(B)` because `⟨b̄⟩ ≤ D_hi`. The isomorphism is the first isomorphism theorem for
the quotient map `D_hi ∩ P(B) → P(B) / (⟨b̄⟩ ∩ P(B))`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c02"]
theorem V_equiv_quotient (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) :
    Nonempty ((FiniteChallenge.challengeSocle p (Dhi p α b D) ⧸
        LocalSocleLift.challengeDenominator p (F := tupleSubgroup b) (D := Dhi p α b D)) ≃ₗ[ZMod p]
      V p α b D) := by
  have hker : LinearMap.ker (FiniteChallenge.challengeToRoom p (tupleSubgroup b) (Dhi p α b D)) =
      LocalSocleLift.challengeDenominator p (F := tupleSubgroup b) (D := Dhi p α b D) := by
    rw [FiniteChallenge.challengeToRoom, LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange _)⟩

/-- **`V` is a vector space over `ℤ/p`.** The quotient group `(D_hi ∩ P(B)) / (⟨b̄⟩ ∩ P(B))`,
formed here as a quotient of additive groups (`⟨b̄⟩ ∩ P(B)` as a subgroup of `D_hi ∩ P(B)`), is
killed by `p`, because every element of `D_hi ∩ P(B)` has order dividing `p`; so it carries a
`ℤ/p`-vector space structure (`AddCommGroup.zmodModule`). -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c03"]
theorem quotient_isVectorSpace (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B) :
    let Q := ↥(Dhi p α b D ⊓ pSocleAt p (0 : Ordinal.{0}) (G := B)) ⧸
      (tupleSubgroup b ⊓ pSocleAt p (0 : Ordinal.{0}) (G := B)).addSubgroupOf
        (Dhi p α b D ⊓ pSocleAt p (0 : Ordinal.{0}) (G := B))
    (∀ q : Q, p • q = 0) ∧ Nonempty (Module (ZMod p) Q) := by
  intro Q
  have h : ∀ q : Q, p • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_nsmul]
      have hx : p • x = 0 := Subtype.ext ((mem_pSocleAt p 0 _).mp x.2.2).1
      rw [hx, QuotientAddGroup.mk_zero]
  exact ⟨h, ⟨AddCommGroup.zmodModule h⟩⟩

/-- Every element of the library's `V` is killed by `p` (true in any `ℤ/p`-module). -/
theorem V_smul_eq_zero (α : Ordinal.{0}) (b : Fin n → B) (D : AddSubgroup B)
    (v : V p α b D) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

-- The paper's filtration `W_β` is the library's `challengeReach`, with `F = ⟨b̄⟩` and `D_hi`.
attribute [paper_claim "thm:bf/proof-odd-step1-reach/c09"] FiniteChallenge.challengeReach

/-- **`W_β` is the set of classes of reach at least `β`.** A class `q ∈ V` lies in the library's
`W_β` if and only if `β ≤ r(q)`, the paper's definition. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c09"]
theorem mem_W_iff_le_classReach (hB : IsReducedPGroup p B) (q : V p α b D) (β : Ordinal.{0}) :
    q ∈ W p α b D β ↔ (β : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) q := by
  obtain ⟨x, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ q
  rw [FiniteChallenge.mem_challengeReach_iff]
  change _ ↔ (β : WithTop Ordinal.{0}) ≤ reach p (tupleSubgroup b) (x : B)
  rw [le_reach_iff p _ (tupleSubgroup_finite p hB.primary b)]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨-e, neg_mem e.2, by simpa [sub_eq_add_neg] using he⟩
  · rintro ⟨e, he, h⟩
    exact ⟨⟨-e, neg_mem he⟩, by simpa [sub_eq_add_neg] using h⟩

/-- **Witnesses for `W_β`.** For `x ∈ D_hi ∩ P(B)`, the class `[x]` lies in `W_β` if and only if
some `e ∈ ⟨b̄⟩` has `x + e ∈ B_β`. (The library's `mem_challengeReach_iff` writes `x - e`.) -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c10"]
theorem mem_W_iff_exists_witness (x : FiniteChallenge.challengeSocle p (Dhi p α b D))
    (β : Ordinal.{0}) :
    cls p α b D x ∈ W p α b D β ↔ ∃ e ∈ tupleSubgroup b, (x : B) + e ∈ ulmSubgroup p β (G := B) := by
  rw [FiniteChallenge.mem_challengeReach_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨-e, neg_mem e.2, by simpa [sub_eq_add_neg] using he⟩
  · rintro ⟨e, he, h⟩
    exact ⟨⟨-e, neg_mem he⟩, by simpa [sub_eq_add_neg] using h⟩

/-- **`W_β` is a subspace of `V`.** The set `{q ∈ V : r(q) ≥ β}` is the carrier of a
`ℤ/p`-subspace of `V`, namely the library's `challengeReach`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c11"]
theorem W_isSubspace (hB : IsReducedPGroup p B) (β : Ordinal.{0}) :
    ∃ S : Submodule (ZMod p) (V p α b D),
      (S : Set (V p α b D)) =
        {q : V p α b D | (β : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) q} :=
  ⟨W p α b D β, Set.ext fun q ↦ mem_W_iff_le_classReach p hB q β⟩

/-- **The filtration decreases.** For `β ≤ β'`, `W_{β'} ≤ W_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c13"]
theorem W_antitone {β β' : Ordinal.{0}} (h : β ≤ β') : W p α b D β' ≤ W p α b D β :=
  FiniteChallenge.challengeReach_antitone p _ _ h

/-- Every class of `V` has a representative in `D ∩ B_{ω·α}` up to `⟨b̄⟩`, so `W_{ω·α} = V`. -/
theorem W_omega_mul_eq_top : W p α b D (ω * α) = ⊤ := by
  refine eq_top_iff.mpr fun q _ ↦ ?_
  obtain ⟨x, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ q
  obtain ⟨e, he, y, hy, hey⟩ := AddSubgroup.mem_sup.mp x.property
  refine (FiniteChallenge.mem_challengeReach_iff p _ _).mpr ⟨⟨e, he⟩, ?_⟩
  rw [show (x : B) = e + y from hey.symm]
  simpa using hy.2

/-- **Lower bound on the reach.** Every class of `V` has reach at least `ω·α`, because it has a
representative `x - e ∈ D ∩ B_{ω·α}` with `e ∈ ⟨b̄⟩`. The paper states this for nonzero classes;
the zero class has reach `∞`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c07"]
theorem omega_mul_le_classReach (hB : IsReducedPGroup p B) (q : V p α b D) :
    ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) q :=
  (mem_W_iff_le_classReach p hB q (ω * α)).mp (by rw [W_omega_mul_eq_top]; trivial)

/-- **Upper bound on the reach.** In the middle case every nonzero class of `V` has reach below
`ω·α + ω`: each element of its coset is nonzero, so has height below `λ_B`, and
`λ_B ≤ λ_A < ω·α + ω`. The library never states this bound: in the bounded case it does not
need it, because the room–kernel inequality is automatic at and above `ω·α + ω` (the private
`budget_of_base_le` in `RAPs.BackForth.OddFiniteExtension`). -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c08"]
theorem classReach_lt_cap (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    (hmid : MiddleCase p hA hB α) (q : V p α b D) (hq : q ≠ 0) :
    classReach p (tupleSubgroup b) q < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  obtain ⟨x, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ q
  change reach p (tupleSubgroup b) (x : B) < _
  obtain ⟨e, he, heq⟩ := exists_reach_eq p _ (tupleSubgroup_finite p hB.primary b) (x : B)
  rw [heq]
  have hne : (x : B) + e ≠ 0 := by
    intro h0
    refine hq ((LocalSocleLift.challengeQuotientMap_eq_zero_iff p x).mpr ⟨?_, x.1.2⟩)
    show (x : B) ∈ tupleSubgroup b
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem he
  exact (BaseLimit.ulmHeight_lt_ulmLength p hB hne).trans
    (WithTop.coe_lt_coe.mpr (hmid.2.1.trans_lt hmid.2.2))

/-- **The finite chain.** In the middle case the filtration runs from `W_{ω·α} = V` down to
`W_{λ_B} = 0`, and `λ_B = ω·α + k` for a natural number `k`, so the chain
`V = W_{ω·α} ≥ W_{ω·α+1} ≥ … ≥ W_{λ_B} = 0` is finite. (The library starts its filtration at
`W_0 = V`, `FiniteChallenge.challengeReach_zero_eq_top`, and never uses `W_{λ_B} = 0`.) -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c14"]
theorem W_chain (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    (hmid : MiddleCase p hA hB α) :
    W p α b D (ω * α) = ⊤ ∧ W p α b D (ulmLength p hB) = ⊥ ∧
      ∃ k : ℕ, ulmLength p hB = ω * α + k := by
  refine ⟨W_omega_mul_eq_top p, eq_bot_iff.mpr fun q hq ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := FiniteChallenge.challengeQuotientMap_surjective p _ _ q
    obtain ⟨e, he⟩ := (FiniteChallenge.mem_challengeReach_iff p x _).mp hq
    rw [ulmLength.at_ulmLength p hB, AddSubgroup.mem_bot, sub_eq_zero] at he
    refine (Submodule.mem_bot _).mpr
      ((LocalSocleLift.challengeQuotientMap_eq_zero_iff p x).mpr ⟨?_, x.1.2⟩)
    show (x : B) ∈ tupleSubgroup b
    rw [he]
    exact e.2
  · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp
      (Ordinal.sub_lt_of_lt_add (hmid.2.1.trans_lt hmid.2.2) Ordinal.omega0_pos)
    exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hmid.1]⟩

/-- **An adapted basis of a finite chain.** A finite-dimensional vector space with a decreasing
ordinal-indexed chain of subspaces `W_β`, equal to the whole space at some `γ₀`, has one basis
`v_1, …, v_m` such that every `W_β` is spanned by a subset of it. This is the library's
`FiniteChallenge.exists_basis_spans_antitone` (stated there for chains starting at `0`; a chain
that is the whole space at `γ₀` is the whole space at `0` as well), reindexed by `Fin m`. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c15"]
theorem exists_basis_adapted_to_chain {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (X : Ordinal.{0} → Submodule K M) (hX : Antitone X)
    (γ₀ : Ordinal.{0}) (htop : X γ₀ = ⊤) :
    ∃ (m : ℕ) (v : Basis (Fin m) K M), ∀ β : Ordinal.{0},
      ∃ I : Set (Fin m), X β = Submodule.span K (v '' I) := by
  obtain ⟨s, c, hs, hc⟩ := FiniteChallenge.exists_basis_spans_antitone X hX
    (top_unique (htop ▸ hX (bot_le (a := γ₀))))
  have : Fintype s := Fintype.ofFinite s
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, c.reindex e, fun β ↦ ?_⟩
  obtain ⟨I, hI⟩ := hc β
  refine ⟨e.symm ⁻¹' I, ?_⟩
  rw [Basis.coe_reindex, Set.image_comp, Set.image_preimage_eq _ e.symm.surjective, hI]

/-- **Claim 1.** `V` has a basis `v_1, …, v_m` such that every `W_β` is spanned by a subset of
it. The chain starts at `W_{ω·α} = V` (`W_chain`) and `V` is finite-dimensional because `D` is
finite (`FiniteChallenge.challengeRoom_finiteDimensional`), so `exists_basis_adapted_to_chain`
applies. -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c12"]
theorem claim_one (hbD : tupleSubgroup b ≤ D) (hD : Set.Finite (D : Set B)) :
    ∃ (m : ℕ) (v : Basis (Fin m) (ZMod p) (V p α b D)), ∀ β : Ordinal.{0},
      ∃ I : Set (Fin m), W p α b D β = Submodule.span (ZMod p) (v '' I) := by
  have := FiniteChallenge.challengeRoom_finiteDimensional p (F := tupleSubgroup b)
    (hD.subset (sup_le hbD inf_le_left) : Set.Finite (Dhi p α b D : Set B))
  exact exists_basis_adapted_to_chain (W p α b D) (fun _ _ h ↦ W_antitone p h) (ω * α)
    (W_omega_mul_eq_top p)

/-- **The fixed basis.** There is a basis `v_1, …, v_m` of `V` with
`W_β = span {v_j : r(v_j) ≥ β}` for every `β`, where `r` is the paper's reach. From Claim 1: if
`W_β` is spanned by some of the `v_j`, it is spanned by all the `v_j` that lie in it, and these
are the `v_j` of reach at least `β` (`mem_W_iff_le_classReach`). -/
@[paper_claim "thm:bf/proof-odd-step1-reach/c16"]
theorem exists_basis_reach_spans (hB : IsReducedPGroup p B) (hbD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set B)) :
    ∃ (m : ℕ) (v : Basis (Fin m) (ZMod p) (V p α b D)), ∀ β : Ordinal.{0},
      W p α b D β = Submodule.span (ZMod p)
        (v '' {j | (β : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) (v j)}) := by
  obtain ⟨m, v, hv⟩ := claim_one p (α := α) hbD hD
  refine ⟨m, v, fun β ↦ ?_⟩
  obtain ⟨I, hI⟩ := hv β
  have hset : {j | (β : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) (v j)} =
      {j | v j ∈ W p α b D β} :=
    Set.ext fun j ↦ (mem_W_iff_le_classReach p hB (v j) β).symm
  rw [hset]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [hI]
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact hj

/-- For a basis adapted as in `exists_basis_reach_spans`, given by reaches `r : Fin m → Ordinal`
(`HeightRado.CompatibleWithReach`), a basis vector lies in `W_β` exactly when `β ≤ r_j`. -/
theorem basis_mem_W_iff {m : ℕ} {v : Basis (Fin m) (ZMod p) (V p α b D)} {r : Fin m → Ordinal.{0}}
    (hcompat : HeightRado.CompatibleWithReach v r (W p α b D)) (j : Fin m) (β : Ordinal.{0}) :
    v j ∈ W p α b D β ↔ β ≤ r j := by
  rw [hcompat β, Basis.self_mem_span_image]
  rfl

/-- For such a basis, `r_j` is the paper's reach `r(v_j)`. -/
theorem classReach_basis_eq (hB : IsReducedPGroup p B) {m : ℕ}
    {v : Basis (Fin m) (ZMod p) (V p α b D)} {r : Fin m → Ordinal.{0}}
    (hcompat : HeightRado.CompatibleWithReach v r (W p α b D)) (j : Fin m) :
    classReach p (tupleSubgroup b) (v j) = r j := by
  have key (β : Ordinal.{0}) :
      (β : WithTop Ordinal.{0}) ≤ classReach p (tupleSubgroup b) (v j) ↔ β ≤ r j :=
    (mem_W_iff_le_classReach p hB (v j) β).symm.trans (basis_mem_W_iff p hcompat j β)
  by_cases htop : classReach p (tupleSubgroup b) (v j) = ⊤
  · exact absurd ((key (Order.succ (r j))).mp (by rw [htop]; exact le_top))
      (Order.lt_succ (r j)).not_ge
  · obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← ho] at key ⊢
    exact congrArg _ (le_antisymm ((key o).mp le_rfl)
      (WithTop.coe_le_coe.mp ((key (r j)).mpr le_rfl)))

end Filtration

/-! ### The candidate images of the basis vectors -/

section Images

variable [Fact p.Prime] {n : ℕ} {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
variable {D : AddSubgroup B}

-- The domain `B_1 = ⟨b̄⟩ + (D_hi ∩ P(B))` of `g_1` is the library's `challengeSocleDomain`.
attribute [paper_claim "thm:bf/proof-odd-step1-heights/c01"]
  LocalFiniteEmbedding.challengeSocleDomain

/-- **Representatives and witnesses.** For a basis `v` of `V` adapted to the filtration with
reaches `r`, each `v_j` has a representative `x_j ∈ D_hi ∩ P(B)` and a witness `b_j ∈ ⟨b̄⟩` with
`x_j + b_j ∈ B_{r_j}`. The library's choice is `LocalSocleLift.sourceBasisSocle` with the anchor
`LocalSocleLift.sourceBasisAnchor`, which is `-b_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c02"]
theorem exists_representative_witness {m : ℕ} {v : Basis (Fin m) (ZMod p) (V p α b D)}
    {r : Fin m → Ordinal.{0}} (hcompat : HeightRado.CompatibleWithReach v r (W p α b D))
    (j : Fin m) :
    ∃ x : FiniteChallenge.challengeSocle p (Dhi p α b D), cls p α b D x = v j ∧
      ∃ e ∈ tupleSubgroup b, (x : B) + e ∈ ulmSubgroup p (r j) (G := B) :=
  ⟨LocalSocleLift.sourceBasisSocle p v j, LocalSocleLift.sourceBasisSocle_quotient p v j,
    -(LocalSocleLift.sourceBasisAnchor p v r hcompat j : B),
    neg_mem (LocalSocleLift.sourceBasisAnchor p v r hcompat j).2,
    by simpa [sub_eq_add_neg] using LocalSocleLift.sourceBasisSocle_sub_anchor_mem p v r hcompat j⟩

omit [Fact p.Prime] in
/-- **The relation `p x_j = 0` moves to the witness.** If `p x = 0` and `x + e ∈ B_β`, then
`p (x + e) = p e` and `p e ∈ B_{β+1}`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c03"]
theorem smul_witness_mem {x e : B} {β : Ordinal.{0}} (hx : p • x = 0)
    (h : x + e ∈ ulmSubgroup p β (G := B)) :
    p • (x + e) = p • e ∧ p • e ∈ ulmSubgroup p (Order.succ β) (G := B) := by
  have hpe : p • (x + e) = p • e := by rw [smul_add, hx, zero_add]
  exact ⟨hpe, (mem_ulmSubgroup_succ_iff p β _).mpr ⟨x + e, h, hpe⟩⟩

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

/-- **The image of `p b_j` is high.** Since `g` is height nondecreasing below `ω·α + ω` (the
height clause (e) of the odd condition, `heightFloorAt_of_heights`) and `β + 1 < ω·α + ω`, the
element `g(p e)` lies in `A_{β+1}` whenever `p x = 0` and `x + e ∈ B_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c04"]
theorem g_smul_witness_mem (C : AlgBFOddCondData p hA hB α a b) {x : B} (e : tupleSubgroup b)
    {β : Ordinal.{0}} (hx : p • x = 0) (h : x + e ∈ ulmSubgroup p β (G := B))
    (hβ : Order.succ β < ω * α + ω) :
    (C.iso.equiv (p • e) : A) ∈ ulmSubgroup p (Order.succ β) (G := A) :=
  heightFloorAt_of_heights p C.iso C.heights (Order.succ β) hβ.le (p • e)
    (by simpa using (smul_witness_mem p hx h).2)

/-- **The element `z_j`.** Under the same hypotheses there is `z ∈ A_β` with `p z = g(p e)`, since
`A_{β+1} = p A_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c05"]
theorem exists_z (C : AlgBFOddCondData p hA hB α a b) {x : B} (e : tupleSubgroup b)
    {β : Ordinal.{0}} (hx : p • x = 0) (h : x + e ∈ ulmSubgroup p β (G := B))
    (hβ : Order.succ β < ω * α + ω) :
    ∃ z ∈ ulmSubgroup p β (G := A), p • z = (C.iso.equiv (p • e) : A) :=
  (mem_ulmSubgroup_succ_iff p β _).mp (g_smul_witness_mem p hA hB C e hx h hβ)

omit [Fact p.Prime] in
/-- **`w'_j` has order `p`.** If `p z = g(p e)` then `w' = z - g(e)` has `p w' = 0`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c06"]
theorem smul_w'_eq_zero (g : TupleIsoMap a b) (e : tupleSubgroup b) {z : A}
    (hz : p • z = (g.equiv (p • e) : A)) : p • (z - (g.equiv e : A)) = 0 := by
  rw [smul_sub, hz]
  simp

omit [Fact p.Prime] in
/-- **`w'_j` is an admissible image of `x_j`.** Sending `x + e ↦ z` and `e ↦ g(e)` sends `x` to
`w' = z - g(e)`, and this respects what is known of `x`: `p w' = 0` (as `p x = 0`) and
`w' + g(e) = z ∈ A_β` (as `x + e ∈ B_β`). -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c07"]
theorem w'_admissible (g : TupleIsoMap a b) (e : tupleSubgroup b) {β : Ordinal.{0}} {z : A}
    (hzβ : z ∈ ulmSubgroup p β (G := A)) (hz : p • z = (g.equiv (p • e) : A)) :
    p • (z - (g.equiv e : A)) = 0 ∧ (z - (g.equiv e : A)) + (g.equiv e : A) ∈ ulmSubgroup p β :=
  ⟨smul_w'_eq_zero p g e hz, by rwa [sub_add_cancel]⟩

omit [Fact p.Prime] in
/-- **The family of admissible images.** Every `w ∈ w' + P_β(A)` is admissible as well:
`p w = 0` and `w + g(e) ∈ A_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c08"]
theorem w_admissible (g : TupleIsoMap a b) (e : tupleSubgroup b) {β : Ordinal.{0}} {z w : A}
    (hzβ : z ∈ ulmSubgroup p β (G := A)) (hz : p • z = (g.equiv (p • e) : A))
    (hw : w - (z - (g.equiv e : A)) ∈ pSocleAt p β (G := A)) :
    p • w = 0 ∧ w + (g.equiv e : A) ∈ ulmSubgroup p β (G := A) := by
  obtain ⟨hw0, hwβ⟩ := (mem_pSocleAt p β _).mp hw
  refine ⟨?_, ?_⟩
  · rw [← sub_add_cancel w (z - (g.equiv e : A)), smul_add, hw0, smul_w'_eq_zero p g e hz,
      add_zero]
  · rw [show w + (g.equiv e : A) = (w - (z - (g.equiv e : A))) + z by abel]
    exact add_mem hwβ hzβ

-- The paper's `Z = P(A) / (⟨ā⟩ ∩ P(A))` is the library's room `R_0(A, ⟨ā⟩)`.
attribute [paper_claim "thm:bf/proof-odd-step1-heights/c09"] room

-- The paper's `Z_β ≤ Z` is the library's `roomSubspace`, the image of `R_β(A, ⟨ā⟩)`.
attribute [paper_claim "thm:bf/proof-odd-step1-heights/c11"] roomSubspace

/-- **`Z_β` is the image of `P_β(A)`.** A class of `Z = R_0(A, E)` lies in `Z_β` if and only if
it is the class of an element of `P(A) ∩ A_β`; so `Z_β = ((E ∩ P(A)) + P_β(A)) / (E ∩ P(A))`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c11"]
theorem mem_roomSubspace_iff (E : AddSubgroup A) (β : Ordinal.{0}) (q : room p E 0) :
    q ∈ roomSubspace p E β ↔ ∃ y : pSocleAt p (0 : Ordinal.{0}) (G := A),
      (y : A) ∈ ulmSubgroup p β (G := A) ∧ (roomSubmodule p E 0).mkQ y = q := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := (roomSubmodule p E β).mkQ_surjective u
    exact ⟨⟨x, pSocleAt_antitone p (bot_le : (0 : Ordinal) ≤ β) x.property⟩, x.2.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(roomSubmodule p E β).mkQ ⟨y, (mem_pSocleAt p β _).mpr
      ⟨((mem_pSocleAt p 0 _).mp y.2).1, hy⟩⟩, rfl⟩

/-- **`R_β(A, E) ≅ Z_β ≤ Z`.** The room `R_β(A, E) = P_β(A) / (E ∩ P_β(A))` is isomorphic to its
image `Z_β` in `Z = R_0(A, E)` (`roomEquivSubspace`); `mem_roomSubspace_iff` identifies `Z_β`
with `((E ∩ P(A)) + P_β(A)) / (E ∩ P(A))`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c10"]
theorem room_equiv_roomSubspace (E : AddSubgroup A) (β : Ordinal.{0}) :
    Nonempty (room p E β ≃ₗ[ZMod p] roomSubspace p E β) :=
  ⟨roomEquivSubspace p E β⟩

/-- **`dim Z_β = dim R_β(A, E)`** (`roomSubspace_rank`). -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c12"]
theorem rank_roomSubspace (E : AddSubgroup A) (β : Ordinal.{0}) :
    Module.rank (ZMod p) (roomSubspace p E β) = Module.rank (ZMod p) (room p E β) :=
  roomSubspace_rank p E β

/-- In the middle case `g` does not lower heights at any level: up to `ω·α + ω` by the height
clause, and above it because `B_{ω·α+ω} = 0`. This is what the library's base map needs. -/
theorem middle_floor (C : AlgBFOddCondData p hA hB α a b) (hmid : MiddleCase p hA hB α) :
    IsHeightFloorOn p C.iso.equiv.toAddMonoidHom :=
  AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hA hB C hmid.2.2

-- The paper's map `Φ : V → Z` is the library's base map `challengeHeightCellBaseMap`.
attribute [paper_claim "thm:bf/proof-odd-step1-heights/c15"]
  FiniteChallenge.challengeHeightCellBaseMap

/-- **The map `Φ`.** The library's base map `Φ : V → Z` sends each basis vector `v_j` to the class
`[w'_j]` of an element `w'_j = z_j - g(b_j)` as in the paper: `x_j` represents `v_j`, the witness
`b_j ∈ ⟨b̄⟩` has `x_j + b_j ∈ B_{r_j}`, and `z_j ∈ A_{r_j}` has `p z_j = g(p b_j)`. (The library
chooses its own `z_j`, through the jump residue of `v_j`; the paper's `z_j` is any such element.
The library's jump residue `π_β` sends the class of `e + z`, `e ∈ ⟨b̄⟩`, `z ∈ B_β`, to `[p e]`,
the negative of the paper's convention, and its anchor `LocalSocleLift.sourceBasisAnchor` is
`-b_j`; kernels and ranks agree, and the statement below is in the paper's signs.)
The proof reads `w'_j` off `LocalSocleLift.targetBasisSocle_spec` with the selector `L = Φ`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c15"]
theorem baseMap_basis_eq (C : AlgBFOddCondData p hA hB α a b) (hmid : MiddleCase p hA hB α)
    {m : ℕ} (v : Basis (Fin m) (ZMod p) (V p α b D)) (r : Fin m → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach v r (W p α b D)) (j : Fin m) :
    ∃ (x : FiniteChallenge.challengeSocle p (Dhi p α b D)) (e : tupleSubgroup b) (z : A)
      (w' : pSocleAt p (0 : Ordinal.{0}) (G := A)),
      cls p α b D x = v j ∧ (x : B) + e ∈ ulmSubgroup p (r j) (G := B) ∧
      z ∈ ulmSubgroup p (r j) (G := A) ∧ p • z = (C.iso.equiv (p • e) : A) ∧
      (w' : A) = z - C.iso.equiv e ∧
      FiniteChallenge.challengeHeightCellBaseMap p C.iso.equiv.toAddMonoidHom
          (middle_floor p hA hB C hmid) v r hcompat (v j) =
        (roomSubmodule p (tupleSubgroup a) 0).mkQ w' := by
  set φ := C.iso.equiv.toAddMonoidHom
  set Φ := FiniteChallenge.challengeHeightCellBaseMap p φ (middle_floor p hA hB C hmid) v r hcompat
  have haccess : ∀ i, Φ (v i) ∈ (HeightRado.affineAccess Φ (roomSubspace p (tupleSubgroup a)) v r i :
      Set (room p (tupleSubgroup a) 0)) :=
    fun i ↦ by
      show Φ (v i) - Φ (v i) ∈ roomSubspace p (tupleSubgroup a) (r i)
      convert (roomSubspace p (tupleSubgroup a) (r i)).zero_mem using 1
      exact sub_self _
  obtain ⟨hq, hy⟩ :=
    LocalSocleLift.targetBasisSocle_spec p φ (middle_floor p hA hB C hmid) v r hcompat Φ haccess j
  set e0 := LocalSocleLift.sourceBasisAnchor p v r hcompat j
  set y := LocalSocleLift.targetBasisSocle p φ (middle_floor p hA hB C hmid) v r hcompat Φ haccess j
  have hy0 : p • (y : A) = 0 := ((mem_pSocleAt p 0 _).mp y.2).1
  refine ⟨LocalSocleLift.sourceBasisSocle p v j, -e0, (y : A) - (φ e0 : A), y,
    LocalSocleLift.sourceBasisSocle_quotient p v j, ?_, hy, ?_, ?_, hq.symm⟩
  · simpa [sub_eq_add_neg] using LocalSocleLift.sourceBasisSocle_sub_anchor_mem p v r hcompat j
  · simp [φ, smul_sub, hy0]
  · simp [φ]

-- The paper's affine sets `L_j = Φ(v_j) + Z_{r_j}` are the library's `affineAccess`.
attribute [paper_claim "thm:bf/proof-odd-step1-heights/c16"] HeightRado.affineAccess

/-- **The affine set `L_j`.** If `Φ(v_j) = [w'_j]`, then `L_j = Φ(v_j) + Z_{r_j}` is the set of
classes `[w]` of the elements `w ∈ w'_j + P_{r_j}(A)`, the admissible images of `x_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c16"]
theorem affineAccess_eq {E : AddSubgroup A} {m : ℕ} (v : Basis (Fin m) (ZMod p) (V p α b D))
    (r : Fin m → Ordinal.{0}) (Φ : V p α b D →ₗ[ZMod p] room p E 0) (j : Fin m)
    (w' : pSocleAt p (0 : Ordinal.{0}) (G := A)) (hw' : Φ (v j) = (roomSubmodule p E 0).mkQ w') :
    HeightRado.affineAccess Φ (roomSubspace p E) v r j =
      {q | ∃ w : pSocleAt p (0 : Ordinal.{0}) (G := A), (w : A) - w' ∈ pSocleAt p (r j) (G := A) ∧
        (roomSubmodule p E 0).mkQ w = q} := by
  ext q
  change q - Φ (v j) ∈ roomSubspace p E (r j) ↔ _
  rw [hw', mem_roomSubspace_iff]
  constructor
  · rintro ⟨y, hy, hyq⟩
    refine ⟨w' + y, ?_, ?_⟩
    · simpa using (mem_pSocleAt p _ _).mpr ⟨((mem_pSocleAt p 0 _).mp y.2).1, hy⟩
    · rw [map_add, hyq]
      abel
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w - w', ((mem_pSocleAt p _ _).mp hw).2, by rw [map_sub]⟩


end Images

/-! ### The choices of Step 1 and the map `g_1` -/

section Extension

variable [Fact p.Prime] {n : ℕ} {a : Fin n → A} {b : Fin n → B}

/-- **The choices made in Step 1**, for the isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` and the challenge `D`. The
paper fixes a basis of `V` adapted to the filtration, then for each basis vector `v_j` a
representative `x_j`, a witness `b_j`, an element `z_j` and finally an image `w_j` taken from the
family `w'_j + P_{r_j}(A)`, where `w'_j = z_j - g(b_j)`. Claim 2 is about every such choice. -/
structure Step1Choice (α : Ordinal.{0}) (g : TupleIsoMap a b) (D : AddSubgroup B) where
  /-- The dimension `m` of `V`. -/
  m : ℕ
  /-- The basis `v_1, …, v_m` of `V`. -/
  v : Basis (Fin m) (ZMod p) (V p α b D)
  /-- The reaches `r_j = r(v_j)` (`classReach_basis_eq`). -/
  r : Fin m → Ordinal.{0}
  /-- `W_β = span {v_j : r_j ≥ β}` for every `β`. -/
  compat : HeightRado.CompatibleWithReach v r (W p α b D)
  /-- The representatives `x_j ∈ D_hi ∩ P(B)`. -/
  x : Fin m → FiniteChallenge.challengeSocle p (Dhi p α b D)
  /-- `x_j` represents `v_j`. -/
  x_cls : ∀ j, cls p α b D (x j) = v j
  /-- The witnesses `b_j ∈ ⟨b̄⟩`. -/
  wit : Fin m → tupleSubgroup b
  /-- `x_j + b_j ∈ B_{r_j}`. -/
  wit_mem : ∀ j, (x j : B) + (wit j : B) ∈ ulmSubgroup p (r j) (G := B)
  /-- The elements `z_j ∈ A`. -/
  z : Fin m → A
  /-- `z_j ∈ A_{r_j}`. -/
  z_mem : ∀ j, z j ∈ ulmSubgroup p (r j) (G := A)
  /-- `p z_j = g(p b_j)`. -/
  z_smul : ∀ j, p • z j = (g.equiv (p • wit j) : A)
  /-- The chosen images `w_j`. -/
  w : Fin m → A
  /-- `w_j ∈ w'_j + P_{r_j}(A)`, where `w'_j = z_j - g(b_j)`. -/
  w_mem : ∀ j, w j - (z j - (g.equiv (wit j) : A)) ∈ pSocleAt p (r j) (G := A)

variable {p} {α : Ordinal.{0}} {g : TupleIsoMap a b} {D : AddSubgroup B}

/-- An element of `⟨b̄⟩`, as an element of `B_1`. -/
abbrev ofTuple (e : tupleSubgroup b) : B₁ p α b D :=
  ⟨e, AddSubgroup.mem_sup_left e.2⟩

namespace Step1Choice

variable (c : Step1Choice p α g D)

/-- The representative `x_j`, as an element of `B_1`. -/
abbrev x₁ (j : Fin c.m) : B₁ p α b D :=
  ⟨c.x j, AddSubgroup.mem_sup_right ⟨(c.x j).2, (c.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)).2⟩⟩

/-- `p w_j = 0`: the chosen images have order `p` (`w_admissible`). -/
theorem smul_w (j : Fin c.m) : p • c.w j = 0 :=
  (w_admissible p g (c.wit j) (c.z_mem j) (c.z_smul j) (c.w_mem j)).1

/-- The class in `V` of `Σ n_j x_j` is `Σ n_j v_j`. -/
theorem cls_sum (k : Fin c.m → ℕ) :
    cls p α b D (∑ j, k j • c.x j) = ∑ j, (k j : ZMod p) • c.v j := by
  simp [map_sum, map_nsmul, c.x_cls, Nat.cast_smul_eq_nsmul]

theorem coe_sum_x (k : Fin c.m → ℕ) :
    ((∑ j, k j • c.x j : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B) =
      ∑ j, k j • (c.x j : B) := by
  simp

/-- Uniqueness of the normal form. -/
theorem normal_form_unique {e e' : tupleSubgroup b} {k k' : Fin c.m → Fin p}
    (h : (e : B) + ∑ j, (k j : ℕ) • (c.x j : B) = e' + ∑ j, (k' j : ℕ) • (c.x j : B)) :
    e = e' ∧ k = k' := by
  set s := ∑ j, (k j : ℕ) • c.x j
  set s' := ∑ j, (k' j : ℕ) • c.x j
  have hss : ((s - s' : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B) ∈ tupleSubgroup b := by
    have : ((s - s' : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B) = e' - e := by
      have h1 := c.coe_sum_x (fun j ↦ (k j : ℕ))
      have h2 := c.coe_sum_x (fun j ↦ (k' j : ℕ))
      simp only [Submodule.coe_sub, AddSubgroup.coe_sub] at h1 h2 ⊢
      rw [h1, h2, sub_eq_sub_iff_add_eq_add, add_comm]
      exact h
    rw [this]
    exact sub_mem e'.2 e.2
  have hcls : cls p α b D (s - s') = 0 :=
    (LocalSocleLift.challengeQuotientMap_eq_zero_iff p _).mpr ⟨hss, (s - s').1.2⟩
  rw [map_sub, sub_eq_zero, c.cls_sum, c.cls_sum] at hcls
  have hrepr := congrArg (fun q ↦ ⇑(c.v.repr q)) hcls
  simp only [Basis.repr_sum_self] at hrepr
  have hk : k = k' := funext fun j ↦ Fin.ext <| by
    have := congrFun hrepr j
    rw [← ZMod.val_cast_of_lt (k j).2, ← ZMod.val_cast_of_lt (k' j).2]
    exact congrArg ZMod.val this
  subst hk
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- **Normal form in `B_1`.** Every element of `B_1 = ⟨b̄⟩ + (D_hi ∩ P(B))` can be written uniquely
as `b + Σ_j n_j x_j` with `b ∈ ⟨b̄⟩` and `0 ≤ n_j < p` (`n_j ∈ Fin p`). Existence: write the
element as `e + y` with `y ∈ D_hi ∩ P(B)`, expand the class of `y` in the basis `v`, and move the
difference, which lies in `⟨b̄⟩`, into `b`. Uniqueness: the classes of two such sums agree, so
their coefficients agree. The library does not need this: it glues `g_1` without a normal form
(`LocalFiniteEmbedding.exists_challengeSocleExtension`). -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c19"]
theorem normal_form (t : B₁ p α b D) :
    ∃! en : tupleSubgroup b × (Fin c.m → Fin p),
      (t : B) = en.1 + ∑ j, (en.2 j : ℕ) • (c.x j : B) := by
  obtain ⟨e, he, y, hy, hey⟩ := AddSubgroup.mem_sup.mp t.2
  let y' : FiniteChallenge.challengeSocle p (Dhi p α b D) := ⟨⟨y, hy.2⟩, hy.1⟩
  let coef : Fin c.m → ZMod p := c.v.repr (cls p α b D y')
  let k : Fin c.m → Fin p := fun j ↦ ⟨(coef j).val, ZMod.val_lt _⟩
  set s := ∑ j, ((k j : ℕ)) • c.x j
  have hcls : cls p α b D (y' - s) = 0 := by
    rw [map_sub, c.cls_sum, sub_eq_zero]
    conv_lhs => rw [← c.v.sum_repr (cls p α b D y')]
    simp [k, coef]
  have hF : ((y' - s : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B) ∈ tupleSubgroup b :=
    ((LocalSocleLift.challengeQuotientMap_eq_zero_iff p _).mp hcls).1
  have hrep : (t : B) = (e + ((y' - s : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B)) +
      ∑ j, (k j : ℕ) • (c.x j : B) := by
    have hs := c.coe_sum_x (fun j ↦ (k j : ℕ))
    simp only [Submodule.coe_sub, AddSubgroup.coe_sub] at hs ⊢
    rw [hs, ← hey]
    simp only [y']
    abel
  refine ⟨(⟨e + ((y' - s : FiniteChallenge.challengeSocle p (Dhi p α b D)) : B), add_mem he hF⟩, k),
    hrep, fun en hen ↦ ?_⟩
  obtain ⟨h1, h2⟩ := c.normal_form_unique (e' := ⟨_, add_mem he hF⟩) (k' := k) (hen.symm.trans hrep)
  exact Prod.ext h1 h2

/-- A homomorphism `g_1 : B_1 → A` that agrees with `g` on `⟨b̄⟩` and sends each `x_j` to `w_j` is
given by the paper's formula `g_1(b + Σ_j n_j x_j) = g(b) + Σ_j n_j w_j`. -/
theorem apply_eq_formula (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (g.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) (t : B₁ p α b D) (e : tupleSubgroup b)
    (k : Fin c.m → ℕ) (ht : (t : B) = e + ∑ j, k j • (c.x j : B)) :
    g₁ t = (g.equiv e : A) + ∑ j, k j • c.w j := by
  have : t = ofTuple e + ∑ j, k j • c.x₁ j := Subtype.ext (by simp [ht])
  rw [this, map_add, map_sum, h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_nsmul, h2]

/-- **`g_1` is a well-defined homomorphism.** For the chosen `w_j` (which have `p w_j = 0`, as do
the `x_j`) there is a homomorphism `g_1 : B_1 → A` with
`g_1(b + Σ_j n_j x_j) = g(b) + Σ_j n_j w_j` for all `b ∈ ⟨b̄⟩` and all `n_j`; in particular it
extends `g` and sends `x_j` to `w_j`. The proof follows the library: extend `g` from
`⟨b̄⟩ ∩ P(B)` to a linear map `G` on `D_hi ∩ P(B)`, correct it into the linear map
`Φ = G + T ∘ q - G ∘ S ∘ q` with `Φ(x_j) = w_j` (where `q` is the quotient map to `V`, and `S`,
`T` send `v_j` to `x_j`, `w_j`), and glue `g` and `Φ` with
`LocalFiniteEmbedding.exists_challengeSocleExtension`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c18", paper_claim "thm:bf/proof-odd-step1-heights/c20"]
theorem exists_g₁ :
    ∃ g₁ : B₁ p α b D →+ A, (∀ e : tupleSubgroup b, g₁ (ofTuple e) = (g.equiv e : A)) ∧
      (∀ j, g₁ (c.x₁ j) = c.w j) ∧
      ∀ (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin c.m → ℕ),
        (t : B) = e + ∑ j, k j • (c.x j : B) → g₁ t = (g.equiv e : A) + ∑ j, k j • c.w j := by
  let φ : tupleSubgroup b →+ tupleSubgroup a := g.equiv.toAddMonoidHom
  have hwP (j : Fin c.m) : c.w j ∈ pSocleAt p (0 : Ordinal.{0}) (G := A) :=
    (mem_pSocleAt p 0 _).mpr ⟨c.smul_w j, by simp⟩
  obtain ⟨G, hG⟩ :=
    (LocalSocleLift.challengeMarkedSocleMap p φ (D := Dhi p α b D)).exists_extend
  let S := c.v.constr (ZMod p) c.x
  let T := c.v.constr (ZMod p) (fun j ↦ (⟨c.w j, hwP j⟩ : pSocleAt p (0 : Ordinal.{0}) (G := A)))
  let q := cls p α b D
  let Φ : FiniteChallenge.challengeSocle p (Dhi p α b D) →ₗ[ZMod p] pSocleAt p (0 : Ordinal.{0}) (G := A) :=
    G + T.comp q - G.comp (S.comp q)
  have hmark : Φ.comp (LocalSocleLift.challengeDenominator p (F := tupleSubgroup b)
      (D := Dhi p α b D)).subtype = LocalSocleLift.challengeMarkedSocleMap p φ := by
    refine LinearMap.ext fun u ↦ ?_
    have hq : q u = 0 := (LocalSocleLift.challengeQuotientMap_eq_zero_iff p _).mpr u.property
    simpa [Φ, hq] using LinearMap.congr_fun hG u
  obtain ⟨g₁', hg₁F, hg₁P⟩ := LocalFiniteEmbedding.exists_challengeSocleExtension p φ Φ hmark
  let g₁ : B₁ p α b D →+ A := (⊤ : AddSubgroup A).subtype.comp g₁'
  have hΦx (j : Fin c.m) : (Φ (c.x j) : A) = c.w j := by
    simp [Φ, S, T, q, c.x_cls]
  have h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (g.equiv e : A) := fun e ↦ hg₁F e
  have h2 : ∀ j, g₁ (c.x₁ j) = c.w j := fun j ↦
    (hg₁P ⟨(c.x j : B), (c.x j).2, (c.x j : pSocleAt p (0 : Ordinal.{0}) (G := B)).2⟩).trans (hΦx j)
  exact ⟨g₁, h1, h2, c.apply_eq_formula g₁ h1 h2⟩

/-- The element `b' = b - Σ_j n_j b_j ∈ ⟨b̄⟩` of the proof of Claim 2. -/
def bPrime (e : tupleSubgroup b) (k : Fin c.m → ℕ) : tupleSubgroup b :=
  e - ∑ j, k j • c.wit j

/-- The element `s = Σ_j n_j (x_j + b_j)` of the proof of Claim 2. -/
def s (k : Fin c.m → ℕ) : B :=
  ∑ j, k j • ((c.x j : B) + (c.wit j : B))

/-- The element `s' = Σ_j n_j (w_j + g(b_j))` of the proof of Claim 2. -/
def s' (k : Fin c.m → ℕ) : A :=
  ∑ j, k j • (c.w j + (g.equiv (c.wit j) : A))

theorem decomposition_source (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin c.m → ℕ)
    (ht : (t : B) = e + ∑ j, k j • (c.x j : B)) :
    (t : B) = (c.bPrime e k : B) + c.s k := by
  simp only [bPrime, s, AddSubgroup.coe_sub, AddSubgroup.val_finsetSum, AddSubgroup.coe_nsmul,
    smul_add, Finset.sum_add_distrib, ht]
  abel

/-- **Splitting off the high part.** Write `t = b + Σ_j n_j x_j ∈ B_1`. With
`b' = b - Σ_j n_j b_j`, `s = Σ_j n_j (x_j + b_j)` and `s' = Σ_j n_j (w_j + g(b_j))`, one has
`t = b' + s` and `g_1(t) = g(b') + s'`, for any homomorphism `g_1` extending `g` with
`g_1(x_j) = w_j`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c22"]
theorem decomposition (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (g.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin c.m → ℕ)
    (ht : (t : B) = e + ∑ j, k j • (c.x j : B)) :
    (t : B) = (c.bPrime e k : B) + c.s k ∧ g₁ t = (g.equiv (c.bPrime e k) : A) + c.s' k := by
  refine ⟨c.decomposition_source t e k ht, ?_⟩
  rw [c.apply_eq_formula g₁ h1 h2 t e k ht]
  simp only [bPrime, s', map_sub, map_sum, map_nsmul, AddSubgroup.coe_sub,
    AddSubgroup.val_finsetSum, AddSubgroup.coe_nsmul, smul_add, Finset.sum_add_distrib]
  abel

/-- **The pieces are high.** For each `j`: `x_j + b_j ∈ B_{r_j}`, `w_j + g(b_j) ∈ z_j + P_{r_j}(A)`,
so `w_j + g(b_j) ∈ A_{r_j}`, and `r_j ≥ ω·α` (every basis vector lies in `W_{ω·α} = V`). -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c23"]
theorem pieces_mem (j : Fin c.m) :
    (c.x j : B) + (c.wit j : B) ∈ ulmSubgroup p (c.r j) (G := B) ∧
      (c.w j + (g.equiv (c.wit j) : A)) - c.z j ∈ pSocleAt p (c.r j) (G := A) ∧
      c.w j + (g.equiv (c.wit j) : A) ∈ ulmSubgroup p (c.r j) (G := A) ∧
      ω * α ≤ c.r j := by
  have hsub : (c.w j + (g.equiv (c.wit j) : A)) - c.z j = c.w j - (c.z j - g.equiv (c.wit j)) := by
    abel
  refine ⟨c.wit_mem j, hsub ▸ c.w_mem j, ?_, ?_⟩
  · rw [show c.w j + (g.equiv (c.wit j) : A) = (c.w j - (c.z j - g.equiv (c.wit j))) + c.z j by
      abel]
    exact add_mem ((mem_pSocleAt p _ _).mp (c.w_mem j)).2 (c.z_mem j)
  · exact (basis_mem_W_iff p c.compat j (ω * α)).mp (by rw [W_omega_mul_eq_top]; trivial)

/-- If every `j` with `n_j ≠ 0` has `r_j ≥ β`, then `s ∈ B_β` and `s' ∈ A_β`. -/
theorem s_mem {β : Ordinal.{0}} (k : Fin c.m → ℕ) (hk : ∀ j, k j ≠ 0 → β ≤ c.r j) :
    c.s k ∈ ulmSubgroup p β (G := B) ∧ c.s' k ∈ ulmSubgroup p β (G := A) := by
  refine ⟨sum_mem fun j _ ↦ ?_, sum_mem fun j _ ↦ ?_⟩
  · by_cases hj : k j = 0
    · simp [hj]
    · exact nsmul_mem (ulmSubgroup_antitone p (hk j hj) (c.pieces_mem j).1) _
  · by_cases hj : k j = 0
    · simp [hj]
    · exact nsmul_mem (ulmSubgroup_antitone p (hk j hj) (c.pieces_mem j).2.2.1) _

end Step1Choice

end Extension

/-! ### Claim 2 -/

section ClaimTwo

variable [Fact p.Prime] {n : ℕ} {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
variable {D : AddSubgroup B}

omit [Fact p.Prime] in
/-- If `x ∈ X_γ` implies `y ∈ Y_γ` for every `γ ≤ θ`, then `min {h(x), θ} ≤ min {h(y), θ}`. -/
theorem min_ulmHeight_le_of_forall [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (x : X) (y : Y) (θ : Ordinal.{0})
    (h : ∀ γ ≤ θ, x ∈ ulmSubgroup p γ (G := X) → y ∈ ulmSubgroup p γ (G := Y)) :
    min (ulmHeight p x) (θ : WithTop Ordinal.{0}) ≤ min (ulmHeight p y) θ :=
  (HillInvariants.min_le_min_iff_forall _ _ θ).mpr fun γ hγ hx ↦
    (mem_ulmSubgroup_iff_le_ulmHeight p y γ).mp
      (h γ hγ ((mem_ulmSubgroup_iff_le_ulmHeight p x γ).mpr hx))

omit [Fact p.Prime] in
/-- Adding an element of `X_θ` does not change `min {h(·), θ}`. -/
theorem min_ulmHeight_add_of_mem [Fact p.Prime] {X : Type*} [AddCommGroup X] {θ : Ordinal.{0}}
    (x : X) {y : X} (hy : y ∈ ulmSubgroup p θ (G := X)) :
    min (ulmHeight p (x + y)) (θ : WithTop Ordinal.{0}) = min (ulmHeight p x) θ :=
  le_antisymm
    (min_ulmHeight_le_of_forall p _ _ θ fun γ hγ h ↦ by
      simpa using (ulmSubgroup p γ).sub_mem h (ulmSubgroup_antitone p hγ hy))
    (min_ulmHeight_le_of_forall p _ _ θ fun γ hγ h ↦
      (ulmSubgroup p γ).add_mem h (ulmSubgroup_antitone p hγ hy))

omit [Fact p.Prime] in
/-- If `min {h(x), θ} = min {h(y), θ}` then `x ∈ X_γ ↔ y ∈ Y_γ` for every `γ ≤ θ`. -/
theorem mem_iff_of_min_eq [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {x : X} {y : Y} {θ : Ordinal.{0}}
    (h : min (ulmHeight p x) (θ : WithTop Ordinal.{0}) = min (ulmHeight p y) θ)
    {γ : Ordinal.{0}} (hγ : γ ≤ θ) :
    x ∈ ulmSubgroup p γ (G := X) ↔ y ∈ ulmSubgroup p γ (G := Y) := by
  have hγθ : (γ : WithTop Ordinal.{0}) ≤ θ := WithTop.coe_le_coe.mpr hγ
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  constructor
  · intro hx
    have := le_min hx hγθ
    rw [h] at this
    exact this.trans (min_le_left _ _)
  · intro hy
    have := le_min hy hγθ
    rw [← h] at this
    exact this.trans (min_le_left _ _)

variable {hA : IsReducedPGroup p A} {hB : IsReducedPGroup p B}

/-- By the height clause (e), `g` is height preserving below `ω·α`:
`min {h(e), ω·α} = min {h(g e), ω·α}` for `e ∈ ⟨b̄⟩`. -/
theorem g_min_eq (C : AlgBFOddCondData p hA hB α a b) (e : tupleSubgroup b) :
    min (ulmHeight p (e : B)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
      min (ulmHeight p (C.iso.equiv e : A)) (ω * α : Ordinal.{0}) := by
  rcases C.heights e with ⟨heq, _⟩ | ⟨hle, hmin⟩
  · rw [heq]
  · have hle' : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (e : B) := hle
    have h2 : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (C.iso.equiv e : A) :=
      (le_min hle' (WithTop.coe_le_coe.mpr le_self_add)).trans hmin
    rw [min_eq_right hle', min_eq_right h2]

/-- **The choices of Step 1 can be made.** In the middle case, with `D ⊇ ⟨b̄⟩` finite, there is a
`Step1Choice`: the basis of `exists_basis_reach_spans`, whose reaches lie below `ω·α + ω`
(`classReach_lt_cap`), representatives and witnesses (`exists_representative_witness`), the
elements `z_j` (`exists_z`, which applies since `r_j + 1 < ω·α + ω`), and `w_j = w'_j`. So the
hypotheses of Claim 2 are not vacuous. -/
theorem exists_step1Choice (C : AlgBFOddCondData p hA hB α a b) (hmid : MiddleCase p hA hB α)
    (hbD : tupleSubgroup b ≤ D) (hD : Set.Finite (D : Set B)) :
    Nonempty (Step1Choice p α C.iso D) := by
  obtain ⟨m, v, hv⟩ := exists_basis_reach_spans p (α := α) hB hbD hD
  have hlt (j : Fin m) := classReach_lt_cap p hA hB hmid (v j) (v.ne_zero j)
  let r : Fin m → Ordinal.{0} := fun j ↦ (classReach p (tupleSubgroup b) (v j)).untop
    (ne_top_of_lt (hlt j))
  have hr (j : Fin m) : ((r j : Ordinal.{0}) : WithTop Ordinal.{0}) =
      classReach p (tupleSubgroup b) (v j) := WithTop.coe_untop _ _
  have compat : HeightRado.CompatibleWithReach v r (W p α b D) := fun β ↦ by
    rw [hv β]
    congr 2
    ext j
    simp only [Set.mem_ofPred_eq, ← hr, WithTop.coe_le_coe]
  choose x hx e he hxe using fun j ↦ exists_representative_witness p compat j
  have hsucc (j : Fin m) : Order.succ (r j) < ω * α + ω :=
    (Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).succ_lt
      (WithTop.coe_lt_coe.mp ((hr j).symm ▸ hlt j))
  have hx0 (j : Fin m) : p • (x j : B) = 0 :=
    ((mem_pSocleAt p 0 _).mp (x j : pSocleAt p (0 : Ordinal.{0}) (G := B)).2).1
  choose z hz hzs using fun j ↦ exists_z p hA hB C ⟨e j, he j⟩ (hx0 j) (hxe j) (hsucc j)
  exact ⟨⟨m, v, r, compat, x, hx, fun j ↦ ⟨e j, he j⟩, hxe, z, hz, hzs,
    fun j ↦ z j - (C.iso.equiv ⟨e j, he j⟩ : A), fun j ↦ by simp⟩⟩

namespace Step1Choice

variable {p} {C : AlgBFOddCondData p hA hB α a b} (c : Step1Choice p α C.iso D)

/-- **Below `ω·α` only `b'` matters.** Since `s ∈ B_{ω·α}` and `s' ∈ A_{ω·α}`, one has
`min {h(t), ω·α} = min {h(b'), ω·α}` and `min {h(g_1 t), ω·α} = min {h(g b'), ω·α}`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c24"]
theorem min_eq_bPrime (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) (t : B₁ p α b D) (e : tupleSubgroup b) (k : Fin c.m → ℕ)
    (ht : (t : B) = e + ∑ j, k j • (c.x j : B)) :
    c.s k ∈ ulmSubgroup p (ω * α) (G := B) ∧ c.s' k ∈ ulmSubgroup p (ω * α) (G := A) ∧
      min (ulmHeight p (t : B)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
        min (ulmHeight p (c.bPrime e k : B)) (ω * α : Ordinal.{0}) ∧
      min (ulmHeight p (g₁ t)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
        min (ulmHeight p (C.iso.equiv (c.bPrime e k) : A)) (ω * α : Ordinal.{0}) := by
  obtain ⟨hs, hs'⟩ := c.s_mem k fun j _ ↦ (c.pieces_mem j).2.2.2
  obtain ⟨ht1, ht2⟩ := c.decomposition g₁ h1 h2 t e k ht
  exact ⟨hs, hs', by rw [ht1, min_ulmHeight_add_of_mem p _ hs],
    by rw [ht2, min_ulmHeight_add_of_mem p _ hs']⟩

/-- **`g_1` is height preserving below `ω·α`:** `min {h(t), ω·α} = min {h(g_1 t), ω·α}` for every
`t ∈ B_1`, because `g` is. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c25"]
theorem g₁_min_eq (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) (t : B₁ p α b D) :
    min (ulmHeight p (t : B)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
      min (ulmHeight p (g₁ t)) (ω * α : Ordinal.{0}) := by
  obtain ⟨⟨e, k⟩, ht, -⟩ := c.normal_form t
  obtain ⟨-, -, hb, hg⟩ := c.min_eq_bPrime g₁ h1 h2 t e (fun j ↦ k j) ht
  rw [hb, hg, g_min_eq p C]

/-- **High elements of `B_1` use only high basis vectors.** If `t = b + Σ_j n_j x_j ∈ B_β` with
`0 ≤ n_j < p`, then `b` witnesses that the class of `Σ_j n_j x_j` lies in
`W_β = span {v_j : r_j ≥ β}`, so `n_j = 0` whenever `r_j < β`. The paper needs this for
`ω·α < β ≤ ω·α + ω`; it holds for every `β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c26"]
theorem coeff_eq_zero {β : Ordinal.{0}} (t : B₁ p α b D) (htβ : (t : B) ∈ ulmSubgroup p β (G := B))
    (e : tupleSubgroup b) (k : Fin c.m → Fin p) (ht : (t : B) = e + ∑ j, (k j : ℕ) • (c.x j : B)) :
    cls p α b D (∑ j, (k j : ℕ) • c.x j) ∈ W p α b D β ∧ ∀ j, c.r j < β → k j = 0 := by
  have hW : cls p α b D (∑ j, (k j : ℕ) • c.x j) ∈ W p α b D β := by
    refine (mem_W_iff_exists_witness p _ β).mpr ⟨e, e.2, ?_⟩
    rw [c.coe_sum_x, add_comm, ← ht]
    exact htβ
  refine ⟨hW, fun j hj ↦ Fin.ext ?_⟩
  rw [c.compat β, c.cls_sum, Basis.mem_span_image] at hW
  have hj' : j ∉ (↑(c.v.repr (∑ i, ((k i : ℕ) : ZMod p) • c.v i)).support : Set (Fin c.m)) :=
    fun hmem ↦ (not_le.mpr hj) (hW hmem)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, not_not, Basis.repr_sum_self] at hj'
  have := congrArg ZMod.val hj'
  rwa [ZMod.val_cast_of_lt (k j).2, ZMod.val_zero] at this

/-- **Then the high part is high.** If `t = b + Σ_j n_j x_j ∈ B_β` with `0 ≤ n_j < p`, then
`s ∈ B_β`, `s' ∈ A_β`, and `b' = t - s ∈ ⟨b̄⟩ ∩ B_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c27"]
theorem high_parts_mem {β : Ordinal.{0}} (t : B₁ p α b D)
    (htβ : (t : B) ∈ ulmSubgroup p β (G := B)) (e : tupleSubgroup b) (k : Fin c.m → Fin p)
    (ht : (t : B) = e + ∑ j, (k j : ℕ) • (c.x j : B)) :
    c.s (fun j ↦ k j) ∈ ulmSubgroup p β (G := B) ∧ c.s' (fun j ↦ k j) ∈ ulmSubgroup p β (G := A) ∧
      (c.bPrime e (fun j ↦ k j) : B) ∈ ulmSubgroup p β (G := B) := by
  have hk : ∀ j, (k j : ℕ) ≠ 0 → β ≤ c.r j := fun j hj ↦ not_lt.mp fun hlt ↦
    hj (by rw [(c.coeff_eq_zero t htβ e k ht).2 j hlt]; rfl)
  obtain ⟨hs, hs'⟩ := c.s_mem (fun j ↦ k j) hk
  refine ⟨hs, hs', ?_⟩
  have := c.decomposition_source t e (fun j ↦ k j) ht
  rw [eq_sub_of_add_eq this.symm]
  exact sub_mem htβ hs

/-- **`g_1` does not lower heights up to `ω·α + ω`.** If `β ≤ ω·α + ω` and `t ∈ B_1 ∩ B_β`, then
`g(b') ∈ A_β`, since `g` is height nondecreasing below `ω·α + ω`, and so
`g_1(t) = g(b') + s' ∈ A_β`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c28"]
theorem g₁_mem {β : Ordinal.{0}} (hβ : β ≤ ω * α + ω) (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) (t : B₁ p α b D)
    (htβ : (t : B) ∈ ulmSubgroup p β (G := B)) (e : tupleSubgroup b) (k : Fin c.m → Fin p)
    (ht : (t : B) = e + ∑ j, (k j : ℕ) • (c.x j : B)) :
    (C.iso.equiv (c.bPrime e (fun j ↦ k j)) : A) ∈ ulmSubgroup p β (G := A) ∧
      g₁ t ∈ ulmSubgroup p β (G := A) := by
  obtain ⟨-, hs', hb⟩ := c.high_parts_mem t htβ e k ht
  have hgb := heightFloorAt_of_heights p C.iso C.heights β hβ _ hb
  refine ⟨hgb, ?_⟩
  rw [(c.decomposition g₁ h1 h2 t e (fun j ↦ k j) ht).2]
  exact add_mem hgb hs'

/-- **Claim 2.** For every choice of the images `w_j ∈ w'_j + P_{r_j}(A)`, the homomorphism
`g_1 : B_1 → A` extending `g` with `g_1(x_j) = w_j` is height preserving below `ω·α` and height
nondecreasing below `ω·α + ω`, in the sense of the paper's definitions:
`min {h(t), ω·α} = min {h(g_1 t), ω·α}` and `min {h(t), ω·α + ω} ≤ min {h(g_1 t), ω·α + ω}`
for every `t ∈ B_1`.

This is what the paper's "`g_1` respects `[ω·α, ω·α + ω)`" means here. The paper defines
"respects" for isomorphisms only, and `g_1` need not be injective until the `w_j` are chosen by
Rado's theorem; the two height conditions, and the proof, do not use injectivity. Lean's
library proves only the second condition for its glued map, and only for an injective one
(`LocalFiniteEmbedding.exists_injective_heightFloor_challengeSocleExtension`); the first it proves
only for the final map on `D_hi` (the private `presBelow_hi`). The library-style form is
`claim_two_library`. -/
@[paper_claim "thm:bf/proof-odd-step1-heights/c21", paper_claim "thm:bf/proof-odd-step1-heights/c29"]
theorem claim_two (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) :
    (∀ t : B₁ p α b D, min (ulmHeight p (t : B)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
        min (ulmHeight p (g₁ t)) (ω * α : Ordinal.{0})) ∧
      ∀ t : B₁ p α b D,
        min (ulmHeight p (t : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          min (ulmHeight p (g₁ t)) (ω * α + ω : Ordinal.{0}) := by
  refine ⟨c.g₁_min_eq g₁ h1 h2, fun t ↦ min_ulmHeight_le_of_forall p _ _ _ fun γ hγ htγ ↦ ?_⟩
  obtain ⟨⟨e, k⟩, ht, -⟩ := c.normal_form t
  exact (c.g₁_mem hγ g₁ h1 h2 t htγ e k ht).2

/-- Claim 2 with `OddSetup.Star`: as a map into `(⊤ : AddSubgroup A)`, `g_1` satisfies the
homomorphism form of the invariant `⋆` (height preserving below `ω·α`, height nondecreasing below
`ω·α + ω`). It is `claim_two` with the two conditions bundled. -/
theorem claim_two_star (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) :
    OddSetup.Star p α (g₁.codRestrict ⊤ fun _ ↦ trivial) := by
  obtain ⟨hpres, hfloor⟩ := c.claim_two g₁ h1 h2
  exact fun t ↦ ⟨hpres t, hfloor t⟩

/-- Claim 2 in the library's vocabulary: as a map into `(⊤ : AddSubgroup A)`, `g_1` satisfies
`IsHeightPresBelowOn` at `ω·α` and `IsHeightFloorAt` at every `γ ≤ ω·α + ω`. -/
theorem claim_two_library (g₁ : B₁ p α b D →+ A)
    (h1 : ∀ e : tupleSubgroup b, g₁ (ofTuple e) = (C.iso.equiv e : A))
    (h2 : ∀ j, g₁ (c.x₁ j) = c.w j) :
    IsHeightPresBelowOn p (g₁.codRestrict ⊤ fun _ ↦ trivial) (ω * α) ∧
      ∀ γ ≤ ω * α + ω, IsHeightFloorAt p (g₁.codRestrict ⊤ fun _ ↦ trivial) γ := by
  obtain ⟨hpres, hfloor⟩ := c.claim_two g₁ h1 h2
  refine ⟨fun γ hγ t ↦ mem_iff_of_min_eq p (hpres t) hγ.le, fun γ hγ t htγ ↦ ?_⟩
  obtain ⟨⟨e, k⟩, ht, -⟩ := c.normal_form t
  exact (c.g₁_mem hγ g₁ h1 h2 t htγ e k ht).2

end Step1Choice

end ClaimTwo

end RAPs.Paper.BF.OddReachHeights
