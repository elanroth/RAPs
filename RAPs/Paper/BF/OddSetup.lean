/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs
import RAPs.Paper.Claim
import RAPs.Paper.HillInvariants
import RAPs.Paper.InducedSpaces
import RAPs.Paper.BF.Statement
import RAPs.Paper.BF.BaseLimit

/-!
# The odd case of the main theorem: its goals, the short case, and the plan of the middle case

This file follows the sufficiency direction of the main theorem at an odd rank `γ = 2α + 1`,
from the statement of the goals to the plan of the middle case. The groups `A` and `B` are the
library's `G` and `H`: the tuple `ā` lies in `A`, the challenge `d̄` is posed in `B` and answered
by `c̄` in `A`, and `g : ⟨b̄⟩ → ⟨ā⟩` sends `bᵢ` to `aᵢ`. Throughout, the conditions of part 1 of
the theorem hold at `α`; in Lean they are a term `C : AlgBFOddCondData p hA hB α a b`, whose
fields are clauses 1(a)–1(e), with `C.iso` the map `g`.

## The goals

To prove `(A, ā) ≤_{2α+1} (B, b̄)` one answers every finite tuple `d̄` in `B` by a tuple `c̄` in
`A` with `(B, b̄d̄) ≤_{2α} (A, āc̄)` (`bf_odd_iff_forall_challenge`). The parameter `α` is a
successor, a limit, or zero, and when `α = δ + 1` we have `ω·δ + ω = ω·α` (`alpha_cases`).

When `α = δ + 1`, the goals for the extended map are collected in the structure `SuccGoals`:
an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` extending `g`, the length goal, Ulm equality below `ω·δ`, Hill
domination and room equality on the window `[ω·δ, ω·α)`, and the height goal (`HeightGoal`).
These are the conditions of part 2 at `δ` with `A` and `B` exchanged (the paper's list
`Statement.PartTwoConditions`), so they give `(B, b̄d̄) ≤_{2δ+2} (A, āc̄)` by part 2 of the
theorem, `Statement.bf_even_iff` (`succGoals_give_bfRel`).

Clause 1(b) splits the proof into three cases on the lengths, exactly one of which holds
(`odd_cases`): short `λ_A = λ_B < ω·α` (`OddShortCase`), middle
`ω·α ≤ λ_B ≤ λ_A < ω·α + ω` (`OddMiddleCase`) and long `λ_B ≥ ω·α`, `λ_A ≥ ω·α + ω`
(`OddLongCase`).

When `α` is a limit or zero, `2α = α`, and the goals are the conditions of part 3 at `α`
(the library's `AlgBFLimitCondData`, with `A` and `B` exchanged), which give the relation by
part 3 of the theorem (`limit_goals`).

The goals other than the height goal come for free. Ulm equality is clause 1(c), and the
successor-case Ulm goal below `ω·δ` follows (`ulm_goal`). The length goal holds by its first
disjunct in the short case and by its second in the middle and long cases (`length_goal`). On
the window, clause 1(c) gives `f_β(B) = f_β(A)` (`ulm_window`); once the extension meets the
height goal it preserves heights below `β + 2 < ω·α`, and the Ulm–Hill Transfer Lemma
(`HillInvariants.hill_transfer`), applied to its inverse, gives Hill domination
(`hill_goal`). For the rooms: in the short case the extension is the restriction of an
isomorphism `B ≅ A`, which carries the rooms onto each other (`short_room`); in the middle and
long cases `P_β(A)` and `P_β(B)` have dimension `ℵ₀` for `β < ω·α` by Proposition `inf-room`
(`socles_aleph0`, from `InducedSpaces.rank_pSocleAt_eq_aleph0`), so both rooms have dimension
`ℵ₀` because `⟨āc̄⟩` and `⟨b̄d̄⟩` are finite (`rooms_aleph0`). So it remains to extend `g` to
an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` that meets the height goal: such an extension satisfies all the
goals (`succGoals_of_heightGoal`, `limitConditions_of_heightGoal`) and gives the relation
(`bfRel_of_heightGoal`).

## The short case

When `λ_A = λ_B < ω·α`, all Ulm invariants of `A` and `B` agree: below `ω·α` by 1(c), and from
the common length on both vanish (`short_ulm_eq`); so `A ≅ B` by Ulm's theorem
(`HillInvariants.ulm`; `short_iso`).
Every nonzero `x ∈ ⟨b̄⟩` has height below `λ_B < ω·α`, so 1(e) gives `h(g x) = h(x)`
(`short_heights`). Identifying `B` with `A` along an isomorphism `ψ : B ≅ A`, Kaplansky's
Exercise 38 (`BaseLimit.kaplansky_exercise_38`) extends the transported `g` to an automorphism
`σ` of `A`, and `ι = σ ∘ ψ : B ≅ A` extends `g` (`short_extends`). With `c̄ = ι(d̄)` the pairs
`(B, b̄d̄)` and `(A, āc̄)` are isomorphic, so `(B, b̄d̄) ≤_{2α} (A, āc̄)` by the remark after the
definition of the relations (`Statement.bf_of_addEquiv`; `short_bfRel_of_iso`; assembled in
`short_case_answer`).

## Notation for the middle and long cases

The subgroups `⟨ā⟩`, `⟨b̄⟩` and `D = ⟨b̄d̄⟩` are finite (`tuple_subgroups_finite`), and so is every
stage `B_i ≤ D` together with its image `A_i = g_i(B_i)` (`stage_finite`). While `D ⊄ B_i`,
Lemma `normalize` supplies `x ∈ D \ B_i` with `p x ∈ B_i`, proper with respect to `B_i`
(`exists_normalized`, from `HillInvariants.exists_normalized`).

## The plan of the middle case

Let `D_hi = B + (D ∩ B_{ω·α})` (`highPart`) and `B₁ = B + (D_hi ∩ P(B))` (`stepOneDomain`, the
library's `LocalFiniteEmbedding.challengeSocleDomain`). The invariant `⋆` is that the map
respects `[ω·α, ω·α + ω)` (`Star`). It is stated for homomorphisms, since the paper asserts it
of `g₁` before `g₁` is known to be injective; for an isomorphism it is
`HillInvariants.Respects` (`star_iff_respects`), and `star_iff` gives its filtration form. The
map `g` satisfies it by 1(e) (`g_star`). The extensions `g_i` are built, and shown to satisfy
`⋆`, in `RAPs.Paper.BF.OddRest`; here the untagged `response_star_of_boundedTarget` shows that the
map the library's construction ends with satisfies `⋆`.

## Auxiliary results

This file builds on `RAPs.Paper.HillInvariants` (Lemma `normalize`, the Ulm–Hill Transfer
Lemma, `Respects`, Ulm's theorem), `RAPs.Paper.InducedSpaces` (Proposition `inf-room`),
`RAPs.Paper.BF.Statement` (the lists of conditions of part 2, `bf_of_addEquiv`) and
`RAPs.Paper.BF.BaseLimit` (Kaplansky's Exercise 38, `ulmHeight_lt_ulmLength`).
`roomInvariant_map_addEquiv` (isomorphisms preserve rooms), `add_omega_le_of_lt_omega_mul`,
`heightGoal_symm`, `isHeightPresBelowOn_of_heightGoal` and `evenStrongData_of_heightGoal` are
proved here because neither the library nor those files state them in this form (the last two
repeat private library code).

## Setup sentences with no Lean statement

* `thm:bf/proof-odd-goals/c09`: "let `ω·δ ≤ β < ω·α`", the introduction of a variable.
* `thm:bf/proof-odd-short/c04`: "let `c̄ = g'(d̄)`"; in `short_room` and `short_case_answer` the
  answer is `fun j => ι (d j)`.
* `thm:bf/proof-odd-short/c06`: the plan of the middle and long cases (extend one element at a
  time, except for Step 1 of the middle case).
* `thm:bf/proof-odd-short/c08`: the plan to extend `g : B → A` to `g : D → C` with
  `C = ⟨āc̄⟩`.
* `thm:bf/proof-odd-short/c09`: the sequence `B = B₀ ⊆ B₁ ⊆ ⋯ = D` with maps `g_i`, `g₀ = g`.
  The library's stages (`LocalFiniteEmbedding.LocalFreeClimbStage`,
  `LocalFiniteEmbedding.LocalCutoffClimbStage`) also carry height conditions, so they are not
  tagged with this sentence.
* `thm:bf/proof-odd-middle/c04`, steps (2) and (3): the tag on `stepOneDomain` covers only the
  definition of `B₁` in step (1). Steps (2) and (3) of the plan have no Lean statement here; they
  are carried out in `RAPs.Paper.BF.OddRest`.
* `thm:bf/proof-odd-middle/c02`, `thm:bf/proof-odd-middle/c03`: the plan of the middle case
  (match the order-`p` part of `D_hi` together, then the rest one element at a time). Lean
  follows the same plan in
  `LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_reachableKernelRoomBudget` and
  `AlgebraicBFConditions.exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget`.

## Claims that Lean checks by a different argument

- `thm:bf/proof-odd-goals/c04`: the paper gets the relation from the induction hypothesis at
  `δ` (part 2); Lean calls the theorem itself (`Statement.bf_even_iff`), which the library
  proves by its own induction.
- `thm:bf/proof-odd-goals/c06`: the paper gets the relation from the induction hypothesis at
  `α` (part 3); Lean calls the theorem itself (`bf_limit_iff_algebraic`), which the library
  proves by its own induction.
- `thm:bf/proof-odd-goals/c15`: the paper gets the relation from the induction hypothesis at
  `δ` (part 2) or at `α` (part 3); `bfRel_of_heightGoal` calls the theorem itself (through
  `succGoals_give_bfRel` and `limit_goals`), which the library proves by its own induction.
  Moreover, in the short case the paper gets room equality only for the answer coming from the
  automorphism of the short case; `succGoals_of_heightGoal` proves it for every extension
  meeting the height goal, by telescoping the rooms along equal marked-graded invariants
  (`AlgBFEvenStrongCondData.roomInvariant_eq_of_shortLengths`). In the middle and long cases it
  follows the paper.

## Claims of this part that Lean does not check

* `thm:bf/proof-odd-middle/c07`: each extension `g_i` will respect `[ω·α, ω·α + ω)`. This is a
  plan; the extensions are built and shown to satisfy `⋆` in `RAPs.Paper.BF.OddRest`.
-/

open Ordinal Cardinal

universe u

namespace RAPs.Paper.BF.OddSetup

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Auxiliary results

Facts used below that the library does not state in the form needed here. -/

section Auxiliary

/-- If `β < ω·α` then `β + ω ≤ ω·α`. -/
theorem add_omega_le_of_lt_omega_mul {α β : Ordinal.{0}} (h : β < ω * α) : β + ω ≤ ω * α := by
  obtain ⟨q, hq, r, hr, rfl⟩ := lt_mul_iff.mp h
  rw [add_assoc, Ordinal.add_omega0 hr, ← Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt hq) ω

/-- An isomorphism `ι : G ≅ H` restricts to an isomorphism `P_β(G) ≅ P_β(H)`. -/
noncomputable def pSocleAtEquiv {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (ι : G ≃+ H) (β : Ordinal.{0}) :
    pSocleAt p β (G := G) ≃+ pSocleAt p β (G := H) where
  toFun x := ⟨ι x, by
    rw [← pSocleAt_map_iso (p := p) ι β]
    exact ⟨x, x.prop, rfl⟩⟩
  invFun y := ⟨ι.symm y, by
    rw [← AddSubgroup.mem_map_equiv, pSocleAt_map_iso (p := p) ι β]
    exact y.prop⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp

/-- An isomorphism `ι : G ≅ H` carries the room `R_β(G, E)` onto `R_β(H, ι E)`, so the two have
the same dimension. -/
theorem roomInvariant_map_addEquiv {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (ι : G ≃+ H) (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomInvariant p (E.map ι.toAddMonoidHom) β = roomInvariant p E β := by
  let e := pSocleAtEquiv p ι β
  let L : pSocleAt p β (G := G) ≃ₗ[ZMod p] pSocleAt p β (G := H) :=
    e.toLinearEquiv fun c x => ZMod.map_smul e.toAddMonoidHom c x
  have hmap : (roomSubmodule p E β).map (L : pSocleAt p β (G := G) →ₗ[ZMod p] _) =
      roomSubmodule p (E.map ι.toAddMonoidHom) β := by
    ext y
    simp only [Submodule.mem_map, roomSubmodule, roomDen, AddSubgroup.mem_toZModSubmodule,
      AddSubgroup.mem_comap, AddSubgroup.mem_inf, AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨x, ⟨hxE, hxP⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, (L x).prop⟩
    · rintro ⟨⟨x, hxE, hxy⟩, hyP⟩
      refine ⟨L.symm y, ⟨?_, (L.symm y).prop⟩, by simp⟩
      have : ((L.symm y : pSocleAt p β (G := G)) : G) = ι.symm y := rfl
      rw [this, ← hxy]
      simpa using hxE
  exact (LinearEquiv.rank_eq (Submodule.Quotient.equiv _ _ L hmap)).symm

end Auxiliary

/-! ## The standing assumptions

The groups `A` and `B` are the library's `G` and `H`: the tuple `ā` lives in `A`, the challenge
`d̄` is posed in `B` and answered by `c̄` in `A`, and `g : ⟨b̄⟩ → ⟨ā⟩`. The conditions of part 1 at
`α` are the library's `AlgBFOddCondData p hA hB α a b`, whose field `iso` is `g`. -/

section Setup

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
variable {n : ℕ} {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}

/-- The odd short case: `λ_A = λ_B < ω·α`. -/
def OddShortCase (α : Ordinal.{0}) : Prop :=
  ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α

/-- The odd middle case: `ω·α ≤ λ_B ≤ λ_A < ω·α + ω`. -/
def OddMiddleCase (α : Ordinal.{0}) : Prop :=
  ω * α ≤ ulmLength p hB ∧ ulmLength p hB ≤ ulmLength p hA ∧ ulmLength p hA < ω * α + ω

/-- The odd long case: `λ_B ≥ ω·α` and `λ_A ≥ ω·α + ω`. -/
def OddLongCase (α : Ordinal.{0}) : Prop :=
  ω * α ≤ ulmLength p hB ∧ ω * α + ω ≤ ulmLength p hA

/-- The height goal at the cutoff `κ` for an isomorphism `g' : ⟨b̄'⟩ → ⟨ā'⟩` (used with
`ā' = āc̄`, `b̄' = b̄d̄` and `κ = ω·α`): every `x ∈ ⟨b̄'⟩` has `h(x) = h(g' x) < κ`, or
`h(x), h(g' x) ≥ κ`. -/
def HeightGoal {k : ℕ} {a' : Fin k → A} {b' : Fin k → B} (κ : Ordinal.{0})
    (g' : TupleIsoMap a' b') : Prop :=
  ∀ x : tupleSubgroup b',
    (ulmHeight p (x : B) = ulmHeight p (g'.equiv x : A) ∧
      ulmHeight p (x : B) < (κ : WithTop Ordinal.{0})) ∨
    ((κ : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
      (κ : WithTop Ordinal.{0}) ≤ ulmHeight p (g'.equiv x : A))

/-- **The goals of the odd case when `α = δ + 1`.** For a response `c̄` to the challenge `d̄`:
* *Isomorphism*: `g` extends to an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` (such an
  isomorphism agrees with `g` on `⟨b̄⟩`, `TupleIsoMap.append_left_equiv_apply_eq`);
* *Length*: `λ_A = λ_B < ω·α`, or `ω·α ≤ λ_A, λ_B`;
* *Ulm equality*: `f_β(B) = f_β(A)` for `β < ω·δ`;
* *Hill domination and room equality*: for `ω·δ ≤ β < ω·α`,
  `dim f_β(A, ⟨āc̄⟩) ≤ dim f_β(B, ⟨b̄d̄⟩)` and `dim R_β(B, ⟨b̄d̄⟩) = dim R_β(A, ⟨āc̄⟩)`;
* *Height*: the height goal at `ω·α`.

Here `ω·α` is written `ω * (δ + 1)`. -/
@[paper_claim "thm:bf/proof-odd-goals/c03"]
structure SuccGoals (δ : Ordinal.{0}) {m : ℕ} (a : Fin n → A) (b : Fin n → B)
    (c : Fin m → A) (d : Fin m → B) : Type u where
  /-- Isomorphism: `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄`. -/
  iso : TupleIsoMap (Fin.append a c) (Fin.append b d)
  /-- Length: `λ_A = λ_B < ω·α`, or `ω·α ≤ λ_A, λ_B`. -/
  lengths : (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * (δ + 1)) ∨
    (ω * (δ + 1) ≤ ulmLength p hA ∧ ω * (δ + 1) ≤ ulmLength p hB)
  /-- Ulm equality below `ω·δ`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * δ →
    ulmInvariant p β (G := B) = ulmInvariant p β (G := A)
  /-- Hill domination on the window `[ω·δ, ω·α)`. -/
  hill : ∀ β : Ordinal.{0}, ω * δ ≤ β → β < ω * (δ + 1) →
    hillInvariant p (tupleSubgroup (Fin.append a c)) β ≤
      hillInvariant p (tupleSubgroup (Fin.append b d)) β
  /-- Room equality on the window `[ω·δ, ω·α)`. -/
  room : ∀ β : Ordinal.{0}, ω * δ ≤ β → β < ω * (δ + 1) →
    roomInvariant p (tupleSubgroup (Fin.append b d)) β =
      roomInvariant p (tupleSubgroup (Fin.append a c)) β
  /-- Height: the height goal at `ω·α`. -/
  heights : HeightGoal p (ω * (δ + 1)) iso

/-! ### Auxiliary facts about the height goal -/

omit hp in
/-- The height goal passes to the inverse isomorphism. -/
theorem heightGoal_symm {k : ℕ} {a' : Fin k → A} {b' : Fin k → B} (g' : TupleIsoMap a' b')
    {κ : Ordinal.{0}} (h : HeightGoal p κ g') (x : tupleSubgroup a') :
    (ulmHeight p (x : A) = ulmHeight p (g'.symm.equiv x : B) ∧
      ulmHeight p (x : A) < (κ : WithTop Ordinal.{0})) ∨
    ((κ : WithTop Ordinal.{0}) ≤ ulmHeight p (x : A) ∧
      (κ : WithTop Ordinal.{0}) ≤ ulmHeight p (g'.symm.equiv x : B)) := by
  obtain ⟨y, rfl⟩ := g'.equiv.surjective x
  rcases h y with h | h
  · exact .inl ⟨by simp [h.1], by simpa [← h.1] using h.2⟩
  · exact .inr ⟨h.2, by simpa using h.1⟩

/-- The height goal at `κ` says that `g'` preserves membership in `B_γ` for `γ < κ`. -/
theorem isHeightPresBelowOn_of_heightGoal {k : ℕ} {a' : Fin k → A} {b' : Fin k → B}
    (g' : TupleIsoMap a' b') {κ : Ordinal.{0}} (h : HeightGoal p κ g') :
    IsHeightPresBelowOn p g'.equiv.toAddMonoidHom κ := by
  intro γ hγ x
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  rcases h x with h | h
  · exact iff_of_eq (congrArg (_ ≤ ·) h.1)
  · have hγ : (γ : WithTop Ordinal.{0}) ≤ κ := WithTop.coe_le_coe.mpr hγ.le
    exact iff_of_true (hγ.trans h.1) (hγ.trans h.2)

/-! ## The goals of the odd case -/

/-- **The task of the odd case.** `(A, ā) ≤_{2α+1} (B, b̄)` holds exactly when every tuple `d̄`
in `B` has an answer `c̄` in `A` with `(B, b̄d̄) ≤_{2α} (A, āc̄)`. This is `bfRel_succ` at `2α`,
with the reversed relation read through `bfRelReverse_iff_bfRel_swap`. -/
@[paper_claim "thm:bf/proof-odd-goals/c01"]
theorem bf_odd_iff_forall_challenge (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) :
    BFRel (2 * α + 1) n a b ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c) := by
  rw [← Order.succ_eq_add_one, bfRel_succ]
  simp only [bfRelReverse_iff_bfRel_swap]

/-- **`α` is a successor, a limit or zero**, and if `α = δ + 1` then `ω·δ + ω = ω·α`. The
trichotomy is `Order.isMin_or_mem_range_succ_or_isSuccLimit`; the identity is `mul_add_one`. -/
@[paper_claim "thm:bf/proof-odd-goals/c02"]
theorem alpha_cases (α : Ordinal.{0}) :
    ((∃ δ : Ordinal.{0}, α = δ + 1) ∨ Order.IsSuccLimit α ∨ α = 0) ∧
      ∀ δ : Ordinal.{0}, α = δ + 1 → ω * δ + ω = ω * α := by
  refine ⟨?_, fun δ hδ => by rw [hδ, mul_add_one]⟩
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with h | ⟨δ, rfl⟩ | h
  · exact .inr (.inr (isMin_iff_eq_bot.mp h))
  · exact .inl ⟨δ, Order.succ_eq_add_one δ⟩
  · exact .inr (.inl h)

/-- **The goals are conditions 2(a)–2(e) at `δ`** for `(B, b̄d̄)` and `(A, āc̄)`, with the roles
of `A` and `B` exchanged (the paper's list `Statement.PartTwoConditions`, with room equality),
so meeting them gives `(B, b̄d̄) ≤_{2δ+2} (A, āc̄)`, that is `≤_{2α}`, by part 2 of the theorem at
`δ < α` (`Statement.bf_even_iff`). The isomorphism of clause (a) is the inverse of the goals'
isomorphism, and `ω·δ + ω = ω·α`. -/
@[paper_claim "thm:bf/proof-odd-goals/c04"]
theorem succGoals_give_bfRel [Countable A] [Countable B] {δ : Ordinal.{0}} {m : ℕ}
    {c : Fin m → A} {d : Fin m → B} (S : SuccGoals p hA hB δ a b c d) :
    Statement.PartTwoConditions p hB hA (Fin.append b d) (Fin.append a c) δ ∧
      BFRel (2 * δ + 2) (n + m) (Fin.append b d) (Fin.append a c) := by
  have h2 : Statement.PartTwoConditions p hB hA (Fin.append b d) (Fin.append a c) δ := by
    refine ⟨S.iso.symm, ?_, fun β hβ => (S.ulm_below β hβ).symm, fun β h1 h2 => ?_, fun x => ?_⟩
    · rcases S.lengths with h | h
      · exact .inl ⟨h.1.symm, by rw [← h.1, ← mul_add_one]; exact h.2⟩
      · exact .inr ⟨by rw [← mul_add_one]; exact h.2, by rw [← mul_add_one]; exact h.1⟩
    · rw [← mul_add_one] at h2
      exact ⟨S.hill β h1 h2, (S.room β h1 h2).symm⟩
    · have := heightGoal_symm p S.iso S.heights x
      rwa [mul_add_one] at this
  exact ⟨h2, (Statement.bf_even_iff p hB hA _ _ δ).2 h2⟩

/-- **The three cases of the odd case.** Under clause 1(b), exactly one of the following holds:
`λ_A = λ_B < ω·α` (short), `ω·α ≤ λ_B ≤ λ_A < ω·α + ω` (middle), or `λ_B ≥ ω·α` and
`λ_A ≥ ω·α + ω` (long). The library splits only into `λ_A < ω·α + ω` and `λ_A ≥ ω·α + ω`. -/
@[paper_claim "thm:bf/proof-odd-goals/c05"]
theorem odd_cases (C : AlgBFOddCondData p hA hB α a b) :
    (OddShortCase p hA hB α ∨ OddMiddleCase p hA hB α ∨ OddLongCase p hA hB α) ∧
      ¬ (OddShortCase p hA hB α ∧ OddMiddleCase p hA hB α) ∧
      ¬ (OddShortCase p hA hB α ∧ OddLongCase p hA hB α) ∧
      ¬ (OddMiddleCase p hA hB α ∧ OddLongCase p hA hB α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases C.lengths with h | ⟨h1, h2⟩
    · exact .inl h
    · by_cases hlong : ω * α + ω ≤ ulmLength p hA
      · exact .inr (.inr ⟨h1, hlong⟩)
      · replace hlong := not_le.mp hlong
        refine .inr (.inl ⟨h1, ?_, hlong⟩)
        rcases min_cases (ulmLength p hB) (ω * α + ω) with ⟨hm, -⟩ | ⟨hm, -⟩
        · rwa [hm] at h2
        · rw [hm] at h2
          exact absurd h2 (not_le.mpr hlong)
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    exact absurd h3 (not_le.mpr (h1 ▸ h2))
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    exact absurd h3 (not_le.mpr (h1 ▸ h2))
  · rintro ⟨⟨-, -, h1⟩, -, h2⟩
    exact absurd h2 (not_le.mpr h1)

/-- **When `α` is a limit or zero**, `2α = α`, and the goals are the conditions of part 3 at `α`
for `(B, b̄d̄)` and `(A, āc̄)`: the isomorphism, length and height goals and Ulm equality below
`ω·α` (the fields of `AlgBFLimitCondData`). Meeting them gives `(B, b̄d̄) ≤_{2α} (A, āc̄)` by
part 3 of the theorem, `bf_limit_iff_algebraic`. -/
@[paper_claim "thm:bf/proof-odd-goals/c06"]
theorem limit_goals [Countable A] [Countable B] (hα : Order.IsSuccLimit α ∨ α = 0)
    {m : ℕ} (c : Fin m → A) (d : Fin m → B) :
    2 * α = α ∧
      (AlgBFLimitCond p hB hA α (Fin.append b d) (Fin.append a c) →
        BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c)) := by
  have h2 : 2 * α = α := by
    rcases hα with h | rfl
    · exact Ordinal.two_mul_eq_self_of_isSuccLimit h
    · exact mul_zero 2
  refine ⟨h2, fun h => ?_⟩
  rw [h2]
  exact (bf_limit_iff_algebraic p hB hA α hα _ _).2 h

/-- **The Ulm goal.** Ulm equality below `ω·α` is clause 1(c); the Ulm goal of the successor case,
below `ω·δ`, follows from it since `ω·δ ≤ ω·α`. -/
@[paper_claim "thm:bf/proof-odd-goals/c07"]
theorem ulm_goal (C : AlgBFOddCondData p hA hB α a b) :
    (∀ β : Ordinal.{0}, β < ω * α →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    ∀ δ : Ordinal.{0}, α = δ + 1 → ∀ β : Ordinal.{0}, β < ω * δ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A) :=
  ⟨C.ulm_below, fun δ hδ β hβ => C.ulm_below β
    (hβ.trans_le (by rw [hδ, mul_add_one]; exact le_self_add))⟩

omit hp in
/-- **The length goal** holds by its first disjunct in the short case, and by its second in the
middle and long cases, since there `ω·α ≤ λ_A, λ_B`. -/
@[paper_claim "thm:bf/proof-odd-goals/c08"]
theorem length_goal :
    (OddShortCase p hA hB α →
      ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∧
    (OddMiddleCase p hA hB α ∨ OddLongCase p hA hB α →
      ω * α ≤ ulmLength p hA ∧ ω * α ≤ ulmLength p hB) := by
  refine ⟨id, ?_⟩
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
  · exact ⟨h1.trans h2, h1⟩
  · exact ⟨le_self_add.trans h2, h1⟩

/-- **Clause 1(c) on the window.** When `α = δ + 1` and `ω·δ ≤ β < ω·α`, clause 1(c) gives
`dim f_β(B) = dim f_β(A)`. -/
@[paper_claim "thm:bf/proof-odd-goals/c10"]
theorem ulm_window {δ : Ordinal.{0}} (C : AlgBFOddCondData p hA hB (δ + 1) a b)
    (β : Ordinal.{0}) (_hlo : ω * δ ≤ β) (hβ : β < ω * (δ + 1)) :
    ulmInvariant p β (G := B) = ulmInvariant p β (G := A) :=
  C.ulm_below β hβ

/-- **Hill domination.** Let `g' : ⟨b̄d̄⟩ → ⟨āc̄⟩` meet the height goal at `ω·α`. Then for
`β < ω·α` it is height preserving below `β + 2 < ω·α`, and since `f_β(A) = f_β(B)` (clause 1(c))
the Ulm–Hill Transfer Lemma (`HillInvariants.hill_transfer`) for its inverse, with the roles of
`A` and `B` exchanged, gives `dim f_β(A, ⟨āc̄⟩) ≤ dim f_β(B, ⟨b̄d̄⟩)`. The paper uses this on the
window `ω·δ ≤ β < ω·α` when `α = δ + 1`; it holds for every `β < ω·α`. -/
@[paper_claim "thm:bf/proof-odd-goals/c11"]
theorem hill_goal (C : AlgBFOddCondData p hA hB α a b) {m : ℕ} {c : Fin m → A}
    {d : Fin m → B} (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hg' : HeightGoal p (ω * α) g') (β : Ordinal.{0}) (hβ : β < ω * α) :
    hillInvariant p (tupleSubgroup (Fin.append a c)) β ≤
      hillInvariant p (tupleSubgroup (Fin.append b d)) β := by
  have hlim : Order.IsSuccPrelimit (ω * α) :=
    Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  have hθ : Order.succ (Order.succ β) < ω * α := hlim.succ_lt (hlim.succ_lt hβ)
  have hpres : HillInvariants.HeightPreservingBelow p g'.equiv.symm
      (Order.succ (Order.succ β)) := by
    intro x
    rcases heightGoal_symm p g' hg' x with h | ⟨h1, h2⟩
    · exact congrArg (min · _) h.1
    · replace h2 : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g'.equiv.symm x : B) := h2
      have hθ' : ((Order.succ (Order.succ β) : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) := WithTop.coe_le_coe.mpr hθ.le
      rw [min_eq_right (hθ'.trans h1), min_eq_right (hθ'.trans h2)]
  exact (HillInvariants.hill_transfer p (tupleSubgroup_finite p hB.primary _)
    (tupleSubgroup_finite p hA.primary _) g'.equiv.symm hpres).2 (C.ulm_below β hβ).symm.le

/-- **Infinite socles in the middle and long cases.** There `ω·α ≤ λ_A, λ_B`, so for `β < ω·α`
we have `β + ω ≤ ω·α ≤ λ_A, λ_B`, and `dim P_β(A) = dim P_β(B) = ℵ₀` by Proposition `inf-room`
(`InducedSpaces.rank_pSocleAt_eq_aleph0`). -/
@[paper_claim "thm:bf/proof-odd-goals/c13"]
theorem socles_aleph0 [Countable A] [Countable B]
    (hcase : OddMiddleCase p hA hB α ∨ OddLongCase p hA hB α)
    (β : Ordinal.{0}) (hβ : β < ω * α) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) = ℵ₀ ∧
      Module.rank (ZMod p) (pSocleAt p β (G := B)) = ℵ₀ := by
  obtain ⟨hlA, hlB⟩ := (length_goal p hA hB).2 hcase
  have hω := add_omega_le_of_lt_omega_mul hβ
  exact ⟨InducedSpaces.rank_pSocleAt_eq_aleph0 p hA β (hω.trans hlA),
    InducedSpaces.rank_pSocleAt_eq_aleph0 p hB β (hω.trans hlB)⟩

/-- **Infinite rooms in the middle and long cases.** Since `⟨āc̄⟩` and `⟨b̄d̄⟩` are finite, for
`β < ω·α` both rooms `R_β(B, ⟨b̄d̄⟩)` and `R_β(A, ⟨āc̄⟩)` have dimension `ℵ₀`, so they are equal
(`InducedSpaces.roomInvariant_eq_aleph0_of_long`, from Proposition `inf-room`). -/
@[paper_claim "thm:bf/proof-odd-goals/c14"]
theorem rooms_aleph0 [Countable A] [Countable B]
    (hcase : OddMiddleCase p hA hB α ∨ OddLongCase p hA hB α)
    {m : ℕ} (c : Fin m → A) (d : Fin m → B) (β : Ordinal.{0}) (hβ : β < ω * α) :
    roomInvariant p (tupleSubgroup (Fin.append b d)) β = ℵ₀ ∧
      roomInvariant p (tupleSubgroup (Fin.append a c)) β = ℵ₀ ∧
      roomInvariant p (tupleSubgroup (Fin.append b d)) β =
        roomInvariant p (tupleSubgroup (Fin.append a c)) β := by
  obtain ⟨hlA, hlB⟩ := (length_goal p hA hB).2 hcase
  have hω := add_omega_le_of_lt_omega_mul hβ
  have hB' := InducedSpaces.roomInvariant_eq_aleph0_of_long p hB β (hω.trans hlB)
    (tupleSubgroup (Fin.append b d)) (tupleSubgroup_finite p hB.primary _)
  have hA' := InducedSpaces.roomInvariant_eq_aleph0_of_long p hA β (hω.trans hlA)
    (tupleSubgroup (Fin.append a c)) (tupleSubgroup_finite p hA.primary _)
  exact ⟨hB', hA', hB'.trans hA'.symm⟩

/-! ### Reduction to the height goal -/

/-- The library's strong even condition at `δ` for `(B, b̄d̄)` and `(A, āc̄)`, built from the odd
condition at `δ + 1` and an isomorphism meeting the height goal. This repeats the private
`evenStrongData_of_heights` of `RAPs.BackForth.OddFiniteExtension`; it is used only for room
equality in the short case. -/
theorem evenStrongData_of_heightGoal {δ : Ordinal.{0}}
    (C : AlgBFOddCondData p hA hB (δ + 1) a b) {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hg' : HeightGoal p (ω * (δ + 1)) g') :
    Nonempty (AlgBFEvenStrongCondData p hB hA δ (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨-, hlen, hulm, -, -⟩ := C
  rw [mul_add_one] at hlen hulm
  refine ⟨{ iso := g'.symm, lengths := ?_,
            ulm_below := fun β hβ ↦ (hulm β (hβ.trans_le le_self_add)).symm
            window := .of_eq p (fun β _ hβ ↦ (hulm β hβ).symm) fun β _ hβ ↦
              (markedGradedInvariant_eq_iff_of_finiteHeightEquiv p _ _
                (tupleSubgroup_finite p hB.primary _)
                g'.equiv _ (fun x ↦ (hg' x).imp_left fun h ↦ ⟨h.1.symm, h.2⟩) β
                (by rwa [mul_add_one])).mp (hulm β hβ),
            heights := fun x ↦ by
              have := heightGoal_symm p g' hg' x
              rwa [mul_add_one] at this }⟩
  rcases hlen with h | h
  · exact .inl ⟨h.1.symm, h.1 ▸ h.2⟩
  · exact .inr ⟨h.1, (le_min h.1 le_self_add).trans h.2⟩

/-- **The other goals hold, `α` a limit or zero.** If `g' : ⟨b̄d̄⟩ → ⟨āc̄⟩` meets the height goal
at `ω·α`, the conditions of part 3 at `α` hold for `(B, b̄d̄)` and `(A, āc̄)`: Ulm equality is
clause 1(c) and the length goal comes from clause 1(b). -/
@[paper_claim "thm:bf/proof-odd-goals/c15"]
theorem limitConditions_of_heightGoal (C : AlgBFOddCondData p hA hB α a b) {m : ℕ}
    {c : Fin m → A} {d : Fin m → B} (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hg' : HeightGoal p (ω * α) g') :
    AlgBFLimitCond p hB hA α (Fin.append b d) (Fin.append a c) := by
  refine ⟨{ iso := g'.symm, lengths := ?_, ulm_below := fun β hβ ↦ (C.ulm_below β hβ).symm,
            heights := heightGoal_symm p g' hg' }⟩
  rcases C.lengths with h | h
  · exact .inl ⟨h.1.symm, h.1 ▸ h.2⟩
  · exact .inr ⟨h.1, (le_min h.1 le_self_add).trans h.2⟩

/-- **The other goals hold, `α = δ + 1`.** If `g' : ⟨b̄d̄⟩ → ⟨āc̄⟩` meets the height goal at
`ω·α`, all the goals of the successor case hold: length (`length_goal`), Ulm equality
(`ulm_goal`), Hill domination (`hill_goal`), and room equality, which in the middle and long
cases is `rooms_aleph0`. In the short case the paper gets room equality from an automorphism
(`short_room`); here it is proved for any such `g'`, by telescoping the rooms along equal
marked-graded invariants (`AlgBFEvenStrongCondData.roomInvariant_eq_of_shortLengths`). -/
@[paper_claim "thm:bf/proof-odd-goals/c15"]
theorem succGoals_of_heightGoal [Countable A] [Countable B] {δ : Ordinal.{0}}
    (C : AlgBFOddCondData p hA hB (δ + 1) a b) {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hg' : HeightGoal p (ω * (δ + 1)) g') :
    Nonempty (SuccGoals p hA hB δ a b c d) := by
  refine ⟨{ iso := g', lengths := ?_, ulm_below := (ulm_goal p hA hB C).2 δ rfl,
            hill := fun β _ hβ ↦ hill_goal p hA hB C g' hg' β hβ, room := ?_,
            heights := hg' }⟩
  · rcases (odd_cases p hA hB C).1 with h | h
    · exact .inl h
    · exact .inr ((length_goal p hA hB).2 h)
  · intro β hlo hhi
    rcases (odd_cases p hA hB C).1 with h | h
    · obtain ⟨D⟩ := evenStrongData_of_heightGoal p hA hB C g' hg'
      refine (D.roomInvariant_eq_of_shortLengths p hB hA ⟨h.1.symm, ?_⟩ β hlo
        (by rwa [← mul_add_one])).symm
      rw [← mul_add_one]
      exact lt_of_eq_of_lt h.1.symm h.2
    · exact (rooms_aleph0 p hA hB h c d β hhi).2.2

/-- **It remains to meet the height goal.** If `g` extends to an isomorphism
`g' : ⟨b̄d̄⟩ → ⟨āc̄⟩` (sending `b̄d̄` to `āc̄`) that meets the height goal at `ω·α`, then
`(B, b̄d̄) ≤_{2α} (A, āc̄)`. For `α = δ + 1` by `succGoals_of_heightGoal` and
`succGoals_give_bfRel`; for `α` a limit or zero by `limitConditions_of_heightGoal` and
`limit_goals`. -/
@[paper_claim "thm:bf/proof-odd-goals/c15"]
theorem bfRel_of_heightGoal [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d)) (hg' : HeightGoal p (ω * α) g') :
    BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c) := by
  rcases (alpha_cases α).1 with ⟨δ, rfl⟩ | hα | hα
  · obtain ⟨S⟩ := succGoals_of_heightGoal p hA hB C g' hg'
    rw [mul_add_one]
    exact (succGoals_give_bfRel p hA hB S).2
  · exact (limit_goals p hA hB (.inl hα) c d).2 (limitConditions_of_heightGoal p hA hB C g' hg')
  · exact (limit_goals p hA hB (.inr hα) c d).2 (limitConditions_of_heightGoal p hA hB C g' hg')

/-! ## The odd short case: `λ_A = λ_B < ω·α` -/

/-- In the short case all Ulm invariants of `A` and `B` agree: below `ω·α` by clause 1(c), and
from `ω·α` on both vanish, since `ω·α > λ_A = λ_B` (`ulmInvariant_eq_zero_of_ulmLength_le`). -/
theorem short_ulm_eq (C : AlgBFOddCondData p hA hB α a b) (hshort : OddShortCase p hA hB α)
    (β : Ordinal.{0}) : ulmInvariant p β (G := A) = ulmInvariant p β (G := B) := by
  by_cases hβ : β < ω * α
  · exact (C.ulm_below β hβ).symm
  · have hle : ulmLength p hA ≤ β := (hshort.2.trans_le (not_lt.mp hβ)).le
    rw [ulmInvariant_eq_zero_of_ulmLength_le p hA β hle,
      ulmInvariant_eq_zero_of_ulmLength_le p hB β (hshort.1 ▸ hle)]

/-- **`A ≅ B` in the short case**, by Ulm's theorem (`HillInvariants.ulm`): the invariants
agree below `ω·α` by 1(c), and vanish from the common length `λ_A = λ_B < ω·α` on (1(b)). -/
@[paper_claim "thm:bf/proof-odd-short/c01"]
theorem short_iso [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) : Nonempty (A ≃+ B) :=
  (HillInvariants.ulm p hA hB).2 (short_ulm_eq p hA hB C hshort)

/-- **`g` preserves heights in the short case.** Every nonzero `x ∈ ⟨b̄⟩` has
`h(g x) = h(x) < ω·α`: its height is below `λ_B < ω·α` (1(b)), so the first disjunct of 1(e)
holds. -/
@[paper_claim "thm:bf/proof-odd-short/c02"]
theorem short_heights (C : AlgBFOddCondData p hA hB α a b) (hshort : OddShortCase p hA hB α)
    (x : tupleSubgroup b) (hx : (x : B) ≠ 0) :
    ulmHeight p (C.iso.equiv x : A) = ulmHeight p (x : B) ∧
      ulmHeight p (x : B) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  rcases C.heights x with h | h
  · exact ⟨h.1.symm, h.2⟩
  · exact absurd (h.1.trans_lt ((BaseLimit.ulmHeight_lt_ulmLength p hB hx).trans
      (WithTop.coe_lt_coe.mpr (lt_of_eq_of_lt hshort.1.symm hshort.2)))) (lt_irrefl _)

/-- **Kaplansky's Exercise 38 in the short case.** `g` extends to an isomorphism `ι : B ≅ A`.
As in the paper: by Ulm's theorem there is `ψ : B ≅ A` (`short_iso`), which identifies `B` with
`A`; transported along `ψ`, `g` becomes the height-preserving isomorphism
`g ∘ ψ⁻¹ : ψ(⟨b̄⟩) → ⟨ā⟩` between finite subgroups of `A` (heights from `short_heights` and
`BaseLimit.ulmHeight_addEquiv`); Exercise 38 (`BaseLimit.kaplansky_exercise_38`) extends it to an
automorphism `σ` of `A`, and `ι = σ ∘ ψ`. The proof follows `BaseLimit.exists_extension_of_short`,
which is stated for the limit conditions. -/
@[paper_claim "thm:bf/proof-odd-short/c03"]
theorem short_extends [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) :
    ∃ ι : B ≃+ A, ∀ x : tupleSubgroup b, ι x = C.iso.equiv x := by
  obtain ⟨φ⟩ := short_iso p hA hB C hshort
  let ψ : B ≃+ A := φ.symm
  have hgy : ∀ y : tupleSubgroup b, ulmHeight p (C.iso.equiv y : A) = ulmHeight p (y : B) := by
    intro y
    by_cases hy : (y : B) = 0
    · obtain rfl : y = 0 := Subtype.ext hy
      simp [BaseLimit.ulmHeight_zero_eq_top]
    · exact (short_heights p hA hB C hshort y hy).1
  let ι : tupleSubgroup b ≃+ (tupleSubgroup b).map ψ.toAddMonoidHom :=
    AddSubgroup.equivMapOfInjective (tupleSubgroup b) ψ.toAddMonoidHom ψ.injective
  let e : (tupleSubgroup b).map ψ.toAddMonoidHom ≃+ tupleSubgroup a := ι.symm.trans C.iso.equiv
  have hF : (((tupleSubgroup b).map ψ.toAddMonoidHom : AddSubgroup A) : Set A).Finite := by
    rw [AddSubgroup.coe_map]
    exact (tupleSubgroup_finite p hB.primary b).image _
  have hι : ∀ y : tupleSubgroup b, ((ι y : A)) = ψ y := fun _ ↦ rfl
  have he : ∀ x, ulmHeight p (e x : A) = ulmHeight p (x : A) := by
    intro x
    obtain ⟨y, rfl⟩ := ι.surjective x
    simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, hι]
    rw [hgy, BaseLimit.ulmHeight_addEquiv]
  obtain ⟨σ, hσ⟩ := BaseLimit.kaplansky_exercise_38 p hA _ _ hF
    (tupleSubgroup_finite p hA.primary a) e he
  refine ⟨ψ.trans σ, fun y ↦ ?_⟩
  have := hσ (ι y)
  simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, hι] at this
  simpa using this

/-- An isomorphism `ι : B ≅ A` that extends `g` sends `b̄d̄` to `ā ι(d̄)`. -/
theorem addEquiv_append_eq (C : AlgBFOddCondData p hA hB α a b) (ι : B ≃+ A)
    (hι : ∀ x : tupleSubgroup b, ι x = C.iso.equiv x) {m : ℕ} (d : Fin m → B) (i : Fin (n + m)) :
    ι (Fin.append b d i) = Fin.append a (fun j => ι (d j)) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    rw [hι ⟨b j, AddSubgroup.subset_closure (Set.mem_range_self j)⟩, C.iso.map_gen j]
  · simp

/-- **Room equality in the short case.** The extension `ι : B ≅ A` of `g` carries `⟨b̄d̄⟩` onto
`⟨āc̄⟩` for `c̄ = ι(d̄)`, so the rooms agree at every `β`, in particular on the window. -/
@[paper_claim "thm:bf/proof-odd-goals/c12"]
theorem short_room [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) {m : ℕ} (d : Fin m → B) :
    ∃ ι : B ≃+ A, (∀ x : tupleSubgroup b, ι x = C.iso.equiv x) ∧
      (tupleSubgroup (Fin.append b d)).map ι.toAddMonoidHom =
        tupleSubgroup (Fin.append a fun j => ι (d j)) ∧
      ∀ β : Ordinal.{0}, roomInvariant p (tupleSubgroup (Fin.append b d)) β =
        roomInvariant p (tupleSubgroup (Fin.append a fun j => ι (d j))) β := by
  obtain ⟨ι, hι⟩ := short_extends p hA hB C hshort
  have hmap : (tupleSubgroup (Fin.append b d)).map ι.toAddMonoidHom =
      tupleSubgroup (Fin.append a fun j => ι (d j)) := by
    unfold tupleSubgroup
    rw [AddMonoidHom.map_closure, ← Set.range_comp]
    congr 2
    funext i
    exact addEquiv_append_eq p hA hB C ι hι d i
  refine ⟨ι, hι, hmap, fun β => ?_⟩
  rw [← hmap, roomInvariant_map_addEquiv]

/-- **Isomorphic pairs are related.** If `ι : B ≅ A` carries `b̄d̄` to `āc̄`, then
`(B, b̄d̄) ≤_{2α} (A, āc̄)` (`Statement.bf_of_addEquiv`, the remark after the definition of the
relations). -/
@[paper_claim "thm:bf/proof-odd-short/c05"]
theorem short_bfRel_of_iso {m : ℕ} (c : Fin m → A) (d : Fin m → B) (ι : B ≃+ A)
    (hι : ∀ i, ι (Fin.append b d i) = Fin.append a c i) :
    BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c) :=
  Statement.bf_of_addEquiv (2 * α) ι _ _ hι

/-- The short case answers every challenge (untagged; it assembles the claims above): with `ι`
from `short_extends` and `c̄ = ι(d̄)`, `(B, b̄d̄) ≤_{2α} (A, āc̄)` by `short_bfRel_of_iso`. -/
theorem short_case_answer [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) {m : ℕ} (d : Fin m → B) :
    ∃ c : Fin m → A, BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c) := by
  obtain ⟨ι, hι⟩ := short_extends p hA hB C hshort
  exact ⟨fun j => ι (d j), short_bfRel_of_iso _ d ι (addEquiv_append_eq p hA hB C ι hι d)⟩

/-! ## Notation for the middle and long cases -/

include hA hB in
/-- **`A = ⟨ā⟩`, `B = ⟨b̄⟩` and `D = ⟨b̄d̄⟩` are finite**, being finitely generated subgroups of
`p`-groups (`tupleSubgroup_finite`). -/
@[paper_claim "thm:bf/proof-odd-short/c07"]
theorem tuple_subgroups_finite {m : ℕ} (d : Fin m → B) :
    Set.Finite (tupleSubgroup a : Set A) ∧ Set.Finite (tupleSubgroup b : Set B) ∧
      Set.Finite (tupleSubgroup (Fin.append b d) : Set B) :=
  ⟨tupleSubgroup_finite p hA.primary a, tupleSubgroup_finite p hB.primary b,
    tupleSubgroup_finite p hB.primary _⟩

include hB in
/-- **Every stage is finite.** A subgroup `B_i ≤ D` is finite, and so is its image
`A_i = g_i(B_i)` under any homomorphism `g_i`. -/
@[paper_claim "thm:bf/proof-odd-short/c10"]
theorem stage_finite {m : ℕ} (d : Fin m → B) (Bi : AddSubgroup B)
    (hBi : Bi ≤ tupleSubgroup (Fin.append b d)) (gi : Bi →+ A) :
    Set.Finite (Bi : Set B) ∧ Set.Finite (Set.range gi) := by
  have hfin : Set.Finite (Bi : Set B) := (tupleSubgroup_finite p hB.primary _).subset hBi
  have : Finite Bi := Set.finite_coe_iff.mpr hfin
  exact ⟨hfin, Set.finite_range gi⟩

include hB in
/-- **The element to adjoin next (Lemma `normalize`).** If `B_i ≤ D` and `D ⊄ B_i`, there is
`x ∈ D \ B_i` with `p x ∈ B_i` that is proper with respect to `B_i`. Take `y ∈ D \ B_i`, the
least `j` with `p^j y ∈ B_i`, and `x'= p^{j-1} y`; then Kaplansky's normalization
(`exists_kaplanskyNormalized`) gives a proper `x ∈ x' + B_i`. -/
@[paper_claim "thm:bf/proof-odd-short/c11"]
theorem exists_normalized {m : ℕ} (d : Fin m → B) (Bi : AddSubgroup B)
    (hBi : Bi ≤ tupleSubgroup (Fin.append b d))
    (hne : ∃ y ∈ tupleSubgroup (Fin.append b d), y ∉ Bi) :
    ∃ x ∈ tupleSubgroup (Fin.append b d), x ∉ Bi ∧ p • x ∈ Bi ∧ IsProper p Bi x := by
  obtain ⟨y, hyD, hyBi⟩ := hne
  have hfin : Set.Finite (Bi : Set B) := (tupleSubgroup_finite p hB.primary _).subset hBi
  obtain ⟨x, ⟨hxD, hxBi⟩, hpx, hprop⟩ :=
    HillInvariants.exists_normalized p hB.primary hBi hfin ⟨y, hyD, hyBi⟩
  exact ⟨x, hxD, hxBi, hpx, hprop⟩

/-! ## The plan of the odd middle case: `ω·α ≤ λ_B ≤ λ_A < ω·α + ω` -/

/-- **`D_hi = B + (D ∩ B_{ω·α})`**, the part of the challenge handled before the elements of
height below `ω·α`. -/
@[paper_claim "thm:bf/proof-odd-middle/c01"]
noncomputable def highPart (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    AddSubgroup B :=
  tupleSubgroup b ⊔ (tupleSubgroup (Fin.append b d) ⊓ ulmSubgroup p (ω * α) (G := B))

/-- **`B₁ = B + (D_hi ∩ P(B))`**, the domain of the map of Step 1: the library's
`LocalFiniteEmbedding.challengeSocleDomain` for `F = ⟨b̄⟩` and the challenge `D_hi`. The tag
`thm:bf/proof-odd-middle/c04` covers only this definition of `B₁`: steps (2) and (3) of the plan
(one element at a time until `D_hi`, then until `D`) have no Lean statement here; they are
carried out in `RAPs.Paper.BF.OddRest`. -/
@[paper_claim "thm:bf/proof-odd-middle/c04"]
noncomputable def stepOneDomain (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    AddSubgroup B :=
  LocalFiniteEmbedding.challengeSocleDomain p (tupleSubgroup b) (highPart p α b d)

/-- **The invariant `⋆` of the middle case**: the map respects `[ω·α, ω·α + ω)`, that is, it is
height preserving below `ω·α` and height nondecreasing below `ω·α + ω`:
`min {h(x), ω·α} = min {h(φ x), ω·α}` and `min {h(x), ω·α + ω} ≤ min {h(φ x), ω·α + ω}` for
every `x ∈ F`. It is stated for a homomorphism `φ : F → E`, not only an isomorphism, because the
paper asserts `⋆` of the map `g₁` of Step 1 before `g₁` is known to be injective; for an
isomorphism it is `HillInvariants.Respects` (`star_iff_respects`). -/
@[paper_claim "thm:bf/proof-odd-middle/c05"]
def Star (α : Ordinal.{0}) {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) : Prop :=
  ∀ x : F,
    min (ulmHeight p (x : B)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) =
        min (ulmHeight p (φ x : A)) ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        min (ulmHeight p (φ x : A)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})

omit hp in
/-- For an isomorphism, `⋆` is the paper's "respects `[ω·α, ω·α + ω)`" of Section 2,
`HillInvariants.Respects`. -/
theorem star_iff_respects (α : Ordinal.{0}) {F : AddSubgroup B} {E : AddSubgroup A}
    (e : F ≃+ E) :
    Star p α e.toAddMonoidHom ↔ HillInvariants.Respects p e (ω * α) (ω * α + ω) :=
  ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩

/-- **`⋆` in filtration form** (Proposition `height-forms`): `φ` preserves membership in `B_β`
for every `β ≤ ω·α`, and is height nondecreasing at every `β ≤ ω·α + ω`. -/
theorem star_iff (α : Ordinal.{0}) {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) :
    Star p α φ ↔
      (∀ β ≤ ω * α, ∀ x : F,
        ((x : B) ∈ ulmSubgroup p β (G := B) ↔ (φ x : A) ∈ ulmSubgroup p β (G := A))) ∧
      ∀ β ≤ ω * α + ω, IsHeightFloorAt p φ β := by
  unfold Star IsHeightFloorAt
  simp only [le_antisymm_iff, HillInvariants.min_le_min_iff_forall,
    mem_ulmSubgroup_iff_le_ulmHeight]
  constructor
  · intro h
    exact ⟨fun β hβ x => ⟨(h x).1.1 β hβ, (h x).1.2 β hβ⟩, fun β hβ x => (h x).2 β hβ⟩
  · intro h x
    exact ⟨⟨fun β hβ => (h.1 β hβ x).1, fun β hβ => (h.1 β hβ x).2⟩, fun β hβ => h.2 β hβ x⟩

/-- **`g` satisfies `⋆`**, by clause 1(e). -/
@[paper_claim "thm:bf/proof-odd-middle/c06"]
theorem g_star (C : AlgBFOddCondData p hA hB α a b) :
    Star p α C.iso.equiv.toAddMonoidHom := by
  intro x
  change min (ulmHeight p (x : B)) _ = min (ulmHeight p (C.iso.equiv x : A)) _ ∧
    min (ulmHeight p (x : B)) _ ≤ min (ulmHeight p (C.iso.equiv x : A)) _
  rcases C.heights x with h | ⟨h1, h2⟩
  · rw [h.1]
    exact ⟨rfl, le_rfl⟩
  · replace h1 : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) := h1
    have hgx : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        ulmHeight p (C.iso.equiv x : A) :=
      (le_min h1 (WithTop.coe_le_coe.mpr le_self_add)).trans h2
    exact ⟨by rw [min_eq_right h1, min_eq_right hgx], le_min h2 (min_le_right _ _)⟩

/-- A variant of `thm:bf/proof-odd-middle/c07` (untagged): the map that the library's
construction ends with in the bounded case `λ_A < ω·α + ω` (which contains the middle case)
satisfies `⋆`. The paper claims `⋆` for every intermediate map `g_i`; the library keeps instead
"height nondecreasing at every level" through the construction and proves preservation below
`ω·α` once, for the final map. -/
theorem response_star_of_boundedTarget (C : AlgBFOddCondData p hA hB α a b)
    (hcap : ulmLength p hA < ω * α + ω) {m : ℕ} (d : Fin m → B) :
    ∃ (c : Fin m → A) (g' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      Star p α g'.equiv.toAddMonoidHom := by
  obtain ⟨c, g', hfloor, hheight⟩ :=
    AlgebraicBFConditions.exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget
      p hA hB C hcap d
  refine ⟨c, g', fun x => ?_⟩
  have hle : ulmHeight p (x : B) ≤ ulmHeight p (g'.equiv x : A) := by
    unfold ulmHeight
    exact iSup₂_le fun γ hγ => le_iSup₂_of_le γ (hfloor γ x hγ) le_rfl
  change min (ulmHeight p (x : B)) _ = min (ulmHeight p (g'.equiv x : A)) _ ∧
    min (ulmHeight p (x : B)) _ ≤ min (ulmHeight p (g'.equiv x : A)) _
  refine ⟨?_, min_le_min_right _ hle⟩
  rcases hheight x with h | ⟨h1, h2⟩
  · rw [h.1]
  · replace h1 : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) := h1
    replace h2 : ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        ulmHeight p (g'.equiv x : A) := h2
    rw [min_eq_right h1, min_eq_right h2]

end Setup

end RAPs.Paper.BF.OddSetup
