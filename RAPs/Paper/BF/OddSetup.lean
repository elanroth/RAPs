/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs
import RAPs.Paper.Claim
import Ulm.Theorem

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
These are the conditions of part 2 at `δ` with `A` and `B` exchanged, so they give
`(B, b̄d̄) ≤_{2δ+2} (A, āc̄)` (`succGoals_give_bfRel`, through the library's part 2,
`bf_even_iff_algebraic`).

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
height goal it preserves heights below `β + 2 < ω·α`, and the Ulm–Hill transfer lemma, applied
to its inverse, gives Hill domination (`hill_goal`). For the rooms: in the short case the
extension is the restriction of an isomorphism `B ≅ A`, which carries the rooms onto each other
(`short_room`); in the middle and long cases `P_β(A)` and `P_β(B)` have dimension `ℵ₀` for
`β < ω·α` (`socles_aleph0`), so both rooms have dimension `ℵ₀` because `⟨āc̄⟩` and `⟨b̄d̄⟩` are
finite (`rooms_aleph0`). So it remains to extend `g` to an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` that
meets the height goal: such an extension satisfies all the goals
(`succGoals_of_heightGoal`, `limitConditions_of_heightGoal`) and gives the relation
(`bfRel_of_heightGoal`).

## The short case

When `λ_A = λ_B < ω·α`, all Ulm invariants of `A` and `B` agree: below `ω·α` by 1(c), and from
the common length on both vanish (`short_ulm_eq`); so `A ≅ B` by Ulm's theorem (`short_iso`).
Every nonzero `x ∈ ⟨b̄⟩` has height below `λ_B < ω·α`, so 1(e) gives `h(g x) = h(x)`
(`short_heights`). Kaplansky's Exercise 38 (proved below as `exercise38`) then extends `g` to an
isomorphism `ι : B ≅ A`, an automorphism of `A` once `B` is identified with `A`
(`short_extends`). With `c̄ = ι(d̄)` the pairs `(B, b̄d̄)` and `(A, āc̄)` are isomorphic, so
`(B, b̄d̄) ≤_{2α} (A, āc̄)` (`short_bfRel_of_iso`; assembled in `short_case_answer`).

## Notation for the middle and long cases

The subgroups `⟨ā⟩`, `⟨b̄⟩` and `D = ⟨b̄d̄⟩` are finite (`tuple_subgroups_finite`), and so is every
stage `B_i ≤ D` together with its image `A_i = g_i(B_i)` (`stage_finite`). While `D ⊄ B_i`,
Lemma `normalize` supplies `x ∈ D \ B_i` with `p x ∈ B_i`, proper with respect to `B_i`
(`exists_normalized`).

## The plan of the middle case

Let `D_hi = B + (D ∩ B_{ω·α})` (`highPart`) and `B₁ = B + (D_hi ∩ P(B))` (`stepOneDomain`, the
library's `LocalFiniteEmbedding.challengeSocleDomain`). The invariant `⋆` is that the map
respects `[ω·α, ω·α + ω)` (`Star`, for the paper's `Respects`), and `g` satisfies it by 1(e)
(`g_star`). The paper's promise that every `g_i` keeps `⋆` is checked in the files of Steps 1–3
only as far as Lean follows them; here the untagged `response_star_of_boundedTarget` shows that
the map the library's construction ends with satisfies `⋆`.

## Auxiliary results

`bfRel_of_addEquiv` (isomorphic pairs are related at every rank), `roomInvariant_map_addEquiv`
(isomorphisms preserve rooms), `rank_pSocleAt_eq_aleph0`, `ulmHeight_lt_ulmLength`,
`add_omega_le_of_lt_omega_mul`, `heightGoal_symm`, `isHeightPresBelowOn_of_heightGoal` and
`evenStrongData_of_heightGoal` are proved here because the library does not state them in this
form or keeps them private. `exercise38` is Kaplansky's Exercise 38: the back-and-forth
construction of `Ulm.Classification`, started from a given finite height-preserving stage
instead of the zero stage.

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
* `thm:bf/proof-odd-middle/c02`, `thm:bf/proof-odd-middle/c03`: the plan of the middle case
  (match the order-`p` part of `D_hi` together, then the rest one element at a time). Lean
  follows the same plan in
  `LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_reachableKernelRoomBudget` and `AlgebraicBFConditions.exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget`.

## Claims of this part that Lean does not check

* `thm:bf/proof-odd-middle/c07`: every map `g_i` of Steps 1–3 satisfies `⋆`. This is a promise
  about the intermediate maps of a construction that the library does not carry out as a
  sequence of maps respecting `[ω·α, ω·α + ω)`. Lean takes another route: through Steps 1 and 2
  its stages are injective and height nondecreasing at every level
  (`LocalFiniteEmbedding.LocalFreeClimbStage`), and preservation of heights below `ω·α` is
  proved once, for the map on `D_hi` (the private `presBelow_hi` of
  `RAPs.BackForth.OddFiniteExtension`); Step 3 keeps both properties. The untagged variant
  `response_star_of_boundedTarget` states `⋆` for the final map only.
-/

open Ordinal Cardinal

universe u

namespace RAPs.Paper.BF.OddSetup

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Auxiliary results

Facts used below that the library does not state in the form needed here. -/

section Auxiliary

/-- An isomorphism of groups carrying one tuple to the other gives the back-and-forth relation
at every rank (the remark after the definition of the relations). By induction on the rank: a
challenge is answered by its preimage. -/
theorem bfRel_of_addEquiv (γ : Ordinal.{0}) :
    ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
      (ι : A ≃+ B) (a : Fin n → A) (b : Fin n → B),
      (∀ i, ι (a i) = b i) → BFRel γ n a b := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
      intro A B _ _ n ι a b h
      rw [bfRel_zero]
      let g : TupleIsoMap a b :=
        TupleIsoMap.ofInjectiveOnGenerators
          (ι.symm.toAddMonoidHom.comp (tupleSubgroup b).subtype)
          (ι.symm.injective.comp Subtype.val_injective)
          (fun i => by simp [← h i])
      exact ⟨_, g.toBase.2⟩
  | add_one γ ih =>
      intro A B _ _ n ι a b h
      rw [← Order.succ_eq_add_one γ, bfRel_succ]
      intro m d
      refine ⟨fun j => ι.symm (d j), ?_⟩
      rw [bfRelReverse_iff_bfRel_swap]
      refine ih ι.symm _ _ fun i => ?_
      cases i using Fin.addCases <;> simp [← h]
  | limit o ho ih =>
      intro A B _ _ n ι a b h
      rw [bfRel_limit o ho]
      exact fun β hβ => ih β hβ ι a b h

/-- If `β < ω·α` then `β + ω ≤ ω·α`. -/
theorem add_omega_le_of_lt_omega_mul {α β : Ordinal.{0}} (h : β < ω * α) : β + ω ≤ ω * α := by
  obtain ⟨q, hq, r, hr, rfl⟩ := lt_mul_iff.mp h
  rw [add_assoc, Ordinal.add_omega0 hr, ← Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt hq) ω

/-- In a countable group, an infinite `P_β` has dimension `ℵ₀` over `ℤ/p`. -/
theorem rank_pSocleAt_eq_aleph0 {G : Type u} [AddCommGroup G] [Countable G] (β : Ordinal.{0})
    (hP : Set.Infinite (pSocleAt p β (G := G) : Set G)) :
    Module.rank (ZMod p) (pSocleAt p β (G := G)) = ℵ₀ := by
  have : Infinite (pSocleAt p β (G := G)) := hP.to_subtype
  refine le_antisymm ((rank_le_card (ZMod p) _).trans Cardinal.mk_le_aleph0)
    (not_lt.1 fun hrank => ?_)
  have := Module.rank_lt_aleph0_iff.mp hrank
  exact (inferInstance : Infinite (pSocleAt p β (G := G))).not_finite
    (Module.finite_of_finite (ZMod p))

/-- In a reduced `p`-group, a nonzero element has height below the length. -/
theorem ulmHeight_lt_ulmLength {G : Type u} [AddCommGroup G] (hG : IsReducedPGroup p G)
    {x : G} (hx : x ≠ 0) :
    ulmHeight p x < ((ulmLength p hG : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  obtain ⟨β, hβ, hβs⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hG hx
  rw [ulmHeight_eq_of_mem_not_mem_succ p x β hβ hβs, WithTop.coe_lt_coe]
  by_contra hle
  have hbot : ulmSubgroup p β (G := G) = ⊥ := le_bot_iff.mp
    ((ulmSubgroup_antitone p (not_lt.mp hle)).trans (ulmLength.at_ulmLength p hG).le)
  exact hx (by simpa [hbot] using hβ)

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

/-! ### Kaplansky's Exercise 38

A height-preserving isomorphism between finite subgroups of countable reduced `p`-groups with
the same Ulm invariants extends to an isomorphism of the groups. This is the back-and-forth
construction of the Ulm library (`Ulm.Classification`), started from the given stage instead of
the zero stage; the construction there is private and always starts at zero, so it is repeated
here with that one change. -/

section Exercise38

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

section Chain

variable
    (hforth : ∀ s : UlmStage p (G := G) (H := H), ∀ g : G,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          g ∈ s'.A ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (hback : ∀ s : UlmStage p (G := G) (H := H), ∀ h : H,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          h ∈ s'.B ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)

omit hp in
include hforth hback in
/-- One forth step followed by one back step. -/
theorem ex38_forth_back
    (s : UlmStage p (G := G) (H := H)) (g : G) (h : H) :
    ∃ (s' : UlmStage p (G := G) (H := H)) (hle : s.A ≤ s'.A),
      s.B ≤ s'.B ∧ g ∈ s'.A ∧ h ∈ s'.B ∧
      ∀ a : s.A, (s'.e ⟨a.val, hle a.prop⟩ : H) = s.e a := by
  obtain ⟨s₁, h₁, h₂, hg₁, h₃⟩ := hforth s g
  obtain ⟨s₂, h₄, h₅, hh₂, h₆⟩ := hback s₁ h
  exact ⟨s₂, h₁.trans h₄, h₂.trans h₅, h₄ hg₁, hh₂,
         fun a ↦ by simpa [h₃ a] using h₆ ⟨a, h₁ a.2⟩⟩

/-- The chain of stages starting at `s₀`: stage `n + 1` extends stage `n` and contains
`enumG n` and `enumH n`. -/
noncomputable def ex38Chain (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) : ℕ → UlmStage p (G := G) (H := H)
  | 0     => s₀
  | n + 1 => (ex38_forth_back p hforth hback
                (ex38Chain s₀ enumG enumH n) (enumG n) (enumH n)).choose

omit hp in
theorem ex38Chain_step (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    let c := ex38Chain p hforth hback s₀ enumG enumH
    ∃ (hle : (c n).A ≤ (c (n+1)).A),
      (c n).B ≤ (c (n+1)).B ∧ enumG n ∈ (c (n+1)).A ∧ enumH n ∈ (c (n+1)).B ∧
      ∀ a : (c n).A, ((c (n+1)).e ⟨a.val, hle a.prop⟩ : H) = (c n).e a :=
  (ex38_forth_back p hforth hback
    (ex38Chain p hforth hback s₀ enumG enumH n) (enumG n) (enumH n)).choose_spec

omit hp in
theorem ex38Chain_A_le (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n) :
    (ex38Chain p hforth hback s₀ enumG enumH m).A ≤
      (ex38Chain p hforth hback s₀ enumG enumH n).A := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
      obtain ⟨hle, -⟩ := ex38Chain_step p hforth hback s₀ enumG enumH k
      exact ih.trans hle

omit hp in
theorem ex38Chain_enumG_mem (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    enumG n ∈ (ex38Chain p hforth hback s₀ enumG enumH (n + 1)).A :=
  (ex38Chain_step p hforth hback s₀ enumG enumH n).choose_spec.2.1

omit hp in
theorem ex38Chain_compat (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n)
    (a : (ex38Chain p hforth hback s₀ enumG enumH m).A) :
    ((ex38Chain p hforth hback s₀ enumG enumH n).e
      ⟨a.val, ex38Chain_A_le p hforth hback s₀ enumG enumH hmn a.prop⟩ : H) =
    (ex38Chain p hforth hback s₀ enumG enumH m).e a := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
      obtain ⟨_, -, -, -, h⟩ := ex38Chain_step p hforth hback s₀ enumG enumH k
      exact h ⟨a, ex38Chain_A_le p hforth hback s₀ enumG enumH hmk a.2⟩ ▸ ih

/-- The union of the chain: `g = enumG n` goes to its image under stage `n + 1`. -/
noncomputable def ex38Map (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) (g : G) : H :=
  let n     := (hG_surj g).choose
  let c     := ex38Chain p hforth hback s₀ enumG enumH
  let props := ex38Chain_step p hforth hback s₀ enumG enumH n
  c (n + 1) |>.e ⟨g, by rw [← (hG_surj g).choose_spec]; exact props.choose_spec.2.1⟩

omit hp in
theorem ex38Map_eq_at (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g : G) (n : ℕ) (hg : g ∈ (ex38Chain p hforth hback s₀ enumG enumH n).A) :
    ex38Map p hforth hback s₀ enumG hG_surj enumH g =
      ((ex38Chain p hforth hback s₀ enumG enumH n).e ⟨g, hg⟩ : H) := by
  by_cases h : n ≤ (hG_surj g).choose + 1
  · exact (ex38Chain_compat p hforth hback s₀ enumG enumH h ⟨g, hg⟩)
  · have hmem : g ∈ (ex38Chain p hforth hback s₀ enumG enumH ((hG_surj g).choose + 1)).A := by
      simpa [(hG_surj g).choose_spec] using
        ex38Chain_enumG_mem p hforth hback s₀ enumG enumH (hG_surj g).choose
    exact (ex38Chain_compat p hforth hback s₀ enumG enumH
        (show (hG_surj g).choose + 1 ≤ n by omega) ⟨g, hmem⟩).symm

omit hp in
theorem ex38Map_add (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g₁ g₂ : G) :
    ex38Map p hforth hback s₀ enumG hG_surj enumH (g₁ + g₂) =
    ex38Map p hforth hback s₀ enumG hG_surj enumH g₁ +
    ex38Map p hforth hback s₀ enumG hG_surj enumH g₂ := by
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hg₁ : enumG n₁ ∈ (ex38Chain p hforth hback s₀ enumG enumH N).A :=
    ex38Chain_A_le p hforth hback s₀ enumG enumH (by omega)
      (ex38Chain_enumG_mem p hforth hback s₀ _ _ n₁)
  have hg₂ : enumG n₂ ∈ (ex38Chain p hforth hback s₀ enumG enumH N).A :=
    ex38Chain_A_le p hforth hback s₀ enumG enumH (by omega)
      (ex38Chain_enumG_mem p hforth hback s₀ _ _ n₂)
  rw [ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hg₁,
    ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hg₂,
    ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH _ N (add_mem hg₁ hg₂)]
  exact congrArg Subtype.val
    ((ex38Chain p hforth hback s₀ enumG enumH N).e.map_add ⟨_, hg₁⟩ ⟨_, hg₂⟩)

omit hp in
theorem ex38Map_injective (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) :
    Function.Injective (ex38Map p hforth hback s₀ enumG hG_surj enumH) := by
  intro g₁ g₂ h_eq
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hN₁ : enumG n₁ ∈ (ex38Chain p hforth hback s₀ enumG enumH N).A :=
    ex38Chain_A_le p hforth hback s₀ enumG enumH (by omega)
      (ex38Chain_enumG_mem p hforth hback s₀ _ _ n₁)
  have hN₂ : enumG n₂ ∈ (ex38Chain p hforth hback s₀ enumG enumH N).A :=
    ex38Chain_A_le p hforth hback s₀ enumG enumH (by omega)
      (ex38Chain_enumG_mem p hforth hback s₀ _ _ n₂)
  have h_eq_N :
      ((ex38Chain p hforth hback s₀ enumG enumH N).e ⟨_, hN₁⟩ : H) =
      ((ex38Chain p hforth hback s₀ enumG enumH N).e ⟨_, hN₂⟩ : H) := by
    rw [← ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hN₁,
        ← ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hN₂, h_eq]
  exact congrArg Subtype.val
    ((ex38Chain p hforth hback s₀ enumG enumH N).e.injective (Subtype.ext h_eq_N))

omit hp in
theorem ex38Map_surjective (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG)
    (enumH : ℕ → H) (hH_surj : Function.Surjective enumH) :
    Function.Surjective (ex38Map p hforth hback s₀ enumG hG_surj enumH) := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h ∈ (ex38Chain p hforth hback s₀ enumG enumH n).B := by
    obtain ⟨n, rfl⟩ := hH_surj h
    exact ⟨n + 1, by
      simpa using (ex38Chain_step p hforth hback s₀ enumG enumH n).choose_spec.2.2.1⟩
  let a := (ex38Chain p hforth hback s₀ enumG enumH n).e.symm ⟨h, hn⟩
  use a.val
  have ha : (ex38Chain p hforth hback s₀ enumG enumH n).e a = ⟨h, hn⟩ := by simp [a]
  rw [ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH a.val n a.prop]
  exact congrArg Subtype.val ha

omit hp in
include hforth hback in
/-- **Back-and-forth from a given stage.** For countable `G` and `H`, if every stage extends forth
and back, then every stage `s₀` extends to an isomorphism `G ≅ H`. -/
theorem exists_addEquiv_extending_of_backAndForth [Countable G] [Countable H]
    (s₀ : UlmStage p (G := G) (H := H)) :
    ∃ φ : G ≃+ H, ∀ x : s₀.A, φ x = s₀.e x := by
  obtain ⟨enumG, hG_surj⟩ := exists_surjective_nat G
  obtain ⟨enumH, hH_surj⟩ := exists_surjective_nat H
  have h_bij : Function.Bijective (ex38Map p hforth hback s₀ enumG hG_surj enumH) :=
    ⟨ex38Map_injective p hforth hback s₀ enumG hG_surj enumH,
     ex38Map_surjective p hforth hback s₀ enumG hG_surj enumH hH_surj⟩
  refine ⟨{ Equiv.ofBijective _ h_bij with
             map_add' := fun x y ↦ by
               simpa using ex38Map_add p hforth hback s₀ enumG hG_surj enumH x y }, fun x ↦ ?_⟩
  exact ex38Map_eq_at p hforth hback s₀ enumG hG_surj enumH x 0 x.prop

end Chain

/-- The back step: Kaplansky's extension lemma for the inverse stage. -/
theorem ex38_extend_back
    (hH : IsReducedPGroup p H)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s : UlmStage p (G := G) (H := H)) (h : H) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      h ∈ s'.B ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  obtain ⟨t, hBB, hAA, hh, hcomp⟩ :=
    kaplansky_extend (p := p) hH (fun β ↦ (hinv β).symm) s.symm h
  refine ⟨t.symm, hAA, hBB, hh, fun a ↦ ?_⟩
  have ht : t.e ⟨s.e a, hBB (s.e a).prop⟩ = ⟨a, hAA a.prop⟩ :=
    Subtype.ext ((hcomp (s.e a)).trans (congrArg Subtype.val (s.e.symm_apply_apply a)))
  exact congrArg Subtype.val (t.e.symm_apply_eq.2 ht.symm)

/-- **Kaplansky, Exercise 38.** Let `G` and `H` be countable reduced `p`-groups with the same
Ulm invariants. Every height-preserving isomorphism between finite subgroups of `G` and `H`
extends to an isomorphism `G ≅ H`. -/
theorem exercise38 [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s₀ : UlmStage p (G := G) (H := H)) :
    ∃ φ : G ≃+ H, ∀ x : s₀.A, φ x = s₀.e x :=
  exists_addEquiv_extending_of_backAndForth p
    (fun s g ↦ kaplansky_extend (p := p) hG hinv s g)
    (fun s h ↦ ex38_extend_back p hH hinv s h) s₀

end Exercise38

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

/-- The goals at `α = δ + 1`, read as the even condition of the library at `δ` for
`(B, b̄d̄)` and `(A, āc̄)`. The room equality gives the library's room inequality. -/
noncomputable def SuccGoals.toEvenCondData {δ : Ordinal.{0}} {m : ℕ}
    {c : Fin m → A} {d : Fin m → B} (S : SuccGoals p hA hB δ a b c d) :
    AlgBFEvenCondData p hB hA δ (Fin.append b d) (Fin.append a c) where
  iso := S.iso.symm
  lengths := by
    rcases S.lengths with h | h
    · exact .inl ⟨h.1.symm, by rw [← h.1, ← mul_add_one]; exact h.2⟩
    · exact .inr ⟨by rw [← mul_add_one]; exact h.2, by rw [← mul_add_one]; exact h.1⟩
  ulm_below β hβ := (S.ulm_below β hβ).symm
  window :=
    { hill_forward := fun β h1 h2 => S.hill β h1 (by rwa [mul_add_one])
      room_reverse := fun β h1 h2 => (S.room β h1 (by rwa [mul_add_one])).le }
  heights x := by
    have := heightGoal_symm p S.iso S.heights x
    rwa [mul_add_one] at this

/-- **The goals are conditions 2(a)–2(e) at `δ`** for `(B, b̄d̄)` and `(A, āc̄)`, with the roles
of `A` and `B` exchanged, so meeting them gives `(B, b̄d̄) ≤_{2δ+2} (A, āc̄)`, that is
`≤_{2α}`. The library's form of part 2 (`AlgBFEvenCondData`) asks only for the room inequality
`dim R_β(B, ⟨b̄d̄⟩) ≤ dim R_β(A, ⟨āc̄⟩)`, which the room equality gives; the relation is then part 2
of the theorem, `bf_even_iff_algebraic`, at `δ < α`. -/
@[paper_claim "thm:bf/proof-odd-goals/c04"]
theorem succGoals_give_bfRel [Countable A] [Countable B] {δ : Ordinal.{0}} {m : ℕ}
    {c : Fin m → A} {d : Fin m → B} (S : SuccGoals p hA hB δ a b c d) :
    AlgBFEvenCond p hB hA δ (Fin.append b d) (Fin.append a c) ∧
      BFRel (2 * δ + 2) (n + m) (Fin.append b d) (Fin.append a c) :=
  ⟨⟨S.toEvenCondData p hA hB⟩,
    (bf_even_iff_algebraic p hB hA δ _ _).2 ⟨S.toEvenCondData p hA hB⟩⟩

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
`β < ω·α` it is height preserving below `β + 2 < ω·α`, and with `f_β(A) = f_β(B)` (clause 1(c))
the Ulm–Hill transfer lemma for its inverse, from `A` to `B`, gives
`dim f_β(A, ⟨āc̄⟩) ≤ dim f_β(B, ⟨b̄d̄⟩)` (`ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le`).
The paper uses this on the window `ω·δ ≤ β < ω·α` when `α = δ + 1`; it holds for every
`β < ω·α`. -/
@[paper_claim "thm:bf/proof-odd-goals/c11"]
theorem hill_goal (C : AlgBFOddCondData p hA hB α a b) {m : ℕ} {c : Fin m → A}
    {d : Fin m → B} (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hg' : HeightGoal p (ω * α) g') (β : Ordinal.{0}) (hβ : β < ω * α) :
    hillInvariant p (tupleSubgroup (Fin.append a c)) β ≤
      hillInvariant p (tupleSubgroup (Fin.append b d)) β := by
  have hlim : Order.IsSuccPrelimit (ω * α) :=
    Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  have hpres := ExactStageTransfer.heightPresBelowOn_symm p g'.equiv
    (isHeightPresBelowOn_of_heightGoal p g' hg')
  let s : UlmStageAt p (G := A) (H := B) β :=
    { A := tupleSubgroup (Fin.append a c)
      B := tupleSubgroup (Fin.append b d)
      hAfinite := tupleSubgroup_finite p hA.primary _
      hBfinite := tupleSubgroup_finite p hB.primary _
      e := g'.equiv.symm
      hφ_at := hpres β hβ
      hφ_succ := hpres _ (hlim.succ_lt hβ)
      hφ_succSucc := hpres _ (hlim.succ_lt (hlim.succ_lt hβ)) }
  exact ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le p s (C.ulm_below β hβ).symm.le

/-- **Infinite socles in the middle and long cases.** There `ω·α ≤ λ_A, λ_B`, so for `β < ω·α`
we have `β + ω ≤ ω·α ≤ λ_A, λ_B`, and `dim P_β(A) = dim P_β(B) = ℵ₀`
(`infinite_pSocleAt_of_add_omega_le_ulmLength`, the paper's Proposition on infinite rooms). -/
@[paper_claim "thm:bf/proof-odd-goals/c13"]
theorem socles_aleph0 [Countable A] [Countable B]
    (hcase : OddMiddleCase p hA hB α ∨ OddLongCase p hA hB α)
    (β : Ordinal.{0}) (hβ : β < ω * α) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) = ℵ₀ ∧
      Module.rank (ZMod p) (pSocleAt p β (G := B)) = ℵ₀ := by
  obtain ⟨hlA, hlB⟩ := (length_goal p hA hB).2 hcase
  have hω := add_omega_le_of_lt_omega_mul hβ
  exact ⟨rank_pSocleAt_eq_aleph0 p β
      (infinite_pSocleAt_of_add_omega_le_ulmLength p hA β (hω.trans hlA)),
    rank_pSocleAt_eq_aleph0 p β
      (infinite_pSocleAt_of_add_omega_le_ulmLength p hB β (hω.trans hlB))⟩

/-- **Infinite rooms in the middle and long cases.** Since `⟨āc̄⟩` and `⟨b̄d̄⟩` are finite, for
`β < ω·α` both rooms `R_β(B, ⟨b̄d̄⟩)` and `R_β(A, ⟨āc̄⟩)` have dimension `ℵ₀`, so they are equal
(`roomInvariant_eq_aleph0_of_infinite`). -/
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
  have hB' := roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup (Fin.append b d))
    (tupleSubgroup_finite p hB.primary _) β
    (infinite_pSocleAt_of_add_omega_le_ulmLength p hB β (hω.trans hlB))
  have hA' := roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup (Fin.append a c))
    (tupleSubgroup_finite p hA.primary _) β
    (infinite_pSocleAt_of_add_omega_le_ulmLength p hA β (hω.trans hlA))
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

/-- **`A ≅ B` in the short case**, by Ulm's theorem (`iso_of_ulm_invariants`): the invariants
agree below `ω·α` by 1(c), and vanish from the common length `λ_A = λ_B < ω·α` on (1(b)). -/
@[paper_claim "thm:bf/proof-odd-short/c01"]
theorem short_iso [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) : Nonempty (A ≃+ B) :=
  iso_of_ulm_invariants p hA hB (short_ulm_eq p hA hB C hshort)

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
  · exact absurd (h.1.trans_lt ((ulmHeight_lt_ulmLength p hB hx).trans
      (WithTop.coe_lt_coe.mpr (lt_of_eq_of_lt hshort.1.symm hshort.2)))) (lt_irrefl _)

/-- **Kaplansky's Exercise 38 in the short case.** `g` extends to an isomorphism `ι : B ≅ A` (an
automorphism of `A` once `B` is identified with `A` by `short_iso`). The stage `g` is height
preserving by `short_heights`, the invariants agree by `short_ulm_eq`, and `exercise38` extends
it. -/
@[paper_claim "thm:bf/proof-odd-short/c03"]
theorem short_extends [Countable A] [Countable B] (C : AlgBFOddCondData p hA hB α a b)
    (hshort : OddShortCase p hA hB α) :
    ∃ ι : B ≃+ A, ∀ x : tupleSubgroup b, ι x = C.iso.equiv x := by
  let s₀ : UlmStage p (G := B) (H := A) :=
    { A := tupleSubgroup b
      B := tupleSubgroup a
      hAfinite := tupleSubgroup_finite p hB.primary b
      hBfinite := tupleSubgroup_finite p hA.primary a
      e := C.iso.equiv
      hφ := fun x γ => by
        by_cases hx : (x : B) = 0
        · obtain rfl : x = 0 := Subtype.ext hx
          simp
        · rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
          exact iff_of_eq (congrArg (_ ≤ ·) (short_heights p hA hB C hshort x hx).1.symm) }
  obtain ⟨ι, hι⟩ := exercise38 p hB hA (fun β => (short_ulm_eq p hA hB C hshort β).symm) s₀
  exact ⟨ι, fun x => hι x⟩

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
`(B, b̄d̄) ≤_{2α} (A, āc̄)` (`bfRel_of_addEquiv`, the remark after the definition of the
relations). -/
@[paper_claim "thm:bf/proof-odd-short/c05"]
theorem short_bfRel_of_iso {m : ℕ} (c : Fin m → A) (d : Fin m → B) (ι : B ≃+ A)
    (hι : ∀ i, ι (Fin.append b d i) = Fin.append a c i) :
    BFRel (2 * α) (n + m) (Fin.append b d) (Fin.append a c) :=
  bfRel_of_addEquiv (2 * α) ι _ _ hι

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
  classical
  obtain ⟨y, hyD, hyBi⟩ := hne
  have hfin : Set.Finite (Bi : Set B) := (tupleSubgroup_finite p hB.primary _).subset hBi
  have hex : ∃ j : ℕ, p ^ j • y ∈ Bi := by
    obtain ⟨k, hk⟩ := hB.primary y
    exact ⟨k, by rw [hk]; exact Bi.zero_mem⟩
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, one_smul] at this
    exact hyBi this
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero hj0
  have hzBi : p ^ i • y ∉ Bi := Nat.find_min hex (by omega)
  have hpz : p • (p ^ i • y) ∈ Bi := by
    rw [← mul_smul, ← pow_succ', ← hi]
    exact Nat.find_spec hex
  have hzD : p ^ i • y ∈ tupleSubgroup (Fin.append b d) := AddSubgroup.nsmul_mem _ hyD _
  obtain ⟨x, hxz, hprop, -⟩ := exists_kaplanskyNormalized (p := p) hfin (p ^ i • y)
  refine ⟨x, ?_, ?_, ?_, hprop⟩
  · simpa using AddSubgroup.add_mem _ hzD (hBi hxz)
  · intro hx
    exact hzBi (by simpa using AddSubgroup.sub_mem _ hx hxz)
  · have := AddSubgroup.add_mem _ hpz (AddSubgroup.nsmul_mem _ hxz p)
    simpa [smul_sub] using this

/-! ## The plan of the odd middle case: `ω·α ≤ λ_B ≤ λ_A < ω·α + ω` -/

/-- **`D_hi = B + (D ∩ B_{ω·α})`**, the part of the challenge handled before the elements of
height below `ω·α`. -/
@[paper_claim "thm:bf/proof-odd-middle/c01"]
noncomputable def highPart (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    AddSubgroup B :=
  tupleSubgroup b ⊔ (tupleSubgroup (Fin.append b d) ⊓ ulmSubgroup p (ω * α) (G := B))

/-- **`B₁ = B + (D_hi ∩ P(B))`**, the domain of the map of Step 1: the library's
`LocalFiniteEmbedding.challengeSocleDomain` for `F = ⟨b̄⟩` and the challenge `D_hi`. Steps 2
and 3 of the plan (one element at a time until `D_hi`, then until `D`) are the library's
`LocalFiniteEmbedding.finite_free_climb_within` and `finite_cutoff_climb_within`. -/
@[paper_claim "thm:bf/proof-odd-middle/c04"]
noncomputable def stepOneDomain (α : Ordinal.{0}) (b : Fin n → B) {m : ℕ} (d : Fin m → B) :
    AddSubgroup B :=
  LocalFiniteEmbedding.challengeSocleDomain p (tupleSubgroup b) (highPart p α b d)

/-- The paper's "`g` respects `[γ, δ)`" for a map `φ : F → E` of subgroups `F ≤ B`, `E ≤ A`:
it is height preserving below `γ` and height nondecreasing below `δ`, that is
`min {h(x), γ} = min {h(φ x), γ}` and `min {h(x), δ} ≤ min {h(φ x), δ}` for every `x ∈ F`. -/
def Respects {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) (γ δ : Ordinal.{0}) : Prop :=
  ∀ x : F,
    min (ulmHeight p (x : B)) (γ : WithTop Ordinal.{0}) =
        min (ulmHeight p (φ x : A)) (γ : WithTop Ordinal.{0}) ∧
      min (ulmHeight p (x : B)) (δ : WithTop Ordinal.{0}) ≤
        min (ulmHeight p (φ x : A)) (δ : WithTop Ordinal.{0})

/-- **The invariant `⋆` of the middle case**: the map respects `[ω·α, ω·α + ω)`. -/
@[paper_claim "thm:bf/proof-odd-middle/c05"]
def Star (α : Ordinal.{0}) {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E) : Prop :=
  Respects p φ (ω * α) (ω * α + ω)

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
