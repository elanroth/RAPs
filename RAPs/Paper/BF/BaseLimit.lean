/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Characterization
import RAPs.PGroups.FiniteSocle
import RAPs.Paper.Claim
import RAPs.Paper.HillInvariants
import RAPs.Paper.InducedSpaces
import RAPs.Paper.BF.Statement
import Ulm.Theorem

/-!
# The main theorem, sufficiency: the base case and the limit case

The main theorem (`thm:bf`) is proved by induction on the rank `γ`, and at each rank the paper
first shows that the algebraic conditions imply the back-and-forth relation. This file follows
the first case of that direction, where `γ` is zero or a limit. Then `γ = α` falls under part 3
of the theorem, and we assume part 3 at `α`: the map `bᵢ ↦ aᵢ` extends to an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩` (a), either `λ_A = λ_B < ω·α` or `ω·α ≤ λ_A, λ_B` (b), `f_β(B) = f_β(A)` for
`β < ω·α` (c), and for every `x ∈ ⟨b̄⟩` either `h(x) = h(g x) < ω·α` or `h(x), h(g x) ≥ ω·α` (d).
In Lean this is a term `C : AlgBFLimitCondData p hA hB α a b`, whose fields are the clauses
(a)–(d), with `C.iso` the map `g`. As everywhere in the library, the paper's `A` (the left side of
`≤_γ`, where challenges are answered) is the first group and the paper's `B` (where challenges
are posed) the second, and `g` goes from `⟨b̄⟩` to `⟨ā⟩`.

This file builds on three files above it: `RAPs.Paper.BF.Statement` (Definition `def:bf` in the
paper's form, `Statement.bf_pos_iff`; the remark that isomorphic pairs are related,
`Statement.bf_of_addEquiv`; the paper's lists of conditions, `Statement.PartOneConditions` and
`Statement.PartTwoConditions`), `RAPs.Paper.HillInvariants` (the Ulm–Hill transfer lemma
`HillInvariants.hill_transfer`, its height predicate `HeightPreservingBelow`, and Ulm's theorem
`HillInvariants.ulm`) and `RAPs.Paper.InducedSpaces` (long tails leave infinite room,
`InducedSpaces.roomInvariant_eq_aleph0_of_long`).

**The base case.** At `α = 0` clauses (b), (c), (d) say nothing, since every length and height is
at least `ω·0 = 0` and there is no `β < 0` (`base_conditions_hold`). The isomorphism `g` alone
says that `ā` and `b̄` satisfy the same quantifier-free formulas, which is `(A, ā) ≤_0 (B, b̄)`
(`rel_zero_of_iso`, and `base_case`).

**The limit case.** Let `α` be a nonzero limit. By Definition `def:bf`, `(A, ā) ≤_α (B, b̄)` asks
that every challenge `d̄` in `B` at every rank `γ' < α` have an answer `c̄` in `A` with
`(B, b̄d̄) ≤_γ' (A, āc̄)` (`Statement.bf_pos_iff`). An answer comes from `(A, ā) ≤_{γ'+1} (B, b̄)`
(`answer_of_rel_succ`), so it suffices to show that relation for every `γ' < α`
(`rel_of_rel_succ`). As `α` is a limit, `γ' + 1 < α` (`succ_lt_of_isSuccLimit`), so the induction
hypothesis is available at `γ' + 1`. Write `γ' + 1 = 2δ + 1` or `2δ + 2`; then `δ < α` and
`ω·δ + ω < ω·α` (`exists_half_of_lt`). Clause 3(b) splits the argument into two subcases.

*First subcase: `λ_A = λ_B < ω·α`.* Here the answer is found directly. The Ulm invariants of `A`
and `B` agree below `ω·α` by 3(c) and vanish from the common length on, so they agree everywhere
(`ulmInvariant_eq_of_short`), and `A ≅ B` by Ulm's theorem (`nonempty_addEquiv_of_short`). Every
nonzero element has height below the length, hence below `ω·α`, so by 3(d) `g` preserves heights
(`ulmHeight_eq_of_short`). Kaplansky's Exercise 38 says that a height-preserving isomorphism
between finite subgroups of a countable reduced `p`-group extends to an automorphism
(`kaplansky_exercise_38`; for two isomorphic groups, `kaplansky_exercise_38_of_iso`). As in the
paper, `B` is identified with `A` along an isomorphism `ψ : B ≅ A`, Exercise 38 extends the
transported `g` to an automorphism `σ` of `A`, and `g' = σ ∘ ψ : B ≅ A` extends `g`
(`exists_extension_of_short`). The answer is `c̄ = g'(d̄)`: `g'` is an isomorphism
`(B, b̄d̄) ≅ (A, āc̄)`, and isomorphic pairs are related at every rank (`rel_of_extension`, from
`Statement.bf_of_addEquiv`). `short_case_answer` puts this subcase together.

*Second subcase: `ω·α ≤ λ_A, λ_B`.* Here we check the conditions of part 1 at `δ` (used when
`γ' + 1 = 2δ + 1`) and of part 2 at `δ` (used when `γ' + 1 = 2δ + 2`). Clause (a) is 3(a), and
Ulm equality below `ω·δ` comes from 3(c) (`iso_and_ulm_below_of_long`). Since
`ω·δ + ω < ω·α ≤ λ_A, λ_B`, the length clause (b) holds by its second disjunct
(`lengths_of_long`), and the height clause (e) follows from 3(d) (`heights_odd_of_long`,
`heights_even_of_long`). In the window `ω·δ ≤ β < ω·δ + ω` we have `β + ω ≤ ω·α`, so the socles
`P_β(A)`, `P_β(B)` are infinite (`pSocleAt_infinite_of_long`) and both rooms have dimension `ℵ₀`
(`roomInvariant_eq_aleph0_of_long`). Hence the room clause of part 1, where the jump map `ḡ_β` is
defined because `g` does not lower heights below `ω·δ + ω` (`kernel_room_of_long`), and the room
clause of part 2 (`room_eq_of_long`) hold. For part 2 we also need Hill domination: by 3(c)
`f_β(B) = f_β(A)`, by 3(d) `g` preserves heights up to `β + 2 < ω·α`, and the Ulm–Hill transfer
lemma (`HillInvariants.hill_transfer`) gives `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)`
(`hill_le_of_long`). So part 1 and part 2 hold at
`δ` (`oddCond_of_long`, `evenCond_of_long`), and the induction hypothesis gives
`(A, ā) ≤_{γ'+1} (B, b̄)` (`rel_succ_of_long`).

`limit_case` assembles the limit case. The induction hypothesis enters as hypotheses: sufficiency
of part 1 at `δ` is the library's predicate `AlgBFOddSufficiencyAt`, and sufficiency of part 2 at
`δ` is `EvenSufficiencyAt`, defined here with the paper's part 2,
`Statement.PartTwoConditions` (whose room clause is the paper's equality; the library's
`AlgBFEvenCond` has an inequality there). Part 1 is the library's `AlgBFOddCond`, which is the
paper's `Statement.PartOneConditions` (`algBFOddCond_iff_partOneConditions`).

## The paper's route and the library's

The library proves this step differently (`AlgBFLimitSufficiencyAt.of_lower` in
`RAPs.BackForth.Characterization`, with `RAPs.BackForth.LimitRestriction`): it shows `≤_β` for
every `β < α` rather than `≤_{γ'+1}`, it has no first subcase (so it uses neither Ulm's theorem
nor Exercise 38 there), and in place of part 2 it checks the strong even condition. This file
checks the paper's argument as written. Nothing in it uses the library's sufficiency induction:
the induction hypothesis is assumed, as in the paper.

## Two places where the paper's justification is brief

* Line 715 derives `ω·δ + ω < ω·α` from `δ < α`; the step needs `δ + 1 < α`, which follows from
  `δ < α` because `α` is a limit (`exists_half_of_lt` goes this way). Later steps only need
  `ω·δ + ω ≤ ω·α`.
* Line 717 obtains equal Ulm invariants from 3(c), which covers only `β < ω·α`; the invariants at
  `β ≥ ω·α` vanish on both sides because `β` is at least the common length `λ_A = λ_B`
  (`ulmInvariant_eq_of_short`).

## Set-up sentences with no Lean statement

Claims c03 (the limit set-up), c07 (the signpost for the first subcase), c09 (identifying `B`
with `A`, done in `exists_extension_of_short` by transport along `ψ : B ≅ A`), c12 (Kaplansky's remark),
c13 (the choice `c̄ = g'(d̄)`, made in `short_case_answer`), c18 (the choice of `β` in the window,
a hypothesis of the window lemmas) and c21 (the signpost for Hill domination).

## Claims that Lean checks by a different argument

- `thm:bf/proof-base-limit/c20`: for the room condition of part 1 the paper bounds
  `dim ker ḡ_β` by the countability of `B`; Lean (`kernel_room_of_long`) uses instead that the
  jump space of the finite subgroup `⟨b̄⟩` is finite
  (`jumpKernelInvariant_lt_aleph0_of_finite_source`), so `ℵ₀ + dim ker ḡ_β = ℵ₀`.

## Claims of this part that Lean does not check

None: every claim of the slice that is not a set-up sentence is tagged.

## Auxiliary results

* `exists_addEquiv_extending_of_backAndForth`, `exists_addEquiv_extending_stage`: the
  back-and-forth construction of `Ulm.Classification` started at a given stage; it extends that
  stage. `exists_addEquiv_extending_stage` is the reusable form: between countable reduced
  groups with the same Ulm invariants, every finite height-preserving `UlmStage` extends to an
  isomorphism. The chain lemmas are repeated here because they are private in the Ulm library.
* `algBFOddCond_iff_partOneConditions`: the library's odd condition is the paper's part 1.
* `ulmHeight_zero_eq_top`, `ulmHeight_lt_ulmLength`: facts about heights.
-/

open Ordinal Cardinal

universe u

namespace RAPs.Paper.BF.BaseLimit

variable (p : ℕ) [Fact p.Prime]

section Auxiliary

/-! ### Auxiliary: the back-and-forth construction started at a given stage

This repeats the back-and-forth construction of `Ulm.Classification`
(`iso_of_ulmInvariant_eq_of_backAndForth`), whose chain lemmas are private there, with one
change: the chain starts at a given stage `s₀` instead of the empty stage, so the union
extends `s₀`. -/

section Chain

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

variable
    (hforth : ∀ s : UlmStage p (G := G) (H := H), ∀ g : G,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          g ∈ s'.A ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (hback : ∀ s : UlmStage p (G := G) (H := H), ∀ h : H,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          h ∈ s'.B ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)

omit [Fact p.Prime] in
include hforth hback in
/-- One forth step followed by one back step. -/
theorem forth_back (s : UlmStage p (G := G) (H := H)) (g : G) (h : H) :
    ∃ (s' : UlmStage p (G := G) (H := H)) (hle : s.A ≤ s'.A),
      s.B ≤ s'.B ∧ g ∈ s'.A ∧ h ∈ s'.B ∧
      ∀ a : s.A, (s'.e ⟨a.val, hle a.prop⟩ : H) = s.e a := by
  obtain ⟨s₁, h₁, h₂, hg₁, h₃⟩ := hforth s g
  obtain ⟨s₂, h₄, h₅, hh₂, h₆⟩ := hback s₁ h
  exact ⟨s₂, h₁.trans h₄, h₂.trans h₅, h₄ hg₁, hh₂,
         fun a ↦ by simpa [h₃ a] using h₆ ⟨a, h₁ a.2⟩⟩

/-- The chain of stages started at `s₀`: stage `n + 1` extends stage `n` and contains the
`n`-th elements `enumG n ∈ G` and `enumH n ∈ H`. -/
noncomputable def chainFrom (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) : ℕ → UlmStage p (G := G) (H := H)
  | 0     => s₀
  | n + 1 => (forth_back p hforth hback
                (chainFrom s₀ enumG enumH n) (enumG n) (enumH n)).choose

omit [Fact p.Prime] in
/-- Consecutive stages of the chain. -/
theorem chainFrom_step (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    let c := chainFrom p hforth hback s₀ enumG enumH
    ∃ (hle : (c n).A ≤ (c (n+1)).A),
      (c n).B ≤ (c (n+1)).B ∧ enumG n ∈ (c (n+1)).A ∧ enumH n ∈ (c (n+1)).B ∧
      ∀ a : (c n).A, ((c (n+1)).e ⟨a.val, hle a.prop⟩ : H) = (c n).e a :=
  (forth_back p hforth hback
    (chainFrom p hforth hback s₀ enumG enumH n) (enumG n) (enumH n)).choose_spec

omit [Fact p.Prime] in
/-- The domains of the chain increase. -/
theorem chainFrom_A_le (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n) :
    (chainFrom p hforth hback s₀ enumG enumH m).A ≤
      (chainFrom p hforth hback s₀ enumG enumH n).A := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
      obtain ⟨hle, -⟩ := chainFrom_step p hforth hback s₀ enumG enumH k
      exact ih.trans hle

omit [Fact p.Prime] in
/-- Stage `n + 1` contains `enumG n`. -/
theorem chainFrom_enumG_mem (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    enumG n ∈ (chainFrom p hforth hback s₀ enumG enumH (n + 1)).A :=
  (chainFrom_step p hforth hback s₀ enumG enumH n).choose_spec.2.1

omit [Fact p.Prime] in
/-- The stages of the chain agree where they are both defined. -/
theorem chainFrom_compat (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n)
    (a : (chainFrom p hforth hback s₀ enumG enumH m).A) :
    ((chainFrom p hforth hback s₀ enumG enumH n).e
      ⟨a.val, chainFrom_A_le p hforth hback s₀ enumG enumH hmn a.prop⟩ : H) =
    (chainFrom p hforth hback s₀ enumG enumH m).e a := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
      obtain ⟨_, -, -, -, h⟩ := chainFrom_step p hforth hback s₀ enumG enumH k
      exact h ⟨a, chainFrom_A_le p hforth hback s₀ enumG enumH hmk a.2⟩ ▸ ih

/-- The union of the chain: `g = enumG n` is sent to its image under stage `n + 1`. -/
noncomputable def chainLimitMap (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) (g : G) : H :=
  let n     := (hG_surj g).choose
  let c     := chainFrom p hforth hback s₀ enumG enumH
  let props := chainFrom_step p hforth hback s₀ enumG enumH n
  c (n + 1) |>.e ⟨g, by rw [← (hG_surj g).choose_spec]; exact props.choose_spec.2.1⟩

omit [Fact p.Prime] in
/-- The union map agrees with every stage whose domain contains `g`. -/
theorem chainLimitMap_eq_at (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g : G) (n : ℕ) (hg : g ∈ (chainFrom p hforth hback s₀ enumG enumH n).A) :
    chainLimitMap p hforth hback s₀ enumG hG_surj enumH g =
      ((chainFrom p hforth hback s₀ enumG enumH n).e ⟨g, hg⟩ : H) := by
  by_cases h : n ≤ (hG_surj g).choose + 1
  · have := chainFrom_compat p hforth hback s₀ enumG enumH h ⟨g, hg⟩; aesop
  · have hmem : g ∈ (chainFrom p hforth hback s₀ enumG enumH ((hG_surj g).choose + 1)).A := by
      simpa [(hG_surj g).choose_spec] using
        chainFrom_enumG_mem p hforth hback s₀ enumG enumH (hG_surj g).choose
    exact (chainFrom_compat p hforth hback s₀ enumG enumH
        (show (hG_surj g).choose + 1 ≤ n by omega) ⟨g, hmem⟩).symm

omit [Fact p.Prime] in
/-- The union map is additive. -/
theorem chainLimitMap_add (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g₁ g₂ : G) :
    chainLimitMap p hforth hback s₀ enumG hG_surj enumH (g₁ + g₂) =
    chainLimitMap p hforth hback s₀ enumG hG_surj enumH g₁ +
    chainLimitMap p hforth hback s₀ enumG hG_surj enumH g₂ := by
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hg₁ : enumG n₁ ∈ (chainFrom p hforth hback s₀ enumG enumH N).A :=
    chainFrom_A_le p hforth hback s₀ enumG enumH (by omega)
      (chainFrom_enumG_mem p hforth hback s₀ _ _ n₁)
  have hg₂ : enumG n₂ ∈ (chainFrom p hforth hback s₀ enumG enumH N).A :=
    chainFrom_A_le p hforth hback s₀ enumG enumH (by omega)
      (chainFrom_enumG_mem p hforth hback s₀ _ _ n₂)
  rw [chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hg₁,
    chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hg₂,
    chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH _ N (add_mem hg₁ hg₂)]
  exact congrArg Subtype.val
    ((chainFrom p hforth hback s₀ enumG enumH N).e.map_add ⟨_, hg₁⟩ ⟨_, hg₂⟩)

omit [Fact p.Prime] in
/-- The union map is injective. -/
theorem chainLimitMap_injective (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) :
    Function.Injective (chainLimitMap p hforth hback s₀ enumG hG_surj enumH) := by
  intro g₁ g₂ h_eq
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hN₁ : enumG n₁ ∈ (chainFrom p hforth hback s₀ enumG enumH N).A :=
    chainFrom_A_le p hforth hback s₀ enumG enumH (by omega)
      (chainFrom_enumG_mem p hforth hback s₀ _ _ n₁)
  have hN₂ : enumG n₂ ∈ (chainFrom p hforth hback s₀ enumG enumH N).A :=
    chainFrom_A_le p hforth hback s₀ enumG enumH (by omega)
      (chainFrom_enumG_mem p hforth hback s₀ _ _ n₂)
  have h_eq_N :
      ((chainFrom p hforth hback s₀ enumG enumH N).e ⟨_, hN₁⟩ : H) =
      ((chainFrom p hforth hback s₀ enumG enumH N).e ⟨_, hN₂⟩ : H) := by
    rw [← chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hN₁,
        ← chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH _ N hN₂, h_eq]
  exact congrArg Subtype.val
    ((chainFrom p hforth hback s₀ enumG enumH N).e.injective (Subtype.ext h_eq_N))

omit [Fact p.Prime] in
/-- The union map is surjective. -/
theorem chainLimitMap_surjective (s₀ : UlmStage p (G := G) (H := H))
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG)
    (enumH : ℕ → H) (hH_surj : Function.Surjective enumH) :
    Function.Surjective (chainLimitMap p hforth hback s₀ enumG hG_surj enumH) := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h ∈ (chainFrom p hforth hback s₀ enumG enumH n).B := by
    obtain ⟨n, rfl⟩ := hH_surj h
    exact ⟨n + 1, by
      simpa using (chainFrom_step p hforth hback s₀ enumG enumH n).choose_spec.2.2.1⟩
  let a := (chainFrom p hforth hback s₀ enumG enumH n).e.symm ⟨h, hn⟩
  use a.val
  have ha : (chainFrom p hforth hback s₀ enumG enumH n).e a = ⟨h, hn⟩ := by simp [a]
  rw [chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH a.val n a.prop]
  exact congrArg Subtype.val ha

end Chain

omit [Fact p.Prime] in
/-- **Back-and-forth from a given stage.** Let `G` and `H` be countable. If every stage
extends forth and back, then every stage `s₀` extends to an isomorphism `G ≅ H`. -/
theorem exists_addEquiv_extending_of_backAndForth
    {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Countable G] [Countable H]
    (hforth : ∀ s : UlmStage p (G := G) (H := H), ∀ g : G,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          g ∈ s'.A ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (hback : ∀ s : UlmStage p (G := G) (H := H), ∀ h : H,
        ∃ (s' : UlmStage p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          h ∈ s'.B ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (s₀ : UlmStage p (G := G) (H := H)) :
    ∃ φ : G ≃+ H, ∀ x : s₀.A, φ x = s₀.e x := by
  obtain ⟨enumG, hG_surj⟩ := exists_surjective_nat G
  obtain ⟨enumH, hH_surj⟩ := exists_surjective_nat H
  have h_bij : Function.Bijective (chainLimitMap p hforth hback s₀ enumG hG_surj enumH) :=
    ⟨chainLimitMap_injective p hforth hback s₀ enumG hG_surj enumH,
     chainLimitMap_surjective p hforth hback s₀ enumG hG_surj enumH hH_surj⟩
  refine ⟨{ Equiv.ofBijective _ h_bij with
             map_add' := fun x y ↦ by
               simpa using chainLimitMap_add p hforth hback s₀ enumG hG_surj enumH x y }, ?_⟩
  intro x
  exact chainLimitMap_eq_at p hforth hback s₀ enumG hG_surj enumH x 0 x.2

/-- The back step of the construction: Kaplansky's extension lemma applied to the inverse
stage `H → G` (a copy of a private lemma of `Ulm.Classification`). -/
theorem kaplansky_extend_back
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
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

/-- Between countable reduced abelian `p`-groups with the same Ulm invariants, every stage
(a height-preserving isomorphism between finite subgroups) extends to an isomorphism. -/
theorem exists_addEquiv_extending_stage
    {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s : UlmStage p (G := G) (H := H)) :
    ∃ φ : G ≃+ H, ∀ x : s.A, φ x = s.e x :=
  exists_addEquiv_extending_of_backAndForth p
    (fun s g ↦ kaplansky_extend (p := p) hG hinv s g)
    (fun s h ↦ kaplansky_extend_back p hH hinv s h) s

end Auxiliary

/-! ## The induction hypothesis for part 2 -/

/-- Sufficiency of part 2 of the theorem at `δ`, for all countable reduced abelian `p`-groups
and tuples: the paper's conditions of part 2 at `δ` (`Statement.PartTwoConditions`, with the
paper's equality of rooms) imply `≤_{2δ+2}`. Together with the library's `AlgBFOddSufficiencyAt`
(sufficiency of part 1, whose library condition is the paper's,
`algBFOddCond_iff_partOneConditions`), this is the induction hypothesis of the paper's limit
step. -/
def EvenSufficiencyAt (δ : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    Statement.PartTwoConditions p hG hH a b δ → BFRel (2 * δ + 2) n a b

/-- The library's odd condition `AlgBFOddCond` is the paper's list of conditions of part 1
(`Statement.PartOneConditions`): the clauses are the same, and the room–kernel clause does not
depend on the proofs that the jump map is defined. -/
theorem algBFOddCond_iff_partOneConditions {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H) (δ : Ordinal.{0})
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    AlgBFOddCond p hG hH δ a b ↔ Statement.PartOneConditions p hG hH a b δ := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.iso, C.lengths, C.ulm_below, fun β h₁ h₂ _ _ ↦ C.kernel_room β h₁ h₂, C.heights⟩
  · rintro ⟨g, hb, hc, hd, he⟩
    exact ⟨{ iso := g, lengths := hb, ulm_below := hc, heights := he
             kernel_room := fun β h₁ h₂ ↦ hd β h₁ h₂ _ _ }⟩

/-! ## The claims -/

section Claims

/-! ### The standing assumptions

`A` and `B` are countable reduced abelian `p`-groups, `ā` and `b̄` tuples of the same length `n`,
and `C` is the data of part 3 at `α`: the isomorphism `g = C.iso` (3(a)) and the clauses 3(b),
3(c), 3(d). Statements that do not need countability omit it. -/

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Countable A] [Countable B]
variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
variable {n : ℕ} {a : Fin n → A} {b : Fin n → B} {α : Ordinal.{0}}
variable (C : AlgBFLimitCondData p hA hB α a b)

/-! ### The base case `γ = 0` -/

omit [Countable A] [Countable B] in
/-- At `γ = 0` we are in part 3 with `α = 0`, and conditions 3(b), 3(c), 3(d) hold for any `g`:
every length and every height is at least `ω·0 = 0`, and there is no `β < ω·0`. Each clause is
written out with `α = 0`; the second disjunct of (b) and of (d) holds. -/
@[paper_claim "thm:bf/proof-base-limit/c01"]
theorem base_conditions_hold (g : TupleIsoMap a b) :
    (((ulmLength p hA : Ordinal.{0}) = (ulmLength p hB : Ordinal.{0}) ∧
        (ulmLength p hA : Ordinal.{0}) < ω * 0) ∨
      (ω * 0 ≤ (ulmLength p hA : Ordinal.{0}) ∧ ω * 0 ≤ (ulmLength p hB : Ordinal.{0}))) ∧
    (∀ β : Ordinal.{0}, β < ω * 0 →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * 0 : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * 0 : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * 0 : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A))) :=
  ⟨.inr ⟨by simp, by simp⟩, by simp, fun _ ↦ .inr ⟨by simp, by simp⟩⟩

omit [Fact p.Prime] [Countable A] [Countable B] in
/-- Since `g : ⟨b̄⟩ → ⟨ā⟩` is an isomorphism with `g(bᵢ) = aᵢ` (condition 3(a)), the tuples `ā`
and `b̄` satisfy the same quantifier-free formulas, that is `(A, ā) ≤_0 (B, b̄)`. In the library
the rank-zero relation is the isomorphism `⟨ā⟩ ≅ ⟨b̄⟩` with `aᵢ ↦ bᵢ` (`bfRel_zero`), which is
the inverse of `g`. -/
@[paper_claim "thm:bf/proof-base-limit/c02"]
theorem rel_zero_of_iso (g : TupleIsoMap a b) : BFRel 0 n a b :=
  (bfRel_zero n a b).2 g.toBase.exists_of_subtype

/-! ### The limit case: reduction to `γ' + 1` -/

section LimitReduction

omit [Fact p.Prime] [Countable A] [Countable B] in
/-- If `(A, ā) ≤_{γ'+1} (B, b̄)`, then by Definition `def:bf` every challenge `d̄` in `B` has an
answer `c̄` in `A` with `(B, b̄d̄) ≤_γ' (A, āc̄)`. This is why, at the limit, it suffices to show
`≤_{γ'+1}`. -/
@[paper_claim "thm:bf/proof-base-limit/c04"]
theorem answer_of_rel_succ {γ' : Ordinal.{0}} (h : BFRel (Order.succ γ') n a b)
    {m : ℕ} (d : Fin m → B) :
    ∃ c : Fin m → A, BFRel γ' (n + m) (Fin.append b d) (Fin.append a c) :=
  ((bfRel_succ γ' n a b).1 h m d).imp fun _ hc ↦ (bfRelReverse_iff_bfRel_swap γ' _ _ _).1 hc

omit [Fact p.Prime] [Countable A] [Countable B] in
/-- At a limit `α` it suffices to show `(A, ā) ≤_{γ'+1} (B, b̄)` for every `γ' < α`: each
challenge at rank `γ'` is then answered by `answer_of_rel_succ`, and Definition `def:bf` at a
positive rank (`Statement.bf_pos_iff`) concludes `(A, ā) ≤_α (B, b̄)`. -/
@[paper_claim "thm:bf/proof-base-limit/c04"]
theorem rel_of_rel_succ (hα : Order.IsSuccLimit α)
    (h : ∀ γ' < α, BFRel (Order.succ γ') n a b) :
    BFRel α n a b :=
  (Statement.bf_pos_iff a b α hα.ne_bot).2 fun γ' hγ' _ d ↦ answer_of_rel_succ (h γ' hγ') d

/-- Since `α` is a limit, `γ' < α` gives `γ' + 1 < α`, so the induction hypothesis is available
at `γ' + 1`. This is Mathlib's `Order.IsSuccLimit.succ_lt`. -/
@[paper_claim "thm:bf/proof-base-limit/c05"]
theorem succ_lt_of_isSuccLimit {γ' : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hγ' : γ' < α) : Order.succ γ' < α :=
  hα.succ_lt hγ'

/-- Write `γ' + 1 = 2δ + 1` or `γ' + 1 = 2δ + 2`; then `δ < α`, so `ω·δ + ω < ω·α`. The
successor `γ' + 1` is neither `0` nor a limit, so `Ordinal.zero_odd_even_limit_cases` leaves
the two forms, and `δ < δ + 1 ≤ 2δ + 1 ≤ γ' + 1 < α`. From `δ < α`: as `α` is a limit,
`δ + 1 < α`, so `ω·δ + ω = ω·(δ + 1) < ω·α`. -/
@[paper_claim "thm:bf/proof-base-limit/c06"]
theorem exists_half_of_lt {γ' : Ordinal.{0}} (hα : Order.IsSuccLimit α) (hγ' : γ' < α) :
    ∃ δ : Ordinal.{0}, (Order.succ γ' = 2 * δ + 1 ∨ Order.succ γ' = 2 * δ + 2) ∧
      δ < α ∧ ω * δ + ω < ω * α := by
  have hs : Order.succ γ' < α := hα.succ_lt hγ'
  have key : ∀ δ : Ordinal.{0}, 2 * δ + 1 ≤ Order.succ γ' →
      δ < α ∧ ω * δ + ω < ω * α := fun δ hle ↦ by
    have hδα : δ < α :=
      ((Order.lt_succ δ).trans_le ((Ordinal.succ_le_two_mul_add_one δ).trans hle)).trans hs
    refine ⟨hδα, ?_⟩
    rw [← Ordinal.mul_succ]
    exact mul_lt_mul_of_pos_left (hα.succ_lt hδα) omega0_pos
  rcases Ordinal.zero_odd_even_limit_cases (Order.succ γ') with h0 | ⟨δ, hδ⟩ | ⟨δ, hδ⟩ | hlim
  · exact absurd h0 (Order.succ_ne_bot γ')
  · exact ⟨δ, .inl hδ, key δ hδ.ge⟩
  · exact ⟨δ, .inr hδ, key δ (hδ ▸ ((add_lt_add_iff_left _).2 _root_.one_lt_two).le)⟩
  · exact absurd hlim (Order.not_isSuccLimit_succ γ')

end LimitReduction

/-! ### Auxiliary facts about heights -/

section HeightsAux

omit [Fact p.Prime] [Countable A] in
/-- The height of `0` is `⊤`. -/
theorem ulmHeight_zero_eq_top : ulmHeight p (0 : A) = ⊤ :=
  WithTop.eq_top_iff_forall_ge.2 fun γ ↦
    coe_le_ulmHeight_of_mem p (0 : A) γ (AddSubgroup.zero_mem _)

omit [Countable A] in
/-- In a reduced `p`-group every nonzero element has height below the Ulm length. -/
theorem ulmHeight_lt_ulmLength {x : A} (hx : x ≠ 0) :
    ulmHeight p x < ((ulmLength p hA : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  obtain ⟨β, hβ, hβs⟩ := exists_ulmHeight_eq_of_ne_zero p hA hx
  rw [ulmHeight_eq_of_mem_not_mem_succ p x β hβ hβs]
  refine WithTop.coe_lt_coe.2 (lt_of_not_ge fun hle ↦ hx ?_)
  have : x ∈ ulmSubgroup p (ulmLength p hA) (G := A) := ulmSubgroup_antitone p hle hβ
  rwa [ulmLength.at_ulmLength, AddSubgroup.mem_bot] at this

end HeightsAux

/-! ### The limit case, first subcase: `λ_A = λ_B < ω·α` -/

section Short

variable (hshort : (ulmLength p hA : Ordinal.{0}) = (ulmLength p hB : Ordinal.{0}) ∧
  (ulmLength p hA : Ordinal.{0}) < ω * α)

omit [Countable A] [Countable B] in
include C hshort in
/-- If `λ_A = λ_B < ω·α`, then `A` and `B` have the same Ulm invariants at every ordinal `β`:
below `ω·α` by 3(c), and from `λ_A = λ_B` on both vanish. (The paper cites 3(c) only; the
vanishing above the common length covers the remaining `β`.) -/
@[paper_claim "thm:bf/proof-base-limit/c08"]
theorem ulmInvariant_eq_of_short :
    ∀ β : Ordinal.{0}, ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  intro β
  rcases lt_or_ge β (ω * α) with h | h
  · exact C.ulm_below β h
  · rw [ulmInvariant_eq_zero_of_ulmLength_le p hB β (hshort.1 ▸ hshort.2.le.trans h),
      ulmInvariant_eq_zero_of_ulmLength_le p hA β (hshort.2.le.trans h)]

include C hshort in
/-- If `λ_A = λ_B < ω·α`, then `A ≅ B` by Ulm's theorem (`HillInvariants.ulm`), since the
Ulm invariants agree everywhere (`ulmInvariant_eq_of_short`). -/
@[paper_claim "thm:bf/proof-base-limit/c08"]
theorem nonempty_addEquiv_of_short : Nonempty (B ≃+ A) :=
  (HillInvariants.ulm p hB hA).2 (ulmInvariant_eq_of_short p hA hB C hshort)

omit [Countable A] [Countable B] in
include hshort in
/-- If `λ_A = λ_B < ω·α`, every nonzero element of `B` has height below `λ_B < ω·α`, so 3(d)
gives `h(g(x)) = h(x)` for every `x ∈ ⟨b̄⟩` (for `x = 0` both heights are `⊤`). -/
@[paper_claim "thm:bf/proof-base-limit/c10"]
theorem ulmHeight_eq_of_short (x : tupleSubgroup b) :
    ulmHeight p (C.iso.equiv x : A) = ulmHeight p (x : B) := by
  rcases C.heights x with h | h
  · exact h.1.symm
  · by_cases hx : (x : B) = 0
    · have hx' : x = 0 := Subtype.ext hx
      subst hx'
      simp only [map_zero, ZeroMemClass.coe_zero, ulmHeight_zero_eq_top]
    · refine absurd h.1 (not_le_of_gt ((ulmHeight_lt_ulmLength p hB hx).trans ?_))
      exact WithTop.coe_lt_coe.2 (hshort.1 ▸ hshort.2)

omit [Fact p.Prime] in
/-- **Kaplansky, Exercise 38, for two isomorphic groups.** Let `G` and `H` be isomorphic countable
reduced abelian `p`-groups, `F ≤ G` and `E ≤ H` finite subgroups, and `e : F ≅ E` a
height-preserving isomorphism. Then `e` extends to an isomorphism `G ≅ H`. The two groups have
the same Ulm invariants (`ulm_invariants_of_iso`), and the back-and-forth construction of Ulm's
theorem, started at `e` instead of at the empty map, extends `e`
(`exists_addEquiv_extending_stage`). -/
theorem kaplansky_exercise_38_of_iso [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H) (hiso : Nonempty (G ≃+ H))
    (F : AddSubgroup G) (E : AddSubgroup H)
    (hF : (F : Set G).Finite) (hE : (E : Set H).Finite) (e : F ≃+ E)
    (he : ∀ x : F, ulmHeight p (e x : H) = ulmHeight p (x : G)) :
    ∃ σ : G ≃+ H, ∀ x : F, σ x = e x :=
  exists_addEquiv_extending_stage p hG hH (ulm_invariants_of_iso p hiso)
    { A := F, B := E, hAfinite := hF, hBfinite := hE, e := e
      hφ := fun x γ ↦ by
        rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
        exact iff_of_eq (congrArg (_ ≤ ·) (he x).symm) }

omit [Fact p.Prime] in
/-- **Kaplansky, Exercise 38.** Let `G` be a countable reduced abelian `p`-group, and let
`e : F ≅ E` be a height-preserving isomorphism between finite subgroups of `G`. Then `e` extends
to an automorphism of `G`. The case `H = G` of `kaplansky_exercise_38_of_iso`. -/
@[paper_claim "thm:bf/proof-base-limit/c11"]
theorem kaplansky_exercise_38 [Fact p.Prime]
    {G : Type u} [AddCommGroup G] [Countable G] (hG : IsReducedPGroup p G)
    (F E : AddSubgroup G) (hF : (F : Set G).Finite) (hE : (E : Set G).Finite) (e : F ≃+ E)
    (he : ∀ x : F, ulmHeight p (e x : G) = ulmHeight p (x : G)) :
    ∃ σ : G ≃+ G, ∀ x : F, σ x = e x :=
  kaplansky_exercise_38_of_iso p hG hG ⟨AddEquiv.refl G⟩ F E hF hE e he

omit [Fact p.Prime] [Countable A] [Countable B] in
/-- An isomorphism `ψ : B ≅ A` preserves heights: `h(ψ y) = h(y)`, since `ψ` carries `B_γ` onto
`A_γ` (`ulmSubgroup_map_iso`). -/
theorem ulmHeight_addEquiv (ψ : B ≃+ A) (y : B) : ulmHeight p (ψ y) = ulmHeight p y := by
  have hmem : ∀ γ : Ordinal.{0}, ψ y ∈ ulmSubgroup p γ (G := A) ↔ y ∈ ulmSubgroup p γ (G := B) :=
    fun γ ↦ by
      rw [← ulmSubgroup_map_iso p ψ γ, AddSubgroup.mem_map_equiv]
      simp
  unfold ulmHeight
  simp_rw [hmem]

include hshort in
/-- If `λ_A = λ_B < ω·α`, then `g : ⟨b̄⟩ → ⟨ā⟩` extends to an isomorphism `g' : B ≅ A`. As in the
paper: by Ulm's theorem there is `ψ : B ≅ A` (`nonempty_addEquiv_of_short`), which identifies `B`
with `A`; transported along `ψ`, `g` becomes the height-preserving isomorphism
`g ∘ ψ⁻¹ : ψ(⟨b̄⟩) → ⟨ā⟩` between finite subgroups of `A` (heights from `ulmHeight_eq_of_short`
and `ulmHeight_addEquiv`); Exercise 38 (`kaplansky_exercise_38`) extends it to an automorphism
`σ` of `A`, and `g' = σ ∘ ψ`. -/
@[paper_claim "thm:bf/proof-base-limit/c11"]
theorem exists_extension_of_short :
    ∃ g' : B ≃+ A, ∀ x : tupleSubgroup b, g' x = C.iso.equiv x := by
  obtain ⟨ψ⟩ := nonempty_addEquiv_of_short p hA hB C hshort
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
    rw [ulmHeight_eq_of_short p hA hB C hshort, ulmHeight_addEquiv]
  obtain ⟨σ, hσ⟩ := kaplansky_exercise_38 p hA _ _ hF (tupleSubgroup_finite p hA.primary a) e he
  refine ⟨ψ.trans σ, fun y ↦ ?_⟩
  have := hσ (ι y)
  simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, hι] at this
  simpa using this

end Short

omit [Fact p.Prime] [Countable A] [Countable B] in
/-- Let `g' : B ≅ A` send `b̄` to `ā` and put `c̄ = g'(d̄)`. Then `g'` is an isomorphism
`(B, b̄d̄) ≅ (A, āc̄)`, so `(B, b̄d̄) ≤_γ' (A, āc̄)` by the remark after Definition `def:bf`
(`Statement.bf_of_addEquiv`). -/
@[paper_claim "thm:bf/proof-base-limit/c14"]
theorem rel_of_extension (g' : B ≃+ A) (hg' : ∀ i, g' (b i) = a i) (γ' : Ordinal.{0})
    {m : ℕ} (d : Fin m → B) :
    BFRel γ' (n + m) (Fin.append b d) (Fin.append a (g' ∘ d)) := by
  refine Statement.bf_of_addEquiv γ' g' _ _ fun i ↦ ?_
  cases i using Fin.addCases <;> simp [hg']

include C in
/-- The first subcase assembled: if `λ_A = λ_B < ω·α`, every challenge `d̄` in `B` at every rank
`γ'` is answered directly by `c̄ = g'(d̄)`, where `g'` extends `g`
(`exists_extension_of_short`, `rel_of_extension`). -/
theorem short_case_answer
    (hshort : (ulmLength p hA : Ordinal.{0}) = (ulmLength p hB : Ordinal.{0}) ∧
      (ulmLength p hA : Ordinal.{0}) < ω * α)
    (γ' : Ordinal.{0}) {m : ℕ} (d : Fin m → B) :
    ∃ c : Fin m → A, BFRel γ' (n + m) (Fin.append b d) (Fin.append a c) := by
  obtain ⟨g', hg'⟩ := exists_extension_of_short p hA hB C hshort
  refine ⟨g' ∘ d, rel_of_extension g' (fun i ↦ ?_) γ' d⟩
  have := hg' ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩
  rw [C.iso.map_gen i] at this
  exact this

/-! ### The limit case, second subcase: `ω·α ≤ λ_A, λ_B`

Here `δ` is the ordinal with `γ' + 1 = 2δ + 1` or `2δ + 2`, so that `ω·δ + ω < ω·α`
(`exists_half_of_lt`). -/

section Long

variable {δ : Ordinal.{0}} (hδ : ω * δ + ω < ω * α)
variable (hlong : ω * α ≤ (ulmLength p hA : Ordinal.{0}) ∧
  ω * α ≤ (ulmLength p hB : Ordinal.{0}))

omit [Countable A] [Countable B] in
include C hδ in
/-- Condition (a) at `δ` is 3(a), and Ulm equality below `ω·δ` follows from 3(c), since
`ω·δ < ω·α`. -/
@[paper_claim "thm:bf/proof-base-limit/c16"]
theorem iso_and_ulm_below_of_long :
    Nonempty (TupleIsoMap a b) ∧
      ∀ β : Ordinal.{0}, β < ω * δ →
        ulmInvariant p β (G := B) = ulmInvariant p β (G := A) :=
  ⟨⟨C.iso⟩, fun β hβ ↦ C.ulm_below β (hβ.trans (le_self_add.trans_lt hδ))⟩

omit [Fact p.Prime] [Countable A] [Countable B] in
include hδ hlong in
/-- Since `ω·δ + ω < ω·α ≤ λ_A, λ_B`, the length condition (b) at `δ` holds by its second
disjunct, both for part 1 (`ω·δ ≤ λ_B` and `λ_A ≥ min {λ_B, ω·δ + ω}`) and for part 2
(`ω·δ + ω ≤ λ_A, λ_B`). -/
@[paper_claim "thm:bf/proof-base-limit/c17"]
theorem lengths_of_long :
    (ω * δ ≤ (ulmLength p hB : Ordinal.{0}) ∧
      min (ulmLength p hB : Ordinal.{0}) (ω * δ + ω) ≤ (ulmLength p hA : Ordinal.{0})) ∧
    (ω * δ + ω ≤ (ulmLength p hA : Ordinal.{0}) ∧
      ω * δ + ω ≤ (ulmLength p hB : Ordinal.{0})) :=
  ⟨⟨le_self_add.trans (hδ.le.trans hlong.2), (min_le_right _ _).trans (hδ.le.trans hlong.1)⟩,
    ⟨hδ.le.trans hlong.1, hδ.le.trans hlong.2⟩⟩

omit [Countable A] [Countable B] in
include hδ in
/-- The height condition (e) of part 1 at `δ` holds by 3(d): for `x ∈ ⟨b̄⟩`,
`h(x) = h(g x) < ω·δ`, or `h(x) ≥ ω·δ` and `h(g x) ≥ min {h(x), ω·δ + ω}`. -/
@[paper_claim "thm:bf/proof-base-limit/c17"]
theorem heights_odd_of_long (x : tupleSubgroup b) :
    (ulmHeight p (x : B) = ulmHeight p (C.iso.equiv x : A) ∧
      ulmHeight p (x : B) < ω * δ) ∨
    (ω * δ ≤ ulmHeight p (x : B) ∧
      min (ulmHeight p (x : B)) ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        ulmHeight p (C.iso.equiv x : A)) := by
  have hle : ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) := WithTop.coe_le_coe.2 hδ.le
  have hbase : ((ω * δ : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) := WithTop.coe_le_coe.2 le_self_add
  rcases C.heights x with h | h
  · rcases lt_or_ge (ulmHeight p (x : B)) ((ω * δ : Ordinal.{0}) : WithTop Ordinal.{0})
      with hx | hx
    · exact .inl ⟨h.1, hx⟩
    · exact .inr ⟨hx, (min_le_left _ _).trans h.1.le⟩
  · exact .inr ⟨hbase.trans (hle.trans h.1), (min_le_right _ _).trans (hle.trans h.2)⟩

omit [Countable A] [Countable B] in
include hδ in
/-- The height condition (e) of part 2 at `δ` holds by 3(d): for `x ∈ ⟨b̄⟩`,
`h(x) = h(g x) < ω·δ + ω`, or `h(x), h(g x) ≥ ω·δ + ω`. -/
@[paper_claim "thm:bf/proof-base-limit/c17"]
theorem heights_even_of_long (x : tupleSubgroup b) :
    (ulmHeight p (x : B) = ulmHeight p (C.iso.equiv x : A) ∧
      ulmHeight p (x : B) < ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
    (((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
      ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (C.iso.equiv x : A)) := by
  have hle : ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) := WithTop.coe_le_coe.2 hδ.le
  rcases C.heights x with h | h
  · rcases lt_or_ge (ulmHeight p (x : B)) ((ω * δ + ω : Ordinal.{0}) : WithTop Ordinal.{0})
      with hx | hx
    · exact .inl ⟨h.1, hx⟩
    · exact .inr ⟨hx, h.1 ▸ hx⟩
  · exact .inr ⟨hle.trans h.1, hle.trans h.2⟩

omit [Fact p.Prime] [Countable A] [Countable B] in
include hδ hlong in
/-- For `ω·δ ≤ β < ω·δ + ω` we have `β + ω = ω·δ + ω ≤ ω·α ≤ λ_A, λ_B`, so `P_β(A)` and `P_β(B)`
are infinite (Proposition `prop:inf-room`, `infinite_pSocleAt_of_add_omega_le_ulmLength`). -/
@[paper_claim "thm:bf/proof-base-limit/c19"]
theorem pSocleAt_infinite_of_long {β : Ordinal.{0}} (hβ₁ : ω * δ ≤ β) (hβ₂ : β < ω * δ + ω) :
    (pSocleAt p β (G := A) : Set A).Infinite ∧ (pSocleAt p β (G := B) : Set B).Infinite := by
  have hβω : β + ω ≤ ω * α :=
    (AlgBFEvenStrongCondData.add_omega_eq_of_mem_window hβ₁ hβ₂).trans_le hδ.le
  exact ⟨infinite_pSocleAt_of_add_omega_le_ulmLength p hA β (hβω.trans hlong.1),
    infinite_pSocleAt_of_add_omega_le_ulmLength p hB β (hβω.trans hlong.2)⟩

include hδ hlong in
/-- For `ω·δ ≤ β < ω·δ + ω`, both rooms `R_β(A, ⟨ā⟩)` and `R_β(B, ⟨b̄⟩)` have dimension `ℵ₀`:
the socles `P_β` are infinite (`pSocleAt_infinite_of_long`), the groups are countable, and the
tuple subgroups are finite (`InducedSpaces.roomInvariant_eq_aleph0_of_long`, Section 4). -/
@[paper_claim "thm:bf/proof-base-limit/c19"]
theorem roomInvariant_eq_aleph0_of_long {β : Ordinal.{0}} (hβ₁ : ω * δ ≤ β)
    (hβ₂ : β < ω * δ + ω) :
    roomInvariant p (tupleSubgroup a) β = ℵ₀ ∧ roomInvariant p (tupleSubgroup b) β = ℵ₀ :=
  have hβω : β + ω ≤ ω * α :=
    (AlgBFEvenStrongCondData.add_omega_eq_of_mem_window hβ₁ hβ₂).trans_le hδ.le
  ⟨InducedSpaces.roomInvariant_eq_aleph0_of_long p hA β (hβω.trans hlong.1) _
      (tupleSubgroup_finite p hA.primary a),
    InducedSpaces.roomInvariant_eq_aleph0_of_long p hB β (hβω.trans hlong.2) _
      (tupleSubgroup_finite p hB.primary b)⟩

include hδ hlong in
/-- The room condition of part 1 at `δ`: for `ω·δ ≤ β < ω·δ + ω`,
`dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨a⟩)`. By 3(d), `g` is height nondecreasing below
`ω·δ + ω` (the odd height clause `heights_odd_of_long`), so the jump map `ḡ_β` is defined; both
rooms are `ℵ₀` (`roomInvariant_eq_aleph0_of_long`) and `dim ker ḡ_β ≤ ℵ₀`, so the inequality
reads `ℵ₀ + dim ker ḡ_β ≤ ℵ₀`. -/
@[paper_claim "thm:bf/proof-base-limit/c20"]
theorem kernel_room_of_long (β : Ordinal.{0}) (hβ₁ : ω * δ ≤ β) (hβ₂ : β < ω * δ + ω) :
    roomInvariant p (tupleSubgroup b) β +
        jumpKernelInvariant p C.iso.equiv.toAddMonoidHom
          (heightFloorAt_of_heights p C.iso (heights_odd_of_long p hA hB C hδ)
            (Order.succ β) (Order.succ_le_of_lt hβ₂))
          (heightFloorAt_of_heights p C.iso (heights_odd_of_long p hA hB C hδ) β hβ₂.le) ≤
      roomInvariant p (tupleSubgroup a) β := by
  obtain ⟨ha, hb⟩ := roomInvariant_eq_aleph0_of_long p hA hB hδ hlong hβ₁ hβ₂
  rw [ha, hb, Cardinal.add_eq_left le_rfl
    (jumpKernelInvariant_lt_aleph0_of_finite_source p (tupleSubgroup_finite p hB.primary b)
      _ _ _).le]

include hδ hlong in
/-- The room condition of part 2 at `δ`: for `ω·δ ≤ β < ω·δ + ω`,
`dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)`, since both are `ℵ₀` (`roomInvariant_eq_aleph0_of_long`). -/
@[paper_claim "thm:bf/proof-base-limit/c20"]
theorem room_eq_of_long (β : Ordinal.{0}) (hβ₁ : ω * δ ≤ β) (hβ₂ : β < ω * δ + ω) :
    roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β := by
  obtain ⟨ha, hb⟩ := roomInvariant_eq_aleph0_of_long p hA hB hδ hlong hβ₁ hβ₂
  rw [ha, hb]

omit [Countable A] [Countable B] in
include C hδ in
/-- Hill domination for part 2 at `δ`: for `ω·δ ≤ β < ω·δ + ω`,
`dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)`. By 3(c), `f_β(B) = f_β(A)` (as `β < ω·α`), and by 3(d),
`g` is height preserving below `β + 2` (as `β + 2 < ω·α`), so the Ulm–Hill transfer lemma
(`HillInvariants.hill_transfer`) turns Ulm equality into Hill domination. -/
@[paper_claim "thm:bf/proof-base-limit/c22"]
theorem hill_le_of_long (β : Ordinal.{0}) (_hβ₁ : ω * δ ≤ β) (hβ₂ : β < ω * δ + ω) :
    hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β := by
  have hlim : Order.IsSuccLimit (ω * δ + ω) :=
    Ordinal.isSuccLimit_add (ω * δ) Ordinal.isSuccLimit_omega0
  have h₁ : Order.succ β < ω * δ + ω := hlim.succ_lt hβ₂
  have h₂ : Order.succ (Order.succ β) < ω * δ + ω := hlim.succ_lt h₁
  have hpres : HillInvariants.HeightPreservingBelow p C.iso.equiv
      (Order.succ (Order.succ β)) := by
    intro x
    rcases C.heights x with h | h
    · rw [h.1]
    · have hθ : ((Order.succ (Order.succ β) : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) :=
        WithTop.coe_le_coe.2 (h₂.trans hδ).le
      rw [min_eq_right (hθ.trans h.1), min_eq_right (hθ.trans h.2)]
  exact (HillInvariants.hill_transfer p (tupleSubgroup_finite p hA.primary a)
    (tupleSubgroup_finite p hB.primary b) C.iso.equiv hpres).2
      (C.ulm_below β (hβ₂.trans hδ)).le

include C hδ hlong in
/-- In the subcase `ω·α ≤ λ_A, λ_B`, the conditions of part 1 hold at `δ`, assembled from
`iso_and_ulm_below_of_long`, `lengths_of_long`, `heights_odd_of_long` and
`kernel_room_of_long`. -/
@[paper_claim "thm:bf/proof-base-limit/c15"]
theorem oddCond_of_long : AlgBFOddCond p hA hB δ a b :=
  ⟨{ iso := C.iso
     lengths := .inr (lengths_of_long p hA hB hδ hlong).1
     ulm_below := (iso_and_ulm_below_of_long p hA hB C hδ).2
     heights := heights_odd_of_long p hA hB C hδ
     kernel_room := kernel_room_of_long p hA hB C hδ hlong }⟩

include C hδ hlong in
/-- In the subcase `ω·α ≤ λ_A, λ_B`, the conditions of part 2 hold at `δ`, assembled from
`iso_and_ulm_below_of_long`, `lengths_of_long`, `heights_even_of_long`, `hill_le_of_long` and
`room_eq_of_long`. -/
@[paper_claim "thm:bf/proof-base-limit/c15"]
theorem evenCond_of_long : Statement.PartTwoConditions p hA hB a b δ :=
  ⟨C.iso, .inr (lengths_of_long p hA hB hδ hlong).2,
    (iso_and_ulm_below_of_long p hA hB C hδ).2,
    fun β hβ₁ hβ₂ ↦ ⟨hill_le_of_long p hA hB C hδ β hβ₁ hβ₂,
      room_eq_of_long p hA hB hδ hlong β hβ₁ hβ₂⟩,
    heights_even_of_long p hA hB C hδ⟩

end Long

/-! ### The induction step and the conclusion -/

include C in
/-- In the subcase `ω·α ≤ λ_A, λ_B`, the induction hypothesis (part 1 at `δ` if
`γ' + 1 = 2δ + 1`, part 2 at `δ` if `γ' + 1 = 2δ + 2`) gives `(A, ā) ≤_{γ'+1} (B, b̄)`, by
`oddCond_of_long` and `evenCond_of_long`. -/
@[paper_claim "thm:bf/proof-base-limit/c23"]
theorem rel_succ_of_long {γ' δ : Ordinal.{0}}
    (hsplit : Order.succ γ' = 2 * δ + 1 ∨ Order.succ γ' = 2 * δ + 2)
    (hδ : ω * δ + ω < ω * α)
    (hlong : ω * α ≤ (ulmLength p hA : Ordinal.{0}) ∧ ω * α ≤ (ulmLength p hB : Ordinal.{0}))
    (IHodd : AlgBFOddSufficiencyAt.{u} p δ) (IHeven : EvenSufficiencyAt.{u} p δ) :
    BFRel (Order.succ γ') n a b := by
  rcases hsplit with h | h <;> rw [h]
  · exact IHodd hA hB a b (oddCond_of_long p hA hB C hδ hlong)
  · exact IHeven hA hB a b (evenCond_of_long p hA hB C hδ hlong)

include C in
/-- **The limit case of sufficiency, by the paper's route.** Let `α` be a limit, assume parts 1
and 2 of the theorem are sufficient at every `δ` with `2δ + 1 < α`, resp. `2δ + 2 < α`, and let
part 3 hold at `α`. Then `(A, ā) ≤_α (B, b̄)`. For `γ' < α` write `γ' + 1 = 2δ + 1` or `2δ + 2`
(`exists_half_of_lt`). If `λ_A = λ_B < ω·α`, every challenge is answered directly
(`short_case_answer`); otherwise `ω·α ≤ λ_A, λ_B` by 3(b), the induction hypothesis gives
`(A, ā) ≤_{γ'+1} (B, b̄)` (`rel_succ_of_long`), and `answer_of_rel_succ` answers the challenge. -/
theorem limit_case (hα : Order.IsSuccLimit α)
    (IHodd : ∀ δ : Ordinal.{0}, 2 * δ + 1 < α → AlgBFOddSufficiencyAt.{u} p δ)
    (IHeven : ∀ δ : Ordinal.{0}, 2 * δ + 2 < α → EvenSufficiencyAt.{u} p δ) :
    BFRel α n a b := by
  refine (Statement.bf_pos_iff a b α hα.ne_bot).2 fun γ' hγ' m d ↦ ?_
  obtain ⟨δ, hsplit, -, hδ⟩ := exists_half_of_lt hα hγ'
  have hs : Order.succ γ' < α := succ_lt_of_isSuccLimit hα hγ'
  rcases C.lengths with hshort | hlong
  · exact short_case_answer p hA hB C hshort γ' d
  · have h1 : 2 * δ + 1 < α := by
      rcases hsplit with h | h
      · exact h ▸ hs
      · exact ((add_lt_add_iff_left _).2 _root_.one_lt_two).trans (h ▸ hs)
    have h2 : 2 * δ + 2 < α := by
      rcases hsplit with h | h
      · have : 2 * δ + 2 = Order.succ (2 * δ + 1) := by
          rw [Order.succ_eq_add_one, add_assoc]; norm_num
        exact this ▸ hα.succ_lt (h ▸ hs)
      · exact h ▸ hs
    exact answer_of_rel_succ
      (rel_succ_of_long p hA hB C hsplit hδ hlong (IHodd δ h1) (IHeven δ h2)) d

omit [Countable A] [Countable B] in
/-- The base case: part 3 at `α = 0` gives `(A, ā) ≤_0 (B, b̄)` (`rel_zero_of_iso`). -/
theorem base_case (C₀ : AlgBFLimitCondData p hA hB 0 a b) : BFRel 0 n a b :=
  rel_zero_of_iso C₀.iso

end Claims

end RAPs.Paper.BF.BaseLimit
