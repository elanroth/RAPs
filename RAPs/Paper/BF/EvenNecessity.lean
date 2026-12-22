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
import RAPs.Paper.RootLemmas
import RAPs.Paper.BF.Statement
import RAPs.Paper.BF.BaseLimit
import RAPs.Paper.BF.OddRest

/-!
# The main theorem: the even case of `(⇐)`, the direction `(⇒)`, and the corollary

This file follows the end of the proof of the main theorem of the paper (`thm:bf`): the even
case `γ = 2α + 2` of the sufficient direction, then the necessary direction, then the
parameter-free corollary (`thm:bf-nopara`). The groups are the paper's `A` and `B`, countable
reduced abelian `p`-groups, with tuples `ā` in `A` and `b̄` in `B`; `(A, ā) ≤_γ (B, b̄)` is the
library's `BFRel γ n a b`, and `g : ⟨b̄⟩ → ⟨ā⟩` is a `TupleIsoMap a b`.

The file builds on the earlier files of the walk-through: the height conditions and Lemma
`normalize` of `RAPs.Paper.HillInvariants`, the room facts and Zippin's theorem of
`RAPs.Paper.InducedSpaces`, Lemma `proper-image` of `RAPs.Paper.RootLemmas`, the paper's lists of
conditions (`Statement.PartOneConditions`, `PartTwoConditions`, `PartThreeConditions`) and the
earlier parts of the theorem of `RAPs.Paper.BF.Statement`, the base and limit case of
`RAPs.Paper.BF.BaseLimit`, and the odd case of `RAPs.Paper.BF.OddRest`.

## The paper's condition of part 2

The paper's clause 2(d) asks for Hill domination and for *equality* of the rooms
`dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` on the window `[ωα, ωα + ω)`. The library's even condition
`AlgBFEvenCondData` keeps only one of the two room inequalities. `PaperEvenCondData` adds the
equality, and is the standing assumption of the sufficiency claims below; it is the paper's
list `Statement.PartTwoConditions` kept as data (`paperEvenCond_iff_partTwoConditions`). The
equality is necessary (`nec_even_room_eq`), so the paper's part 2 is a correct characterization
(`main_theorem`).

## The even case of `(⇐)`

Given `d̄` in `B` we must find `c̄` in `A` with `(B, b̄d̄) ≤_{2α+1} (A, āc̄)`
(`even_goal_iff`); by part 1 for the exchanged groups the goals are conditions (a)–(e) of
part 1 for `(B, b̄d̄)` and `(A, āc̄)` (`even_goals_iff_odd_conditions`).

*Short case*, `λ_A = λ_B < ωα + ω`. The paper checks the hypotheses of Fuchs' extension lemma:
`g` preserves all heights (`even_short_heights_eq`), `⟨b̄⟩`, `⟨ā⟩` are finite
(`even_short_iso_finite`), and Hill domination holds below `ωα` (`even_short_hill_below`), on the
window (`even_short_hill_window`) and above it (`even_short_hill_above`). Fuchs' lemma is not
formalized; Lean gets an answer whose isomorphism `g'⁻¹ : ⟨āc̄⟩ → ⟨b̄d̄⟩` preserves every height
from the library's construction (`even_short_response_heights`, `even_short_case`). The length
and Ulm goals hold (`even_short_length_ulm_goals`); the jump kernel of `g'⁻¹` vanishes
(`even_short_jumpKernel_eq_zero`), so the room goal is a room inequality
(`even_short_room_goal_iff`). Since `g` and `g'` preserve heights, they match the marked parts
of `P_β` (`even_short_marked_parts`); by 2(d) the rooms of `⟨b̄⟩` and `⟨ā⟩` are equal
(`even_short_room_eq_initial`), and cancelling the finite dimensions of the marked parts gives
equality of the rooms of `⟨b̄d̄⟩` and `⟨āc̄⟩` (`room_eq_current_of_room_eq_initial`,
`even_short_room_finite_case`), or both rooms are `ℵ₀` (`even_short_room_infinite_case`). So the
room goal holds (`even_short_room_goal`).

*Long case*, `ωα + ω ≤ λ_A, λ_B`. For the finite `D = ⟨b̄d̄⟩` choose `M` with
`D ∩ B_{ωα+M} ⊆ B_{ωα+ω}` (`even_long_cutoff`, `even_long_cutoff_heights`). The invariant
`⋆_k` (`Star`) is height preservation below `ωα + k` in the paper's sense, which includes the
level `ωα + k` (`star_iff`; for an isomorphism it is `HillInvariants.HeightPreservingBelow`,
`star_iff_heightPreservingBelow`); `⋆_{k+1}` implies `⋆_k` (`star_succ_imp`), and `g`
satisfies every `⋆_N` (`even_long_initial_star`). The induction step adjoins an element `x`
of `D` given by Lemma `normalize` (`HillInvariants.exists_normalized`). If `h(x) = β < ωα + ω`
then `β < ωα + M` (`even_long_low_lt_cutoff`), so `⋆_{k+1}` makes the map height preserving
below `β + 2` (`even_long_pres_below_add_two`); the Ulm invariants of `B` are dominated by those
of `A` below `ωα + ω` (`even_long_ulm_below`, `even_long_ulm_window`, `even_long_ulm_le`); Lemma
`proper-image` (`RootLemmas.ProperImageSetup.proper_image`, through `proper_image`) gives a
proper image `w` (`even_long_proper_image`), and Lemma
`adjoin`(1) extends the map (`even_long_adjoin_low`, `even_long_step_low`). If `h(x) ≥ ωα + ω`
then `h(x) > ωα + k` (`even_long_high_gt`); the Relative Root Lemma (`even_long_rel_root`) applies
because `g_i(p x) ∈ A_{ωα+k+1}` (`even_long_high_image_mem`) and `P_{ωα+k}(A)` is infinite
(`even_long_room_ne_zero`), giving a root `w ∉ g_i(B_i)` (`even_long_high_root`), and Lemma
`adjoin`(2) extends the map (`even_long_adjoin_high`, `even_long_step_high`). Together this is
the induction step `even_long_step`: from `⋆_{k+1}` with `k ≥ M` the extension satisfies `⋆_k`,
exactly as in the paper. Each step multiplies the order by `p` (`card_adjoinElem`,
`exists_card_eq_pow_mul`), so starting from `⋆_{M+n}` with `n = log_p [D : ⟨b̄⟩]` the
extensions reach all of `D` with `⋆_M` (`even_long_iterate`, `even_long_final`). With
`c̄ = g_n(d̄)` the isomorphism goal holds (`even_long_iso_goal`), the length and Ulm goals hold
(`even_long_length_ulm_goals`), and the height goal follows from `⋆_M` and the choice of `M`
(`even_long_height_low`, `even_long_height_high`, `even_long_height_goal`), so the jump maps of
`g_n⁻¹` are defined (`even_long_floors`). On the window the room of `⟨b̄d̄⟩` is `ℵ₀`
(`even_long_room_target`) and the left side is at most `ℵ₀` (`even_long_room_source_le`), so the
room goal holds (`even_long_room_goal`). Assembled, these steps give the long case
(`even_long_case`); with part 1 at `α` for the exchanged groups (the induction hypothesis, here
the walk-through's odd case `OddRest.odd_case_done`) the even case follows
(`even_sufficiency`), and with it `(⇐)` (`sufficiency`).

## The direction `(⇒)`

The paper derives each condition from Ash and Knight's characterization of `≤_γ` by infinitary
formulas and a table of formulas expressing the invariants. None of that is formalized. The
library proves the same algebraic conclusions by playing the back-and-forth game directly
(`RAPs.BackForth.Necessity`); the theorems below state the paper's conclusions and cite that
argument. A level below `ωα` has the form `ωα' + k` (`level_below_base`); for a limit `α`,
`2α' + 2 < 2α = α` (`two_mul_add_two_lt_of_isSuccLimit`); for countable groups two different
dimensions have a finite minimum (`countable_rank_dichotomy`); at `α = 0` only (a) has content
(`limit_zero_clauses`). Then: (a) (`nec_iso_equation`, `nec_iso`); the lengths
(`nec_length_low`, `length_clause_of_ne_imp`, `odd_length_failure`, `nec_length_odd`); the Ulm
invariants below `ωα` (`nec_ulm`); the heights (`succ_lt_base_and_cap`, `nec_heights`); Hill
domination and room equality in 2(d) (`nec_even_hill`, `nec_even_room_eq`); and 1(d)
(`nec_jumpMap_defined`, `nec_kernel_room_case_impossible`, `nec_kernel_room_choice`,
`nec_kernel_room`). Assembled clause by clause into the paper's lists, with `sufficiency`, this is
the main theorem as the paper states it (`main_theorem`).

## The corollary

With empty tuples the generated subgroups are `{0}` (`tupleSubgroup_elim0`), (a) holds
(`nopara_iso`), the height clauses hold (`nopara_heights`), (c) is premise (a)
(`nopara_ulm_clause`), the jump kernel is zero (`nopara_jumpKernel_eq_zero`), the room of `{0}`
is `P_β` (`nopara_room`, `nopara_room_clauses`), and Hill domination with `{0}` is Ulm domination
(`nopara_hill`). The length clauses follow from the other premises (`nopara_lengths`). For that
the paper cites Zippin's theorem; from the necessity half in `InducedSpaces`, below the length
some Ulm invariant in each block `[γ, γ + ω)` is nonzero (`exists_ulmInvariant_add_nat_ne_zero`),
so equal Ulm invariants below `ωα` force the length
clause (`lengths_of_ulm_eq_below`), and `P_β = 0` exactly when `β ≥ λ`
(`pSocleAt_eq_bot_iff`). The three parts are `nopara_odd`, `nopara_even`, `nopara_limit`.

## Claims that Lean checks by a different argument

- `thm:bf/proof-even-goals/c08`: the paper's sentence only identifies the five goals with
  conditions (a)–(e) of part 1 for the exchanged groups; Lean states it as an equivalence with
  the relation at `2α + 1` for the exchanged pair, proved by part 1 of the theorem
  (`Statement.bf_odd_iff`), where the paper would invoke the induction hypothesis.
- `thm:bf/proof-even-short/c01`: the paper extends `g` to all of `B` by Fuchs' Lemma
  `nice-extend`; Lean answers each challenge by the library's construction for `⟨b̄d̄⟩`
  (`AlgebraicBFConditions.evenFiniteTupleOddResponses_of_evenData`).
- `thm:bf/proof-even-short/c10`: the paper restricts Fuchs' embedding of `B`; Lean takes the
  library's answer (`exists_evenFiniteTupleOddCoreData`), which preserves heights below `ωα + ω`
  in the short case, hence all heights.
- `thm:bf/proof-even-short/c17`: the paper uses that `n` is finite to write
  `n + m₀ - m₁`; Lean cancels the finite `m₀`, `m₁` from sums of cardinals and does not use the
  finiteness of `n`.
- `thm:bf/proof-even-short/c19`: the paper concludes from its two cases, `n` finite (`c17`) and
  `n` infinite (`c18`); Lean skips the split and cancels the finite marked parts whatever `n` is
  (`room_eq_current_of_room_eq_initial`).
- `thm:bf/proof-even-long/c05`: a heuristic sentence ("we may lose one level at each step"),
  tagged with its precise form, the induction step `even_long_step`.
- `thm:bf/proof-even-long/c09`: a sentence saying the plan suffices, tagged with its precise
  form, the induction `even_long_iterate`.
- `thm:bf/proof-even-long/c24`, `thm:bf/proof-even-long/c33`: "by Lemma `adjoin`"; Lean uses the
  library's one-generator extension lemmas (`FiniteEmbedding.socle_extend_build_map_*`, and the
  local `extend_presBelow_succ_of_mem`), which do the same computation, not
  `RootLemmas.adjoin_lemma` itself.
- `thm:bf/proof-even-long/c46`: every part runs through the walk-through's own cases (the odd
  case of `OddRest`, the even case of this file, the base and limit case of `BaseLimit`). What is
  still taken from the library: the even short case is the library's construction in place of
  Fuchs' Lemma `nice-extend` (see `…/proof-even-short/c01`), and inside the odd case, where the
  paper invokes the induction hypothesis at a lower rank (parts 2 and 3), Lean calls the theorem
  itself (`Statement.bf_even_iff`, `bf_limit_iff_algebraic`; see the list of
  `RAPs.Paper.BF.OddSetup`).
- `thm:bf/proof-nec-iso/c02`: the paper uses a `Δ_0` equation below `γ`; Lean descends the
  relation to rank `0` (`tupleIsoMap_of_bfRel`).
- `thm:bf/proof-nec-length/c03`, `thm:bf/proof-nec-length/c06`: the paper uses the formulas
  `L̂_μ`; Lean plays the game (`AlgBFNecessity.odd_lengths_of_bfRel`, the length clauses of the
  library's necessity theorems).
- `thm:bf/proof-nec-ulm/c01`: the paper uses the formulas `Θ̂^{n+1}_β`; Lean plays the game
  (`AlgBFNecessity.ulmInvariant_block_le_of_bfRel`).
- `thm:bf/proof-nec-heights/c04`: the paper uses the formulas `φ_{μ+1}`; Lean plays the game
  (`AlgBFNecessity.generatedHeightsDirectional_of_bfRel_odd` and the library's even and limit
  necessity).
- `thm:bf/proof-nec-even-window/c02`: the paper uses `Θ̂^{n+1}_β(ȳ)`; Lean plays the game for
  `f_β(B) ≤ f_β(A)` and applies the Ulm–Hill transfer.
- `thm:bf/proof-nec-even-window/c03`: the paper uses `ρ̂^{n+1}_β(ȳ)`; Lean combines 1(d) for
  both orientations, each obtained by the game.
- `thm:bf/proof-nec-kernel-room/c03`, `thm:bf/proof-nec-kernel-room/c07`: the paper derives a
  contradiction from the formulas `ρ̂^{n+1}_β(ȳ; ū)`; Lean proves 1(d) by the game
  (`AlgBFNecessity.kernelRoomBudgetAt_of_bfRel_odd`).
- `thm:bf/proof-nec-kernel-room/c08`: `(⇒)` is assembled from the clause theorems above, which
  use the game; `(⇐)` is `sufficiency`, which runs through the walk-through's own odd, even, and
  base and limit cases, except that the even short case is the library's construction in place
  of Fuchs' lemma, and that inside the odd case the induction hypothesis at lower ranks is the
  theorem itself (`Statement.bf_even_iff`, `bf_limit_iff_algebraic`).

## Claims of this part that Lean does not check

* `thm:bf/proof-even-short/c08`: Fuchs' Lemma `nice-extend` extends `g` to a height-preserving
  embedding of all of `B`. Not formalized anywhere in the library.
* `thm:bf/proof-even-long/c48`: the appeal to Ash–Knight Proposition 15.1. Needs infinitary logic.
* `thm:bf/proof-even-long/c49`: a `Σ_γ` formula true of `b̄` in `B` is true of `ā` in `A`. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c50`: a formula that is `Σ_γ` and `Π_γ` transfers both ways. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c51`: `Δ_0` formulas and formulas below `γ` transfer both ways. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c53`: the row of atomic equations (`Δ_0`). Needs infinitary logic (the
  table of formulas).
* `thm:bf/proof-even-long/c54`: the row of `φ_β` and its complexity. Needs infinitary logic.
* `thm:bf/proof-even-long/c55`: the row of `L̂_β` and its complexity. Needs infinitary logic.
* `thm:bf/proof-even-long/c56`: the row of `Θ̂^m_β` and its complexity. Needs infinitary logic.
* `thm:bf/proof-even-long/c57`: the row of `Θ̂^m_β(ȳ)` and its complexity. Needs infinitary logic.
* `thm:bf/proof-even-long/c58`: the row of `ρ̂^m_β(ȳ)` and its complexity. Needs infinitary logic.
* `thm:bf/proof-even-long/c59`: the row of `ρ̂^m_β(ȳ; ū)` and its complexity. Needs infinitary
  logic.
* `thm:bf/proof-even-long/c60`: a failing condition is witnessed by a formula of the table. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c61`: a `Σ_γ` formula true in `B` and false in `A` contradicts `≤_γ`.
  Needs infinitary logic.
* `thm:bf/proof-even-long/c62`: a formula below `γ` failing on either side contradicts `≤_γ`.
  Needs infinitary logic.
* `thm:bf/proof-even-long/c65`: the formulas at a level below `ωα` are `Σ_{2α'+2}`. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c67`: so formulas at levels below `ωα` are below `γ`. Needs infinitary
  logic.
* `thm:bf/proof-even-long/c68`: in part 1 the window formulas other than `Θ̂` are `Σ_γ`. Needs
  infinitary logic.
* `thm:bf/proof-even-long/c69`: in part 2 they are below `γ` and the `Θ̂` formulas are `Σ_γ`.
  Needs infinitary logic.
* `thm:bf/proof-nec-length/c02`: `L̂_μ` holds in exactly one group. Needs infinitary logic.
* `thm:bf/proof-nec-heights/c02`: `φ_{μ+1}` holds of exactly one of `a`, `b`. Needs infinitary
  logic.
* `thm:bf/proof-nec-kernel-room/c05`: `ρ̂^{n+1}_β(ȳ; ū)` holds in `B`. Needs infinitary logic.
* `thm:bf/proof-nec-kernel-room/c06`: `ρ̂^{n+1}_β(g(ȳ); g(ū))` holds in `A` iff `dim R_β(A, ⟨ā⟩) ≥
  n + 1`. Needs infinitary logic.

The setup sentences `thm:bf/proof-even-goals/c02`, `thm:bf/proof-even-short/c02, c09, c15`,
`thm:bf/proof-even-long/c06, c07, c14, c16, c34, c37, c42, c52, c63, c71`,
`thm:bf/proof-nec-iso/c03`, `thm:bf/proof-nec-length/c01`, `thm:bf/proof-nec-heights/c01`,
`thm:bf/proof-nec-even-window/c01`, `thm:bf/proof-nec-kernel-room/c01` and `thm:bf-nopara/c02`
introduce no Lean object.
-/

noncomputable section

open Ordinal Cardinal

universe u

namespace RAPs.Paper.BF.EvenNecessity

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {n : ℕ}

/-! ### The paper's condition of part 2 -/

/-- The paper's condition of part 2 of the main theorem at `α`, for `(A, ā)` and `(B, b̄)`.
It is the library's even condition `AlgBFEvenCondData`, whose window clause (d) asks only
`dim R_β(A, ⟨ā⟩) ≤ dim R_β(B, ⟨b̄⟩)`, together with the reverse inequality, so that (d) is the
paper's room equality. -/
structure PaperEvenCondData (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) : Type u
    extends AlgBFEvenCondData p hA hB α a b where
  /-- The room half of 2(d): `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` for `β ∈ [ωα, ωα + ω)`. -/
  room_eq : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
    roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β

/-- The paper's condition of part 2 holds. -/
def PaperEvenCond (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) : Prop :=
  Nonempty (PaperEvenCondData p hA hB α a b)

/-- **Bridge.** `PaperEvenCond` is the paper's list of conditions of part 2,
`Statement.PartTwoConditions` (room equality in 2(d)); the structure only keeps the same
clauses as data. -/
theorem paperEvenCond_iff_partTwoConditions (hA : IsReducedPGroup p A)
    (hB : IsReducedPGroup p B) (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) :
    PaperEvenCond p hA hB α a b ↔ Statement.PartTwoConditions p hA hB a b α := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.iso, C.lengths, C.ulm_below,
      fun β h₁ h₂ ↦ ⟨C.window.hill_forward β h₁ h₂, C.room_eq β h₁ h₂⟩, C.heights⟩
  · rintro ⟨g, hb, hc, hd, he⟩
    exact ⟨{ iso := g, lengths := hb, ulm_below := hc
             window := ⟨fun β h₁ h₂ ↦ (hd β h₁ h₂).1, fun β h₁ h₂ ↦ (hd β h₁ h₂).2.ge⟩
             heights := he, room_eq := fun β h₁ h₂ ↦ (hd β h₁ h₂).2 }⟩

/-! ### Auxiliary lemmas -/

section Auxiliary

omit [Fact p.Prime] in
/-- `2α + 2 = succ (2α + 1)`. -/
theorem two_mul_add_two_eq_succ (α : Ordinal.{0}) :
    2 * α + 2 = Order.succ (2 * α + 1) := by
  rw [Order.succ_eq_add_one, ← one_add_one_eq_two, ← add_assoc]

omit [Fact p.Prime] in
/-- `ωα + ω` is a limit. -/
theorem isSuccLimit_cap (α : Ordinal.{0}) : Order.IsSuccLimit (ω * α + ω) :=
  Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0

omit [Fact p.Prime] in
/-- `ωα` is zero or a limit. -/
theorem isSuccPrelimit_base (α : Ordinal.{0}) : Order.IsSuccPrelimit (ω * α) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨α, rfl⟩

omit [Fact p.Prime] in
/-- `γ + (k + 1) = succ (γ + k)`. -/
theorem add_natCast_succ (γ : Ordinal.{0}) (k : ℕ) :
    γ + ((k + 1 : ℕ) : Ordinal.{0}) = Order.succ (γ + k) := by
  rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]

end Auxiliary

open RAPs.Paper.BF.BaseLimit (ulmHeight_zero_eq_top ulmHeight_lt_ulmLength)

/-! ### The goals of the even case -/

/-- **Goal of the even case.** `(A, ā) ≤_{2α+2} (B, b̄)` holds if and only if for every finite
tuple `d̄` in `B` there is `c̄` in `A` with `(B, b̄d̄) ≤_{2α+1} (A, āc̄)`. This is the successor
step of the definition of the relations (`bfRel_succ`), with the reversed relation read as the
relation between the exchanged groups (`bfRelReverse_iff_bfRel_swap`). -/
@[paper_claim "thm:bf/proof-even-goals/c01"]
theorem even_goal_iff (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) :
    BFRel (2 * α + 2) n a b ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        BFRel (G := B) (H := A) (2 * α + 1) (n + m) (Fin.append b d) (Fin.append a c) := by
  rw [two_mul_add_two_eq_succ, bfRel_succ]
  simp only [bfRelReverse_iff_bfRel_swap]

-- The five goals are the five clauses of the odd condition for `(B, b̄d̄)` and `(A, āc̄)`.
attribute [paper_claim "thm:bf/proof-even-goals/c03"] AlgBFOddCondData.iso
attribute [paper_claim "thm:bf/proof-even-goals/c04"] AlgBFOddCondData.lengths
attribute [paper_claim "thm:bf/proof-even-goals/c05"] AlgBFOddCondData.ulm_below
attribute [paper_claim "thm:bf/proof-even-goals/c06"] AlgBFOddCondData.kernel_room
attribute [paper_claim "thm:bf/proof-even-goals/c07"] AlgBFOddCondData.heights

/-- **The goals are the odd conditions with the groups exchanged.** For countable groups, the
goal of the even case (`even_goal_iff`) holds if and only if every `d̄` has an answer `c̄` such
that `(B, b̄d̄)` and `(A, āc̄)` satisfy conditions (a)–(e) of part 1 at `α`. This is part 1 of
the main theorem (`Statement.bf_odd_iff`) for the exchanged groups. -/
@[paper_claim "thm:bf/proof-even-goals/c08"]
theorem even_goals_iff_odd_conditions [Countable A] [Countable B]
    (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    (α : Ordinal.{0}) (a : Fin n → A) (b : Fin n → B) :
    (∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        BFRel (G := B) (H := A) (2 * α + 1) (n + m) (Fin.append b d) (Fin.append a c)) ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        Statement.PartOneConditions p hB hA (Fin.append b d) (Fin.append a c) α := by
  simp only [Statement.bf_odd_iff p hB hA]

/-! ### The even short case -/

section EvenShort

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

/-- **Even short case.** If `λ_A = λ_B < ωα + ω`, the goal of the even case holds: every `d̄` in
`B` has an answer `c̄` in `A` with `(B, b̄d̄) ≤_{2α+1} (A, āc̄)`.

Lean does not prove this case through Fuchs' extension lemma (`lemma:nice-extend`, not
formalized). The library answers every challenge in both length cases by the same construction
(`AlgebraicBFConditions.evenFiniteTupleOddResponses_of_evenData`): the finite countdown on the
high part of `⟨b̄d̄⟩`, then the cutoff climb below `ωα`. The short length hypothesis is not
needed. -/
@[paper_claim "thm:bf/proof-even-short/c01"]
theorem even_short_case [Countable A] [Countable B]
    {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (_hshort : ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω) :
    ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
      BFRel (G := B) (H := A) (2 * α + 1) (n + m) (Fin.append b d) (Fin.append a c) :=
  fun m d ↦ (AlgebraicBFConditions.evenFiniteTupleOddResponses_of_evenData p hA hB
    C.toAlgBFEvenCondData m d).imp fun _ hc ↦ (bf_odd_iff_algebraic p hB hA α _ _).2 hc

/-- Since `λ_B < ωα + ω`, every nonzero `x ∈ ⟨b̄⟩` has `h(x) < ωα + ω`, so `h(g x) = h(x)` by
2(e). (The statement includes `x = 0`, where both heights are `∞`.) -/
@[paper_claim "thm:bf/proof-even-short/c03"]
theorem even_short_heights_eq {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hshort : ulmLength p hB < ω * α + ω) (x : tupleSubgroup b) :
    ulmHeight p (C.iso.equiv x : A) = ulmHeight p (x : B) := by
  by_cases hx : (x : B) = 0
  · have : C.iso.equiv x = 0 := by
      rw [show x = 0 from Subtype.ext hx, map_zero]
    rw [this, hx, ZeroMemClass.coe_zero, ulmHeight_zero_eq_top, ulmHeight_zero_eq_top]
  rcases C.heights x with h | h
  · exact h.1.symm
  · exact absurd ((h.1.trans_lt (ulmHeight_lt_ulmLength p hB hx)).trans
      (WithTop.coe_lt_coe.2 hshort)) (lt_irrefl _)

/-- `g` is an isomorphism between the finite subgroups `⟨b̄⟩` and `⟨ā⟩`. -/
@[paper_claim "thm:bf/proof-even-short/c04"]
theorem even_short_iso_finite {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) :
    Function.Bijective C.iso.equiv ∧ Set.Finite (tupleSubgroup b : Set B) ∧
      Set.Finite (tupleSubgroup a : Set A) :=
  ⟨C.iso.equiv.bijective, tupleSubgroup_finite p hB.primary b,
    tupleSubgroup_finite p hA.primary a⟩

/-- The marked isomorphism `g`, viewed as a stage of the Ulm–Hill transfer at a level `β` with
`β + 2 < ωα + ω`. -/
def initialStage {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : AlgBFEvenCondData p hA hB α a b) (β : Ordinal.{0}) (hβ : β < ω * α + ω) :
    UlmStageAt p (G := B) (H := A) β :=
  have hpres := C.isHeightPresBelowOn_cap p hA hB
  have h1 := (isSuccLimit_cap α).succ_lt hβ
  { A := tupleSubgroup b
    B := tupleSubgroup a
    hAfinite := tupleSubgroup_finite p hB.primary b
    hBfinite := tupleSubgroup_finite p hA.primary a
    e := C.iso.equiv
    hφ_at := hpres β hβ
    hφ_succ := hpres _ h1
    hφ_succSucc := hpres _ ((isSuccLimit_cap α).succ_lt h1) }

/-- By 2(c) and the Ulm–Hill transfer lemma, Hill domination
`dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` holds for every `β < ωα`; `g` preserves heights below
`β + 2 < ωα + ω` by 2(e). Lean: `ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le`. -/
@[paper_claim "thm:bf/proof-even-short/c05"]
theorem even_short_hill_below {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0}) (hβ : β < ω * α) :
    hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β :=
  ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le p
    (initialStage p hA hB C.toAlgBFEvenCondData β (hβ.trans_le le_self_add))
    (C.ulm_below β hβ).le

/-- For `ωα ≤ β < ωα + ω`, 2(d) gives Hill domination. -/
@[paper_claim "thm:bf/proof-even-short/c06"]
theorem even_short_hill_window {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0})
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β :=
  C.window.hill_forward β hbase hcap

/-- If `B_β = 0`, every Hill invariant of `B` at `β` is zero. -/
theorem hillInvariant_eq_zero_of_ulmSubgroup_eq_bot (E : AddSubgroup B) {β : Ordinal.{0}}
    (h : ulmSubgroup p β (G := B) = ⊥) : hillInvariant p E β = 0 := by
  have : Subsingleton (pSocleAt p β (G := B)) := by
    rw [pSocleAt, h, inf_bot_eq]
    infer_instance
  exact le_antisymm ((rank_quotient_le _).trans (rank_subsingleton' _ _).le) zero_le

/-- For `β ≥ ωα + ω`, `P_β(B) = 0` since `β > λ_B`, so Hill domination holds. -/
@[paper_claim "thm:bf/proof-even-short/c07"]
theorem even_short_hill_above {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (hshort : ulmLength p hB < ω * α + ω) (β : Ordinal.{0}) (hβ : ω * α + ω ≤ β) :
    hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β := by
  rw [hillInvariant_eq_zero_of_ulmSubgroup_eq_bot p _ (le_bot_iff.mp
    ((ulmSubgroup_antitone p (hshort.le.trans hβ)).trans_eq
      (ulmLength.at_ulmLength (p := p) (hred := hB))))]
  exact zero_le

/-- In the short case there is an answer `c̄` whose isomorphism `g'⁻¹ : ⟨āc̄⟩ → ⟨b̄d̄⟩`
(a `TupleIsoMap (b̄d̄) (āc̄)`) preserves every height; so the isomorphism and height goals hold.

The paper gets `g'` by restricting a height-preserving embedding of all of `B` (Fuchs' lemma).
Lean takes the library's answer (`AlgebraicBFConditions.exists_evenFiniteTupleOddCoreData`),
which preserves heights below `ωα + ω` when `λ_B < ωα + ω`; since every nonzero element has
height below `λ_A < ωα + ω`, it preserves all heights. -/
@[paper_claim "thm:bf/proof-even-short/c10"]
theorem even_short_response_heights [Countable A] [Countable B]
    {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hshort : ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω)
    {m : ℕ} (d : Fin m → B) :
    ∃ (c : Fin m → A) (g' : TupleIsoMap (Fin.append b d) (Fin.append a c)),
      ∀ x : tupleSubgroup (Fin.append a c),
        ulmHeight p (g'.equiv x : B) = ulmHeight p (x : A) := by
  obtain ⟨R⟩ := AlgebraicBFConditions.exists_evenFiniteTupleOddCoreData p hA hB
    (EvenHighCountdown.Context.ofEvenData p hA hB C.toAlgBFEvenCondData) d
  have hpres := R.short_presBelowCap (hshort.1 ▸ hshort.2)
  refine ⟨R.response, R.iso, fun x ↦ ?_⟩
  by_cases hx : (x : A) = 0
  · have : R.iso.equiv x = 0 := by rw [show x = 0 from Subtype.ext hx, map_zero]
    rw [this, hx, ZeroMemClass.coe_zero, ulmHeight_zero_eq_top, ulmHeight_zero_eq_top]
  rcases heightsMatchBelow_of_heightPresBelowOn p hB hA (isSuccLimit_cap α).isSuccPrelimit
    R.iso hpres x with h | h
  · exact h.1.symm
  · exact absurd ((h.1.trans_lt (ulmHeight_lt_ulmLength p hA hx)).trans
      (WithTop.coe_lt_coe.2 hshort.2)) (lt_irrefl _)

/-- In the short case, the length goal holds (by its first disjunct if `λ_A = λ_B < ωα`, by its
second if `ωα ≤ λ_A = λ_B`), and the Ulm goal is 2(c). -/
@[paper_claim "thm:bf/proof-even-short/c11"]
theorem even_short_length_ulm_goals {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hshort : ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω) :
    ((ulmLength p hB = ulmLength p hA ∧ ulmLength p hB < ω * α) ∨
      (ω * α ≤ ulmLength p hA ∧ min (ulmLength p hA) (ω * α + ω) ≤ ulmLength p hB)) ∧
    ∀ β : Ordinal.{0}, β < ω * α → ulmInvariant p β (G := A) = ulmInvariant p β (G := B) := by
  refine ⟨?_, fun β hβ ↦ (C.ulm_below β hβ).symm⟩
  rcases lt_or_ge (ulmLength p hB) (ω * α) with hlt | hge
  · exact .inl ⟨hshort.1.symm, hlt⟩
  · exact .inr ⟨hshort.1 ▸ hge, hshort.1 ▸ min_le_left _ _⟩

/-- By Lemma `g-bar-inj`, the jump kernel of `g'⁻¹` vanishes: an isomorphism that preserves
heights below `ωα + ω` has injective jump maps at every `β < ωα + ω`. -/
@[paper_claim "thm:bf/proof-even-short/c12"]
theorem even_short_jumpKernel_eq_zero {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (gi : TupleIsoMap (Fin.append b d) (Fin.append a c))
    (hpres : IsHeightPresBelowOn p gi.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hβ : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p gi.equiv.toAddMonoidHom (Order.succ β))
    (hfloor : IsHeightFloorAt p gi.equiv.toAddMonoidHom β) :
    jumpKernelInvariant p gi.equiv.toAddMonoidHom hsucc hfloor = 0 :=
  (jumpKernelInvariant_eq_zero_iff p _ hsucc hfloor).2
    (jumpMap_injective_of_equiv_of_reflectsAt p gi.equiv hsucc hfloor
      fun x hx ↦ (hpres β hβ x).mpr hx)

/-- So the room goal reduces to `dim R_β(A, ⟨āc̄⟩) ≤ dim R_β(B, ⟨b̄d̄⟩)`. -/
@[paper_claim "thm:bf/proof-even-short/c13"]
theorem even_short_room_goal_iff {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (gi : TupleIsoMap (Fin.append b d) (Fin.append a c))
    (hpres : IsHeightPresBelowOn p gi.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hβ : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p gi.equiv.toAddMonoidHom (Order.succ β))
    (hfloor : IsHeightFloorAt p gi.equiv.toAddMonoidHom β) :
    roomInvariant p (tupleSubgroup (Fin.append a c)) β +
        jumpKernelInvariant p gi.equiv.toAddMonoidHom hsucc hfloor ≤
      roomInvariant p (tupleSubgroup (Fin.append b d)) β ↔
    roomInvariant p (tupleSubgroup (Fin.append a c)) β ≤
      roomInvariant p (tupleSubgroup (Fin.append b d)) β := by
  rw [even_short_jumpKernel_eq_zero p gi hpres β hβ hsucc hfloor, add_zero]

omit [Fact p.Prime] in
/-- An isomorphism of subgroups that preserves membership in `G_β` matches the parts of order
`p` and height at least `β`: `x ∈ P_β ↔ e x ∈ P_β`. -/
theorem mem_pSocleAt_iff_of_pres {F : AddSubgroup B} {E : AddSubgroup A} (e : F ≃+ E)
    {β : Ordinal.{0}}
    (hβ : ∀ x : F, (x : B) ∈ ulmSubgroup p β (G := B) ↔ (e x : A) ∈ ulmSubgroup p β (G := A))
    (x : F) : (x : B) ∈ pSocleAt p β (G := B) ↔ (e x : A) ∈ pSocleAt p β (G := A) := by
  rw [mem_pSocleAt, mem_pSocleAt, hβ x]
  refine and_congr_left fun _ ↦ ?_
  have : p • (e x : A) = (e (p • x) : A) := by rw [map_nsmul]; rfl
  rw [this]
  constructor
  · intro h
    rw [show p • x = 0 from Subtype.ext h, map_zero]
    rfl
  · intro h
    have : e (p • x) = 0 := Subtype.ext h
    rw [e.map_eq_zero_iff] at this
    exact congrArg Subtype.val this

/-- Since `g` and `g'` preserve heights, `g(⟨b̄⟩ ∩ P_β(B)) = ⟨ā⟩ ∩ P_β(A)` and
`g'(⟨b̄d̄⟩ ∩ P_β(B)) = ⟨āc̄⟩ ∩ P_β(A)`, stated pointwise for the bijections `g` and `g'`. Only
preservation below `ωα + ω` is used. -/
@[paper_claim "thm:bf/proof-even-short/c14"]
theorem even_short_marked_parts {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hpres : IsHeightPresBelowOn p g'.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hβ : β < ω * α + ω) :
    (∀ x : tupleSubgroup b,
      (x : B) ∈ pSocleAt p β (G := B) ↔ (C.iso.equiv x : A) ∈ pSocleAt p β (G := A)) ∧
    (∀ x : tupleSubgroup (Fin.append b d),
      (x : B) ∈ pSocleAt p β (G := B) ↔ (g'.equiv x : A) ∈ pSocleAt p β (G := A)) :=
  ⟨mem_pSocleAt_iff_of_pres p C.iso.equiv (C.isHeightPresBelowOn_cap p hA hB β hβ),
    mem_pSocleAt_iff_of_pres p g'.equiv (hpres β hβ)⟩

/-- By 2(d), `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` for `ωα ≤ β < ωα + ω`. The library's even
condition has only `≤` here (`EvenWindowHillRoom.room_reverse`); the equality is the extra field
`PaperEvenCondData.room_eq`. -/
@[paper_claim "thm:bf/proof-even-short/c16"]
theorem even_short_room_eq_initial {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0})
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β :=
  C.room_eq β hbase hcap

/-- The room computation of the short case, without the case split: if `g` and `g'` preserve
heights below `ωα + ω` and the rooms of `⟨b̄⟩` and `⟨ā⟩` at `β` are equal, then
`dim P_β(B) = dim P_β(A)` and `dim R_β(A, ⟨āc̄⟩) = dim R_β(B, ⟨b̄d̄⟩)`. The marked parts
`⟨b̄⟩ ∩ P_β ≅ ⟨ā⟩ ∩ P_β` and `⟨b̄d̄⟩ ∩ P_β ≅ ⟨āc̄⟩ ∩ P_β` have equal finite dimensions `m₀`,
`m₁`, and a finite summand cancels from a sum of cardinals. -/
theorem room_eq_current_of_room_eq_initial {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : AlgBFEvenCondData p hA hB α a b)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hpres : IsHeightPresBelowOn p g'.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hβ : β < ω * α + ω)
    (heq : roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β) :
    Module.rank (ZMod p) (pSocleAt p β (G := B)) = Module.rank (ZMod p) (pSocleAt p β (G := A)) ∧
    roomInvariant p (tupleSubgroup (Fin.append a c)) β =
      roomInvariant p (tupleSubgroup (Fin.append b d)) β := by
  have h1 := (isSuccLimit_cap α).succ_lt hβ
  let s₀ := initialStage p hA hB C β hβ
  let s₁ : UlmStageAt p (G := B) (H := A) β :=
    { A := tupleSubgroup (Fin.append b d)
      B := tupleSubgroup (Fin.append a c)
      hAfinite := tupleSubgroup_finite p hB.primary _
      hBfinite := tupleSubgroup_finite p hA.primary _
      e := g'.equiv
      hφ_at := hpres β hβ
      hφ_succ := hpres _ h1
      hφ_succSucc := hpres _ ((isSuccLimit_cap α).succ_lt h1) }
  have hP : Module.rank (ZMod p) (pSocleAt p β (G := B)) =
      Module.rank (ZMod p) (pSocleAt p β (G := A)) := by
    rw [← Submodule.rank_quotient_add_rank (roomSubmodule p s₀.A β),
      ← Submodule.rank_quotient_add_rank (roomSubmodule p s₀.B β),
      ExactStageTransfer.roomSubmodule_rank_eq p s₀]
    exact congrArg (· + _) heq
  refine ⟨hP, ?_⟩
  have h := hP
  rw [← Submodule.rank_quotient_add_rank (roomSubmodule p s₁.A β),
    ← Submodule.rank_quotient_add_rank (roomSubmodule p s₁.B β),
    ExactStageTransfer.roomSubmodule_rank_eq p s₁,
    Cardinal.add_right_inj_of_lt_aleph0
      ((ExactStageTransfer.roomSubmodule_rank_eq p s₁) ▸
        ExactStageTransfer.roomSubmodule_rank_lt_aleph0 p s₁)] at h
  exact h.symm

/-- **Case `n` finite.** With `n = dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` finite and `g'`
height preserving, `dim P_β(B) = n + m₀ = dim P_β(A)` and
`dim R_β(A, ⟨āc̄⟩) = n + m₀ - m₁ = dim R_β(B, ⟨b̄d̄⟩)`. The proof
(`room_eq_current_of_room_eq_initial`) cancels the finite `m₀` and `m₁` from sums of cardinals,
so it does not use that `n` is finite. -/
@[paper_claim "thm:bf/proof-even-short/c17"]
theorem even_short_room_finite_case {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (g' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hpres : IsHeightPresBelowOn p g'.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (_hn : roomInvariant p (tupleSubgroup b) β < ℵ₀) :
    Module.rank (ZMod p) (pSocleAt p β (G := B)) = Module.rank (ZMod p) (pSocleAt p β (G := A)) ∧
    roomInvariant p (tupleSubgroup (Fin.append a c)) β =
      roomInvariant p (tupleSubgroup (Fin.append b d)) β :=
  room_eq_current_of_room_eq_initial p hA hB C.toAlgBFEvenCondData g' hpres β hcap
    (C.room_eq β hbase hcap)

/-- If the room `R_β(G, E)` has infinite dimension, `P_β(G)` is infinite. -/
theorem infinite_pSocleAt_of_roomInvariant (E : AddSubgroup B) {β : Ordinal.{0}}
    (h : ¬ roomInvariant p E β < ℵ₀) : Set.Infinite (pSocleAt p β (G := B) : Set B) := by
  intro hfin
  have : Finite (pSocleAt p β (G := B)) := hfin.to_subtype
  exact h ((rank_quotient_le _).trans_lt
    ((rank_le_card (ZMod p) (pSocleAt p β (G := B))).trans_lt (Cardinal.lt_aleph0_of_finite _)))

/-- **Case `n` infinite.** Then `P_β(A)` and `P_β(B)` are infinite, and both rooms
`R_β(A, ⟨āc̄⟩)` and `R_β(B, ⟨b̄d̄⟩)` have dimension `ℵ₀`, since `⟨āc̄⟩` and `⟨b̄d̄⟩` are finite
and the groups countable (`roomInvariant_eq_aleph0_of_infinite`). -/
@[paper_claim "thm:bf/proof-even-short/c18"]
theorem even_short_room_infinite_case [Countable A] [Countable B]
    {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    {m : ℕ} (c : Fin m → A) (d : Fin m → B)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (hn : ¬ roomInvariant p (tupleSubgroup b) β < ℵ₀) :
    Set.Infinite (pSocleAt p β (G := A) : Set A) ∧ Set.Infinite (pSocleAt p β (G := B) : Set B) ∧
    roomInvariant p (tupleSubgroup (Fin.append a c)) β = ℵ₀ ∧
      roomInvariant p (tupleSubgroup (Fin.append b d)) β = ℵ₀ := by
  have hB' := infinite_pSocleAt_of_roomInvariant p _ hn
  have hA' := infinite_pSocleAt_of_roomInvariant p (tupleSubgroup a) (β := β)
    (C.room_eq β hbase hcap ▸ hn)
  exact ⟨hA', hB', roomInvariant_eq_aleph0_of_infinite p _ (tupleSubgroup_finite p hA.primary _)
    β hA', roomInvariant_eq_aleph0_of_infinite p _ (tupleSubgroup_finite p hB.primary _) β hB'⟩

/-- **The room goal in the short case.** If `g'⁻¹ : ⟨āc̄⟩ → ⟨b̄d̄⟩` preserves heights below
`ωα + ω`, then `dim R_β(A, ⟨āc̄⟩) + dim ker ḡ'⁻¹_β ≤ dim R_β(B, ⟨b̄d̄⟩)` for every `β` in the
window: the kernel vanishes (`even_short_jumpKernel_eq_zero`) and the rooms are equal
(`room_eq_current_of_room_eq_initial`), without the paper's split on whether `n` is finite. -/
@[paper_claim "thm:bf/proof-even-short/c19"]
theorem even_short_room_goal {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (gi : TupleIsoMap (Fin.append b d) (Fin.append a c))
    (hpres : IsHeightPresBelowOn p gi.equiv.toAddMonoidHom (ω * α + ω))
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p gi.equiv.toAddMonoidHom (Order.succ β))
    (hfloor : IsHeightFloorAt p gi.equiv.toAddMonoidHom β) :
    roomInvariant p (tupleSubgroup (Fin.append a c)) β +
        jumpKernelInvariant p gi.equiv.toAddMonoidHom hsucc hfloor ≤
      roomInvariant p (tupleSubgroup (Fin.append b d)) β := by
  rw [even_short_room_goal_iff p gi hpres β hcap hsucc hfloor]
  exact (room_eq_current_of_room_eq_initial p hA hB C.toAlgBFEvenCondData gi.symm
    (by simpa using ExactStageTransfer.heightPresBelowOn_symm p gi.equiv hpres) β hcap
    (C.room_eq β hbase hcap)).2.le

end EvenShort

/-! ### The even long case -/

section EvenLong

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

omit [Fact p.Prime] in
/-- Since `D` is finite, there is `M < ω` with `D ∩ B_{ωα+M} ⊆ B_{ωα+ω}`. -/
@[paper_claim "thm:bf/proof-even-long/c01"]
theorem even_long_cutoff (α : Ordinal.{0}) (D : AddSubgroup B) (hD : Set.Finite (D : Set B)) :
    ∃ M : ℕ, D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B) :=
  EvenHighCountdown.exists_finite_tail_cutoff p D hD (ω * α)

/-- This means that for `x ∈ D`, `h(x) ≥ ωα + M` implies `h(x) ≥ ωα + ω`. -/
@[paper_claim "thm:bf/proof-even-long/c02"]
theorem even_long_cutoff_heights {α : Ordinal.{0}} {D : AddSubgroup B} {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∀ x ∈ D, ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p x →
      ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p x := by
  intro x hx h
  rw [← mem_ulmSubgroup_iff_le_ulmHeight] at h ⊢
  exact hstab ⟨hx, h⟩

omit [Fact p.Prime] in
/-- **The invariant `⋆_k`**: a map is height preserving below `ωα + k` in the paper's sense,
which includes the level `ωα + k` itself (`star_iff`). In the library's notation this is
preservation of the filtration below `succ (ωα + k)`. -/
@[paper_claim "thm:bf/proof-even-long/c03"]
def Star (α : Ordinal.{0}) {S : AddSubgroup B} {T : AddSubgroup A} (f : S →+ T) (k : ℕ) : Prop :=
  IsHeightPresBelowOn p f (Order.succ (ω * α + k))

omit [Fact p.Prime] in
/-- `min {u, L} = min {v, L}` iff `u` and `v` lie above the same levels `γ ≤ L`; two uses of
`HillInvariants.min_le_min_iff_forall`. -/
theorem min_eq_min_iff {u v : WithTop Ordinal.{0}} {L : Ordinal.{0}} :
    min u (L : WithTop Ordinal.{0}) = min v (L : WithTop Ordinal.{0}) ↔
      ∀ γ ≤ L, ((γ : WithTop Ordinal.{0}) ≤ u ↔ (γ : WithTop Ordinal.{0}) ≤ v) := by
  rw [le_antisymm_iff, HillInvariants.min_le_min_iff_forall,
    HillInvariants.min_le_min_iff_forall]
  exact ⟨fun h γ hγ ↦ ⟨h.1 γ hγ, h.2 γ hγ⟩,
    fun h ↦ ⟨fun γ hγ ↦ (h γ hγ).1, fun γ hγ ↦ (h γ hγ).2⟩⟩

/-- Preserving the filtration below `θ + 1` (the library's form, levels `< θ + 1`) is the
paper's height preservation below `θ` (levels `≤ θ`): `min {h(x), θ} = min {h(f x), θ}`. -/
theorem isHeightPresBelowOn_succ_iff {S : AddSubgroup B} {T : AddSubgroup A} (f : S →+ T)
    (θ : Ordinal.{0}) :
    IsHeightPresBelowOn p f (Order.succ θ) ↔ ∀ x : S,
      min (ulmHeight p (x : B)) (θ : WithTop Ordinal.{0}) =
        min (ulmHeight p (f x : A)) (θ : WithTop Ordinal.{0}) := by
  constructor
  · intro h x
    rw [min_eq_min_iff]
    intro γ hγ
    rw [← mem_ulmSubgroup_iff_le_ulmHeight, ← mem_ulmSubgroup_iff_le_ulmHeight]
    exact h γ (Order.lt_succ_of_le hγ) x
  · intro h γ hγ x
    have := min_eq_min_iff.1 (h x) γ (Order.le_of_lt_succ hγ)
    rwa [← mem_ulmSubgroup_iff_le_ulmHeight, ← mem_ulmSubgroup_iff_le_ulmHeight] at this

/-- `⋆_k` is the paper's "height preserving below `ωα + k`":
`min {h(x), ωα + k} = min {h(f x), ωα + k}` for every `x`. -/
theorem star_iff (α : Ordinal.{0}) {S : AddSubgroup B} {T : AddSubgroup A} (f : S →+ T)
    (k : ℕ) :
    Star p α f k ↔ ∀ x : S,
      min (ulmHeight p (x : B)) ((ω * α + k : Ordinal.{0}) : WithTop Ordinal.{0}) =
        min (ulmHeight p (f x : A)) ((ω * α + k : Ordinal.{0}) : WithTop Ordinal.{0}) :=
  isHeightPresBelowOn_succ_iff p f _

/-- **Bridge.** For an isomorphism `g : S → T`, `⋆_k` is `HillInvariants.HeightPreservingBelow`
at `ωα + k`. (In the language of `HillInvariants.Respects` this is `g` respecting
`[ωα + k, ωα + k)`; the odd case's `Respects (ωα) (ωα + k)` is a different invariant.) -/
theorem star_iff_heightPreservingBelow (α : Ordinal.{0}) {S : AddSubgroup B}
    {T : AddSubgroup A} (g : S ≃+ T) (k : ℕ) :
    Star p α g.toAddMonoidHom k ↔ HillInvariants.HeightPreservingBelow p g (ω * α + k) :=
  star_iff p α g.toAddMonoidHom k

omit [Fact p.Prime] in
/-- `⋆_l` implies `⋆_k` for `k ≤ l`. -/
theorem star_mono (α : Ordinal.{0}) {S : AddSubgroup B} {T : AddSubgroup A} (f : S →+ T)
    {k l : ℕ} (hkl : k ≤ l) (h : Star p α f l) : Star p α f k :=
  fun γ hγ ↦ h γ (hγ.trans_le
    (Order.succ_le_succ ((add_le_add_iff_left _).2 (by exact_mod_cast hkl))))

omit [Fact p.Prime] in
/-- `⋆_{k+1}` implies `⋆_k`. -/
@[paper_claim "thm:bf/proof-even-long/c04", paper_claim "thm:bf/proof-even-long/c32"]
theorem star_succ_imp (α : Ordinal.{0}) {S : AddSubgroup B} {T : AddSubgroup A} (f : S →+ T)
    (k : ℕ) (h : Star p α f (k + 1)) : Star p α f k :=
  star_mono p α f (Nat.le_succ k) h

/-- By 2(e), `g` is height preserving below `ωα + ω`, so `g₀ = g` satisfies `⋆_N` for every
`N`. -/
@[paper_claim "thm:bf/proof-even-long/c08", paper_claim "thm:bf/proof-even-long/c15"]
theorem even_long_initial_star {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (N : ℕ) :
    Star p α C.iso.equiv.toAddMonoidHom N :=
  fun γ hγ ↦ C.isHeightPresBelowOn_cap p hA hB γ (hγ.trans ((isSuccLimit_cap α).succ_lt
    ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 N))))

/-- By the choice of `M`, an element of `D` of height `β < ωα + ω` has `β < ωα + M`. -/
@[paper_claim "thm:bf/proof-even-long/c18"]
theorem even_long_low_lt_cutoff {α : Ordinal.{0}} {D : AddSubgroup B} {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B))
    {x : B} (hxD : x ∈ D)
    (hx : ulmHeight p x < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) :
    ulmHeight p x < ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  refine lt_of_not_ge fun h ↦ hx.not_ge ?_
  rw [← mem_ulmSubgroup_iff_le_ulmHeight] at h ⊢
  exact hstab ⟨hxD, h⟩

omit [Fact p.Prime] in
/-- `β < ωα + M ≤ ωα + k` gives `β + 2 ≤ ωα + k + 1`, in the form `β + 3 ≤ succ (ωα + k + 1)`. -/
theorem succ_succ_succ_le {α β : Ordinal.{0}} {M k : ℕ} (hMk : M ≤ k) (hβ : β < ω * α + M) :
    Order.succ (Order.succ (Order.succ β)) ≤ Order.succ (ω * α + ((k + 1 : ℕ) : Ordinal.{0})) := by
  have h1 : Order.succ β ≤ ω * α + k :=
    (Order.succ_le_of_lt hβ).trans ((add_le_add_iff_left _).2 (by exact_mod_cast hMk))
  have h2 : Order.succ (Order.succ β) ≤ ω * α + ((k + 1 : ℕ) : Ordinal.{0}) := by
    rw [add_natCast_succ]
    exact Order.succ_le_succ h1
  exact Order.succ_le_succ h2

omit [Fact p.Prime] in
/-- Since `β < ωα + M ≤ ωα + k`, `β + 2 ≤ ωα + k + 1`, so `⋆_{k+1}` makes `g_i` height
preserving below `β + 2` (at every level up to `β + 2`). -/
@[paper_claim "thm:bf/proof-even-long/c19"]
theorem even_long_pres_below_add_two {α β : Ordinal.{0}} {S : AddSubgroup B}
    {T : AddSubgroup A} (f : S →+ T) {M k : ℕ} (hMk : M ≤ k) (hβ : β < ω * α + M)
    (h : Star p α f (k + 1)) :
    IsHeightPresBelowOn p f (Order.succ (Order.succ (Order.succ β))) :=
  fun γ hγ ↦ h γ (hγ.trans_le (succ_succ_succ_le hMk hβ))

/-- If `β < ωα`, `dim f_β(B) = dim f_β(A)` by 2(c). -/
@[paper_claim "thm:bf/proof-even-long/c21"]
theorem even_long_ulm_below {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0}) (hβ : β < ω * α) :
    ulmInvariant p β (G := B) = ulmInvariant p β (G := A) :=
  C.ulm_below β hβ

/-- If `ωα ≤ β < ωα + ω`, 2(d) gives `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)`, and since `g`
preserves heights below `β + 2` by 2(e), the Ulm–Hill transfer lemma gives
`dim f_β(B) ≤ dim f_β(A)` (`ExactStageTransfer.ulmInvariant_le_of_hillInvariant_le`). The paper
needs this only for `β < ωα + M`. -/
@[paper_claim "thm:bf/proof-even-long/c22"]
theorem even_long_ulm_window {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0})
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A) :=
  ExactStageTransfer.ulmInvariant_le_of_hillInvariant_le p
    (initialStage p hA hB C.toAlgBFEvenCondData β hcap) (C.window.hill_forward β hbase hcap)

/-- `dim f_β(B) ≤ dim f_β(A)` for every `β < ωα + ω` (the paper: for `β < ωα + M`). -/
@[paper_claim "thm:bf/proof-even-long/c20"]
theorem even_long_ulm_le {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) (β : Ordinal.{0}) (hβ : β < ω * α + ω) :
    ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A) := by
  rcases lt_or_ge β (ω * α) with h | h
  exacts [(even_long_ulm_below p hA hB C β h).le, even_long_ulm_window p hA hB C β h hβ]

omit [Fact p.Prime] in
/-- An injective homomorphism `f : S → A`, as an isomorphism of `S` onto its range. -/
def rangeEquiv {S : AddSubgroup B} (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) :
    S ≃+ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) :=
  AddEquiv.ofBijective ((⊤ : AddSubgroup A).subtype.comp f).rangeRestrict
    ⟨fun _ _ h ↦ hf (Subtype.ext (by simpa using congrArg Subtype.val h)),
      AddMonoidHom.rangeRestrict_surjective _⟩

/-- **Lemma `proper-image`** (`RootLemmas.ProperImageSetup.proper_image`) for an injective
homomorphism `f` on a finite `S ≤ B`, read as an isomorphism onto its range: if `f` preserves
heights at every level up to `β + 2`, `x` has height `β`, is proper with respect to `S` with
`p x ∈ S`, and `dim f_β(B) ≤ dim f_β(A)`, then some `w` of height `β`, proper with respect to
`f(S)`, has `p w = f(p x)`. -/
theorem proper_image {S : AddSubgroup B} (hS : Set.Finite (S : Set B))
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f)
    {θ β : Ordinal.{0}} (hpres : IsHeightPresBelowOn p f θ)
    (h2 : Order.succ (Order.succ β) < θ)
    (hulm : ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A))
    {x : B} (hpx : p • x ∈ S) (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxs : x ∉ ulmSubgroup p (Order.succ β) (G := B)) (hxP : IsProper p S x) :
    ∃ w : A, p • w = (f ⟨p • x, hpx⟩ : A) ∧ w ∈ ulmSubgroup p β (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧
      IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) w := by
  have hE : Set.Finite (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) : Set A) := by
    let : Finite S := hS.to_subtype
    exact Set.finite_range _
  let g := rangeEquiv f hf
  have hg : HillInvariants.HeightPreservingBelow p g (Order.succ (Order.succ β)) :=
    (isHeightPresBelowOn_succ_iff p g.toAddMonoidHom _).1
      fun γ hγ z ↦ hpres γ ((Order.le_of_lt_succ hγ).trans_lt h2) z
  let S' : RootLemmas.ProperImageSetup p A B β :=
    { E := _, F := S, hE := hE, hF := hS, g := g, hg := hg, x := x, hxProper := hxP,
      hpx := hpx, hxβ := hxβ, hxSucc := hxs, hulm := hulm }
  obtain ⟨w, hwP, hpw, hwβ, hws⟩ := S'.proper_image
  exact ⟨w, hpw, hwβ, hws, hwP⟩

/-- **Lemma `proper-image` in the induction step.** Let `g_i : B_i → A` be injective on the
finite `B_i` and satisfy `⋆_{k+1}` with `k ≥ M`, and let `x` be proper with respect to `B_i`
with `p x ∈ B_i` and `h(x) = β < ωα + M`. Then some `w` proper with respect to `A_i = g_i(B_i)`
has `p w = y = g_i(p x)` and `h(w) = β`. -/
@[paper_claim "thm:bf/proof-even-long/c23"]
theorem even_long_proper_image {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    {S : AddSubgroup B} (hS : Set.Finite (S : Set B))
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {M k : ℕ} (hMk : M ≤ k)
    (h : Star p α f (k + 1)) {x : B} (hpx : p • x ∈ S) {β : Ordinal.{0}}
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (hxs : x ∉ ulmSubgroup p (Order.succ β) (G := B))
    (hxP : IsProper p S x) (hβ : β < ω * α + M) :
    ∃ w : A, p • w = (f ⟨p • x, hpx⟩ : A) ∧ w ∈ ulmSubgroup p β (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ β) (G := A) ∧
      IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) w := by
  have h2 := (Order.lt_succ _).trans_le (succ_succ_succ_le hMk hβ)
  exact proper_image p hS f hf h h2
    (even_long_ulm_le p hA hB C β (hβ.trans ((add_lt_add_iff_left _).2
      (Ordinal.natCast_lt_omega0 M)))) hpx hxβ hxs hxP

/-- **Lemma `adjoin`(1).** If `g_i` satisfies `⋆_{k+1}`, `x ∉ B_i` is proper with respect to
`B_i` with `p x ∈ B_i` and `h(x) = β`, and `w` is proper with respect to `g_i(B_i)` with
`p w = g_i(p x)` and `h(w) = β`, then `g_i` extends to an injective `g_{i+1}` on `⟨B_i, x⟩`
with `g_{i+1}(x) = w` satisfying `⋆_{k+1}`. Injectivity is the paper's argument: a proper `w`
of finite height is not in `g_i(B_i)`. -/
@[paper_claim "thm:bf/proof-even-long/c24"]
theorem even_long_adjoin_low {α : Ordinal.{0}} {S : AddSubgroup B}
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {k : ℕ}
    (h : Star p α f (k + 1)) {x : B} (hxS : x ∉ S) (hpx : p • x ∈ S) {β : Ordinal.{0}}
    (hxβ : x ∈ ulmSubgroup p β (G := B)) (hxs : x ∉ ulmSubgroup p (Order.succ β) (G := B))
    (hxP : IsProper p S x) {w : A} (hpw : p • w = (f ⟨p • x, hpx⟩ : A))
    (hwβ : w ∈ ulmSubgroup p β (G := A)) (hws : w ∉ ulmSubgroup p (Order.succ β) (G := A))
    (hwP : IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) w) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧
      (f' ⟨x, mem_adjoinElem_right S x⟩ : A) = w ∧ Function.Injective f' ∧
      Star p α f' (k + 1) := by
  obtain ⟨f', hS, hx, hpres⟩ := FiniteEmbedding.socle_extend_build_map_heightPresBelow p f h
    hxS hpx hpw hxβ hxs hwβ hws hxP hwP
  have hwR : w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) := fun hw ↦ by
    have := hwP ⟨-w, neg_mem hw⟩
    simp only [add_neg_cancel, ulmHeight_zero_eq_top, ge_iff_le, top_le_iff] at this
    rw [ulmHeight_eq_of_mem_not_mem_succ p w β hwβ hws] at this
    exact WithTop.coe_ne_top this
  exact ⟨f', hS, hx, FiniteEmbedding.socle_extend_build_map_injective_of_not_mem_range p f hf
    hpx hpw hwR f' hS hx, hpres⟩

/-- **Case `β < ωα + ω`.** Let `g_i` be injective on the finite `B_i ≤ D`, satisfy `⋆_{k+1}`
with `k ≥ M`, and let `x ∈ D ∖ B_i` be proper with respect to `B_i` with `p x ∈ B_i` and
`h(x) < ωα + ω`. Then `g_i` extends to an injective `g_{i+1}` on `⟨B_i, x⟩` satisfying
`⋆_{k+1}`, hence `⋆_k`. -/
@[paper_claim "thm:bf/proof-even-long/c17", paper_claim "thm:bf/proof-even-long/c25"]
theorem even_long_step_low {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) {D : AddSubgroup B} {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B))
    {S : AddSubgroup B} (hS : Set.Finite (S : Set B))
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {k : ℕ} (hMk : M ≤ k)
    (h : Star p α f (k + 1)) {x : B} (hxD : x ∈ D) (hxS : x ∉ S) (hpx : p • x ∈ S)
    (hxP : IsProper p S x) (hxcap : x ∉ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧ Function.Injective f' ∧
      Star p α f' (k + 1) ∧ Star p α f' k := by
  obtain ⟨β, hxβ, hxs⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hB
    fun h0 : x = 0 ↦ hxS (h0 ▸ zero_mem S)
  have hheight := ulmHeight_eq_of_mem_not_mem_succ p x β hxβ hxs
  have hβ : β < ω * α + M := by
    have := even_long_low_lt_cutoff p hstab hxD (lt_of_not_ge fun h' ↦ hxcap
      ((mem_ulmSubgroup_iff_le_ulmHeight p x _).2 h'))
    rw [hheight] at this
    exact WithTop.coe_lt_coe.1 this
  obtain ⟨w, hpw, hwβ, hws, hwP⟩ :=
    even_long_proper_image p hA hB C hS f hf hMk h hpx hxβ hxs hxP hβ
  obtain ⟨f', hS', -, hinj, hstar⟩ :=
    even_long_adjoin_low p f hf h hxS hpx hxβ hxs hxP hpw hwβ hws hwP
  exact ⟨f', hS', hinj, hstar, star_succ_imp p α f' k hstar⟩

omit [Fact p.Prime] in
/-- **Case `β ≥ ωα + ω`.** Then `β > ωα + k`. -/
@[paper_claim "thm:bf/proof-even-long/c27"]
theorem even_long_high_gt {α : Ordinal.{0}} {k : ℕ} {u : WithTop Ordinal.{0}}
    (h : ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ u) :
    ((ω * α + k : Ordinal.{0}) : WithTop Ordinal.{0}) < u :=
  (WithTop.coe_lt_coe.2 ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 k))).trans_le h

/-- **The Relative Root Lemma reduction.** If `y ∈ A_{δ+1}` and `R_δ(A, T) ≠ 0`, some root `w`
of `y` has `h(w) ≥ δ` and `w ∉ T` (`exists_root_notMem_iff`). In the step, `δ = ωα + k` and
`T = A_i`. -/
@[paper_claim "thm:bf/proof-even-long/c28"]
theorem even_long_rel_root (T : AddSubgroup A) (y : A) (δ : Ordinal.{0})
    (hy : y ∈ ulmSubgroup p (Order.succ δ) (G := A)) (hroom : Nontrivial (room p T δ)) :
    ∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p δ (G := A) ∧ w ∉ T :=
  (exists_root_notMem_iff p T y δ).2 ⟨hy, .inl ((room_nontrivial_iff p T δ).1 hroom)⟩

omit [Fact p.Prime] in
/-- Since `p x ∈ B_i ∩ B_{β+1} ⊆ B_{ωα+k+1}` and `g_i` satisfies `⋆_{k+1}`,
`y = g_i(p x) ∈ A_{ωα+k+1}`. -/
@[paper_claim "thm:bf/proof-even-long/c29"]
theorem even_long_high_image_mem {α : Ordinal.{0}} {S : AddSubgroup B}
    (f : S →+ (⊤ : AddSubgroup A)) {k : ℕ} (h : Star p α f (k + 1)) {x : B} (hpx : p • x ∈ S)
    (hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := B)) :
    (f ⟨p • x, hpx⟩ : A) ∈ ulmSubgroup p (Order.succ (ω * α + k)) (G := A) := by
  rw [← add_natCast_succ]
  refine (h _ (Order.lt_succ _) ⟨p • x, hpx⟩).1 (ulmSubgroup_antitone p ?_ (nsmul_mem hxcap p))
  exact (add_le_add_iff_left _).2 (Ordinal.natCast_lt_omega0 _).le

/-- By Proposition `inf-room`, `P_{ωα+k}(A)` is infinite since `ωα + k + ω = ωα + ω ≤ λ_A`, so
`R_{ωα+k}(A, T) ≠ 0` for every finite `T`. -/
@[paper_claim "thm:bf/proof-even-long/c30"]
theorem even_long_room_ne_zero {α : Ordinal.{0}}
    (hlong : ω * α + ω ≤ ulmLength p hA) (k : ℕ) (T : AddSubgroup A)
    (hT : Set.Finite (T : Set A)) :
    Set.Infinite (pSocleAt p (ω * α + k) (G := A) : Set A) ∧
      Nontrivial (room p T (ω * α + k)) := by
  have hP := AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow p hA hlong le_self_add
    ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 k))
  exact ⟨hP, (room_nontrivial_iff p T _).2 fun hle ↦ hP (hT.subset hle)⟩

/-- So there is `w` with `p w = y`, `h(w) ≥ ωα + k` and `w ∉ A_i`. -/
@[paper_claim "thm:bf/proof-even-long/c31"]
theorem even_long_high_root {α : Ordinal.{0}} (hlong : ω * α + ω ≤ ulmLength p hA)
    {S : AddSubgroup B} (hS : Set.Finite (S : Set B)) (f : S →+ (⊤ : AddSubgroup A)) {k : ℕ}
    (h : Star p α f (k + 1)) {x : B} (hpx : p • x ∈ S)
    (hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∃ w : A, p • w = (f ⟨p • x, hpx⟩ : A) ∧ w ∈ ulmSubgroup p (ω * α + k) (G := A) ∧
      w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) := by
  have hT : Set.Finite (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f) : Set A) := by
    let : Finite S := hS.to_subtype
    exact Set.finite_range _
  exact even_long_rel_root p _ _ _ (even_long_high_image_mem p f h hpx hxcap)
    (even_long_room_ne_zero p hA hlong k _ hT).2

/-- Adjoining an element above a level: if `f` preserves heights at every level `≤ δ`, and
`x ∈ B_δ`, `w ∈ A_δ` with `p w = f(p x)`, then `a + n x ↦ f a + n w` preserves heights at every
level `≤ δ`. (The library's `FiniteEmbedding.socle_extend_build_map_heightPresBelow_of_mem`
needs `x, w` one level higher for the same conclusion.) -/
theorem extend_presBelow_succ_of_mem {S : AddSubgroup B} (f : S →+ (⊤ : AddSubgroup A))
    {δ : Ordinal.{0}} (hpres : IsHeightPresBelowOn p f (Order.succ δ)) {x : B} (hxS : x ∉ S)
    {w : A} (hpx : p • x ∈ S) (hpw : p • w = (f ⟨p • x, hpx⟩ : A))
    (hx : x ∈ ulmSubgroup p δ (G := B)) (hw : w ∈ ulmSubgroup p δ (G := A)) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧
      (f' ⟨x, mem_adjoinElem_right S x⟩ : A) = w ∧
      IsHeightPresBelowOn p f' (Order.succ δ) := by
  obtain ⟨f', hS, hx'⟩ := socle_extend_build_map (p := p) f hxS hpx hpw
  refine ⟨f', hS, hx', fun γ hγ z ↦ ?_⟩
  have hγ' := Order.le_of_lt_succ hγ
  obtain ⟨a, ha, m, hrepr⟩ := mem_adjoinElem_iff.1 z.2
  have hz : z = ⟨a, le_adjoinElem S x ha⟩ + m • ⟨x, mem_adjoinElem_right S x⟩ :=
    Subtype.ext (by simpa using hrepr.symm)
  have hfz : (f' z : A) = f ⟨a, ha⟩ + m • w := by
    rw [hz, map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hx', hS ⟨a, ha⟩]
  rw [hfz, ← hrepr, add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hγ' hx) m),
    add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hγ' hw) m)]
  exact hpres γ hγ ⟨a, ha⟩

/-- **Lemma `adjoin`(2).** If `g_i` satisfies `⋆_k`, `x ∉ B_i` has `p x ∈ B_i` and
`h(x) ≥ ωα + k`, and `w ∉ g_i(B_i)` has `p w = g_i(p x)` and `h(w) ≥ ωα + k`, then `g_i`
extends to an injective `g_{i+1}` on `⟨B_i, x⟩` with `g_{i+1}(x) = w` satisfying `⋆_k`. -/
@[paper_claim "thm:bf/proof-even-long/c33"]
theorem even_long_adjoin_high {α : Ordinal.{0}} {S : AddSubgroup B}
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {k : ℕ} (h : Star p α f k)
    {x : B} (hxS : x ∉ S) (hpx : p • x ∈ S) (hxk : x ∈ ulmSubgroup p (ω * α + k) (G := B))
    {w : A} (hpw : p • w = (f ⟨p • x, hpx⟩ : A)) (hwk : w ∈ ulmSubgroup p (ω * α + k) (G := A))
    (hwR : w ∉ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp f)) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧
      (f' ⟨x, mem_adjoinElem_right S x⟩ : A) = w ∧ Function.Injective f' ∧
      Star p α f' k := by
  obtain ⟨f', hS, hx, hpres⟩ := extend_presBelow_succ_of_mem p f h hxS hpx hpw hxk hwk
  exact ⟨f', hS, hx, FiniteEmbedding.socle_extend_build_map_injective_of_not_mem_range p f hf
    hpx hpw hwR f' hS hx, hpres⟩

/-- **Case `β ≥ ωα + ω`.** Let `λ_A ≥ ωα + ω`, let `g_i` be injective on the finite `B_i` and
satisfy `⋆_{k+1}`, and let `x ∉ B_i` with `p x ∈ B_i` and `h(x) ≥ ωα + ω`. Then `g_i` extends
to an injective `g_{i+1}` on `⟨B_i, x⟩` satisfying `⋆_k`: the root of `c31` is adjoined by
Lemma `adjoin`(2). -/
@[paper_claim "thm:bf/proof-even-long/c26"]
theorem even_long_step_high {α : Ordinal.{0}} (hlong : ω * α + ω ≤ ulmLength p hA)
    {S : AddSubgroup B} (hS : Set.Finite (S : Set B))
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {k : ℕ}
    (h : Star p α f (k + 1)) {x : B} (hxS : x ∉ S) (hpx : p • x ∈ S)
    (hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧ Function.Injective f' ∧
      Star p α f' k := by
  obtain ⟨w, hpw, hwk, hwR⟩ := even_long_high_root p hA hlong hS f h hpx hxcap
  obtain ⟨f', hS', -, hinj, hstar⟩ := even_long_adjoin_high p f hf (star_succ_imp p α f k h)
    hxS hpx (ulmSubgroup_antitone p ((add_le_add_iff_left _).2 (Ordinal.natCast_lt_omega0 k).le)
      hxcap)
    hpw hwk hwR
  exact ⟨f', hS', hinj, hstar⟩

/-- **The induction step of the even long case.** In the long case, let `g_i` be injective on
the finite `B_i` and satisfy `⋆_{k+1}` with `k ≥ M`, and let `x ∈ D ∖ B_i` be as in Lemma
`normalize` (`p x ∈ B_i`, `x` proper with respect to `B_i`). Then `g_i` extends to an injective
`g_{i+1}` on `⟨B_i, x⟩` satisfying `⋆_k`.

This is the paper's statement in the paper's indexing, with `k ∈ {M, M + 1}` included. The
library's `EvenHighCountdown.Stage.extend_one` needs `M + 3 ≤ N` and an extra invariant
`cap_floor`, because its `presBelow` excludes the top level; with the paper's inclusive `⋆_k`
neither is needed, and the paper's margin `k ≥ M` suffices. -/
@[paper_claim "thm:bf/proof-even-long/c10", paper_claim "thm:bf/proof-even-long/c05"]
theorem even_long_step {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hlong : ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB)
    {D : AddSubgroup B} {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B))
    {S : AddSubgroup B} (hS : Set.Finite (S : Set B))
    (f : S →+ (⊤ : AddSubgroup A)) (hf : Function.Injective f) {k : ℕ} (hMk : M ≤ k)
    (h : Star p α f (k + 1)) {x : B} (hxD : x ∈ D) (hxS : x ∉ S) (hpx : p • x ∈ S)
    (hxP : IsProper p S x) :
    ∃ f' : adjoinElem S x →+ (⊤ : AddSubgroup A),
      (∀ a : S, (f' ⟨a, le_adjoinElem S x a.2⟩ : A) = f a) ∧ Function.Injective f' ∧
      Star p α f' k := by
  by_cases hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := B)
  · exact even_long_step_high p hA hlong.1 hS f hf h hxS hpx hxcap
  · obtain ⟨f', h1, h2, -, h4⟩ :=
      even_long_step_low p hA hB C hstab hS f hf hMk h hxD hxS hpx hxP hxcap
    exact ⟨f', h1, h2, h4⟩

/-! #### Counting the extensions -/

/-- Adjoining `x ∉ S` with `p x ∈ S` multiplies the order by `p`: `|⟨S, x⟩| = p |S|`. -/
theorem card_adjoinElem {S : AddSubgroup B} {x : B} (hxS : x ∉ S) (hpx : p • x ∈ S) :
    Nat.card (adjoinElem S x) = p * Nat.card S := by
  have hp := (Fact.out : p.Prime)
  let ψ : S × Fin p → adjoinElem S x := fun q ↦
    ⟨(q.1 : B) + (q.2 : ℕ) • x, add_mem (le_adjoinElem S x q.1.2)
      (nsmul_mem (mem_adjoinElem_right S x) _)⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨a, i⟩ ⟨c, j⟩ h
      have h' : (a : B) + (i : ℕ) • x = c + (j : ℕ) • x := congrArg Subtype.val h
      have hij : (((i : ℕ) : ℤ) - (j : ℕ)) • x ∈ S := by
        have : (((i : ℕ) : ℤ) - (j : ℕ)) • x = (c : B) - a := by
          have hc : (c : B) = a + (i : ℕ) • x - (j : ℕ) • x := by rw [h']; abel
          rw [sub_zsmul, natCast_zsmul, natCast_zsmul, hc]
          abel
        rw [this]
        exact sub_mem c.2 a.2
      have hdvd := dvd_of_zsmul_mem_of_not_mem (p := p) hxS hpx _ hij
      have hi := i.2
      have hj := j.2
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      have hij' : i = j := Fin.ext (by omega)
      subst hij'
      exact Prod.ext (Subtype.ext (add_right_cancel h')) rfl
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha, m, rfl⟩ := mem_adjoinElem_iff.1 hz
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hr0 : 0 ≤ m % p := Int.emod_nonneg _ hp0.ne'
      have hrp : m % p < p := Int.emod_lt_of_pos _ hp0
      refine ⟨(⟨a + (m / p) • (p • x), add_mem ha (zsmul_mem hpx _)⟩,
        ⟨(m % p).toNat, by omega⟩), Subtype.ext ?_⟩
      change a + (m / p) • (p • x) + ((m % p).toNat : ℕ) • x = a + m • x
      have e1 : (((m % p).toNat : ℕ) • x : B) = (m % p) • x := by
        rw [← natCast_zsmul]
        congr 1
        exact Int.toNat_of_nonneg hr0
      have e2 : (p • x : B) = (p : ℤ) • x := by rw [natCast_zsmul]
      rw [e1, e2, smul_smul, add_assoc, ← add_zsmul, mul_comm, Int.mul_ediv_add_emod]
  rw [← Nat.card_congr (Equiv.ofBijective ψ hψ), Nat.card_prod, Nat.card_fin, mul_comm]

/-- If `S ≤ D` are finite subgroups of a `p`-group, `|D| = p^j |S|` for some `j`, the number of
extensions from `S` to `D` (`n = log_p [D : S]` in the paper). -/
theorem exists_card_eq_pow_mul (hBp : IsPrimaryPGroup p B) {D : AddSubgroup B}
    (hD : Set.Finite (D : Set B)) :
    ∀ S : AddSubgroup B, S ≤ D → ∃ j : ℕ, Nat.card D = p ^ j * Nat.card S := by
  have : Finite D := hD.to_subtype
  intro S
  induction h : Nat.card D - Nat.card S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    intro hSD
    by_cases hSD' : S = D
    · exact ⟨0, by simp [hSD']⟩
    obtain ⟨d, hdD, hdS⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hSD hSD')
    obtain ⟨x, ⟨hxD, hxS⟩, hpx, -⟩ :=
      HillInvariants.exists_normalized p hBp hSD (hD.subset hSD) ⟨d, hdD, hdS⟩
    have hS'D : adjoinElem S x ≤ D :=
      sup_le hSD ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
    have hcard := card_adjoinElem p hxS hpx
    have : Finite S := (hD.subset hSD).to_subtype
    have hSpos : 0 < Nat.card S := Nat.card_pos
    have hle := AddSubgroup.card_le_of_le hS'D
    have hp2 := (Fact.out : p.Prime).two_le
    have hlt : Nat.card S < Nat.card (adjoinElem S x) := by
      rw [hcard]
      exact lt_mul_of_one_lt_left hSpos (by omega)
    obtain ⟨j, hj⟩ := ih _ (by omega) (adjoinElem S x) rfl hS'D
    exact ⟨j + 1, by rw [hj, hcard, pow_succ, mul_assoc]⟩

/-- **`g_i` satisfies `⋆_{N - i}`**, in the form of the induction: if `S ≤ D`,
`|D| = p^j |S|` (so `j` extensions remain) and `g_i : S → A` is injective and satisfies
`⋆_{M+j}`, then the `j` remaining extensions give an injective map on all of `D`
(so `B_n = D`) extending `g_i` and satisfying `⋆_M`. Each extension is `even_long_step`, applied
to an element given by Lemma `normalize` (`HillInvariants.exists_normalized`); it multiplies
the order by `p`
(`card_adjoinElem`) and costs one level. With `S = ⟨b̄⟩` and `j = n` this is the paper's
count: starting from `⋆_N`, `N = M + n`, the final map satisfies `⋆_M`, which suffices. -/
@[paper_claim "thm:bf/proof-even-long/c11", paper_claim "thm:bf/proof-even-long/c12",
  paper_claim "thm:bf/proof-even-long/c09"]
theorem even_long_iterate {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hlong : ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB)
    {D : AddSubgroup B} (hD : Set.Finite (D : Set B)) {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∀ (j : ℕ) (S : AddSubgroup B) (hSD : S ≤ D) (f : S →+ (⊤ : AddSubgroup A)),
      Function.Injective f → Nat.card D = p ^ j * Nat.card S → Star p α f (M + j) →
      ∃ f' : D →+ (⊤ : AddSubgroup A), (∀ s : S, (f' ⟨s, hSD s.2⟩ : A) = f s) ∧
        Function.Injective f' ∧ Star p α f' M := by
  have : Finite D := hD.to_subtype
  intro j
  induction j with
  | zero =>
    intro S hSD f hf hcard hstar
    have hDS : D ≤ S := (AddSubgroup.eq_of_le_of_card_ge hSD (by simp [hcard])).ge
    refine ⟨f.comp (AddSubgroup.inclusion hDS), fun s ↦ rfl,
      hf.comp (AddSubgroup.inclusion_injective hDS), fun γ hγ z ↦ ?_⟩
    exact hstar γ hγ (AddSubgroup.inclusion hDS z)
  | succ j ih =>
    intro S hSD f hf hcard hstar
    have : Finite S := (hD.subset hSD).to_subtype
    have hSpos : 0 < Nat.card S := Nat.card_pos
    have hp2 := (Fact.out : p.Prime).two_le
    have hSD' : S ≠ D := by
      rintro rfl
      have : 1 * Nat.card S < p ^ (j + 1) * Nat.card S :=
        Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (Nat.succ_ne_zero j) hp2) hSpos
      omega
    obtain ⟨d, hdD, hdS⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hSD hSD')
    have hS : Set.Finite (S : Set B) := hD.subset hSD
    obtain ⟨x, ⟨hxD, hxS⟩, hpx, hxP⟩ :=
      HillInvariants.exists_normalized p hB.primary hSD hS ⟨d, hdD, hdS⟩
    obtain ⟨f₁, hf₁S, hf₁, hstar₁⟩ := even_long_step p hA hB C hlong hstab hS f hf
      (Nat.le_add_right M j) (by simpa only [Nat.add_assoc] using hstar) hxD hxS hpx hxP
    have hS₁D : adjoinElem S x ≤ D :=
      sup_le hSD ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
    obtain ⟨f', hf'S, hf', hstar'⟩ := ih (adjoinElem S x) hS₁D f₁ hf₁
      (by rw [hcard, card_adjoinElem p hxS hpx, pow_succ, mul_assoc]) hstar₁
    exact ⟨f', fun s ↦ (hf'S ⟨s, le_adjoinElem S x s.2⟩).trans (hf₁S s), hf', hstar'⟩

/-- **`g_n` satisfies `⋆_M`.** In the long case, for a finite `D ≥ ⟨b̄⟩` with
`D ∩ B_{ωα+M} ⊆ B_{ωα+ω}`, the marked isomorphism `g` extends to an injective map
`g_n : D → A` satisfying `⋆_M`. It starts from `g₀ = g`, which satisfies `⋆_N` with
`N = M + n` (`even_long_initial_star`), and runs `even_long_iterate`. -/
@[paper_claim "thm:bf/proof-even-long/c13"]
theorem even_long_final {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hlong : ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB)
    {D : AddSubgroup B} (hD : Set.Finite (D : Set B)) (hbD : tupleSubgroup b ≤ D) {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B)) :
    ∃ gn : D →+ (⊤ : AddSubgroup A), Function.Injective gn ∧ Star p α gn M ∧
      ∀ x : tupleSubgroup b, (gn ⟨x, hbD x.2⟩ : A) = C.iso.equiv x := by
  obtain ⟨j, hj⟩ := exists_card_eq_pow_mul p hB.primary hD _ hbD
  let g₀ : tupleSubgroup b →+ (⊤ : AddSubgroup A) :=
    ((tupleSubgroup a).subtype.comp C.iso.equiv.toAddMonoidHom).codRestrict ⊤ (fun _ ↦ by simp)
  have hg₀ : Function.Injective g₀ := fun x y hxy ↦ C.iso.equiv.injective
    (Subtype.ext (congrArg (fun z : (⊤ : AddSubgroup A) ↦ (z : A)) hxy))
  have hstar₀ : Star p α g₀ (M + j) := fun γ hγ x ↦ even_long_initial_star p hA hB C _ γ hγ x
  obtain ⟨gn, hext, hinj, hstar⟩ :=
    even_long_iterate p hA hB C hlong hD hstab j _ hbD g₀ hg₀ hj hstar₀
  exact ⟨gn, hinj, hstar, fun x ↦ hext x⟩

/-! #### Checking the goals for `g_n` -/

omit [Fact p.Prime] in
/-- The entries of `d̄` lie in `⟨b̄d̄⟩`. -/
theorem mem_tupleSubgroup_append_right (b : Fin n → B) {m : ℕ} (d : Fin m → B) (j : Fin m) :
    d j ∈ tupleSubgroup (Fin.append b d) := by
  have h : (Fin.append b d) (Fin.natAdd n j) ∈ tupleSubgroup (Fin.append b d) :=
    AddSubgroup.subset_closure (Set.mem_range_self _)
  simpa using h

/-- **The isomorphism goal.** With `c̄ = g_n(d̄)`, the injective `g_n : ⟨b̄d̄⟩ → A` extending
`g` is an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄`. -/
@[paper_claim "thm:bf/proof-even-long/c35"]
theorem even_long_iso_goal {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b) {m : ℕ} (d : Fin m → B)
    (gn : tupleSubgroup (Fin.append b d) →+ (⊤ : AddSubgroup A)) (hgn : Function.Injective gn)
    (hmark : ∀ x : tupleSubgroup b,
      (gn ⟨x, tupleSubgroup_le_append_left b d x.2⟩ : A) = C.iso.equiv x) :
    ∃ e : TupleIsoMap
        (Fin.append a (fun j ↦ (gn ⟨d j, mem_tupleSubgroup_append_right b d j⟩ : A)))
        (Fin.append b d),
      ∀ x, (e.equiv x : A) = gn x := by
  let fG : tupleSubgroup (Fin.append b d) →+ A := (⊤ : AddSubgroup A).subtype.comp gn
  have hfG : Function.Injective fG := fun x y hxy ↦ hgn (Subtype.ext hxy)
  have hgen : ∀ i, fG ⟨(Fin.append b d) i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
      (Fin.append a (fun j ↦ (gn ⟨d j, mem_tupleSubgroup_append_right b d j⟩ : A))) i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)
    · simp only [Fin.append_left]
      have hb : b j ∈ tupleSubgroup b := AddSubgroup.subset_closure (Set.mem_range_self j)
      exact (hmark ⟨b j, hb⟩).trans (congrArg Subtype.val (C.iso.map_gen j))
    · simp only [Fin.append_right]
      rfl
  exact ⟨TupleIsoMap.ofInjectiveOnGenerators fG hfG hgen, fun _ ↦ rfl⟩

/-- **The length and Ulm goals** in the long case: the length goal by its second disjunct,
since `ωα + ω ≤ λ_A, λ_B`, and the Ulm goal by 2(c). -/
@[paper_claim "thm:bf/proof-even-long/c36"]
theorem even_long_length_ulm_goals {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (C : PaperEvenCondData p hA hB α a b)
    (hlong : ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB) :
    ((ulmLength p hB = ulmLength p hA ∧ ulmLength p hB < ω * α) ∨
      (ω * α ≤ ulmLength p hA ∧ min (ulmLength p hA) (ω * α + ω) ≤ ulmLength p hB)) ∧
    ∀ β < ω * α, ulmInvariant p β (G := A) = ulmInvariant p β (G := B) :=
  ⟨.inr ⟨le_self_add.trans hlong.1, (min_le_right _ _).trans hlong.2⟩,
    fun β hβ ↦ (C.ulm_below β hβ).symm⟩

/-- Since `g_n` satisfies `⋆_M`, `h(g_n(x)) < ωα + M` implies `h(x) = h(g_n(x))`. -/
@[paper_claim "thm:bf/proof-even-long/c38"]
theorem even_long_height_low {α : Ordinal.{0}} {S : AddSubgroup B} {T : AddSubgroup A}
    (f : S →+ T) {M : ℕ} (h : Star p α f M) (x : S)
    (hx : ulmHeight p (f x : A) < ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0})) :
    ulmHeight p (x : B) = ulmHeight p (f x : A) := by
  have e := (star_iff p α f M).1 h x
  rw [min_eq_left hx.le] at e
  rcases le_total (ulmHeight p (x : B)) ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0})
    with hle | hle
  · rwa [min_eq_left hle] at e
  · rw [min_eq_right hle] at e
    exact absurd (e ▸ hx) (lt_irrefl _)

/-- Otherwise `h(x) ≥ ωα + M`, so `h(x) ≥ ωα + ω` by the choice of `M`. -/
@[paper_claim "thm:bf/proof-even-long/c39"]
theorem even_long_height_high {α : Ordinal.{0}} {D : AddSubgroup B} {T : AddSubgroup A}
    {M : ℕ}
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤ ulmSubgroup p (ω * α + ω) (G := B))
    (f : D →+ T) (h : Star p α f M) (x : D)
    (hx : ¬ ulmHeight p (f x : A) < ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0})) :
    ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) := by
  rw [not_lt, ← mem_ulmSubgroup_iff_le_ulmHeight] at hx
  rw [← mem_ulmSubgroup_iff_le_ulmHeight]
  exact hstab ⟨x.2, (h _ (Order.lt_succ _) x).2 hx⟩

/-- **The height goal.** If `g_n` (as a `TupleIsoMap (āc̄) (b̄d̄)`) satisfies `⋆_M` and
`⟨b̄d̄⟩ ∩ B_{ωα+M} ⊆ B_{ωα+ω}`, then for `a ∈ ⟨āc̄⟩` and `b = g_n⁻¹(a)`: `h(a) = h(b) < ωα`, or
`h(a) ≥ ωα` and `h(b) ≥ min {h(a), ωα + ω}`. -/
@[paper_claim "thm:bf/proof-even-long/c40"]
theorem even_long_height_goal {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (e : TupleIsoMap (Fin.append a c) (Fin.append b d)) {M : ℕ}
    (he : Star p α e.equiv.toAddMonoidHom M)
    (hstab : tupleSubgroup (Fin.append b d) ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤
      ulmSubgroup p (ω * α + ω) (G := B)) :
    ∀ y : tupleSubgroup (Fin.append a c),
      (ulmHeight p (y : A) = ulmHeight p (e.symm.equiv y : B) ∧ ulmHeight p (y : A) < ω * α) ∨
      (ω * α ≤ ulmHeight p (y : A) ∧
        min (ulmHeight p (y : A)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (e.symm.equiv y : B)) := by
  intro y
  have hy : e.equiv (e.equiv.symm y) = y := e.equiv.apply_symm_apply y
  rw [TupleIsoMap.symm_equiv]
  by_cases hlt : ulmHeight p (y : A) < ((ω * α + M : Ordinal.{0}) : WithTop Ordinal.{0})
  · have heq := even_long_height_low p e.equiv.toAddMonoidHom he (e.equiv.symm y)
      (by simpa [hy] using hlt)
    simp only [AddEquiv.coe_toAddMonoidHom, hy] at heq
    by_cases hb : ulmHeight p (y : A) < ω * α
    · exact .inl ⟨heq.symm, hb⟩
    · exact .inr ⟨le_of_not_gt hb, (min_le_left _ _).trans heq.ge⟩
  · have hhigh := even_long_height_high p hstab e.equiv.toAddMonoidHom he (e.equiv.symm y)
      (by simpa [hy] using hlt)
    exact .inr ⟨(WithTop.coe_le_coe.2 le_self_add).trans (le_of_not_gt hlt),
      (min_le_right _ _).trans hhigh⟩

/-- So `g_n⁻¹` is height nondecreasing below `ωα + ω` (at every level `γ ≤ ωα + ω`), and the
jump maps `ḡ_n⁻¹_β` are defined for every `β < ωα + ω`. -/
@[paper_claim "thm:bf/proof-even-long/c41"]
theorem even_long_floors {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (e : TupleIsoMap (Fin.append a c) (Fin.append b d)) {M : ℕ}
    (he : Star p α e.equiv.toAddMonoidHom M)
    (hstab : tupleSubgroup (Fin.append b d) ⊓ ulmSubgroup p (ω * α + M) (G := B) ≤
      ulmSubgroup p (ω * α + ω) (G := B)) :
    ∀ γ : Ordinal.{0}, γ ≤ ω * α + ω → IsHeightFloorAt p e.symm.equiv.toAddMonoidHom γ :=
  fun γ hγ ↦ heightFloorAt_of_heights p e.symm (even_long_height_goal p e he hstab) γ hγ

/-- For `ωα ≤ β < ωα + ω`: since `β + ω ≤ ωα + ω ≤ λ_B`, `P_β(B)` is infinite, and since
`⟨b̄d̄⟩` is finite, `dim R_β(B, ⟨b̄d̄⟩) = ℵ₀`. -/
@[paper_claim "thm:bf/proof-even-long/c43"]
theorem even_long_room_target [Countable B] {α : Ordinal.{0}} {b : Fin n → B}
    (hlongB : ω * α + ω ≤ ulmLength p hB) {m : ℕ} (d : Fin m → B) (β : Ordinal.{0})
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    Set.Infinite (pSocleAt p β (G := B) : Set B) ∧
      roomInvariant p (tupleSubgroup (Fin.append b d)) β = ℵ₀ := by
  have hP := AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow p hB hlongB hbase hcap
  exact ⟨hP, roomInvariant_eq_aleph0_of_infinite p _ (tupleSubgroup_finite p hB.primary _) β hP⟩

/-- The left side of the room goal is at most `ℵ₀`, since `A` is countable. -/
@[paper_claim "thm:bf/proof-even-long/c44"]
theorem even_long_room_source_le [Countable A] {E : AddSubgroup A} {F : AddSubgroup B}
    (φ : E →+ F) (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    roomInvariant p E β + jumpKernelInvariant p φ hsucc hβ ≤ ℵ₀ :=
  Cardinal.add_le_aleph0.2
    ⟨(rank_le_card _ _).trans ((Cardinal.mk_le_of_surjective
        (roomSubmodule p E β).mkQ_surjective).trans Cardinal.mk_le_aleph0),
      (Submodule.rank_le _).trans ((rank_le_card _ _).trans ((Cardinal.mk_le_of_surjective
        QuotientAddGroup.mk_surjective).trans Cardinal.mk_le_aleph0))⟩

/-- **The room goal in the long case**: for `ωα ≤ β < ωα + ω`,
`dim R_β(A, ⟨āc̄⟩) + dim ker ḡ'⁻¹_β ≤ dim R_β(B, ⟨b̄d̄⟩)`, for any isomorphism
`g'⁻¹ : ⟨āc̄⟩ → ⟨b̄d̄⟩` whose jump map is defined. -/
@[paper_claim "thm:bf/proof-even-long/c45"]
theorem even_long_room_goal [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (hlongB : ω * α + ω ≤ ulmLength p hB)
    {m : ℕ} {c : Fin m → A} {d : Fin m → B}
    (e : TupleIsoMap (Fin.append b d) (Fin.append a c)) (β : Ordinal.{0})
    (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p e.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p e.equiv.toAddMonoidHom β) :
    roomInvariant p (tupleSubgroup (Fin.append a c)) β +
        jumpKernelInvariant p e.equiv.toAddMonoidHom hsucc hβ ≤
      roomInvariant p (tupleSubgroup (Fin.append b d)) β := by
  rw [(even_long_room_target p hB hlongB d β hbase hcap).2]
  exact even_long_room_source_le p _ β hsucc hβ

end EvenLong

/-! ### Necessity -/

section Necessity

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

-- `(A, ā) ≤_γ (B, b̄)` is the library's `BFRel γ n a b`; without parameters it is `BFRel γ 0`
-- at the empty tuples.
attribute [paper_claim "thm:bf/proof-even-long/c47", paper_claim "thm:bf-nopara/c01"] BFRel

omit [Fact p.Prime] in
/-- A level `β < ωα` has the form `β = ωα' + k` with `α' < α` and `k < ω`. -/
@[paper_claim "thm:bf/proof-even-long/c64"]
theorem level_below_base {α β : Ordinal.{0}} (h : β < ω * α) :
    ∃ α' < α, ∃ k : ℕ, β = ω * α' + k := by
  obtain ⟨α', hα', r, hr, rfl⟩ := lt_mul_iff.mp h
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  exact ⟨α', hα', k, rfl⟩

omit [Fact p.Prime] in
/-- In part 3, `α` is a limit, so `2α' + 2 < 2α = α` for every `α' < α`. -/
@[paper_claim "thm:bf/proof-even-long/c66"]
theorem two_mul_add_two_lt_of_isSuccLimit {α α' : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (h : α' < α) : 2 * α' + 2 < 2 * α ∧ 2 * α = α := by
  refine ⟨?_, Ordinal.two_mul_eq_self_of_isSuccLimit hα⟩
  rw [Ordinal.two_mul_eq_self_of_isSuccLimit hα, ← Ordinal.two_mul_eq_self_of_isSuccLimit hα,
    ← Ordinal.mul_succ]
  exact mul_lt_mul_of_pos_left (hα.succ_lt h) two_pos

/-- For countable groups every invariant is a `ℤ/p`-space of dimension at most `ℵ₀`, so when two
dimensions differ, the smaller one is finite. -/
@[paper_claim "thm:bf/proof-even-long/c70"]
theorem countable_rank_dichotomy (M N : Type u) [AddCommGroup M] [Module (ZMod p) M]
    [Countable M] [AddCommGroup N] [Module (ZMod p) N] [Countable N] :
    Module.rank (ZMod p) M ≤ ℵ₀ ∧ Module.rank (ZMod p) N ≤ ℵ₀ ∧
      (Module.rank (ZMod p) M ≠ Module.rank (ZMod p) N →
        min (Module.rank (ZMod p) M) (Module.rank (ZMod p) N) < ℵ₀) := by
  have hM := (rank_le_card (ZMod p) M).trans Cardinal.mk_le_aleph0
  have hN := (rank_le_card (ZMod p) N).trans Cardinal.mk_le_aleph0
  refine ⟨hM, hN, fun hne ↦ lt_of_not_ge fun h ↦ hne ?_⟩
  exact (hM.antisymm (h.trans (min_le_left _ _))).trans
    (hN.antisymm (h.trans (min_le_right _ _))).symm

/-- When `α = 0`, conditions (b), (c) and (d) of part 3 always hold: any isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ` completes to the condition at `0`. -/
@[paper_claim "thm:bf/proof-even-long/c72"]
theorem limit_zero_clauses {a : Fin n → A} {b : Fin n → B} (g : TupleIsoMap a b) :
    ∃ C : AlgBFLimitCondData p hA hB 0 a b, C.iso = g :=
  ⟨{ iso := g
     lengths := Or.inr ⟨by simp, by simp⟩
     ulm_below := by simp
     heights := fun _ ↦ Or.inr ⟨by simp, by simp⟩ }, rfl⟩

omit [Fact p.Prime] in
/-- The homomorphism `ℤⁿ → G`, `z ↦ ∑ zᵢ vᵢ`, whose range is `⟨v̄⟩`. -/
def tupleCombination {G : Type u} [AddCommGroup G] (v : Fin n → G) : (Fin n → ℤ) →+ G where
  toFun z := ∑ i, z i • v i
  map_zero' := by simp
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]

omit [Fact p.Prime] in
theorem tupleCombination_range {G : Type u} [AddCommGroup G] (v : Fin n → G) :
    (tupleCombination v).range = tupleSubgroup v := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨z, rfl⟩
    change ∑ i, z i • v i ∈ AddSubgroup.closure (Set.range v)
    exact AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (f := v) i)) _
  · rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by simp [tupleCombination, Pi.single_apply]⟩

omit [Fact p.Prime] in
theorem tupleCombination_single {G : Type u} [AddCommGroup G] (v : Fin n → G) (i : Fin n) :
    tupleCombination v (Pi.single i 1) = v i := by
  simp [tupleCombination, Pi.single_apply]

omit [Fact p.Prime] in
/-- **(a) through equations.** If `g` does not extend to an isomorphism `⟨b̄⟩ → ⟨ā⟩`, some
equation `z₁x₁ + ⋯ + zₙxₙ = 0` holds of one tuple and not of the other. Contrapositively, if the
tuples satisfy the same equations, `ℤⁿ/K ≅ ⟨b̄⟩` and `ℤⁿ/K ≅ ⟨ā⟩` for the common kernel `K`. -/
@[paper_claim "thm:bf/proof-nec-iso/c01"]
theorem nec_iso_equation {a : Fin n → A} {b : Fin n → B} (h : ¬ Nonempty (TupleIsoMap a b)) :
    ∃ z : Fin n → ℤ, ¬ ((∑ i, z i • b i = 0) ↔ (∑ i, z i • a i = 0)) := by
  by_contra hall
  push Not at hall
  have hker : (tupleCombination b).ker = (tupleCombination a).ker := by
    ext z
    exact hall z
  let e : tupleSubgroup b ≃+ tupleSubgroup a :=
    (AddEquiv.addSubgroupCongr (tupleCombination_range b).symm).trans
      ((QuotientAddGroup.quotientKerEquivRange (tupleCombination b)).symm.trans
        ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
          ((QuotientAddGroup.quotientKerEquivRange (tupleCombination a)).trans
            (AddEquiv.addSubgroupCongr (tupleCombination_range a)))))
  refine h ⟨⟨e, fun i ↦ ?_⟩⟩
  have hb : (QuotientAddGroup.quotientKerEquivRange (tupleCombination b)).symm
      ⟨b i, tupleCombination_range b ▸ AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
      (Pi.single i 1 : Fin n → ℤ) := by
    rw [AddEquiv.symm_apply_eq]
    exact Subtype.ext (tupleCombination_single b i).symm
  apply Subtype.ext
  simp only [e, AddEquiv.trans_apply]
  erw [hb]
  simp only [QuotientAddGroup.quotientAddEquivOfEq_mk, AddEquiv.addSubgroupCongr_apply]
  exact tupleCombination_single a i

/-- **(a) holds.** At every rank `γ`, `(A, ā) ≤_γ (B, b̄)` makes `bᵢ ↦ aᵢ` extend to an
isomorphism `⟨b̄⟩ → ⟨ā⟩`. Lean's argument is the game: the relation descends to rank `0`
(`bfRel_antitone`), where it is the isomorphism of the generated subgroups
(`tupleIsoMap_of_bfRel`), not the paper's argument with equations. -/
@[paper_claim "thm:bf/proof-nec-iso/c02"]
theorem nec_iso (γ : Ordinal.{0}) {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ n a b) : Nonempty (TupleIsoMap a b) :=
  tupleIsoMap_of_bfRel γ h

/-- **Lengths, low levels.** If `λ_A ≠ λ_B`, then `μ = min {λ_A, λ_B}` is at least `ωα` in
parts 1 and 3, and at least `ωα + ω` in part 2. Lean's argument is the game, through the length
clauses of the library's necessity theorems, not the formula `L̂_μ`. -/
@[paper_claim "thm:bf/proof-nec-length/c03"]
theorem nec_length_low [Countable A] [Countable B] (α : Ordinal.{0})
    (a : Fin n → A) (b : Fin n → B) :
    (BFRel (2 * α + 1) n a b → ulmLength p hA ≠ ulmLength p hB →
      ω * α ≤ min (ulmLength p hA) (ulmLength p hB)) ∧
    (BFRel (2 * α + 2) n a b → ulmLength p hA ≠ ulmLength p hB →
      ω * α + ω ≤ min (ulmLength p hA) (ulmLength p hB)) ∧
    ((Order.IsSuccLimit α ∨ α = 0) → BFRel α n a b → ulmLength p hA ≠ ulmLength p hB →
      ω * α ≤ min (ulmLength p hA) (ulmLength p hB)) := by
  refine ⟨fun h hne ↦ ?_, fun h hne ↦ ?_, fun hα h hne ↦ ?_⟩
  · rcases AlgBFNecessity.odd_lengths_of_bfRel p hA hB h with h' | h'
    · exact absurd h'.1 hne
    · exact le_min ((le_min h'.1 le_self_add).trans h'.2) h'.1
  · obtain ⟨C⟩ := AlgBFNecessity.even_necessity_of_bfRel p hA hB h
    rcases C.lengths with h' | h'
    · exact absurd h'.1 hne
    · exact le_min h'.1 h'.2
  · obtain ⟨C⟩ := (bf_limit_iff_algebraic p hA hB α hα a b).1 h
    rcases C.lengths with h' | h'
    · exact absurd h'.1 hne
    · exact le_min h'.1 h'.2

/-- The first bullet covers every failure of 2(b) and 3(b): if `λ_A ≠ λ_B` forces
`c ≤ min {λ_A, λ_B}`, then `λ_A = λ_B < c` or `c ≤ λ_A, λ_B`. -/
@[paper_claim "thm:bf/proof-nec-length/c04"]
theorem length_clause_of_ne_imp {lA lB c : Ordinal.{0}}
    (h : lA ≠ lB → c ≤ min lA lB) : (lA = lB ∧ lA < c) ∨ (c ≤ lA ∧ c ≤ lB) := by
  by_cases hne : lA = lB
  · subst hne
    rcases lt_or_ge lA c with hlt | hge
    exacts [.inl ⟨rfl, hlt⟩, .inr ⟨hge, hge⟩]
  · have := h hne
    exact .inr ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

omit [Fact p.Prime] in
/-- In part 1, once both lengths are at least `ωα` when they differ, 1(b) can only fail with
`λ_A = ωα + k < λ_B` for some `k < ω`. -/
@[paper_claim "thm:bf/proof-nec-length/c05"]
theorem odd_length_failure {α lA lB : Ordinal.{0}}
    (hmin : lA ≠ lB → ω * α ≤ min lA lB)
    (hfail : ¬ ((lA = lB ∧ lA < ω * α) ∨ (ω * α ≤ lB ∧ min lB (ω * α + ω) ≤ lA))) :
    ∃ k : ℕ, lA = ω * α + k ∧ lA < lB := by
  have hne : lA ≠ lB := by
    rintro rfl
    rcases lt_or_ge lA (ω * α) with hlt | hge
    exacts [hfail (.inl ⟨rfl, hlt⟩), hfail (.inr ⟨hge, min_le_left _ _⟩)]
  have hm := hmin hne
  have hlt : lA < min lB (ω * α + ω) :=
    lt_of_not_ge fun h ↦ hfail (.inr ⟨hm.trans (min_le_right _ _), h⟩)
  have hbase : ω * α ≤ lA := hm.trans (min_le_left _ _)
  have hcap : lA < ω * α + ω := hlt.trans_le (min_le_right _ _)
  rw [← Ordinal.add_sub_cancel_of_le hbase, add_lt_add_iff_left] at hcap
  obtain ⟨k, hk⟩ := lt_omega0.1 hcap
  exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hbase], hlt.trans_le (min_le_left _ _)⟩

omit [Fact p.Prime] in
/-- **1(b) holds.** `(A, ā) ≤_{2α+1} (B, b̄)` gives `λ_A = λ_B < ωα`, or `ωα ≤ λ_B` and
`λ_A ≥ min {λ_B, ωα + ω}`. Lean's argument is the game (`AlgBFNecessity.odd_lengths_of_bfRel`:
a nonzero element of `B_{ωα+k}` and a root of it in `B_{ωα}` are challenged, and the answer is a
nonzero element of `A_{ωα+k}`), not the formula `L̂_{ωα+k}`. -/
@[paper_claim "thm:bf/proof-nec-length/c06"]
theorem nec_length_odd {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (2 * α + 1) n a b) :
    (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hB ∧ min (ulmLength p hB) (ω * α + ω) ≤ ulmLength p hA) :=
  AlgBFNecessity.odd_lengths_of_bfRel p hA hB h

include hA hB in
/-- **(c) holds** in all three parts: `dim f_β(B) = dim f_β(A)` for every `β < ωα`. Lean's
argument is the game: independent families in `P_β/P_{β+1}` are challenged together with roots
(`AlgBFNecessity.ulmInvariant_block_le_of_bfRel`), not the formulas `Θ̂`. -/
@[paper_claim "thm:bf/proof-nec-ulm/c01"]
theorem nec_ulm [Countable A] [Countable B] (α : Ordinal.{0})
    (a : Fin n → A) (b : Fin n → B) :
    (BFRel (2 * α + 1) n a b → ∀ β < ω * α,
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (BFRel (2 * α + 2) n a b → ∀ β < ω * α,
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    ((Order.IsSuccLimit α ∨ α = 0) → BFRel α n a b → ∀ β < ω * α,
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) := by
  refine ⟨fun h ↦ AlgBFNecessity.ulmInvariant_eq_belowBase_of_bfRel_odd p h, fun h ↦ ?_,
    fun hα h ↦ ?_⟩
  · obtain ⟨C⟩ := AlgBFNecessity.even_necessity_of_bfRel p hA hB h
    exact C.ulm_below
  · obtain ⟨C⟩ := (bf_limit_iff_algebraic p hA hB α hα a b).1 h
    exact C.ulm_below

omit [Fact p.Prime] in
/-- Since `ωα` and `ωα + ω` are limits or zero, `μ + 1 < ωα` when `μ < ωα`, and
`μ + 1 < ωα + ω` when `μ < ωα + ω`. -/
@[paper_claim "thm:bf/proof-nec-heights/c03"]
theorem succ_lt_base_and_cap (α μ : Ordinal.{0}) :
    (μ < ω * α → Order.succ μ < ω * α) ∧ (μ < ω * α + ω → Order.succ μ < ω * α + ω) :=
  ⟨(isSuccPrelimit_base α).succ_lt, (isSuccLimit_cap α).succ_lt⟩

include hA hB in
/-- **1(e), 2(e) and 3(d) hold.** Lean's argument is the game
(`AlgBFNecessity.generatedHeightsDirectional_of_bfRel_odd`: for `x = p^k y ∈ ⟨b̄⟩` challenge with
`y`), not the formulas `φ_{μ+1}`. -/
@[paper_claim "thm:bf/proof-nec-heights/c04"]
theorem nec_heights [Countable A] [Countable B] (α : Ordinal.{0})
    (a : Fin n → A) (b : Fin n → B) :
    (BFRel (2 * α + 1) n a b →
      ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
        (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
        (ω * α ≤ ulmHeight p (x : B) ∧
          min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
            ulmHeight p (g.equiv x : A))) ∧
    (BFRel (2 * α + 2) n a b →
      ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
        (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
          ulmHeight p (x : B) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
        (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
          ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A))) ∧
    ((Order.IsSuccLimit α ∨ α = 0) → BFRel α n a b →
      ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
        (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
          ulmHeight p (x : B) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
        (((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
          ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A))) := by
  refine ⟨fun h ↦ AlgBFNecessity.generatedHeightsDirectional_of_bfRel_odd p hA hB h,
    fun h ↦ ?_, fun hα h ↦ ?_⟩
  · obtain ⟨C⟩ := AlgBFNecessity.even_necessity_of_bfRel p hA hB h
    exact ⟨C.iso, C.heights⟩
  · obtain ⟨C⟩ := (bf_limit_iff_algebraic p hA hB α hα a b).1 h
    exact ⟨C.iso, C.heights⟩

include hA hB in
/-- **Hill domination in 2(d).** `(A, ā) ≤_{2α+2} (B, b̄)` gives
`dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` for `ωα ≤ β < ωα + ω`. Lean's argument is the game: it
proves `f_β(B) ≤ f_β(A)` (`AlgBFNecessity.ulmInvariant_block_le_of_bfRel`) and transfers it to
the Hill invariants by the Ulm–Hill transfer lemma, not by the formula `Θ̂(ȳ)`. -/
@[paper_claim "thm:bf/proof-nec-even-window/c02"]
theorem nec_even_hill [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel (2 * α + 2) n a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β := by
  obtain ⟨C⟩ := AlgBFNecessity.even_necessity_of_bfRel p hA hB h
  exact C.window.hill_forward β hbase hcap

include hA hB in
/-- **Room equality in 2(d).** `(A, ā) ≤_{2α+2} (B, b̄)` gives
`dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)` for `ωα ≤ β < ωα + ω`. Lean's argument is the game, not the
formula `ρ̂(ȳ)`: `≤` is 1(d) for the relation at `2α + 1` with its kernel term dropped
(`AlgBFNecessity.odd_necessity_of_bfRel`), and `≥` is 1(d) for the exchanged pair, which
`≤_{2α+2}` gives by answering the empty challenge
(`AlgBFNecessity.roomInvariant_le_of_reverse_odd`). -/
@[paper_claim "thm:bf/proof-nec-even-window/c03"]
theorem nec_even_room_eq [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel (2 * α + 2) n a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω) :
    roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β := by
  obtain ⟨C⟩ := AlgBFNecessity.odd_necessity_of_bfRel p hA hB
    (bfRel_antitone (by simp) a b h : BFRel (2 * α + 1) n a b)
  obtain ⟨D⟩ := AlgBFNecessity.odd_necessity_of_bfRel p hB hA
    (AlgBFNecessity.swapped_bfRel_odd_of_bfRel_even h)
  exact le_antisymm (le_self_add.trans (C.kernel_room β hbase hcap))
    (AlgBFNecessity.roomInvariant_le_of_reverse_odd p hA hB D hbase hcap)

include hA hB in
/-- By 1(e), `g` is height nondecreasing below `β + 1` for every `β < ωα + ω`, so the jump map
`ḡ_β` is defined, and `ker ḡ_β` is finite since `⟨b̄⟩` is. -/
@[paper_claim "thm:bf/proof-nec-kernel-room/c02"]
theorem nec_jumpMap_defined [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel (2 * α + 1) n a b) :
    ∃ g : TupleIsoMap a b, ∀ β : Ordinal.{0}, β < ω * α + ω →
      ∃ (hsucc : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
        (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β),
        jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ < ℵ₀ := by
  obtain ⟨g, hh⟩ := AlgBFNecessity.generatedHeightsDirectional_of_bfRel_odd p hA hB h
  refine ⟨g, fun β hβ ↦ ⟨heightFloorAt_of_heights p g hh _ (Order.succ_le_of_lt hβ),
    heightFloorAt_of_heights p g hh _ hβ.le, ?_⟩⟩
  exact jumpKernelInvariant_lt_aleph0_of_finite_source p (tupleSubgroup_finite p hB.primary b) _
    _ _

include hB in
/-- **The choice in the proof of 1(d).** Suppose
`dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β > n` with `n` finite. With `l = min {dim ker ḡ_β, n + 1}`,
`dim R_β(B, ⟨b̄⟩) + l ≥ n + 1`, and there are `u₁, …, u_l ∈ p⟨b̄⟩ ∩ B_{β+1}` whose classes in
the jump space `S_β(B, ⟨b̄⟩)` are linearly independent and lie in `ker ḡ_β`: take `l` vectors
of a basis of the finite-dimensional `ker ḡ_β` and representatives of them. -/
@[paper_claim "thm:bf/proof-nec-kernel-room/c04"]
theorem nec_kernel_room_choice {a : Fin n → A} {b : Fin n → B} (g : TupleIsoMap a b)
    (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β) (N : ℕ)
    (hgt : (N : Cardinal) < roomInvariant p (tupleSubgroup b) β +
      jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ) :
    ∃ l : ℕ, (l : Cardinal) = min (jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ)
        ((N + 1 : ℕ) : Cardinal) ∧
      ((N + 1 : ℕ) : Cardinal) ≤ roomInvariant p (tupleSubgroup b) β + l ∧
      ∃ u : Fin l → jumpNum p (tupleSubgroup b) β,
        LinearIndependent (ZMod p)
          (fun i ↦ (QuotientAddGroup.mk (u i) : jumpSpace p (tupleSubgroup b) β)) ∧
        ∀ i, (QuotientAddGroup.mk (u i) : jumpSpace p (tupleSubgroup b) β) ∈
          LinearMap.ker (jumpLinearMap p g.equiv.toAddMonoidHom hsucc hβ) := by
  classical
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 (jumpKernelInvariant_lt_aleph0_of_finite_source p
    (tupleSubgroup_finite p hB.primary b) g.equiv.toAddMonoidHom hsucc hβ)
  set V := LinearMap.ker (jumpLinearMap p g.equiv.toAddMonoidHom hsucc hβ)
  have hrank : Module.rank (ZMod p) V = k := hk
  have : Module.Finite (ZMod p) V :=
    Module.rank_lt_aleph0_iff.1 (hrank ▸ Cardinal.natCast_lt_aleph0)
  let bV := Module.finBasisOfFinrankEq (ZMod p) V (Module.finrank_eq_of_rank_eq hrank)
  let l := min k (N + 1)
  let v : Fin l → jumpSpace p (tupleSubgroup b) β :=
    fun i ↦ (bV (Fin.castLE (min_le_left _ _) i) : jumpSpace p (tupleSubgroup b) β)
  have hv : LinearIndependent (ZMod p) v :=
    (bV.linearIndependent.comp _ (Fin.castLE_injective _)).map' V.subtype V.ker_subtype
  choose u hu using fun i ↦ QuotientAddGroup.mk_surjective (v i)
  have hfun : (fun i ↦ (QuotientAddGroup.mk (u i) : jumpSpace p (tupleSubgroup b) β)) = v :=
    funext hu
  refine ⟨l, ?_, ?_, u, hfun ▸ hv, fun i ↦ (hu i).symm ▸ (bV _).2⟩
  · rw [hk, Nat.mono_cast.map_min]
  · rw [hk] at hgt
    rcases le_total k (N + 1) with hkN | hkN
    · rw [show l = k from min_eq_left hkN, Nat.cast_succ]
      exact Cardinal.natCast_add_one_le_iff.mpr hgt
    · rw [show l = N + 1 from min_eq_right hkN]
      exact le_add_self

include hA hB in
/-- **1(d) holds.** `(A, ā) ≤_{2α+1} (B, b̄)` gives
`dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for `ωα ≤ β < ωα + ω`. Lean's argument is the
game (`AlgBFNecessity.kernelRoomBudgetAt_of_bfRel_odd`): if `P_β(A)` is infinite both sides are
counted, otherwise an independent family in the kernel of the selector map is challenged together
with roots and the corrected answers are independent in `R_β(A, ⟨ā⟩)`; it does not use the
formulas `ρ̂(ȳ; ū)`. -/
@[paper_claim "thm:bf/proof-nec-kernel-room/c07"]
theorem nec_kernel_room [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel (2 * α + 1) n a b) (g : TupleIsoMap a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β) :
    roomInvariant p (tupleSubgroup b) β + jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ ≤
      roomInvariant p (tupleSubgroup a) β :=
  AlgBFNecessity.kernelRoomBudgetAt_of_bfRel_odd p hA hB h g hbase hcap hsucc hβ

include hA hB in
/-- The case `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β > dim R_β(A, ⟨ā⟩)` does not occur
(`nec_kernel_room`). -/
@[paper_claim "thm:bf/proof-nec-kernel-room/c03"]
theorem nec_kernel_room_case_impossible [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel (2 * α + 1) n a b) (g : TupleIsoMap a b)
    (β : Ordinal.{0}) (hbase : ω * α ≤ β) (hcap : β < ω * α + ω)
    (hsucc : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β) :
    ¬ roomInvariant p (tupleSubgroup a) β <
      roomInvariant p (tupleSubgroup b) β + jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ :=
  not_lt.2 (nec_kernel_room p hA hB h g β hbase hcap hsucc hβ)

end Necessity

/-! ### Assembling the theorem -/

section Assembly

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

/-- **The even long case, assembled from the steps above.** In the long case
`ωα + ω ≤ λ_A, λ_B`, every `d̄` in `B` has an answer `c̄` in `A` such that `(B, b̄d̄)` and
`(A, āc̄)` satisfy the conditions of part 1 at `α` (`Statement.PartOneConditions`). Choose `M`
(`even_long_cutoff`), extend `g` to `g_n` on `⟨b̄d̄⟩` with `⋆_M` (`even_long_final`), let
`c̄ = g_n(d̄)` (`even_long_iso_goal`), and check the goals for `g_n⁻¹`
(`even_long_length_ulm_goals`, `even_long_room_goal`, `even_long_height_goal`). -/
theorem even_long_case [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (C : PaperEvenCondData p hA hB α a b)
    (hlong : ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB) {m : ℕ} (d : Fin m → B) :
    ∃ c : Fin m → A, Statement.PartOneConditions p hB hA (Fin.append b d) (Fin.append a c) α := by
  have hD := tupleSubgroup_finite p hB.primary (Fin.append b d)
  obtain ⟨M, hstab⟩ := even_long_cutoff p α _ hD
  obtain ⟨gn, hinj, hstar, hmark⟩ := even_long_final p hA hB C hlong hD
    (tupleSubgroup_le_append_left b d) hstab
  obtain ⟨e, he⟩ := even_long_iso_goal p hA hB C d gn hinj hmark
  have hestar : Star p α e.equiv.toAddMonoidHom M := fun γ hγ x ↦ by
    simpa only [AddEquiv.coe_toAddMonoidHom, he] using hstar γ hγ x
  have hgoals := even_long_length_ulm_goals p hA hB C hlong
  exact ⟨_, e.symm, hgoals.1, hgoals.2,
    fun β h₁ h₂ hs hβ ↦ even_long_room_goal p hB hlong.2 e.symm β h₁ h₂ hs hβ,
    even_long_height_goal p e hestar hstab⟩

/-- **The even case of `(⇐)`.** For countable groups, the conditions of part 2 imply
`(A, ā) ≤_{2α+2} (B, b̄)`: by `even_goal_iff` it suffices to answer every `d̄`; in the long case
the answer is `even_long_case`, and part 1 at `α` for the exchanged groups (the induction
hypothesis, the walk-through's odd case `OddRest.odd_case_done`) turns its conditions into the
relation; in
the short case the answer is `even_short_case`. -/
theorem even_sufficiency [Countable A] [Countable B] {α : Ordinal.{0}}
    {a : Fin n → A} {b : Fin n → B} (h : Statement.PartTwoConditions p hA hB a b α) :
    BFRel (2 * α + 2) n a b := by
  obtain ⟨C⟩ := (paperEvenCond_iff_partTwoConditions p hA hB α a b).2 h
  rw [even_goal_iff]
  intro m d
  rcases C.lengths with hshort | hlong
  · exact even_short_case p hA hB C hshort m d
  · obtain ⟨c, hc⟩ := even_long_case p hA hB C hlong d
    exact ⟨c, OddRest.odd_case_done p hB hA
      ((BaseLimit.algBFOddCond_iff_partOneConditions p hB hA α _ _).2 hc)⟩

/-- **The direction `(⇐)` of the main theorem**, with the even long case done: for countable
groups, each of the paper's lists of conditions (`Statement.PartOneConditions`,
`PartTwoConditions`, `PartThreeConditions`) implies its relation. Part 1 is the walk-through's
odd case (`OddRest.odd_case_done`, through `BaseLimit.algBFOddCond_iff_partOneConditions`);
part 2 is `even_sufficiency`; part 3 is the base and limit case (`BaseLimit.base_case`,
`BaseLimit.limit_case`), whose hypotheses at the lower ranks are parts 1 and 2, which hold at
every rank. -/
@[paper_claim "thm:bf/proof-even-long/c46"]
theorem sufficiency [Countable A] [Countable B] (α : Ordinal.{0})
    (a : Fin n → A) (b : Fin n → B) :
    (Statement.PartOneConditions p hA hB a b α → BFRel (2 * α + 1) n a b) ∧
    (Statement.PartTwoConditions p hA hB a b α → BFRel (2 * α + 2) n a b) ∧
    ((Order.IsSuccLimit α ∨ α = 0) →
      Statement.PartThreeConditions p hA hB a b α → BFRel α n a b) := by
  refine ⟨fun h ↦ OddRest.odd_case_done p hA hB
      ((BaseLimit.algBFOddCond_iff_partOneConditions p hA hB α a b).2 h),
    even_sufficiency p hA hB, fun hα ⟨g, hb, hc, hd⟩ ↦ ?_⟩
  let C : AlgBFLimitCondData p hA hB α a b :=
    { iso := g, lengths := hb, ulm_below := hc, heights := hd }
  rcases hα with hlim | rfl
  · exact BaseLimit.limit_case p hA hB C hlim
      (fun _ _ _ _ _ _ _ _ hG hH _ _ _ h ↦ OddRest.odd_case_done p hG hH h)
      (fun _ _ _ _ _ _ _ _ hG hH _ _ _ h ↦ even_sufficiency p hG hH h)
  · exact BaseLimit.base_case p hA hB C

/-- **The main theorem, as the paper states it** (`thm:bf`): for countable reduced abelian
`p`-groups, `≤_{2α+1}`, `≤_{2α+2}` and (for `α` a limit or zero) `≤_α` are characterized by the
paper's three lists of conditions. `(⇐)` is `sufficiency`; `(⇒)` is assembled clause by clause
from the necessity theorems of this file: (a) and the heights (`nec_heights`), the lengths
(`nec_length_odd`, `nec_length_low` with `length_clause_of_ne_imp`), the Ulm invariants
(`nec_ulm`), 1(d) (`nec_kernel_room`) and 2(d) (`nec_even_hill`, `nec_even_room_eq`). -/
@[paper_claim "thm:bf/proof-nec-kernel-room/c08"]
theorem main_theorem [Countable A] [Countable B] (α : Ordinal.{0})
    (a : Fin n → A) (b : Fin n → B) :
    (BFRel (2 * α + 1) n a b ↔ Statement.PartOneConditions p hA hB a b α) ∧
    (BFRel (2 * α + 2) n a b ↔ Statement.PartTwoConditions p hA hB a b α) ∧
    ((Order.IsSuccLimit α ∨ α = 0) →
      (BFRel α n a b ↔ Statement.PartThreeConditions p hA hB a b α)) := by
  have hsuf := sufficiency p hA hB α a b
  refine ⟨⟨fun h ↦ ?_, hsuf.1⟩, ⟨fun h ↦ ?_, hsuf.2.1⟩, fun hα ↦ ⟨fun h ↦ ?_, hsuf.2.2 hα⟩⟩
  · obtain ⟨g, hh⟩ := (nec_heights p hA hB α a b).1 h
    exact ⟨g, nec_length_odd p hA hB h, (nec_ulm p hA hB α a b).1 h,
      fun β h₁ h₂ hs hβ ↦ nec_kernel_room p hA hB h g β h₁ h₂ hs hβ, hh⟩
  · obtain ⟨g, hh⟩ := (nec_heights p hA hB α a b).2.1 h
    exact ⟨g, length_clause_of_ne_imp ((nec_length_low p hA hB α a b).2.1 h),
      (nec_ulm p hA hB α a b).2.1 h,
      fun β h₁ h₂ ↦ ⟨nec_even_hill p hA hB h β h₁ h₂, nec_even_room_eq p hA hB h β h₁ h₂⟩, hh⟩
  · obtain ⟨g, hh⟩ := (nec_heights p hA hB α a b).2.2 hα h
    exact ⟨g, length_clause_of_ne_imp ((nec_length_low p hA hB α a b).2.2 hα h),
      (nec_ulm p hA hB α a b).2.2 hα h, hh⟩

end Assembly

/-! ### The parameter-free corollary -/

section Corollary

/-! #### Zippin's theorem, the half that is needed

Below the length, the Ulm invariants cannot all vanish on a block `[γ, γ + ω)`. This is
`InducedSpaces.infinite_ulmInvariant_ne_zero` when `γ + ω ≤ λ`, and
`InducedSpaces.ulmInvariant_ne_zero_at_last` (the last invariant before a length `ωα' + k`,
`k > 0`, is nonzero) when `λ < γ + ω`. -/

omit [Fact p.Prime] in
/-- A nonzero element of `G_β` in a `p`-group gives a nonzero element of `P_β`. -/
theorem exists_ne_zero_mem_pSocleAt {G : Type u} [AddCommGroup G] (hG : IsPrimaryPGroup p G)
    {β : Ordinal.{0}} {x : G} (hx : x ∈ ulmSubgroup p β (G := G)) (hx0 : x ≠ 0) :
    ∃ y ∈ pSocleAt p β (G := G), y ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, p ^ k • x = 0 := hG x
  have hm0 : Nat.find hex ≠ 0 := fun h ↦ hx0 (by simpa [h] using Nat.find_spec hex)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨p ^ m • x, (mem_pSocleAt p β _).2 ⟨?_, nsmul_mem hx _⟩,
    Nat.find_min hex (by omega)⟩
  rw [smul_smul, ← pow_succ', ← Nat.succ_eq_add_one, ← hm]
  exact Nat.find_spec hex

omit [Fact p.Prime] in
/-- In a reduced `p`-group, `P_β = 0` exactly when `β ≥ λ`. -/
theorem pSocleAt_eq_bot_iff {G : Type u} [AddCommGroup G] (hG : IsReducedPGroup p G)
    (β : Ordinal.{0}) : pSocleAt p β (G := G) = ⊥ ↔ ulmLength p hG ≤ β := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left
      (AlgBFNecessity.ulmSubgroup_ne_bot_of_lt_ulmLength p hG hlt)
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_pSocleAt p hG.primary hx hx0
    exact hy0 (by simpa [h] using hy)
  · have hbot : ulmSubgroup p β (G := G) = ⊥ := le_bot_iff.mp ((ulmSubgroup_antitone p h).trans_eq
      (ulmLength.at_ulmLength (p := p) (hred := hG)))
    rw [pSocleAt, hbot, inf_bot_eq]

/-- In a reduced `p`-group, `dim P_β = 0` exactly when `β ≥ λ`. -/
theorem rank_pSocleAt_eq_zero_iff {G : Type u} [AddCommGroup G] (hG : IsReducedPGroup p G)
    (β : Ordinal.{0}) :
    Module.rank (ZMod p) (pSocleAt p β (G := G)) = 0 ↔ ulmLength p hG ≤ β := by
  rw [rank_zero_iff, ← pSocleAt_eq_bot_iff p hG, ← not_nontrivial_iff_subsingleton,
    AddSubgroup.nontrivial_iff_ne_bot, not_not]

/-- **Below the length, some Ulm invariant in each block is nonzero.** If `γ < λ_G`, then
`f_{γ+k}(G) ≠ 0` for some `k < ω`. From the two halves of Zippin's theorem in
`InducedSpaces`. -/
theorem exists_ulmInvariant_add_nat_ne_zero {G : Type u} [AddCommGroup G]
    (hG : IsReducedPGroup p G) {γ : Ordinal.{0}} (hγ : γ < ulmLength p hG) :
    ∃ k : ℕ, ulmInvariant p (γ + k) (G := G) ≠ 0 := by
  by_cases hlong : γ + ω ≤ ulmLength p hG
  · obtain ⟨k, hk⟩ := (InducedSpaces.infinite_ulmInvariant_ne_zero p hG γ hlong).nonempty
    exact ⟨k, hk⟩
  have hlt : ulmLength p hG < γ + ω := lt_of_not_ge hlong
  have hle := hγ.le
  rw [← Ordinal.add_sub_cancel_of_le hle, add_lt_add_iff_left] at hlt
  obtain ⟨j, hj⟩ := lt_omega0.1 hlt
  have hlen : ulmLength p hG = γ + j := by rw [← hj, Ordinal.add_sub_cancel_of_le hle]
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, add_zero] at hlen
    exact hγ.ne hlen.symm
  obtain ⟨r, hr⟩ := lt_omega0.1 (Ordinal.mod_lt γ Ordinal.omega0_ne_zero)
  have hγeq : γ = ω * (γ / ω) + r := by rw [← hr, Ordinal.div_add_mod]
  have hlen' : ulmLength p hG = ω * (γ / ω) + ((r + j : ℕ) : Ordinal.{0}) := by
    rw [hlen, Nat.cast_add, ← add_assoc, ← hγeq]
  have hne := InducedSpaces.ulmInvariant_ne_zero_at_last p hG (γ / ω) (r + j) (by omega) hlen'
  refine ⟨j - 1, ?_⟩
  have heq : γ + ((j - 1 : ℕ) : Ordinal.{0}) = ω * (γ / ω) + ((r + j - 1 : ℕ) : Ordinal.{0}) := by
    conv_lhs => rw [hγeq]
    rw [add_assoc, ← Nat.cast_add]
    congr 2
    omega
  rwa [heq]

omit [Fact p.Prime] in
/-- A level `θ` that is zero or a limit is closed under adding natural numbers. -/
theorem add_natCast_lt_of_isSuccPrelimit {θ γ : Ordinal.{0}} (hθ : Order.IsSuccPrelimit θ)
    (hγ : γ < θ) (k : ℕ) : γ + k < θ := by
  induction k with
  | zero => simpa using hγ
  | succ k ih => rw [add_natCast_succ]; exact hθ.succ_lt ih

/-- If `f_β(H) = f_β(G)` for `β < θ` (`θ` zero or a limit) and `λ_G < θ`, then `λ_H ≤ λ_G`. -/
theorem ulmLength_le_of_ulm_eq_below {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H) {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (h : ∀ β < θ, ulmInvariant p β (G := H) = ulmInvariant p β (G := G))
    (hlt : ulmLength p hG < θ) : ulmLength p hH ≤ ulmLength p hG := by
  refine le_of_not_gt fun hGH ↦ ?_
  obtain ⟨k, hk⟩ := exists_ulmInvariant_add_nat_ne_zero p hH hGH
  exact hk ((h _ (add_natCast_lt_of_isSuccPrelimit hθ hlt k)).trans
    (ulmInvariant_eq_zero_of_ulmLength_le p hG _ le_self_add))

/-- **Equal Ulm invariants below `θ` force the length clause** (`θ` zero or a limit; in the
corollary `θ = ωα`): `λ_A = λ_B < θ`, or `θ ≤ λ_A, λ_B`. This is what the paper takes from
Zippin's theorem; Lean proves it from `exists_ulmInvariant_add_nat_ne_zero`. -/
@[paper_claim "thm:bf-nopara/c15"]
theorem lengths_of_ulm_eq_below (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    {θ : Ordinal.{0}} (hθ : Order.IsSuccPrelimit θ)
    (h : ∀ β < θ, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) :
    (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < θ) ∨
      (θ ≤ ulmLength p hA ∧ θ ≤ ulmLength p hB) := by
  by_cases hA' : ulmLength p hA < θ
  · have h1 := ulmLength_le_of_ulm_eq_below p hA hB hθ h hA'
    exact .inl ⟨le_antisymm (ulmLength_le_of_ulm_eq_below p hB hA hθ (fun β hβ ↦ (h β hβ).symm)
      (h1.trans_lt hA')) h1, hA'⟩
  · refine .inr ⟨le_of_not_gt hA', le_of_not_gt fun hB' ↦ hA' ?_⟩
    exact (ulmLength_le_of_ulm_eq_below p hB hA hθ (fun β hβ ↦ (h β hβ).symm) hB').trans_lt hB'

attribute [paper_claim "thm:bf-nopara/c15"] pSocleAt_eq_bot_iff

omit [Fact p.Prime] in
/-- With no parameters the generated subgroups are trivial: `⟨∅⟩ = {0}`. -/
@[paper_claim "thm:bf-nopara/c06"]
theorem tupleSubgroup_elim0 (G : Type u) [AddCommGroup G] :
    tupleSubgroup (Fin.elim0 : Fin 0 → G) = ⊥ := by
  simp [tupleSubgroup, Set.range_eq_empty]

omit [Fact p.Prime] in
theorem coe_eq_zero_of_elim0 {G : Type u} [AddCommGroup G]
    (x : tupleSubgroup (Fin.elim0 : Fin 0 → G)) : (x : G) = 0 := by
  exact AddSubgroup.mem_bot.1 (tupleSubgroup_elim0 G ▸ x.2)

/-- The isomorphism `{0} → {0}` of the empty tuples. -/
def tupleIsoMapElim0 : TupleIsoMap (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) where
  equiv := (AddEquiv.addSubgroupCongr (tupleSubgroup_elim0 B)).trans
    (AddEquiv.ofUnique.trans (AddEquiv.addSubgroupCongr (tupleSubgroup_elim0 A).symm))
  map_gen i := i.elim0

/-- Condition (a) holds for the empty tuples: `g` extends to the isomorphism `{0} → {0}`. -/
@[paper_claim "thm:bf-nopara/c07"]
theorem nopara_iso : Nonempty (TupleIsoMap (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :=
  ⟨tupleIsoMapElim0⟩

omit [Fact p.Prime] in
/-- The height conditions 1(e), 2(e) and 3(d) hold for the empty tuples, since the only element
of `{0}` has height `∞`. -/
@[paper_claim "thm:bf-nopara/c08"]
theorem nopara_heights (g : TupleIsoMap (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (α : Ordinal.{0}) (x : tupleSubgroup (Fin.elim0 : Fin 0 → B)) :
    ((ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : B) ∧
        min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : A))) ∧
    ((ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A))) ∧
    ((ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A))) := by
  rw [coe_eq_zero_of_elim0 x, coe_eq_zero_of_elim0 (g.equiv x), ulmHeight_zero_eq_top,
    ulmHeight_zero_eq_top]
  exact ⟨.inr ⟨le_top, le_top⟩, .inr ⟨le_top, le_top⟩, .inr ⟨le_top, le_top⟩⟩

/-- Since `S_β(B, {0}) = 0`, the jump map of the empty tuples is injective: `ker ḡ_β = 0`. -/
@[paper_claim "thm:bf-nopara/c10"]
theorem nopara_jumpKernel_eq_zero {E : AddSubgroup A}
    (φ : tupleSubgroup (Fin.elim0 : Fin 0 → B) →+ E) (β : Ordinal.{0})
    (hsucc : IsHeightFloorAt p φ (Order.succ β)) (hβ : IsHeightFloorAt p φ β) :
    Subsingleton (jumpSpace p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β) ∧
      jumpKernelInvariant p φ hsucc hβ = 0 := by
  have hsub := jumpSpace_subsingleton_of_le p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β
    (by rw [tupleSubgroup_elim0]; exact bot_le)
  exact ⟨hsub, (jumpKernelInvariant_eq_zero_iff p φ hsucc hβ).2
    (jumpMap_injective_of_source_subsingleton p φ hsucc hβ hsub)⟩

/-- The room of the trivial subgroup is all of `P_β`, in `A` and in `B`. -/
@[paper_claim "thm:bf-nopara/c11"]
theorem nopara_room (β : Ordinal.{0}) :
    roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → A)) β =
        Module.rank (ZMod p) (pSocleAt p β (G := A)) ∧
      roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β =
        Module.rank (ZMod p) (pSocleAt p β (G := B)) := by
  simp only [tupleSubgroup_elim0, InducedSpaces.roomInvariant_bot, and_self]

/-- So, for the empty tuples, 1(d) is `dim P_β(B) ≤ dim P_β(A)` (premise 1(b)), and the room
equality of 2(d) is `dim P_β(B) = dim P_β(A)` (the second half of premise 2(b)). -/
@[paper_claim "thm:bf-nopara/c12"]
theorem nopara_room_clauses (g : TupleIsoMap (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (β : Ordinal.{0}) (hsucc : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β) :
    (roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β +
        jumpKernelInvariant p g.equiv.toAddMonoidHom hsucc hβ ≤
          roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → A)) β ↔
      Module.rank (ZMod p) (pSocleAt p β (G := B)) ≤
        Module.rank (ZMod p) (pSocleAt p β (G := A))) ∧
    (roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β =
        roomInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → A)) β ↔
      Module.rank (ZMod p) (pSocleAt p β (G := B)) =
        Module.rank (ZMod p) (pSocleAt p β (G := A))) := by
  rw [(nopara_jumpKernel_eq_zero p g.equiv.toAddMonoidHom β hsucc hβ).2, add_zero,
    (nopara_room (A := A) (B := B) p β).1, (nopara_room (A := A) (B := B) p β).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Hill domination with `{0}` is Ulm domination: `f_β(G, {0}) = f_β(G)`, in `A` and in `B`. -/
@[paper_claim "thm:bf-nopara/c13"]
theorem nopara_hill (β : Ordinal.{0}) :
    hillInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → A)) β = ulmInvariant p β (G := A) ∧
      hillInvariant p (tupleSubgroup (Fin.elim0 : Fin 0 → B)) β = ulmInvariant p β (G := B) := by
  simp only [tupleSubgroup_elim0, hillInvariant_bot, and_self]

variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)

/-- In the window, equal (or dominated) dimensions of `P_β` compare the lengths: if
`dim P_β(B) ≤ dim P_β(A)` and `λ_A ≤ β`, then `λ_B ≤ β`. -/
theorem ulmLength_le_of_rank_le (β : Ordinal.{0})
    (h : Module.rank (ZMod p) (pSocleAt p β (G := B)) ≤
      Module.rank (ZMod p) (pSocleAt p β (G := A)))
    (hA' : ulmLength p hA ≤ β) : ulmLength p hB ≤ β :=
  (rank_pSocleAt_eq_zero_iff p hB β).1
    (le_antisymm (h.trans ((rank_pSocleAt_eq_zero_iff p hA β).2 hA').le) zero_le)

/-- **The length condition (b) of each part follows from the other premises of the
corollary**: Ulm equality below `ωα` gives 3(b); with `dim P_β(B) ≤ dim P_β(A)` on the window it
gives 1(b); with `dim P_β(B) = dim P_β(A)` on the window it gives 2(b). -/
@[paper_claim "thm:bf-nopara/c14"]
theorem nopara_lengths (α : Ordinal.{0})
    (hulm : ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) :
    ((ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hA ∧ ω * α ≤ ulmLength p hB)) ∧
    ((∀ β, ω * α ≤ β → β < ω * α + ω → Module.rank (ZMod p) (pSocleAt p β (G := B)) ≤
        Module.rank (ZMod p) (pSocleAt p β (G := A))) →
      (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
        (ω * α ≤ ulmLength p hB ∧ min (ulmLength p hB) (ω * α + ω) ≤ ulmLength p hA)) ∧
    ((∀ β, ω * α ≤ β → β < ω * α + ω → Module.rank (ZMod p) (pSocleAt p β (G := B)) =
        Module.rank (ZMod p) (pSocleAt p β (G := A))) →
      (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω) ∨
        (ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB)) := by
  have h3 := lengths_of_ulm_eq_below p hA hB (isSuccPrelimit_base α) hulm
  refine ⟨h3, fun hP ↦ ?_, fun hP ↦ ?_⟩
  · rcases h3 with h | ⟨hbA, hbB⟩
    · exact .inl h
    refine .inr ⟨hbB, le_of_not_gt fun hlt ↦ ?_⟩
    have hle := ulmLength_le_of_rank_le p hA hB _
      (hP _ hbA (hlt.trans_le (min_le_right _ _))) le_rfl
    exact (hlt.trans_le (min_le_left _ _)).not_ge hle
  · rcases h3 with h | ⟨hbA, hbB⟩
    · exact .inl ⟨h.1, h.2.trans_le le_self_add⟩
    by_cases hA' : ulmLength p hA < ω * α + ω
    · have h1 := ulmLength_le_of_rank_le p hA hB _ (hP _ hbA hA').le le_rfl
      have h2 := ulmLength_le_of_rank_le p hB hA _ (hP _ hbB (h1.trans_lt hA')).ge le_rfl
      exact .inl ⟨le_antisymm h2 h1, hA'⟩
    · refine .inr ⟨le_of_not_gt hA', le_of_not_gt fun hB' ↦ hA' ?_⟩
      exact (ulmLength_le_of_rank_le p hB hA _ (hP _ hbB hB').ge le_rfl).trans_lt hB'

/-- In each part, condition (c) is premise (a) of the corollary: for the empty tuples, clause (c)
of each of the paper's three lists (`Statement.PartOneConditions`, `PartTwoConditions`,
`PartThreeConditions`) is `dim f_β(B) = dim f_β(A)` for every `β < ωα`, the corollary's premise
(a). Clause (c) does not mention the tuples, so this is the same condition in all three parts. -/
@[paper_claim "thm:bf-nopara/c09"]
theorem nopara_ulm_clause (α : Ordinal.{0}) :
    (Statement.PartOneConditions p hA hB (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) α →
      ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (Statement.PartTwoConditions p hA hB (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) α →
      ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (Statement.PartThreeConditions p hA hB (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) α →
      ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) :=
  ⟨fun ⟨_, _, hc, _⟩ ↦ hc, fun ⟨_, _, hc, _⟩ ↦ hc, fun ⟨_, _, hc, _⟩ ↦ hc⟩

include hA hB in
/-- **Corollary, part 1.** For countable reduced abelian `p`-groups, `A ≤_{2α+1} B` if and only
if `dim f_β(B) = dim f_β(A)` for every `β < ωα` and `dim P_β(B) ≤ dim P_β(A)` for every
`β ∈ [ωα, ωα + ω)`. -/
@[paper_claim "thm:bf-nopara/c03"]
theorem nopara_odd [Countable A] [Countable B] (α : Ordinal.{0}) :
    BFRel (2 * α + 1) 0 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      (∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
      (∀ β, ω * α ≤ β → β < ω * α + ω → Module.rank (ZMod p) (pSocleAt p β (G := B)) ≤
        Module.rank (ZMod p) (pSocleAt p β (G := A))) := by
  rw [(main_theorem p hA hB α _ _).1]
  refine ⟨fun ⟨g, _, hc, hd, he⟩ ↦ ⟨hc, fun β hb hc' ↦ ?_⟩, fun ⟨hulm, hP⟩ ↦
    ⟨tupleIsoMapElim0, (nopara_lengths p hA hB α hulm).2.1 hP, hulm,
      fun β hb hc hs hβ ↦ (nopara_room_clauses p _ β hs hβ).1.2 (hP β hb hc),
      fun x ↦ (nopara_heights p tupleIsoMapElim0 α x).1⟩⟩
  obtain ⟨hs, hβ⟩ := Statement.odd_jump_map_defined p g he hc'
  exact (nopara_room_clauses p g β hs hβ).1.1 (hd β hb hc' hs hβ)

include hA hB in
/-- **Corollary, part 2.** For countable reduced abelian `p`-groups, `A ≤_{2α+2} B` if and only
if `dim f_β(B) = dim f_β(A)` for every `β < ωα`, and `dim f_β(B) ≤ dim f_β(A)` and
`dim P_β(B) = dim P_β(A)` for every `β ∈ [ωα, ωα + ω)`. -/
@[paper_claim "thm:bf-nopara/c04"]
theorem nopara_even [Countable A] [Countable B] (α : Ordinal.{0}) :
    BFRel (2 * α + 2) 0 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      (∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
      (∀ β, ω * α ≤ β → β < ω * α + ω →
        ulmInvariant p β (G := B) ≤ ulmInvariant p β (G := A) ∧
        Module.rank (ZMod p) (pSocleAt p β (G := B)) =
          Module.rank (ZMod p) (pSocleAt p β (G := A))) := by
  rw [(main_theorem p hA hB α _ _).2.1]
  have hhill := nopara_hill (A := A) (B := B) p
  have hroom := nopara_room (A := A) (B := B) p
  refine ⟨fun ⟨_, _, hc, hd, _⟩ ↦ ⟨hc, fun β hb hc' ↦ ⟨?_, ?_⟩⟩, fun ⟨hulm, hW⟩ ↦ ?_⟩
  · simpa only [(hhill β).1, (hhill β).2] using (hd β hb hc').1
  · simpa only [(hroom β).1, (hroom β).2] using (hd β hb hc').2
  refine ⟨tupleIsoMapElim0, (nopara_lengths p hA hB α hulm).2.2 fun β hb hc ↦ (hW β hb hc).2,
    hulm, fun β hb hc ↦ ⟨?_, ?_⟩, fun x ↦ (nopara_heights p tupleIsoMapElim0 α x).2.1⟩
  · rw [(hhill β).1, (hhill β).2]
    exact (hW β hb hc).1
  · rw [(hroom β).1, (hroom β).2]
    exact (hW β hb hc).2

include hA hB in
/-- **Corollary, part 3.** For countable reduced abelian `p`-groups and `α` a limit or zero,
`A ≤_α B` if and only if `dim f_β(B) = dim f_β(A)` for every `β < ωα`. -/
@[paper_claim "thm:bf-nopara/c05"]
theorem nopara_limit [Countable A] [Countable B] (α : Ordinal.{0})
    (hα : Order.IsSuccLimit α ∨ α = 0) :
    BFRel α 0 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  rw [(main_theorem p hA hB α _ _).2.2 hα]
  exact ⟨fun ⟨_, _, hc, _⟩ ↦ hc, fun hulm ↦ ⟨tupleIsoMapElim0,
    (nopara_lengths p hA hB α hulm).1, hulm, fun x ↦ (nopara_heights p tupleIsoMapElim0 α x).2.2⟩⟩

end Corollary

end RAPs.Paper.BF.EvenNecessity
