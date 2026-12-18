/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenFiniteExtension
import RAPs.BackForth.LimitRestriction
import RAPs.BackForth.Necessity
import RAPs.BackForth.OddFiniteExtension

/-!
# The algebraic characterization of the back-and-forth relations

This file states and proves the main theorem. Let `G` and `H` be countable reduced abelian
`p`-groups, `ā` and `b̄` tuples of the same length in `G` and `H`, and `α` a countable ordinal.
Then:

* `(G, ā) ≤_{2α+1} (H, b̄)` iff the odd condition `AlgBFOddCond α` holds (`bf_odd_iff_algebraic`);
* `(G, ā) ≤_{2α+2} (H, b̄)` iff the even condition `AlgBFEvenCond α` holds
  (`bf_even_iff_algebraic`);
* if `α` is a limit or zero, `(G, ā) ≤_α (H, b̄)` iff the condition `AlgBFLimitCond α` holds
  (`bf_limit_iff_algebraic`).

Since every ordinal is `0`, a limit, `2α + 1` or `2α + 2`, this describes `≤_γ` at every rank.
The conditions are stated in `RAPs.BackForth.Algebraic`.

Necessity (relation implies condition) is proved in `RAPs.BackForth.Necessity`. Sufficiency is one
induction on the rank `γ`, uniform in the groups and tuples, which is assembled here. To show
`(G, ā) ≤_{2α+1} (H, b̄)`, a challenge `d̄` in `H` must be answered by some `c̄` in `G` with
`(H, b̄d̄) ≤_{2α} (G, āc̄)`; the answer is constructed so that the swapped pair satisfies the
strong even condition at `δ` when `α = δ + 1`, or the condition at limits and zero at `α` when `α`
is a limit (where `2α = α`), and the induction hypothesis turns that condition into the relation.
At `α = 0` the answer is constructed directly. The construction splits into the bounded case `λ_G < ω·α + ω` and the long case
`λ_G ≥ ω·α + ω`; it is carried out in `RAPs.BackForth.OddFiniteExtension` and the files it
imports. The even case at `α` reduces to the odd case at the same `α` with the groups swapped
(`RAPs.BackForth.EvenFiniteExtension`), and the limit case to all lower ranks
(`RAPs.BackForth.LimitRestriction`). Sufficiency is proved for the strong even condition
`AlgBFEvenStrongCond` as well (`bf_even_of_strong_algebraic`); its converse fails.

## Main definitions

* `AlgBFOddSufficiencyAt`, `AlgBFEvenStrongSufficiencyAt`, `AlgBFLimitSufficiencyAt`: the
  sufficiency claim at one parameter, uniformly in all countable groups and tuples.
* `AlgBFSufficiencyAtRank`, `AlgBFNecessityAtRank`, `AlgBFCharacterizationAtRank`: the claims
  for the conditions whose relation has rank `γ`, indexed by the rank itself so that the
  induction runs over `γ`.

## Main statements

* `bf_odd_iff_algebraic`, `bf_even_iff_algebraic`, `bf_limit_iff_algebraic`: the main theorem.
* `algBFCharacterizationAtRank`: the three statements at a fixed rank.
* `algBFSufficiencyAtRank`: the sufficiency induction.
* `algBFNecessityAtRank`: necessity at every rank.
* `bf_even_of_strong_algebraic`: the strong even condition is sufficient.
* `bf_one_iff_algebraic_odd_zero`: the case `γ = 1`.

## References

* R. Alvir, B. F. Csima and L. MacLean, *Scott complexity of reduced abelian `p`-groups*,
  Ann. Pure Appl. Logic 177 (2026).
* E. J. Barker, *Back and forth relations for reduced abelian `p`-groups*, Ann. Pure Appl.
  Logic 75 (1995), 223–249.
-/

open Ordinal Cardinal
open AlgebraicBFConditions

universe u

variable (p : ℕ) [Fact p.Prime]

/-! ### Sufficiency

The three sufficiency statements are proved together, by one induction on the rank of the
relation. The predicates below name the statement at one parameter. -/

/-- Odd sufficiency at `α`: for all countable reduced abelian `p`-groups `G`, `H` and tuples
`ā`, `b̄` of any common length, the odd condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. -/
def AlgBFOddSufficiencyAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    AlgBFOddCond p hG hH α a b → BFRel (2 * α + 1) n a b

/-- Even sufficiency at `α`, for the strong even condition: for all countable reduced abelian
`p`-groups and tuples, `AlgBFEvenStrongCond α` implies `(G, ā) ≤_{2α+2} (H, b̄)`. -/
def AlgBFEvenStrongSufficiencyAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    AlgBFEvenStrongCond p hG hH α a b → BFRel (2 * α + 2) n a b

/-- Sufficiency at limits and zero: if `α` is a limit or zero, then for all countable reduced
abelian `p`-groups and tuples, `AlgBFLimitCond α` implies `(G, ā) ≤_α (H, b̄)`. -/
def AlgBFLimitSufficiencyAt (α : Ordinal.{0}) : Prop :=
  (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      [Countable G] [Countable H]
      (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      AlgBFLimitCond p hG hH α a b → BFRel α n a b

/-- The three sufficiency statements at the same parameter `α` (ranks `2α + 1`, `2α + 2`, `α`). -/
structure AlgBFSufficiencyAt (α : Ordinal.{0}) : Prop where
  odd : AlgBFOddSufficiencyAt.{u} p α
  even : AlgBFEvenStrongSufficiencyAt.{u} p α
  limit : AlgBFLimitSufficiencyAt.{u} p α

/-- Odd sufficiency at `α` implies even sufficiency at `α`: the even case answers a challenge at
rank `2α + 2` by an answer satisfying the odd condition at `α` for the swapped groups. -/
theorem AlgBFEvenStrongSufficiencyAt.of_odd
    {α : Ordinal.{0}} (hOdd : AlgBFOddSufficiencyAt.{u} p α) :
    AlgBFEvenStrongSufficiencyAt.{u} p α := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩
  exact bf_even_of_strongEvenData_of_oddSufficiency p hG hH C (hOdd hH hG)

/-- Sufficiency at rank zero, from `bf_limit_iff_algebraic_zero`. -/
theorem AlgBFLimitSufficiencyAt.zero : AlgBFLimitSufficiencyAt.{u} p 0 :=
  fun _ _ _ _ _ _ _ hG hH _ a b ↦ (bf_limit_iff_algebraic_zero p hG hH a b).2

/-- At a nonzero limit `α`, sufficiency follows from sufficiency at all lower ranks.

The condition at `α` restricts to the condition at every limit `β < α`, and to the strong even
condition at every `δ` with `2δ + 1 < α`; the strong even condition in turn yields the odd
condition at `δ`. -/
theorem AlgBFLimitSufficiencyAt.of_lower
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hOdd : ∀ δ : Ordinal.{0}, 2 * δ + 1 < α →
      AlgBFOddSufficiencyAt.{u} p δ)
    (hEven : ∀ δ : Ordinal.{0}, 2 * δ + 2 < α →
      AlgBFEvenStrongSufficiencyAt.{u} p δ)
    (hLimit : ∀ β : Ordinal.{0}, β < α →
      AlgBFLimitSufficiencyAt.{u} p β) :
    AlgBFLimitSufficiencyAt.{u} p α := by
  rintro - G H _ _ _ _ hG hH n a b ⟨C⟩
  rw [bfRel_limit α hα]
  intro β hβα
  rcases Ordinal.zero_odd_even_limit_cases β with rfl | ⟨δ, rfl⟩ | ⟨δ, rfl⟩ | hlimit
  · exact AlgBFLimitSufficiencyAt.zero p (.inr rfl) hG hH a b
      ⟨C.restrict p hG hH (zero_le (a := α))⟩
  · exact hOdd δ hβα hG hH a b ⟨(C.toEvenStrong p hG hH
      ((Ordinal.succ_le_two_mul_add_one δ).trans hβα.le)).toOddData p hG hH⟩
  · exact hEven δ hβα hG hH a b ⟨C.toEvenStrong p hG hH ((Ordinal.succ_le_two_mul_add_one δ).trans
      (((add_lt_add_iff_left _).2 _root_.one_lt_two).trans hβα).le)⟩
  · exact hLimit β hβα (.inl hlimit) hG hH a b ⟨C.restrict p hG hH hβα.le⟩

/-- Odd sufficiency at `α` in the bounded case `λ_G < ω·α + ω`. With the length clause, this
covers `λ_G = λ_H < ω·α` and `ω·α ≤ λ_H ≤ λ_G < ω·α + ω`. -/
def AlgBFOddBoundedSufficiencyAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    AlgBFOddCond p hG hH α a b →
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω →
      BFRel (2 * α + 1) n a b

/-- The bounded odd case at `α = 0`, by the direct construction at rank one. -/
theorem AlgBFOddBoundedSufficiencyAt.zero :
    AlgBFOddBoundedSufficiencyAt.{u} p 0 := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hGcap
  simpa using bf_one_of_oddData_of_boundedTarget p hG hH C (by simpa using hGcap)

/-- The bounded odd case at `δ + 1` follows from even sufficiency at `δ`. -/
theorem AlgBFOddBoundedSufficiencyAt.succ_of_even
    {δ : Ordinal.{0}} (hEven : AlgBFEvenStrongSufficiencyAt.{u} p δ) :
    AlgBFOddBoundedSufficiencyAt.{u} p (Order.succ δ) := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hGcap
  exact bf_odd_succ_of_oddData_of_boundedTarget_of_evenSufficiency p hG hH C hGcap (hEven hH hG)

/-- The bounded odd case at a limit `α` follows from sufficiency at the limit rank
`α = 2 * α`, the rank just below `2 * α + 1`. -/
theorem AlgBFOddBoundedSufficiencyAt.limit_of_limit
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hLimit : AlgBFLimitSufficiencyAt.{u} p α) :
    AlgBFOddBoundedSufficiencyAt.{u} p α := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hGcap
  exact bf_odd_limit_of_oddData_of_boundedTarget_of_limitSufficiency p hG hH hα C hGcap
    (hLimit (.inl hα) hH hG)

/-- The bounded odd case at `α`, from the cases `α = 0`, `α` a successor, `α` a limit. -/
theorem AlgBFOddBoundedSufficiencyAt.of_parameter_cases
    {α : Ordinal.{0}}
    (hSucc : ∀ δ : Ordinal.{0}, α = Order.succ δ →
      AlgBFEvenStrongSufficiencyAt.{u} p δ)
    (hLimit : Order.IsSuccLimit α →
      AlgBFLimitSufficiencyAt.{u} p α) :
    AlgBFOddBoundedSufficiencyAt.{u} p α := by
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hzero | ⟨δ, rfl⟩ | hlimit
  · obtain rfl : α = 0 := hzero.eq_bot
    exact AlgBFOddBoundedSufficiencyAt.zero p
  · exact AlgBFOddBoundedSufficiencyAt.succ_of_even p (hSucc δ rfl)
  · exact AlgBFOddBoundedSufficiencyAt.limit_of_limit p hlimit (hLimit hlimit)

/-- Odd sufficiency at `α` in the long case `λ_G ≥ ω·α + ω`. -/
def AlgBFOddLongSufficiencyAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    AlgBFOddCond p hG hH α a b →
      ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) →
      BFRel (2 * α + 1) n a b

/-- The long odd case at `α = 0`, by the direct construction at rank one. -/
theorem AlgBFOddLongSufficiencyAt.zero :
    AlgBFOddLongSufficiencyAt.{u} p 0 := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hlong
  simpa using bf_one_of_oddData_of_longTarget p hG hH C (by simpa using hlong)

/-- The long odd case at `δ + 1` follows from even sufficiency at `δ`: the answer to a challenge
is built so that the swapped pair satisfies the strong even condition at `δ`. -/
theorem AlgBFOddLongSufficiencyAt.succ_of_even
    {δ : Ordinal.{0}} (hEven : AlgBFEvenStrongSufficiencyAt.{u} p δ) :
    AlgBFOddLongSufficiencyAt.{u} p (Order.succ δ) := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hlong
  exact bf_odd_succ_of_oddData_of_longTarget_of_evenSufficiency p hG hH C hlong (hEven hH hG)

/-- The long odd case at a limit `α` follows from sufficiency at the rank `α = 2 * α`: the answer
to a challenge is built so that the swapped pair satisfies the condition at limits at `α`. -/
theorem AlgBFOddLongSufficiencyAt.limit_of_limit
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hLimit : AlgBFLimitSufficiencyAt.{u} p α) :
    AlgBFOddLongSufficiencyAt.{u} p α := by
  rintro G H _ _ _ _ hG hH n a b ⟨C⟩ hlong
  exact bf_odd_limit_of_oddData_of_longTarget_of_limitSufficiency p hG hH hα C hlong
    (hLimit (.inl hα) hH hG)

/-- The long odd case at `α`, from the cases `α = 0`, `α` a successor, `α` a limit. -/
theorem AlgBFOddLongSufficiencyAt.of_parameter_cases
    {α : Ordinal.{0}}
    (hSucc : ∀ δ : Ordinal.{0}, α = Order.succ δ →
      AlgBFEvenStrongSufficiencyAt.{u} p δ)
    (hLimit : Order.IsSuccLimit α →
      AlgBFLimitSufficiencyAt.{u} p α) :
    AlgBFOddLongSufficiencyAt.{u} p α := by
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hzero | ⟨δ, rfl⟩ | hlimit
  · obtain rfl : α = 0 := hzero.eq_bot
    exact AlgBFOddLongSufficiencyAt.zero p
  · exact AlgBFOddLongSufficiencyAt.succ_of_even p (hSucc δ rfl)
  · exact AlgBFOddLongSufficiencyAt.limit_of_limit p hlimit (hLimit hlimit)

/-- The bounded and long cases together give odd sufficiency at `α`. -/
theorem AlgBFOddSufficiencyAt.of_bounded_and_long
    {α : Ordinal.{0}}
    (hBounded : AlgBFOddBoundedSufficiencyAt.{u} p α)
    (hLong : AlgBFOddLongSufficiencyAt.{u} p α) :
    AlgBFOddSufficiencyAt.{u} p α := by
  intro G H _ _ _ _ hG hH n a b hOdd
  obtain h | h := lt_or_ge (ulmLength p (G := G) hG : Ordinal.{0}) (ω * α + ω)
  exacts [hBounded hG hH a b hOdd h, hLong hG hH a b hOdd h]

/-- The sufficiency claims for the relation of rank `γ`: odd sufficiency at `α` if
`γ = 2α + 1`, even sufficiency at `α` if `γ = 2α + 2`, and sufficiency at limits and zero at `γ`.
At a given `γ` at most one field has content. Indexing by the rank lets one well-founded induction
on `γ` reach each case's predecessor. -/
structure AlgBFSufficiencyAtRank (γ : Ordinal.{0}) : Prop where
  odd : ∀ α : Ordinal.{0}, γ = 2 * α + 1 →
    AlgBFOddSufficiencyAt.{u} p α
  even : ∀ α : Ordinal.{0}, γ = 2 * α + 2 →
    AlgBFEvenStrongSufficiencyAt.{u} p α
  limit : AlgBFLimitSufficiencyAt.{u} p γ

private theorem algBFSufficiencyAtRank_aux
    (hLong : ∀ α : Ordinal.{0},
      (∀ δ : Ordinal.{0}, α = Order.succ δ → AlgBFEvenStrongSufficiencyAt.{u} p δ) →
      (Order.IsSuccLimit α → AlgBFLimitSufficiencyAt.{u} p α) →
      AlgBFOddLongSufficiencyAt.{u} p α)
    (γ : Ordinal.{0}) : AlgBFSufficiencyAtRank.{u} p γ := by
  induction γ using Ordinal.lt_wf.induction with | _ γ ih
  refine ⟨?_, ?_, ?_⟩
  · intro α hγα
    have hSucc (δ : Ordinal.{0}) (hδ : α = Order.succ δ) :
        AlgBFEvenStrongSufficiencyAt.{u} p δ := by
      refine (ih (2 * δ + 2) ?_).even δ rfl
      rw [hγα, hδ, Ordinal.mul_succ]
      exact lt_add_one _
    have hLimit (_ : Order.IsSuccLimit α) : AlgBFLimitSufficiencyAt.{u} p α :=
      (ih α (hγα ▸ (Order.lt_succ α).trans_le (Ordinal.succ_le_two_mul_add_one α))).limit
    exact @AlgBFOddSufficiencyAt.of_bounded_and_long p _ α
      (AlgBFOddBoundedSufficiencyAt.of_parameter_cases p hSucc hLimit) (hLong α hSucc hLimit)
  · intro α hγα
    exact AlgBFEvenStrongSufficiencyAt.of_odd p
      ((ih _ (hγα ▸ (add_lt_add_iff_left _).2 _root_.one_lt_two)).odd α rfl)
  · rintro (hγ | rfl)
    · exact AlgBFLimitSufficiencyAt.of_lower p hγ (fun δ hδ ↦ (ih _ hδ).odd δ rfl)
        (fun δ hδ ↦ (ih _ hδ).even δ rfl) (fun β hβ ↦ (ih β hβ).limit) (.inl hγ)
    · exact AlgBFLimitSufficiencyAt.zero p (.inr rfl)

/-- **The sufficiency induction, given the long odd case.** If the long odd case holds at every
parameter, all sufficiency claims hold at every rank `γ`. The induction on `γ` uses:

* odd at `0`: the direct construction at rank one;
* odd at `δ + 1`: even at `δ`, rank `2δ + 2`;
* odd at a limit `α`: limits at `α = 2α`;
* even at `α`: odd at `α`, rank `2α + 1`;
* limit at `γ`: the claims at every rank `β < γ`.
-/
theorem algBFSufficiencyAtRank_of_oddLong
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (γ : Ordinal.{0}) : AlgBFSufficiencyAtRank.{u} p γ :=
  algBFSufficiencyAtRank_aux p (fun α _ _ ↦ hLong α) γ

/-- Odd sufficiency at every `α`, given the long odd case at every parameter. -/
theorem algBFOddSufficiencyAt_of_oddLong
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (α : Ordinal.{0}) : AlgBFOddSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank_of_oddLong p hLong (2 * α + 1)).odd α rfl

/-- Even sufficiency at every `α`, given the long odd case at every parameter. -/
theorem algBFEvenStrongSufficiencyAt_of_oddLong
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (α : Ordinal.{0}) : AlgBFEvenStrongSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank_of_oddLong p hLong (2 * α + 2)).even α rfl

/-- Sufficiency at limits and zero, given the long odd case at every parameter. -/
theorem algBFLimitSufficiencyAt_of_oddLong
    (hLong : ∀ α : Ordinal.{0}, AlgBFOddLongSufficiencyAt.{u} p α)
    (α : Ordinal.{0}) : AlgBFLimitSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank_of_oddLong p hLong α).limit

/-- **Sufficiency at every rank.** For every `γ`, each algebraic condition whose relation has
rank `γ` implies that relation. This is `algBFSufficiencyAtRank_of_oddLong` with the long odd
case proved. -/
theorem algBFSufficiencyAtRank
    (γ : Ordinal.{0}) : AlgBFSufficiencyAtRank.{u} p γ :=
  algBFSufficiencyAtRank_aux p (fun _ ↦ AlgBFOddLongSufficiencyAt.of_parameter_cases p) γ

/-- **Sufficiency of the odd condition.** `AlgBFOddCond α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. -/
theorem algBFOddSufficiencyAt
    (α : Ordinal.{0}) : AlgBFOddSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank p (2 * α + 1)).odd α rfl

/-- **Sufficiency of the strong even condition.** `AlgBFEvenStrongCond α` implies
`(G, ā) ≤_{2α+2} (H, b̄)`. -/
theorem algBFEvenStrongSufficiencyAt
    (α : Ordinal.{0}) : AlgBFEvenStrongSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank p (2 * α + 2)).even α rfl

/-- **Sufficiency at limits and zero.** For `α` a limit or zero, `AlgBFLimitCond α` implies
`(G, ā) ≤_α (H, b̄)`. -/
theorem algBFLimitSufficiencyAt
    (α : Ordinal.{0}) : AlgBFLimitSufficiencyAt.{u} p α :=
  (algBFSufficiencyAtRank p α).limit

/-! ### Necessity

Necessity is indexed by the rank in the same way as sufficiency: the odd condition at `α` belongs
to rank `2α + 1`, the even condition at `α` to rank `2α + 2`, and the condition at limits and zero
at `α` to rank `α`. The even condition here is `AlgBFEvenCond`. -/

/-- Odd necessity at `α`: for all countable reduced abelian `p`-groups and tuples,
`(G, ā) ≤_{2α+1} (H, b̄)` implies the odd condition at `α`. -/
def AlgBFOddNecessityAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    BFRel (2 * α + 1) n a b → AlgBFOddCond p hG hH α a b

/-- Even necessity at `α`: `(G, ā) ≤_{2α+2} (H, b̄)` implies the even condition at `α`. -/
def AlgBFEvenNecessityAt (α : Ordinal.{0}) : Prop :=
  ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H),
    BFRel (2 * α + 2) n a b → AlgBFEvenCond p hG hH α a b

/-- Necessity at limits and zero: if `α` is a limit or zero, `(G, ā) ≤_α (H, b̄)` implies
`AlgBFLimitCond α`. -/
def AlgBFLimitNecessityAt (α : Ordinal.{0}) : Prop :=
  (Order.IsSuccLimit α ∨ α = 0) →
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      [Countable G] [Countable H]
      (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      BFRel α n a b → AlgBFLimitCond p hG hH α a b

/-- The necessity claims for the relation of rank `γ`, indexed as in `AlgBFSufficiencyAtRank`;
at a given `γ` at most one field has content. -/
structure AlgBFNecessityAtRank (γ : Ordinal.{0}) : Prop where
  odd : ∀ α : Ordinal.{0}, γ = 2 * α + 1 →
    AlgBFOddNecessityAt.{u} p α
  even : ∀ α : Ordinal.{0}, γ = 2 * α + 2 →
    AlgBFEvenNecessityAt.{u} p α
  limit : AlgBFLimitNecessityAt.{u} p γ

/-- **Necessity at every rank.** For every `γ`, the relation of rank `γ` implies the algebraic
condition belonging to it. -/
theorem algBFNecessityAtRank (γ : Ordinal.{0}) :
    AlgBFNecessityAtRank.{u} p γ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro α rfl G H _ _ _ _ hG hH n a b
    exact AlgBFNecessity.odd_necessity_of_bfRel p hG hH
  · rintro α rfl G H _ _ _ _ hG hH n a b
    exact AlgBFNecessity.even_necessity_of_bfRel p hG hH
  · rintro (hlimit | rfl) G H _ _ _ _ hG hH n a b
    · exact AlgBFNecessity.limit_necessity_of_bfRel p hG hH hlimit
    · exact (bf_limit_iff_algebraic_zero p hG hH a b).mp

/-- **The case `γ = 1`.** `(G, ā) ≤_1 (H, b̄)` iff the odd condition at `α = 0` holds. -/
theorem bf_one_iff_algebraic_odd_zero
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    BFRel 1 n a b ↔ AlgBFOddCond p hG hH 0 a b :=
  ⟨AlgBFNecessity.odd_zero_necessity_of_bfRel_one p hG hH,
    fun h ↦ by simpa using algBFOddSufficiencyAt p 0 hG hH a b h⟩

section FiniteOddBaseCharacterization

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable [Fintype G] [Fintype H]
variable {n : ℕ}

/-- The case `γ = 1` for finite groups, with necessity proved by the argument for finite groups
(`AlgBFNecessity.odd_zero_necessity_of_finite_bfRel_one`). -/
theorem bf_one_iff_algebraic_odd_zero_finite
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel 1 n a b ↔ AlgBFOddCond p hG hH 0 a b :=
  ⟨AlgBFNecessity.odd_zero_necessity_of_finite_bfRel_one p hG hH,
    fun h ↦ by simpa using algBFOddSufficiencyAt p 0 hG hH a b h⟩

end FiniteOddBaseCharacterization

section MainCharacterization

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}
variable [Countable G] [Countable H]

/-- **Characterization of `≤_{2α+1}`.** Let `G`, `H` be countable reduced abelian `p`-groups and
`ā`, `b̄` tuples of the same length. Then `(G, ā) ≤_{2α+1} (H, b̄)` iff `bᵢ ↦ aᵢ` extends to an
isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` such that (b) `λ_G = λ_H < ω·α`, or `λ_H ≥ ω·α` and
`λ_G ≥ min {λ_H, ω·α + ω}`; (c) `f_β(H) = f_β(G)` for `β < ω·α`;
(d) `dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)` for `β ∈ [ω·α, ω·α + ω)`; and
(e) every `x ∈ ⟨b̄⟩` has `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and
`h(g x) ≥ min {h(x), ω·α + ω}`. -/
theorem bf_odd_iff_algebraic
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    BFRel (2 * α + 1) n a b ↔
      AlgBFOddCond p hG hH α a b :=
  ⟨AlgBFNecessity.odd_necessity_of_bfRel p hG hH, algBFOddSufficiencyAt p α hG hH a b⟩

/-- **Characterization of `≤_{2α+2}`.** Let `G`, `H` be countable reduced abelian `p`-groups and
`ā`, `b̄` tuples of the same length. Then `(G, ā) ≤_{2α+2} (H, b̄)` iff `bᵢ ↦ aᵢ` extends to an
isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` such that (b) `λ_G = λ_H < ω·α + ω`, or `λ_G, λ_H ≥ ω·α + ω`;
(c) `f_β(H) = f_β(G)` for `β < ω·α`; (d) `f_β(H, ⟨b̄⟩) ≤ f_β(G, ⟨ā⟩)` and
`dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` for `β ∈ [ω·α, ω·α + ω)`; and (e) every `x ∈ ⟨b̄⟩` has
`h(x) = h(g x) < ω·α + ω`, or `h(x), h(g x) ≥ ω·α + ω`. -/
theorem bf_even_iff_algebraic
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    BFRel (2 * α + 2) n a b ↔
      AlgBFEvenCond p hG hH α a b :=
  ⟨AlgBFNecessity.even_necessity_of_bfRel p hG hH, fun ⟨C⟩ ↦
    bf_even_of_evenData_of_oddSufficiency p hG hH C (algBFOddSufficiencyAt p α hH hG)⟩

/-- The strong even condition `AlgBFEvenStrongCond α` implies `(G, ā) ≤_{2α+2} (H, b̄)`.

The converse fails: with empty tuples, `H = ⊕_ℕ ℤ/p²` and `G = H ⊕ ℤ/p` satisfy `G ≤_2 H`, but
the Ulm invariant at height `0` is `1` for `G` and `0` for `H`, so the marked-graded clause of the
strong condition fails. -/
theorem bf_even_of_strong_algebraic
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    AlgBFEvenStrongCond p hG hH α a b →
      BFRel (2 * α + 2) n a b :=
  algBFEvenStrongSufficiencyAt p α hG hH a b

/-- **Characterization of `≤_α` for `α` a limit or zero.** Let `G`, `H` be countable reduced
abelian `p`-groups and `ā`, `b̄` tuples of the same length. If `α` is a limit or zero, then
`(G, ā) ≤_α (H, b̄)` iff `bᵢ ↦ aᵢ` extends to an isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` such that
(b) `λ_G = λ_H < ω·α`, or `λ_G, λ_H ≥ ω·α`; (c) `f_β(H) = f_β(G)` for `β < ω·α`; and
(d) every `x ∈ ⟨b̄⟩` has `h(x) = h(g x) < ω·α`, or `h(x), h(g x) ≥ ω·α`. -/
theorem bf_limit_iff_algebraic
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (hα : Order.IsSuccLimit α ∨ α = 0)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel α n a b ↔
      AlgBFLimitCond p hG hH α a b :=
  ⟨(algBFNecessityAtRank p α).limit hα hG hH a b, algBFLimitSufficiencyAt p α hα hG hH a b⟩

/-- The characterizations of the relation of rank `γ`: by the odd condition at `α` if
`γ = 2α + 1`, by the even condition at `α` if `γ = 2α + 2`, and by the condition at limits and zero
if `γ` is a limit or zero. At a given `γ` at most one field has content. -/
structure AlgBFCharacterizationAtRank (γ : Ordinal.{0}) : Prop where
  odd : ∀ α : Ordinal.{0}, γ = 2 * α + 1 →
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      [Countable G] [Countable H]
      (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      BFRel γ n a b ↔ AlgBFOddCond p hG hH α a b
  even : ∀ α : Ordinal.{0}, γ = 2 * α + 2 →
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      [Countable G] [Countable H]
      (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      BFRel γ n a b ↔ AlgBFEvenCond p hG hH α a b
  limit : (Order.IsSuccLimit γ ∨ γ = 0) →
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      [Countable G] [Countable H]
      (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      BFRel γ n a b ↔ AlgBFLimitCond p hG hH γ a b

/-- **The main theorem at a fixed rank.** For every `γ`, `≤_γ` is characterized by the algebraic
condition belonging to `γ`. -/
theorem algBFCharacterizationAtRank (γ : Ordinal.{0}) :
    AlgBFCharacterizationAtRank.{u} p γ := by
  refine ⟨?_, ?_, fun hγ _ _ _ _ _ _ hG hH _ a b ↦ bf_limit_iff_algebraic p hG hH γ hγ a b⟩
  · rintro α rfl G H _ _ _ _ hG hH n a b
    exact bf_odd_iff_algebraic p hG hH α a b
  · rintro α rfl G H _ _ _ _ hG hH n a b
    exact bf_even_iff_algebraic p hG hH α a b

end MainCharacterization
