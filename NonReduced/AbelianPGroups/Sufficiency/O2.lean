/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.O2.Loop
import AbelianPGroups.Sufficiency.Statements
import AbelianPGroups.Structure.FactS

/-!
# Theorem O2: the odd level in case (O2)

[BF, Theorem 6.2], the part of its proof in case (O2) of Lemma 6.1;
[M], Section 5, the odd middle case. The statement is
`AbelianPGroups.Sufficiency.TheoremO2` (`Sufficiency/Statements.lean`).

## Proof plan (the steps, and the lemma each step uses)

Fix `α`, `θ = ω * α`, `δ = θ + ω`, the pair `(ā, b̄)` with the clauses of part 1, and
`θ ≤ λ_A < δ`. Write `g : ⟨b̄⟩ → ⟨ā⟩`. For `BFRel (2α + 1) a b` it suffices
(`bfRel_add_one_iff`) to answer every challenge `d̄ ∈ B` by some `c̄ ∈ A` with
`(B, b̄d̄) ≤_{2α} (A, āc̄)`.

0. `⋆`: `g` respects `I(θ, δ)`, from clause 1(e) (`O2.respectsI_of_oddCore`, in
   `LemmaM/Main.lean`).
1. **Step 1** (`O2.exists_realization`, files `O2/Setup.lean`, `O2/Step1.lean`): the order-`p`
   elements of `D_hi = ⟨b̄⟩ + (⟨b̄d̄⟩ ∩ B_θ)` are matched all at once.
   * the space `V = sB / ⟨b̄⟩` and the reach filtration `W_β` (`O2.sB`, `O2.reach`,
     `O2.levelSub` in `Invariants/Lemmas.lean`, `O2.le_reach_iff`); a compatible basis
     (`Classical.FilteredBasis.exists_basis_compatibleWithReach_of_height`);
   * roots not lowering heights, with the "root in `D`" branch (`O2.exists_root_ulmHeight_le`,
     in `LemmaM/Adjoin.lean`);
   * the demand `dim T_β ≤ dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β` (`O2.fpDim_stSub_le`, through
     `fpDim_add_fpDim` and the kernel term `tupleJumpKerDim`), clause 1(d), and the supply
     `dim R_β(A, ⟨ā⟩) ≤ dim Z_β` (`O2.fpDim_le_rank_levelSub`, in `Invariants/Lemmas.lean`),
     read at `β' = min β λ_A` ("truncated reach", on the target side);
   * affine Height-Rado
     (`Classical.HeightRado.hasInjectiveRealization_affineAccess_of_rank_reach_budget`);
   * the extended pair: isomorphism, `⋆`, cover of `(⟨b̄d̄⟩ ∩ B_θ)[p]` (`O2.Realization.qfEquiv`,
     `.respectsI`, `.cover_mem`, file `O2/Extend.lean`).
2. **Steps 2 and 3**, one loop (`LemmaM.exists_extension`, `O2.LoopInv.snoc`, file
   `O2/Loop.lean`): an adjoined `x` proper with respect to the current domain has
   * `h(x) < θ`: [M] Lemma 3.12 (`exists_isProper_root`, clause 1(c)) and Lemma 3.13 (1)
     (`adjoin_of_isProper`);
   * `h(x) ≥ θ` (possibly `⊤`): a root with `h(w) ≥ h(x)` (`O2.exists_root_ulmHeight_le`, in
     `D_A` above `λ_A`), injective because the order-`p` part was matched in Step 1; [M]
     Lemma 3.13 (2) (`adjoin_of_le`).
   The answer `c̄` is read off by `LemmaM.exists_answer`; `b̄d̄ ↦ āc̄` is an isomorphism, height
   preserving below `θ` (`O2.exists_answer_htPresBelow`).
3. **End**: Lemma M at level `2α` for the swapped pair `(B, A)`: (M0) at `α = 0`, (M2) at `γ'` for
   `α = γ' + 1`, (M3) at a limit `α` (`LemmaM.m1At_and_m2At_and_m3At`). Its rooms below `θ`:
   `Room(A, θ)` from `θ ≤ λ_A` ([M] Prop. 3.4, `socleDim_eq_aleph0_of_add_omega0_le`, which uses
   Zippin (b)), and `Room(B, θ)` from (b*). Ulm equality below `θ` is clause 1(c).

## Hypotheses that are not used

Of the case hypotheses of `TheoremO2`, only `θ ≤ λ_A < θ + ω` is used: `¬Room(A, θ + ω)` and
`θ ≤ λ_B < θ + ω` are not needed by this proof (the room clause 1(d) does the work at every level
of the window, finite or not). `α < ω₁` and countability of `B` are not used; countability of `A`
is used only for `Room(A, θ)`. `theoremO2_window` is the theorem without these five hypotheses;
`theoremO2` is derived from it.

## Classical input

`theoremO2` takes Zippin's theorem (b) (`Targets.ZippinB`) as a hypothesis, for `Room(A, θ)` only.
-/

universe u

open Ordinal Cardinal Order

namespace AbelianPGroups.Sufficiency

/-- **Theorem O2 in window form**. The proof of `theoremO2` with the five
hypotheses it does not use removed: `α < ω₁`, `[Countable B]`, `¬Room(A, θ + ω)`, `θ ≤ λ_B` and
`λ_B < θ + ω`. What remains is part 1's clauses (`OddClauses`) and `θ ≤ λ_A < θ + ω`, with
`θ = ω * α`. Countability of `A` and Zippin (b) are used only for `Room(A, θ)`.

So the argument covers every pair in case (O2) of Lemma 6.1 and also the part of case (L) with
`θ ≤ λ_A < θ + ω` (there `λ_B` may be `≥ θ + ω`); the truncation of [BF] at `μ = max λ_A λ_B` is not
needed, the reach being read on the A side at `λ_A` (`O2.exists_answer_htPresBelow`). -/
theorem theoremO2_window {p : ℕ} [Fact p.Prime] (hZ : Targets.ZippinB.{u} p)
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    [Countable A] (α : Ordinal.{u}) {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (hc : OddClauses p α a b) (hθA : ω * α ≤ reducedLength p A)
    (hlA : reducedLength p A < ω * α + ω) : BFRel (2 * α + 1) a b := by
  have hroomA : Room p A (ω * α) := fun β hβ =>
    socleDim_eq_aleph0_of_add_omega0_le hZ ((add_omega0_le_omega0_mul hβ).trans hθA)
  have hroomB : Room p B (ω * α) := fun β hβ => (hc.bstar_socle β hβ).symm.trans (hroomA β hβ)
  rw [bfRel_add_one_iff]
  intro m d
  obtain ⟨c, hqf, hpres⟩ := O2.exists_answer_htPresBelow hc.toOddCore hθA hlA d
  refine ⟨c, ?_⟩
  have hulm : ∀ β < ω * α, ulmDim p B β = ulmDim p A β := hc.c_ulm
  rcases zero_or_succ_or_isSuccLimit α with h0 | ⟨γ', hγ'⟩ | hlim
  · rw [h0, mul_zero, bfRel_zero_iff]
    exact hqf
  · obtain rfl : α = γ' + 1 := by rw [← hγ', Order.succ_eq_add_one]
    rw [mul_add_one] at hulm hroomA hroomB hpres ⊢
    exact (LemmaM.m1At_and_m2At_and_m3At γ').2.1 (Fin.append b d) (Fin.append a c) hqf
      (fun β hβ => hulm β (hβ.trans_le le_self_add)) (fun β _ hβ => (hulm β hβ).ge)
      hroomB hroomA hpres
  · rw [two_mul_of_isSuccLimit hlim]
    exact (LemmaM.m1At_and_m2At_and_m3At α).2.2 hlim (Fin.append b d) (Fin.append a c) hqf hulm
      hroomB hroomA hpres

/-- **Theorem O2** ([BF, Theorem 6.2], case (O2); [M] Theorem 5.2, odd middle
case, repaired for non-reduced groups), from Zippin's theorem (b). A special case of
`theoremO2_window`, which drops the five hypotheses the proof does not use. -/
theorem theoremO2 {p : ℕ} [Fact p.Prime] (hZ : Targets.ZippinB.{u} p) : TheoremO2.{u} p :=
  fun _ _ _ _ _ _ _ _ α _ _ a b hc hθA hlA _ _ _ => theoremO2_window hZ α a b hc hθA hlA

end AbelianPGroups.Sufficiency
