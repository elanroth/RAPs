/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.Decomposition
import AbelianPGroups.Targets.Existence
import Mathlib.Data.DFinsupp.Encodable

/-!
# Zippin's existence theorem, stage 1b: the reduction to top blocks

`Targets.ZippinA p` follows from two statements, both stated here as `def … : Prop` and both
proved elsewhere: `DirectSumUlm p` by `directSumUlm` (`DirectSum.lean`) and
`TopBlockExistence p` by `topBlockExistence` (`BlockInduction.lean`). With them the target
is `Classical.zippinA` (`Classical/ZippinAProof.lean`).

* `DirectSumUlm p` : for a family of reduced groups `H i` (`i : ι : Type u`), the direct sum
  `⨁ i, H i` is reduced, its length is `⨆ i, λ_{H i}` and its Ulm invariants are
  `u(β) = Σ_i u_{H i}(β)`. (Proof: `(⨁ H_i)_β = ⨁ (H_i)_β` by induction on `β`, the
  successor step choosing preimages on the finite support and the limit step reading the
  intersection coordinatewise; then `P_β` and `P_β / P_{β+1}` split as direct sums, and
  `G_β = 0` iff every `(H_i)_β = 0`. [F, Ch. 11], [Kaplansky (1954), §11, Exercise 31, p. 31] (Ulm
  invariants only).)
* `TopBlockExistence p` : for a countable `β` and a set `S ⊆ [0, β)` meeting every `ω`-block
  below `β` infinitely (`IsTopBlock β S`), there is a countable reduced `p`-group of length
  `β + 1` whose Ulm invariants are `1` on `insert β S` and `0` elsewhere. This is the
  "generalized Prüfer group with prescribed support": the classical construction is Zippin's
  ([Zippin 1935, §9]; [F, Ch. 11, Thm 1.9, p. 347]; [Kaplansky, Infinite Abelian Groups (1954),
  §11, Exercises 41-42, p. 33]).

## Why top blocks with a prescribed support, and not one fixed group `H_β` per `β`
A fixed `H_β` (length `β + 1`, `u(β) = 1`, a fixed sequence below) cannot work: for `l = ω + 1`
the sequences `f = 1` on the even `n < ω` and at `ω` (`0` elsewhere) and `f' = 1` on the odd
`n < ω` and at `ω` are both admissible, a direct sum realizing either must contain a summand of
length `ω + 1` (lengths add as a supremum), and that summand's invariants below `ω` are nonzero
infinitely often (`zippinB`) and must sit inside the evens for `f` and inside the odds for `f'`.
So the support below the top has to be a parameter; `IsTopBlock` is exactly the admissibility of
such a support (`topBlockExistence_of_zippinA`: `TopBlockExistence` is a special case of
`ZippinA`, so with `DirectSumUlm` the two are equivalent).

## Main results
* `zippinA_of_topBlockExistence : DirectSumUlm p → TopBlockExistence p → Targets.ZippinA p`.
* `topBlockExistence_of_zippinA : Targets.ZippinA p → TopBlockExistence p` (sanity: the reduced
  statement is no stronger than the target).
* (`sum_ite_eq_mk`, `Σ_i (if P i then 1 else 0) = #{i // P i}`, is in `ForMathlib/Cardinal.lean`.)
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ}

/-- **Ulm invariants and lengths add over direct sums** (the input (i) of the reduction; proved
in `DirectSum.lean`). For any family `H : ι → Type u` of reduced groups, `⨁ i, H i` is reduced,
has length `⨆ i, λ_{H i}` (the supremum, `0` for `ι` empty), and `u_{⨁ H}(β) = Σ_i u_{H i}(β)`
for every `β`. No countability or `p`-primarity is needed. Proof sketch: `(⨁ H_i)_β = ⨁ (H_i)_β`
(induction on `β`), hence `P_β(⨁ H_i) = ⨁ P_β(H_i)` and the quotients `P_β / P_{β+1}` split; a
reduced group has `G_β = G_{β+1}` iff `G_β = 0`. Proved as `directSumUlm` in
`Classical/ZippinA/DirectSum.lean`; it is the first hypothesis of `zippinA_of_topBlockExistence`,
discharged in `zippinA_of_topBlockExistence'`. -/
@[nolint unusedArguments]
def DirectSumUlm (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃ι : Type u⦄ (H : ι → Type u) [∀ i, AddCommGroup (H i)], (∀ i, IsReduced p (H i)) →
    IsReduced p (⨁ i, H i) ∧ reducedLength p (⨁ i, H i) = (⨆ i, reducedLength p (H i)) ∧
      ∀ β, ulmDim p (⨁ i, H i) β = Cardinal.sum fun i => ulmDim p (H i) β

open scoped Classical in
/-- **Existence of a group for each top block** (the input (ii) of the reduction; proved in
`BlockInduction.lean`). For a countable ordinal `β` and `S ⊆ [0, β)` meeting every `ω`-block
below `β` in infinitely many levels (`IsTopBlock β S`), there is a countable reduced `p`-group
`H : Type u` with `λ_H = β + 1` and `u_H(γ) = 1` for `γ ∈ insert β S`, `u_H(γ) = 0` otherwise.

This is `Targets.ZippinA` for `0/1`-valued sequences of successor length
(`topBlockExistence_of_zippinA`). The classical proof builds `H` by generators and relations,
by induction on `β`: `β = 0` is `ZMod p`; for `β = n < ω` with support `S` it is
`ZMod (p ^ (n + 1)) ⊕ ⨁_{m ∈ S} ZMod (p ^ (m + 1))`; in general one glues, under a top generator
`x` with `p x = 0`, groups realizing the restrictions of `S` to the blocks below `β`, identifying
their tops with suitable `p`-power multiples so that `x` gets height exactly `β` ([F, Ch. 11,
§1], the generalized Prüfer groups; Zippin 1935, §9). Proved as `topBlockExistence` in
`Classical/ZippinA/BlockInduction.lean`, through the stronger statement `BlockReal`
(a block with a cyclic top of any order `p^(m+1)`), by transfinite induction on the top. -/
@[nolint unusedArguments]
def TopBlockExistence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (β : Ordinal.{u}) (S : Set Ordinal.{u}), β < ω₁ → IsTopBlock β S →
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : IsPPrimary p H) (_ : Countable H),
      IsReduced p H ∧ reducedLength p H = β + 1 ∧
        ∀ γ, ulmDim p H γ = if γ ∈ insert β S then 1 else 0

/-- **Stage 1 of `ZippinA`: the reduction.** If Ulm invariants and lengths add over direct sums
(`DirectSumUlm`) and every top block is realized (`TopBlockExistence`), then Zippin's existence
theorem holds. Proof: split `(l, f)` into countably many top blocks
(`exists_topBlock_decomposition`), realize each, and take the direct sum. -/
theorem zippinA_of_topBlockExistence [Fact p.Prime] (hD : DirectSumUlm.{u} p)
    (hT : TopBlockExistence.{u} p) : Targets.ZippinA.{u} p := by
  classical
  intro l f hl h1 h2 h3 h4
  obtain ⟨ι, hι, t, S, htl, hS, hcount, hsup⟩ :=
    exists_topBlock_decomposition (⟨hl, h1, h2, h3, h4⟩ : Admissible l f)
  choose H iG iP iC hR hlen hu using fun i => hT (t i) (S i) ((htl i).trans hl) (hS i)
  obtain ⟨hR', hlen', hu'⟩ := hD H hR
  refine ⟨⨁ i, H i, inferInstance, inferInstance, inferInstanceAs (Countable (Π₀ i, H i)), hR',
    ?_, fun γ => ?_⟩
  · rw [hlen', ← hsup]
    simp only [hlen]
  · rw [hu']
    simp only [hu]
    rw [sum_ite_eq_mk, hcount]

/-- **Sanity: `TopBlockExistence` is a special case of `ZippinA`.** The indicator of
`insert β S` with length `β + 1` satisfies the hypotheses of `ZippinA` when `IsTopBlock β S`.
With `zippinA_of_topBlockExistence`, given `DirectSumUlm`, the two statements are equivalent. -/
theorem topBlockExistence_of_zippinA [Fact p.Prime] (hZ : Targets.ZippinA.{u} p) :
    TopBlockExistence.{u} p := by
  classical
  intro β S hβ hS
  refine hZ (β + 1) (fun γ => if γ ∈ insert β S then 1 else 0)
    ((isSuccLimit_omega 1).add_one_lt hβ) (fun γ => ?_) (fun γ hγ => ?_) (fun γ hγ => ?_)
    (fun δ hδ => ?_)
  · split_ifs
    exacts [one_le_aleph0, zero_le]
  · have hγβ : β < γ := Order.add_one_le_iff.1 hγ
    have hn : γ ∉ insert β S := by
      rintro (rfl | hm)
      exacts [hγβ.false, (hS.1 hm).not_gt hγβ]
    simp only [hn, ite_false]
  · have hle : γ + ω ≤ β := by
      by_contra hlt
      exact ((isSuccLimit_add γ isSuccLimit_omega0).add_one_lt (lt_of_not_ge hlt)).not_ge hγ
    refine (hS.2 γ hle).mono fun j hj => ?_
    simp only [Set.mem_ofPred_eq] at hj ⊢
    simp only [Set.mem_insert_of_mem _ hj, ite_true]
    exact one_ne_zero
  · have : δ = β := Order.succ_injective (by simpa [Order.succ_eq_add_one] using hδ.symm)
    subst this
    simp

end AbelianPGroups.ZippinA
