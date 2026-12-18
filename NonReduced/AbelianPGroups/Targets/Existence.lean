/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Basic.PPrimary
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Targets: two classical existence theorems

Published theorems that the Scott classification needs. Both are proved with no hypothesis:
`PruferBounded` (`Classical.pruferBounded`) and `ZippinA` (`Classical.zippinA`,
`Classical/ZippinAProof.lean`). The results that use them take them as explicit hypotheses
(`(hZ : Targets.ZippinA p) → ...`), never as axioms; the final theorems discharge those hypotheses.

* `ZippinA` : **Zippin's existence theorem** (Zippin's theorem in [M], the "if" direction;
  [Zippin, §9]; [F, Ch. 11, Thm 1.9]): every admissible countable sequence of Ulm invariants,
  with an admissible countable length, is realized by a countable reduced `p`-group. The converse
  ("only if") is
  `ZippinB` (proved, `Classical.zippinB`) together with the facts `u_G(β) = 0` for `β ≥ λ_G`
  (`ulmDim_of_reducedLength_le`) and `u_G(δ) ≠ 0` when `λ_G = δ + 1`.
* `PruferBounded` : **Prüfer's theorem** for bounded groups, countable case ([F, Ch. 3, Thm 5.2];
  used in [Sc], Lemma "bounded-top", and the `γ = 0` rows): a countable group killed
  by `p ^ n` is a direct sum of cyclic groups `ZMod (p ^ (k + 1))`, `k + 1 ≤ n`.

Sanity lemmas (satisfiability of the hypotheses, consistency with `zippinB`, a trivial instance of
`PruferBounded`) are in `Classical/ExistenceSanity.lean`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Targets

/-- **Zippin's existence theorem** (Zippin's theorem in [M], "if" direction; Zippin 1935, §9; Fuchs,
*Abelian Groups* (2015), Ch. 11, Thm 1.9). Let `l` be a countable ordinal and `f` a function from
ordinals to cardinals with

1. `f β ≤ ℵ₀` for every `β` (countable invariants);
2. `f β = 0` for every `β ≥ l` (nothing at or above the length);
3. for every `β` with `β + ω ≤ l`, infinitely many `j < ω` have `f (β + j) ≠ 0`
   ([M] condition (b), exactly the conclusion of `ZippinB`);
4. if `l = δ + 1` then `f δ ≠ 0` ([M] condition (c): `l = ω·α + k`, `k > 0`,
   `δ = ω·α + k - 1`).

Then there is a countable reduced `p`-group `G : Type u` with `λ_G = l` and `u_G(β) = f β` for every
`β`. ([M] condition (a), `l = ω·α + k` with `k < ω`, holds for every ordinal.)

**The hypotheses are exactly the necessary ones.** For a countable reduced `G` of length `l`:
(1) `P_β` is countable; (2) is `ulmDim_of_reducedLength_le`; (3) is `ZippinB` (`Classical.zippinB`,
same shape: `β + ω ≤ reducedLength p G`, `Set.Infinite {j : ℕ | ulmDim p G (β + j) ≠ 0}`);
(4): `reducedLength` is the least `β` with `G_β = G_{β+1}`, so for `l = δ + 1` we have
`G_δ ≠ 0 = G_{δ+1} = p G_δ`, hence `G_δ = P_δ ≠ 0 = P_{δ+1}` and `u_G(δ) ≠ 0`. Hypothesis (4) cannot
be dropped (the length would not be determined: `f = 0`, `l = 1` has no group of length `1`), and
(3) is needed with `≤`, not `<`: with `l` a limit and `β + ω = l` it is what makes `G_β ≠ 0` for
every `β < l`. Fuchs states (b) for every `β < l` and omits (c); [M] explains the
correction in the remark after its statement of Zippin's theorem. (Fuchs's statement:
[F, Ch. 11, Thm 1.9, p. 347].)

**Checks against known groups** (these are the cases a wrong statement would get wrong):
* `ZMod (p ^ k)`, `k ≥ 1`: `l = k`, `f (k - 1) = 1`, `f β = 0` otherwise. (3) is vacuous
  (`β + ω ≤ k` never holds); (4) holds at `δ = k - 1`. `k = 0`: the zero group, `l = 0`,
  `f = 0`, all vacuous.
* `SumCyclic p = ⊕_{n ≥ 1} (ℤ/p^n)^{(ℵ₀)}` (`Examples/Basic.lean`): `l = ω`, `f n = ℵ₀` for `n < ω`,
  `0` from `ω` on. (3) at finite `β` (`β + ω = ω ≤ ω`): infinitely many; `ω` is not a successor.
* `HOmegaPlusOne p = H_{ω+1}` (`Examples/Basic.lean`): `l = ω + 1`, `f n = 1` for `n < ω`,
  `f ω = 1`. (3): `β + ω ≤ ω + 1` iff `β < ω`, and every `f (β + j) = 1`; (4) at `δ = ω`.
* Not realizable, and excluded: `l = ω + 1`, `f 0 = f ω = 1`, `0` elsewhere (fails (3) at `β = 0`;
  by `zippinB` no group has these invariants and length).

Universe: the group lives in `Type u`, the universe of the ordinals and cardinals, as in `Ulm` and
`ZippinB`, so the callers (`Scott/LowerBound`, `TheoremA`) can feed the group back to them.
Proved, with no hypothesis, as `Classical.zippinA` in `Classical/ZippinAProof.lean`:
`ZippinA.zippinA_of_topBlockExistence'` (`Classical/ZippinA/DirectSum.lean`: a direct sum over
top blocks) applied to `ZippinA.topBlockExistence` (`Classical/ZippinA/BlockInduction.lean`: every
top block is realized, by transfinite induction on blocks). Used by: `classification_case3` (row 3
of `Classification`), `TheoremA` (Lemma D2-split), row 4 (`classification_case4_succ`) and the
reduced cases (`redCase2d`, `redCase2bZero`). -/
@[nolint unusedArguments]
def ZippinA (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (l : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}), l < ω₁ →
    (∀ β, f β ≤ ℵ₀) →
    (∀ β, l ≤ β → f β = 0) →
    (∀ β, β + ω ≤ l → Set.Infinite {j : ℕ | f (β + j) ≠ 0}) →
    (∀ δ, l = δ + 1 → f δ ≠ 0) →
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : IsPPrimary p G) (_ : Countable G),
      IsReduced p G ∧ reducedLength p G = l ∧ ∀ β, ulmDim p G β = f β

/-- **Prüfer's theorem for bounded groups**, countable case (Prüfer 1923, Baer; Fuchs, *Abelian
Groups* (2015), Ch. 3, Thm 5.2): a countable abelian group `G : Type u` with `p ^ n • x = 0` for
every `x` is isomorphic to `⨁ i : ι, ZMod (p ^ (k i + 1))` for a countable index type `ι : Type u`
and exponents with `k i + 1 ≤ n`.

**Form.** The exponent is written `k i + 1` (as in `SumCyclic`) so that every summand is nonzero
without a side hypothesis; `k i + 1 ≤ n` is the bound. `p`-primarity is not assumed: it follows
from `p ^ n • x = 0`. The index type is countable and in `Type u` so that the direct sum is again a
countable group in the universe of `G`.

**Why this form** (the `γ = 0` row-4 chain, [Sc], Theorem "chain-M" at `θ = 0`,
from the main theorem of [M]): `R` is bounded with `u_R(k) = ℵ₀`; the chain `R_m` keeps every
summand of order other than `p ^ (k + 1)` and the first `m` of order `p ^ (k + 1)`. A
sub-direct-sum over a subset of `ι` is a direct summand, so it is pure and heights agree in `R_m`,
`R_{m+1}` and `R`; the union over `m` is `R`. So the chain needs an indexed external
decomposition with the exponent of each summand readable from the index, which is what is
stated. The number of `i` with `k i = j` equals `u_G(j)`;
that is a computation on direct sums (Ulm invariants of a direct sum of cyclics), not part of the
classical theorem, and is left to the caller. Lemma "bounded-top" uses the same decomposition.
Proved as `Classical.pruferBounded` in `Classical/PruferBounded.lean` (countability is used only
to make the index type countable). -/
@[nolint unusedArguments]
def PruferBounded (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] [Countable G] (n : ℕ), (∀ x : G, p ^ n • x = 0) →
    ∃ (ι : Type u) (_ : Countable ι) (k : ι → ℕ), (∀ i, k i + 1 ≤ n) ∧
      Nonempty (G ≃+ DirectSum ι fun i => ZMod (p ^ (k i + 1)))

end AbelianPGroups.Targets
