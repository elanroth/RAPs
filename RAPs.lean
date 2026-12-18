import RAPs.BackForth.Algebraic
import RAPs.BackForth.Characterization
import RAPs.BackForth.EvenFiniteExtension
import RAPs.BackForth.EvenHighCountdown
import RAPs.BackForth.EvenToOdd
import RAPs.BackForth.EvenWindow
import RAPs.BackForth.ExactStageTransfer
import RAPs.BackForth.FilteredBasis
import RAPs.BackForth.FiniteChallenge
import RAPs.BackForth.FiniteEmbedding
import RAPs.BackForth.FiniteRado
import RAPs.BackForth.HeightCell
import RAPs.BackForth.HeightRado
import RAPs.BackForth.JumpMap
import RAPs.BackForth.JumpSpace
import RAPs.BackForth.KernelRoom
import RAPs.BackForth.LimitRestriction
import RAPs.BackForth.LocalFiniteEmbedding
import RAPs.BackForth.LocalSocleLift
import RAPs.BackForth.MarkedCorrection
import RAPs.BackForth.MarkedGradedTransfer
import RAPs.BackForth.Necessity
import RAPs.BackForth.OddFiniteExtension
import RAPs.BackForth.OddLongCountdown
import RAPs.BackForth.OverhangTransfer
import RAPs.BackForth.Reachable
import RAPs.BackForth.Relations
import RAPs.BackForth.RoomTail
import RAPs.BackForth.SocleLift
import RAPs.BackForth.Survival
import RAPs.PGroups.FiniteSocle
import RAPs.Scott.AlgebraicTail
import RAPs.Scott.BackAndForth
import RAPs.Scott.Complexity
import RAPs.Scott.Domination
import RAPs.Scott.Tuples

/-!
# RAPs: back-and-forth relations of countable reduced abelian `p`-groups

This root module imports every module of the library.

## Scope

For countable reduced abelian `p`-groups we formalize an algebraic characterization of the
back-and-forth relations `(G, a) ≤_α (H, b)` (`BFRel`) at odd, even and limit ranks
(`RAPs.BackForth.Characterization`). This is the algebraic input to the Scott-complexity
analysis of these groups in the work of Alvir, Csima and MacLean, whose motivating goal is a
sharp classification of the Σ/Π/d-Σ complexity of Scott sentences for groups of Ulm length
`ω·γ + n`, including the rigid-tail case `f(ω·γ) = … = f(ω·γ + n − 2) = 0`.

Ulm's theorem and the `p`-group basics it rests on (heights, Ulm subgroups, socles, purity,
Kaplansky's extension lemma) come from the Ulm library (`Ulm.*`).

The library contains no infinitary formulas and no satisfaction relation, so it proves no
Scott-sentence upper or lower bound. `RAPs.Scott.Complexity` records the sentence-template
targets as data only, and `scottBackAndForth_characterization` is the algebraic input a
future construction of Scott sentences would use.

## Notation

Throughout we work with additive abelian groups.
- `p ^ n • x` : the `n`-fold `p`-multiple of `x` (standard Mathlib `nsmul`)
- `pPow p n G` : Ulm subgroup `p^n · G ⊆ G` (ℕ-indexed)
- `ulmSubgroup p α G` : Ulm subgroup `p^α · G ⊆ G` (ordinal-indexed)
- `ulmInvariant p α G` : `dim_{ℤ/pℤ} (P_α / P_{α+1})` where `P_α = G[p] ∩ p^α G`
- `ulmLength p G` : least `α` with `p^α G = 0` (for reduced groups)
-/
