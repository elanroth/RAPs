/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.AddGroup
import AbelianPGroups.Invariants.Socle

/-!
# Group-side definitions used by the Scott statements

* `GSentence`: sentences of `L_{ω₁ω}` in the language of groups `{0, -, +}`.
* `windowSeq p G γ n`: the window sequence `(a₀, …, aₙ)` of [Sc, Definition 1.1],
  with its sanity lemmas `windowSeq_of_lt`, `windowSeq_last`.

Target files hold only `def … : Prop`, so these live here. The statements that
use them are in `AbelianPGroups/Targets/Scott.lean`.

Reference: [Sc], Definition 1.1 and Lemma 2.2.
-/

universe u

open scoped Ordinal Cardinal

open FirstOrder FirstOrder.Language

namespace AbelianPGroups

/-- Sentences of `L_{ω₁ω}` in the language of groups `{0, -, +}`. -/
abbrev GSentence := Language.addGroup.Sentenceω

/-- The **window sequence** `(a₀, …, aₙ)` of [Sc, Definition 1.1], for a group
whose reduced part has length `ω·γ + n`: `aⱼ = u_G(ω·γ + j)` for `j < n` (Ulm invariants read in
the whole group, which are those of the reduced part, [Sc, Lemma 2.2]), and `aₙ = d`. The argument
`[Fact p.Prime]` is kept for uniformity with the statements. -/
@[nolint unusedArguments]
noncomputable def windowSeq (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G]
    (γ : Ordinal.{u}) (n : ℕ) : Fin (n + 1) → Cardinal.{u} :=
  fun j => if (j : ℕ) < n then ulmDim p G (ω * γ + (j : ℕ)) else divisibleRank p G

theorem windowSeq_of_lt (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] (γ : Ordinal.{u})
    {n : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) < n) :
    windowSeq p G γ n j = ulmDim p G (ω * γ + (j : ℕ)) := by
  simp [windowSeq, hj]

theorem windowSeq_last (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] (γ : Ordinal.{u})
    (n : ℕ) : windowSeq p G γ n (Fin.last n) = divisibleRank p G := by
  simp [windowSeq]

end AbelianPGroups
