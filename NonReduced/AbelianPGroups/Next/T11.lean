/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Remaining.Reduced

/-!
# A one-step pair lower bound for reduced case 2(d)

Let `G` be a countable reduced `p`-group of length `ω * γ + n` with two infinite window Ulm
invariants, `u(ω * γ + k₁) = u(ω * γ + k₂) = ℵ₀`, `k₁ < k₂ < n` ([M] Theorem 6.1, case 2(d)).
Let `X` be the reduced group with the Ulm invariants of `G` except `u_X(ω * γ + k₁) = 0`
(Zippin's existence theorem, through `ReducedScott.exists_partner` with `c = 0`). Then `X` has the
socle dimensions of `G` at every level, Theorem C part 2 gives `G ≤_{2γ+2} X`, and `X ≇ G`
(their Ulm invariants differ at `ω * γ + k₁`). So `G` has no `Π_{2γ+2}` Scott sentence, hence
none in any class below `Π_{2γ+2}`, d-`Σ_{2γ+1}` included.

The conclusion is not new: it follows from `reducedClassification`, case 2(d) (Scott complexity
`Π_{2γ+3}`). What is new here is the one-step pair proof, which avoids the chain of subgroups.
The proof is `ReducedScott.not_hasScottSentenceIn_pi_even` with "lower `u(ω * γ + j)` by one"
replaced by "set it to `0`", which removes that theorem's hypotheses that `u(ω * γ + j)` is
finite and nonzero.

## Main results
* `not_hasScottSentenceIn_pi_even_of_two_inf` : no `Π_{2γ+2}` Scott sentence.
* `not_hasScottSentenceIn_of_le_pi_even_of_two_inf` : none in any class `c ≤ Π_{2γ+2}`.
* `not_hasScottSentenceIn_dSigma_odd_of_two_inf` : none in d-`Σ_{2γ+1}`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups.Next.T11

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

/-- **One-step pair lower bound.** Let `G` be a countable reduced `p`-group of reduced length
`ω * γ + n`, and let `k₁ < k₂ < n` with `u_G(ω * γ + k₁) ≥ ℵ₀` and `u_G(ω * γ + k₂) ≥ ℵ₀`. Then `G`
has no Scott sentence in `Π_{2γ+2}`. -/
theorem not_hasScottSentenceIn_pi_even_of_two_inf (hR : IsReduced p G) {γ : Ordinal.{u}}
    {n k₁ k₂ : ℕ} (hl : reducedLength p G = ω * γ + n) (h12 : k₁ < k₂) (h2n : k₂ < n)
    (h1 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₁ : ℕ))) (h2 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₂ : ℕ))) :
    ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G := by
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  obtain ⟨X, _, _, _, hXj, hXoff, hXs⟩ :=
    ReducedScott.exists_partner Classical.zippinA hR hl h12 h2n h2 0 zero_le
  have hθj : ω * γ ≤ ω * γ + (k₁ : ℕ) := le_self_add
  have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → X) :=
    (TheoremC.evenPart p (A := G) (B := X) γ (ReducedScott.lt_omega_one_of_le hθ)).2
      { a_ulm := fun β hβ => (hXoff β (fun h => (h ▸ hβ).not_ge hθj)).symm
        c_socle := fun β _ => (hXs β).symm
        b2_ulm := fun β _ _ => by
          by_cases h : β = ω * γ + (k₁ : ℕ)
          · rw [h, hXj]
            exact zero_le
          · rw [hXoff β h]
        b2_socle := fun β _ _ => hXs β }
  refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
  have he := ulmDim_map_equiv (p := p) e.toAddEquiv (ω * γ + (k₁ : ℕ))
  rw [he, hXj] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_pos)

/-- Under the hypotheses of `not_hasScottSentenceIn_pi_even_of_two_inf`, `G` has no Scott
sentence in any complexity class `c ≤ Π_{2γ+2}` (`HasScottSentenceIn.mono`). -/
theorem not_hasScottSentenceIn_of_le_pi_even_of_two_inf (hR : IsReduced p G) {γ : Ordinal.{u}}
    {n k₁ k₂ : ℕ} (hl : reducedLength p G = ω * γ + n) (h12 : k₁ < k₂) (h2n : k₂ < n)
    (h1 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₁ : ℕ))) (h2 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₂ : ℕ)))
    {c : ComplexityClass.{u}} (hc : c ≤ pi (2 * γ + 2)) :
    ¬Language.addGroup.HasScottSentenceIn c G := fun h =>
  not_hasScottSentenceIn_pi_even_of_two_inf hR hl h12 h2n h1 h2 (h.mono hc)

/-- Under the hypotheses of `not_hasScottSentenceIn_pi_even_of_two_inf`, `G` has no Scott
sentence in d-`Σ_{2γ+1}` (d-`Σ_{2γ+1} ≤ Π_{2γ+2}`, `dSigma_le_pi_succ`). -/
theorem not_hasScottSentenceIn_dSigma_odd_of_two_inf (hR : IsReduced p G) {γ : Ordinal.{u}}
    {n k₁ k₂ : ℕ} (hl : reducedLength p G = ω * γ + n) (h12 : k₁ < k₂) (h2n : k₂ < n)
    (h1 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₁ : ℕ))) (h2 : ℵ₀ ≤ ulmDim p G (ω * γ + (k₂ : ℕ))) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G := by
  refine not_hasScottSentenceIn_of_le_pi_even_of_two_inf hR hl h12 h2n h1 h2 ?_
  have h := dSigma_le_pi_succ (2 * γ + 1)
  rwa [add_assoc, one_add_one_eq_two] at h

end AbelianPGroups.Next.T11
