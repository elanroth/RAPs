/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.LowLevels

/-!
# Miller's theorem from Montalbán's theorem

`Miller.of_montalban`: in a countable language, Montalbán's theorem (`Montalban.Statement`,
direction (1 ⇒ 2): a `Π_{η+1}` Scott sentence makes every automorphism orbit `Σ_η`-definable)
gives Miller's theorem (`Miller.Statement`): a countable structure with a `Π_{η+1}` and a
`Σ_{η+1}` Scott sentence has a d-`Σ_η` Scott sentence.

## Proof (AGHT p. 6, Alvir's short proof)
At `η = 0` there is no `Σ₁` Scott sentence (`NoSigmaOne.statement`). For `η ≠ 0`, the normal form
of the `Σ_{η+1}` Scott sentence `φ` has a disjunct `∃x̄ θ(x̄)` true in `M`, `θ ∈ Π_η`, at a tuple
`d`; let `ψ` be a `Σ_η` formula defining the orbit of `d` (Montalbán). Then
`∃x̄ ψ(x̄) ∧ ∀x̄ (ψ(x̄) → θ(x̄))` is d-`Σ_η`, true in `M`, and implies `∃x̄ θ`, hence `φ`.
-/

universe u v w₁ w₂

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω ComplexityClass

/-- **Miller's theorem, from Montalbán's theorem** (`Miller.Statement` with `Montalban.Statement`
as an explicit hypothesis). -/
theorem Miller.of_montalban (hMon : Montalban.Statement.{u, v, w₁, w₂} L) :
    Miller.Statement.{u, v, w₁, w₂} L := by
  intro hL M _ _ η hpi ⟨φ, hφ, hs⟩
  rcases eq_or_ne η 0 with rfl | hη
  · refine absurd ⟨φ, ?_, hs⟩ (NoSigmaOne.statement.{u, v, w₁, w₂} hL M)
    rwa [zero_add] at hφ
  obtain ⟨m, θ, β, hβ, hθ, ⟨d, hd⟩, hN⟩ :=
    exists_pi_witness_of_isSigma (M := M) hφ (InClass.add_one_ne_zero η) hs.realize_self
  have hθη : θ.IsPi η := hθ.inClass.mono (Order.lt_add_one_iff.1 hβ)
  obtain ⟨ψ, hψ, horb⟩ := hMon hL M η hpi (0 + m) d
  let χ : L.Sentenceω := exs m ψ ⊓ alls m (ψ.imp θ)
  have hχ : IsDSigma η χ :=
    IsDSigma.inf (.sigma (InClass.exs hη hψ))
      (.pi (InClass.alls hη (InClass.imp (s := .pi) hψ hθη)))
  -- `χ` holds in a structure iff it holds in `M`'s isomorphism class
  have hMχ : M ⊨ω χ := by
    rw [Sentenceω.realize_iff, realize_inf, realize_exs_zero_iff, realize_alls_zero_iff]
    refine ⟨⟨d, (horb d).2 ⟨Equiv.refl L M, rfl⟩⟩, fun c hc => ?_⟩
    obtain ⟨σ, rfl⟩ := (horb c).1 hc
    rw [← Subsingleton.elim (σ ∘ (default : Empty → M)) default, realize_equiv]
    exact hd
  refine ⟨χ, hχ, fun N _ _ =>
    ⟨fun hNχ => ?_, fun ⟨g⟩ => (Sentenceω.realize_iff_of_equiv g χ).1 hMχ⟩⟩
  rw [Sentenceω.realize_iff, realize_inf, realize_exs_zero_iff, realize_alls_zero_iff] at hNχ
  obtain ⟨⟨c, hc⟩, hall⟩ := hNχ
  exact (hs N).1 (hN N c (hall c hc))

end Language

end FirstOrder
