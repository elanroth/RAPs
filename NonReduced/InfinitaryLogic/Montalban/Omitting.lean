/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Reduction

/-!
# The `Π_{η+1}`-theory of a countable structure, by types

For countable `M` and `η ≠ 0`,

  `B` satisfies every `Π_{η+1}` sentence true in `M`
  iff every tuple `b` of `B` has a tuple `a'` of `M` with `(B, b) ≤_η (M, a')` (`PiTypeLE`)

(`realize_of_forall_exists_piTypeLE`, `exists_piTypeLE_of_realize`, `forall_realize_pi_succ_iff`).
This characterization is not used in the proof of Montalbán's theorem (`MontalbanProof.lean`),
which works with one Scott sentence only (`OmittingForcing.lean` and after).

## Proofs
* (⇐) Write the `Π_{η+1}` sentence in normal form `⋀ᵢ ∀ȳ σᵢ(ȳ)` with `σᵢ ∈ Σ_{βᵢ}`, `βᵢ ≤ η`.
  For a tuple `c` of `B` take `a'` with `c ≤_η a'`; `σᵢ(a')` holds in `M` and moves to `c`.
* (⇒) If no `a'` works for `b`, choose for each tuple `a'` of `M` (countably many) a `Π_η` formula
  true of `b` and false of `a'`; their conjunction `Ψ` is `Π_η`, and `∀x̄ ¬Ψ` is a `Π_{η+1}`
  sentence true in `M` and false in `B`.
-/

universe u v w w₁

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω ComplexityClass

section Characterization

variable {M B : Type w} [L.Structure M] [L.Structure B] {η : Ordinal.{w₁}}

/-- If every tuple of `B` is `≤_η` a tuple of `M`, every `Π_{η+1}` sentence true in `M` is true
in `B`. -/
theorem realize_of_forall_exists_piTypeLE
    (h : ∀ (n : ℕ) (b : Fin n → B), ∃ a' : Fin n → M, L.PiTypeLE η b a') {φ : L.Sentenceω}
    (hφ : φ.IsPi (η + 1)) (hM : M ⊨ω φ) : B ⊨ω φ := by
  obtain ⟨χ, hχ, e⟩ := (InClass.hasNF hφ : HasNF.{u, v, 0, w₁, w} _ _ _)
  obtain ⟨m, ψ, β, hβ, hψ, rfl⟩ := hχ.pi_data (InClass.add_one_ne_zero η)
  rw [Sentenceω.realize_iff, ← e, realize_iInf] at hM ⊢
  refine fun i => (realize_alls_zero_iff _).2 fun c => ?_
  obtain ⟨a', ha'⟩ := h _ c
  exact ha'.realize_of_isSigma ((hψ i).inClass.mono (Order.lt_add_one_iff.1 (hβ i)))
    ((realize_alls_zero_iff _).1 (hM i) a')

/-- If `M` is countable and `η ≠ 0`, and every `Π_{η+1}` sentence true in `M` is true in `B`, then
every tuple of `B` is `≤_η` a tuple of `M`. -/
theorem exists_piTypeLE_of_realize [Countable M] (hη : η ≠ 0)
    (h : ∀ φ : L.Sentenceω, φ.IsPi (η + 1) → M ⊨ω φ → B ⊨ω φ) {n : ℕ} (b : Fin n → B) :
    ∃ a' : Fin n → M, L.PiTypeLE η b a' := by
  by_contra hne
  push Not at hne
  have hne' : ∀ a' : Fin n → M, ∃ π : L.BoundedFormulaω Empty n,
      π.IsPi η ∧ π.Realize default b ∧ ¬π.Realize default a' := fun a' => by
    simpa only [PiTypeLE, not_forall, exists_prop] using hne a'
  choose π hπ hπb hπa using hne'
  let Ψ : L.BoundedFormulaω Empty n := iInfOf π
  have hΨ : Ψ.IsPi η := InClass.iInfOf hη hπ
  have hs : (allsZero Ψ.not).IsPi (η + 1) :=
    isPi_allsZero (InClass.add_one_ne_zero η) (InClass.lift_succ (InClass.not_dual hΨ))
  have hMs : M ⊨ω allsZero Ψ.not := by
    rw [Sentenceω.realize_iff, realize_allsZero]
    exact fun a' ha' => hπa a' ((realize_iInfOf π).1 ha' a')
  have hBs := h _ hs hMs
  rw [Sentenceω.realize_iff, realize_allsZero] at hBs
  exact hBs b ((realize_iInfOf π).2 hπb)

/-- For countable `M` and `η ≠ 0`: `B` satisfies the `Π_{η+1}` sentences true in `M` iff every
tuple of `B` is `≤_η` a tuple of `M`. -/
theorem forall_realize_pi_succ_iff [Countable M] (hη : η ≠ 0) :
    (∀ φ : L.Sentenceω, φ.IsPi (η + 1) → M ⊨ω φ → B ⊨ω φ) ↔
      ∀ (n : ℕ) (b : Fin n → B), ∃ a' : Fin n → M, L.PiTypeLE η b a' :=
  ⟨fun h _ b => exists_piTypeLE_of_realize hη h b,
    fun h _ hφ hM => realize_of_forall_exists_piTypeLE h hφ hM⟩

end Characterization

end Language

end FirstOrder
