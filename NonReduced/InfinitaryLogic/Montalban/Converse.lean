/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Orbits

/-!
# Montalbán's theorem, the easy direction (2 ⇒ 1)

`Montalban.hasScottSentence_pi_succ_of_orbitDefinable`: in a countable language, if `η ≠ 0` and
every automorphism orbit of a tuple of the countable structure `M` is defined by a `Σ_η` formula
`ψ_a`, then `M` has a `Π_{η+1}` Scott sentence,
`ψ_∅ ∧ ⋀_a ∀x̄ (ψ_a(x̄) → diag_a(x̄) ∧ ⋀_{x ∈ M} ∃y ψ_{a x}(x̄, y) ∧ ∀y ⋁_{x ∈ M} ψ_{a x}(x̄, y))`
(Montalbán, "A robuster Scott rank", Theorem 1.1, (U1) ⇒ (U2)). A countable model carries the
back-and-forth system `{(a, b) : ψ_a(b)}` (`nonempty_equiv_of_backForth`).

With the hard direction, for `η ≠ 0`: `M` has a `Π_{η+1}` Scott sentence iff all orbits are
`Σ_η`-definable (`Montalban.hasScottSentence_pi_succ_iff`, `MontalbanProof.lean`) iff no tuple is
`η`-free (`forall_orbitDefinable_iff_forall_isIsolated`). The hypothesis `η ≠ 0` is needed:
`(ℤ, succ, pred)` has every orbit quantifier-free definable (`x = x`, `y = sᵏ x`, ...) but no `Π₁`
Scott sentence (`ℤ ⊔ ℤ` satisfies every `Π₁` sentence true in `ℤ`).
-/

universe u v w w₁

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω ComplexityClass

namespace Montalban

variable [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
variable {M : Type w} [L.Structure M] [Countable M] {η : Ordinal.{w₁}}

/-- The body of the Scott sentence at the tuple `p`: `diag_p ∧ ⋀_x ∃y ψ_{p x} ∧ ∀y ⋁_x ψ_{p x}`. -/
noncomputable def orbitStep (ψ : ∀ n, (Fin n → M) → L.BoundedFormulaω Empty n) {n : ℕ}
    (p : Fin n → M) : L.BoundedFormulaω Empty n :=
  diagram p ⊓ (iInfOf fun x : M => (ψ (n + 1) (Fin.snoc p x)).ex) ⊓
    (iSupOf fun x : M => ψ (n + 1) (Fin.snoc p x)).all

/-- The Scott sentence built from orbit formulas. -/
noncomputable def orbitScottSentence (ψ : ∀ n, (Fin n → M) → L.BoundedFormulaω Empty n) :
    L.Sentenceω :=
  ψ 0 Fin.elim0 ⊓ iInfOf fun p : Σ n, Fin n → M => allsZero ((ψ p.1 p.2).imp (orbitStep ψ p.2))

theorem realize_orbitStep {N : Type w} [L.Structure N]
    (ψ : ∀ n, (Fin n → M) → L.BoundedFormulaω Empty n) {n : ℕ} (p : Fin n → M)
    (b : Fin n → N) :
    (orbitStep ψ p).Realize default b ↔ L.SameAtomicType p b ∧
      (∀ x : M, ∃ y : N, (ψ (n + 1) (Fin.snoc p x)).Realize default (Fin.snoc b y)) ∧
      ∀ y : N, ∃ x : M, (ψ (n + 1) (Fin.snoc p x)).Realize default (Fin.snoc b y) := by
  simp only [orbitStep, realize_inf, realize_diagram, realize_iInfOf, realize_ex, realize_all,
    realize_iSupOf, and_assoc]

theorem realize_orbitScottSentence {N : Type w} [L.Structure N]
    (ψ : ∀ n, (Fin n → M) → L.BoundedFormulaω Empty n) :
    N ⊨ω orbitScottSentence ψ ↔
      (ψ 0 Fin.elim0).Realize default (Fin.elim0 : Fin 0 → N) ∧
        ∀ (n : ℕ) (p : Fin n → M) (b : Fin n → N),
          (ψ n p).Realize default b → (orbitStep ψ p).Realize default b := by
  rw [Sentenceω.realize_iff, orbitScottSentence, realize_inf, realize_iInfOf,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0]
  refine and_congr Iff.rfl ⟨fun h n p b => ?_, fun h p => ?_⟩
  · exact (realize_allsZero _).1 (h ⟨n, p⟩) b
  · exact (realize_allsZero _).2 fun b => h p.1 p.2 b

theorem isPi_orbitScottSentence (hη : η ≠ 0) (ψ : ∀ n, (Fin n → M) → L.BoundedFormulaω Empty n)
    (hψ : ∀ n p, (ψ n p).IsSigma η) : (orbitScottSentence ψ).IsPi (η + 1) := by
  have h1 : η + 1 ≠ 0 := InClass.add_one_ne_zero η
  refine InClass.inf (InClass.lift_succ (hψ 0 _)) (InClass.iInfOf h1 fun p => ?_)
  refine isPi_allsZero h1 (InClass.imp (s := .pi) (InClass.lift_succ (hψ _ _)) ?_)
  refine InClass.inf (InClass.inf (isPi_diagram h1 _)
    (InClass.iInfOf h1 fun x => InClass.lift_succ (InClass.ex hη (hψ _ _)))) ?_
  exact InClass.all h1 (InClass.lift_succ (InClass.iSupOf hη fun x => hψ _ _))

/-- **Montalbán's theorem, (2 ⇒ 1)**: if `η ≠ 0` and every orbit is `Σ_η`-definable, `M` has a
`Π_{η+1}` Scott sentence. -/
theorem hasScottSentence_pi_succ_of_orbitDefinable (hη : η ≠ 0)
    (h : ∀ (n : ℕ) (a : Fin n → M), L.OrbitDefinable η a) :
    L.HasScottSentenceIn (pi (η + 1)) M := by
  choose ψ hψ e using h
  refine ⟨orbitScottSentence ψ, isPi_orbitScottSentence hη ψ hψ, ?_⟩
  have hM : M ⊨ω orbitScottSentence ψ := by
    rw [realize_orbitScottSentence]
    refine ⟨(e 0 _ _).2 ⟨Equiv.refl L M, rfl⟩, fun n p b hb => ?_⟩
    obtain ⟨σ, rfl⟩ := (e n p b).1 hb
    rw [realize_orbitStep]
    refine ⟨SameAtomicType.of_equiv σ p, fun x => ⟨σ x, ?_⟩, fun y => ⟨σ.symm y, ?_⟩⟩
    · exact (e _ _ _).2 ⟨σ, Fin.comp_snoc σ p x⟩
    · refine (e _ _ _).2 ⟨σ, ?_⟩
      rw [Fin.comp_snoc, Equiv.apply_symm_apply]
  intro N _ _
  refine ⟨fun hN => ?_, fun ⟨g⟩ => (Sentenceω.realize_iff_of_equiv g _).1 hM⟩
  rw [realize_orbitScottSentence] at hN
  obtain ⟨h0, hstep⟩ := hN
  refine nonempty_equiv_of_backForth (fun n p b => (ψ n p).Realize default b) h0
    (fun n p b h => ((realize_orbitStep ψ p b).1 (hstep n p b h)).1)
    (fun n p b h x => ((realize_orbitStep ψ p b).1 (hstep n p b h)).2.1 x)
    (fun n p b h y => ((realize_orbitStep ψ p b).1 (hstep n p b h)).2.2 y)

end Montalban

end Language

end FirstOrder
