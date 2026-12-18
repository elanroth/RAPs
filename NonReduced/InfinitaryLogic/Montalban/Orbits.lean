/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Defs
import InfinitaryLogic.Montalban.BackForth

/-!
# Montalbán's theorem, stage 2: no free tuple gives definable orbits

`orbitDefinable_of_forall_isIsolated`: if `η ≠ 0` and no tuple of the
countable structure `M` is `η`-free (every `Π_η`-type of a tuple is isolated in `M` by a `Σ_η`
formula), then every automorphism orbit is `Σ_η`-definable, by the isolating formula. This is the
direction "(U4) ⇒ (U1)" of Montalbán, "A robuster Scott rank", Theorem 1.1, for the notion of
freeness of `Defs.lean`. With `OrbitDefinable.isIsolated` it gives
`forall_orbitDefinable_iff_forall_isIsolated`. No countability of the language is needed: the
atomic types are compared formula by formula (`PiTypeLE.sameAtomicType`).

## Proof
Choose an isolating `Σ_η` formula `ψ_a` for each tuple `a`.
1. *Symmetry.* If `a ≤_η b` (`PiTypeLE`) then `b ≤_η a`: `ψ_b` is `Σ_η` and true of `b`, so true
   of `a` (`Σ_η` formulas move from right to left), and it implies the type of `b`.
2. *Back and forth.* `{(a, b) : a ≤_η b}` is a back-and-forth system: the atomic types agree
   (`PiTypeLE.sameAtomicType`); given `x`, the formula `∃y ψ_{a x}(x̄, y)` is `Σ_η` (`η ≠ 0`) and
   true of `a`, so true of `b` (by symmetry `b ≤_η a`), and a witness `y` gives `a x ≤_η b y`; back
   is forth with the sides swapped, by symmetry. So `a ≤_η b` gives an automorphism `σ` with
   `σ ∘ a = b` (`exists_equiv_of_backForth`).
3. Hence `ψ_a` defines the orbit: `ψ_a(b)` gives `a ≤_η b`, hence an automorphism; conversely
   formulas are invariant under automorphisms.
-/

universe u v w w₁

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω

section

variable {M : Type w} [L.Structure M] {η : Ordinal.{w₁}}

/-- Step 1: if every tuple is isolated, `≤_η` is symmetric on the tuples of `M`. -/
theorem PiTypeLE.symm_of_isIsolated {n : ℕ} {a b : Fin n → M} (hb : L.IsIsolated η b)
    (h : L.PiTypeLE η a b) : L.PiTypeLE η b a := by
  obtain ⟨ψ, hψ, hψb, hiso⟩ := hb
  exact hiso a (h.realize_of_isSigma hψ hψb)

/-- Step 2, forth: an extension on the left is matched on the right. -/
theorem PiTypeLE.exists_snoc_of_isIsolated (hη : η ≠ 0) {n : ℕ} {a b : Fin n → M}
    (hiso : ∀ c : Fin n → M, L.IsIsolated η c) (hext : ∀ c : Fin (n + 1) → M, L.IsIsolated η c)
    (h : L.PiTypeLE η a b) (x : M) : ∃ y : M, L.PiTypeLE η (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨ψ, hψ, hψa, hψiso⟩ := hext (Fin.snoc a x)
  have hba : L.PiTypeLE η b a := h.symm_of_isIsolated (hiso b)
  have hex : ψ.ex.Realize default a := (realize_ex ψ).2 ⟨x, hψa⟩
  obtain ⟨y, hy⟩ := (realize_ex ψ).1 (hba.realize_of_isSigma (InClass.ex hη hψ) hex)
  exact ⟨y, hψiso _ hy⟩

end

/-- Steps 1 and 2: if every tuple of the countable structure `M` is isolated at level `η ≠ 0`,
tuples with `a ≤_η b` are automorphic. -/
theorem exists_equiv_of_piTypeLE {M : Type w} [L.Structure M] [Countable M] {η : Ordinal.{w₁}}
    (hη : η ≠ 0) (h : ∀ (n : ℕ) (a : Fin n → M), L.IsIsolated η a) {n : ℕ} {a b : Fin n → M}
    (hab : L.PiTypeLE η a b) : ∃ σ : M ≃[L] M, σ ∘ a = b := by
  refine exists_equiv_of_backForth (fun n a b => L.PiTypeLE η a b)
    (fun n a b hab => hab.sameAtomicType)
    (fun n a b hab x => hab.exists_snoc_of_isIsolated hη (h n) (h (n + 1)) x)
    (fun n a b hab y => ?_) a b hab
  obtain ⟨x, hx⟩ :=
    (hab.symm_of_isIsolated (h n b)).exists_snoc_of_isIsolated hη (h n) (h (n + 1)) y
  exact ⟨x, hx.symm_of_isIsolated (h (n + 1) _)⟩

/-- **Stage 2: no free tuple gives definable orbits.** If `η ≠ 0` and every tuple of the
countable structure `M` is isolated at level `η` (no tuple is `η`-free), the automorphism orbit
of every tuple is defined by a `Σ_η` formula. -/
theorem orbitDefinable_of_forall_isIsolated {M : Type w} [L.Structure M] [Countable M]
    {η : Ordinal.{w₁}} (hη : η ≠ 0) (h : ∀ (n : ℕ) (a : Fin n → M), L.IsIsolated η a) {n : ℕ}
    (a : Fin n → M) : L.OrbitDefinable η a := by
  obtain ⟨ψ, hψ, hψa, hψiso⟩ := h n a
  refine ⟨ψ, hψ, fun b => ⟨fun hb => exists_equiv_of_piTypeLE hη h (hψiso b hb), ?_⟩⟩
  rintro ⟨σ, rfl⟩
  rwa [← Subsingleton.elim (σ ∘ (default : Empty → M)) default, realize_equiv]

/-- For `η ≠ 0`, all orbits are `Σ_η`-definable iff no tuple is `η`-free. -/
theorem forall_orbitDefinable_iff_forall_isIsolated {M : Type w} [L.Structure M] [Countable M]
    {η : Ordinal.{w₁}} (hη : η ≠ 0) :
    (∀ (n : ℕ) (a : Fin n → M), L.OrbitDefinable η a) ↔
      ∀ (n : ℕ) (a : Fin n → M), L.IsIsolated η a :=
  ⟨fun h n a => (h n a).isIsolated, fun h _ a => orbitDefinable_of_forall_isIsolated hη h a⟩

end Language

end FirstOrder
