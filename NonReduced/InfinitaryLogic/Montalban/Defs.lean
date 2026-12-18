/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.LowLevels
import InfinitaryLogic.Transfer

/-!
# Montalbán's theorem, stage 1: types, isolation, free tuples, definable orbits

Montalbán's theorem (`Montalban.Statement`, "A robuster Scott rank", Proc. AMS 2015; AGHT
Theorem 1.2), direction (1 ⇒ 2): in a countable language, if a countable structure `M` has a
`Π_{η+1}` Scott sentence, every automorphism orbit of a tuple is definable by a `Σ_η` formula.
This file holds the notions the proof is organized around.

* `L.PiTypeLE η a b`: the `Π_η`-type of `a` (in `M`) is contained in that of `b` (in `N`), that is
  every `Π_η` formula true of `a` is true of `b`; equivalently every `Σ_η` formula true of `b` is
  true of `a` (`piTypeLE_iff_sigma`). This is Montalbán's `ā ≤_η b̄` (`Π^in_η`-types), the
  *syntactic* back-and-forth relation. It is implied by the game relation `L.BF η a b`
  (`BF.piTypeLE`, from (T1)); the converse fails at level `1` for languages with infinitely many
  symbols (see `BackForth.lean`, and `KarpConverse` in `Targets.lean`), which is why the proof is
  written with `PiTypeLE` and not with `L.BF`. Levels may live in any universe, independent of the
  structures.
* `L.IsIsolated η a`: some `Σ_η` formula true of `a` in `M` implies, inside `M`, the whole
  `Π_η`-type of `a` ("the `Π_η`-type of `a` is `Σ_η`-isolated in `M`").
* `L.IsFree η a := ¬L.IsIsolated η a`: `a` is `η`-free.
* `L.IsMontalbanFree η a`: Montalbán's definition, "for every `β < η` and every `b̄` there are
  `ā', b̄'` with `ā b̄ ≤_β ā' b̄'` and `ā ≰_η ā'`". It implies `IsFree` for `η ≠ 0`
  (`IsMontalbanFree.isFree`, through the normal form). The converse can be shown for `η ≥ 2`
  (with the bad-set formulas of `Karp.lean`; not formalized). It **fails at `η = 1` under the
  literal reading in which `≤₀` means having the same full atomic type**, in languages with
  infinitely many relation symbols: with unary `Pᵢ`, `i ∈ ℕ`, and `M = {a} ∪ {bₙ}`,
  `a ∈ Pᵢ` for all `i`, `bₙ ∈ Pᵢ ↔ i ≠ n`, the element `a` is not Montalbán-`1`-free under that
  reading (only `a` has the full atomic type of `a`), yet its orbit `{a}` is not `Σ₁` definable
  (a finitary formula sees finitely many `Pᵢ`). So under that reading "no `1`-free tuple ⇒ orbits
  `Σ₁`-definable" fails for such languages. Montalbán probably intends, as is usual in computable
  structure theory, the atomic type of an `s`-tuple in the first `s` symbols only; then `≤₀` is
  finitary and the example does not apply. This is not an error in the source. The isolation form
  `IsFree` used here is stated with formulas and is the one the proof needs.
* `L.OrbitDefinable η a`: the automorphism orbit of `a` is defined in `M` by a `Σ_η` formula;
  `Montalban.Statement` asks for this for every tuple.

## Main results
* `PiTypeLE.refl`, `.trans`, `.mono`, `piTypeLE_iff_sigma`, `PiTypeLE.of_equiv`, `BF.piTypeLE`,
  `PiTypeLE.sameAtomicType`, `piTypeLE_zero_iff` (level `0` is having the same atomic type)
* `OrbitDefinable.isIsolated`, `OrbitDefinable.mono`, `IsMontalbanFree.isFree`,
  `isMontalbanFree_zero` (every tuple is Montalbán-`0`-free, so his notion needs `η ≥ 1`)
-/

universe u v w w' w'' w₁

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω

/-! ### The syntactic back-and-forth relation -/

section PiTypeLE

variable {M : Type w} {N : Type w'} {P : Type w''} [L.Structure M] [L.Structure N]
  [L.Structure P] {n : ℕ}

variable (L) in
/-- `(M, a) ≤_η (N, b)` syntactically: every `Π_η` formula (closure class `InClass .pi η`) true of
`a` in `M` is true of `b` in `N`. Montalbán, "A robuster Scott rank", Section 1 (`ā ≤_α b̄` via
`Π^in_α`-types); Ash-Knight Proposition 15.1 (2). Orientation as `L.BF`: `Π` formulas move from
left to right, `Σ` formulas from right to left (`piTypeLE_iff_sigma`). At `η = 0` it is having
the same atomic type (`piTypeLE_zero_iff`). The empty tuple compares the `Π_η` sentences. -/
def PiTypeLE (η : Ordinal.{w₁}) (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormulaω Empty n, φ.IsPi η → φ.Realize default a → φ.Realize default b

variable {η η' : Ordinal.{w₁}} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}

theorem PiTypeLE.refl (η : Ordinal.{w₁}) (a : Fin n → M) : L.PiTypeLE η a a :=
  fun _ _ h => h

theorem PiTypeLE.trans (h₁ : L.PiTypeLE η a b) (h₂ : L.PiTypeLE η b c) : L.PiTypeLE η a c :=
  fun φ hφ ha => h₂ φ hφ (h₁ φ hφ ha)

/-- Lower levels compare fewer formulas. -/
theorem PiTypeLE.mono (h : L.PiTypeLE η a b) (hle : η' ≤ η) : L.PiTypeLE η' a b :=
  fun φ hφ ha => h φ (hφ.mono hle) ha

/-- `Σ_η` formulas move from right to left. -/
theorem piTypeLE_iff_sigma : L.PiTypeLE η a b ↔
    ∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma η → φ.Realize default b → φ.Realize default a :=
  ⟨fun h φ hφ hb => Classical.byContradiction fun ha => h φ.not (InClass.not_dual hφ) ha hb,
    fun h φ hφ ha => Classical.byContradiction fun hb => h φ.not (InClass.not_dual hφ) hb ha⟩

/-- The `Σ` half, in dot notation. -/
theorem PiTypeLE.realize_of_isSigma (h : L.PiTypeLE η a b) {φ : L.BoundedFormulaω Empty n}
    (hφ : φ.IsSigma η) (hb : φ.Realize default b) : φ.Realize default a :=
  piTypeLE_iff_sigma.1 h φ hφ hb

/-- Isomorphisms preserve every formula, so the types are equal. -/
theorem PiTypeLE.of_equiv (g : M ≃[L] N) (η : Ordinal.{w₁}) (a : Fin n → M) :
    L.PiTypeLE η a (g ∘ a) := by
  intro φ _ ha
  rw [← Subsingleton.elim (g ∘ (default : Empty → M)) default, realize_equiv]
  exact ha

/-- The converse of `PiTypeLE.of_equiv`. -/
theorem PiTypeLE.of_equiv_symm (g : M ≃[L] N) (η : Ordinal.{w₁}) (a : Fin n → M) :
    L.PiTypeLE η (g ∘ a) a := by
  intro φ _ ha
  rwa [← Subsingleton.elim (g ∘ (default : Empty → M)) default, realize_equiv] at ha

/-- The game relation implies the syntactic one (transfer lemma (T1)). -/
theorem BF.piTypeLE {M N : Type w} [L.Structure M] [L.Structure N] {γ : Ordinal.{w}}
    {a : Fin n → M} {b : Fin n → N} (h : L.BF γ a b) : L.PiTypeLE γ a b :=
  fun _ hφ ha => h.realize_of_isPi hφ ha

/-- `PiTypeLE` at any level forces the same atomic type (atomic formulas and their negations are
quantifier-free, hence `Π_η` for every `η`). -/
theorem PiTypeLE.sameAtomicType (h : L.PiTypeLE η a b) : L.SameAtomicType a b := by
  rw [Atom.sameAtomicType_iff]
  refine fun x => ⟨fun hx => ?_, fun hx => Classical.byContradiction fun hx' => ?_⟩
  · rw [← Atom.realize_formula] at hx ⊢
    exact h _ (InClass.qf (Atom.isQF_formula x)) hx
  · rw [← Atom.realize_formula] at hx hx'
    exact h _ (InClass.qf (Atom.isQF_formula x).not) hx' hx

/-- Sanity: `≤₀` is having the same atomic type. -/
theorem piTypeLE_zero_iff : L.PiTypeLE (0 : Ordinal.{w₁}) a b ↔ L.SameAtomicType a b := by
  refine ⟨PiTypeLE.sameAtomicType, fun h φ hφ ha => ?_⟩
  exact (hφ.isQF_of_level_zero.realize_iff_of_sameAtomicType h).1 ha

end PiTypeLE

/-! ### Isolation, free tuples and definable orbits -/

section Isolation

variable {M : Type w} [L.Structure M] {n : ℕ} {η : Ordinal.{w₁}}

variable (L) in
/-- The `Π_η`-type of `a` is `Σ_η`-isolated in `M`: some `Σ_η` formula `ψ` is true of `a`, and
every tuple of `M` satisfying `ψ` satisfies every `Π_η` formula true of `a`. This is the negation
of "`a` is `η`-free" in the form the proof of Montalbán's theorem uses (see the module docstring
for the comparison with Montalbán's definition, `IsMontalbanFree`). -/
def IsIsolated (η : Ordinal.{w₁}) (a : Fin n → M) : Prop :=
  ∃ ψ : L.BoundedFormulaω Empty n, ψ.IsSigma η ∧ ψ.Realize default a ∧
    ∀ b : Fin n → M, ψ.Realize default b → L.PiTypeLE η a b

variable (L) in
/-- `a` is `η`-free: no `Σ_η` formula true of `a` implies, inside `M`, the `Π_η`-type of `a`. -/
def IsFree (η : Ordinal.{w₁}) (a : Fin n → M) : Prop :=
  ¬L.IsIsolated η a

variable (L) in
/-- Montalbán's `η`-free tuples ("A robuster Scott rank", Definition before Lemma 1.2): for every
`β < η` and every tuple `b`, there are `a'`, `b'` in `M` with `a b ≤_β a' b'` and `a ≰_η a'`
(`≤` is `PiTypeLE`). For `η = 0` every tuple is free (`isMontalbanFree_zero`). For `η ≠ 0` it
implies `IsFree` (`IsMontalbanFree.isFree`); the converse fails at `η = 1` when `≤₀` is read as
the same full atomic type (module docstring). -/
def IsMontalbanFree (η : Ordinal.{w₁}) (a : Fin n → M) : Prop :=
  ∀ β < η, ∀ (m : ℕ) (b : Fin m → M), ∃ (a' : Fin n → M) (b' : Fin m → M),
    L.PiTypeLE β (Fin.append a b) (Fin.append a' b') ∧ ¬L.PiTypeLE η a a'

variable (L) in
/-- The automorphism orbit of `a` is definable in `M` without parameters by a `Σ_η` formula. This
is the conclusion of `Montalban.Statement` for one tuple. -/
def OrbitDefinable (η : Ordinal.{w₁}) (a : Fin n → M) : Prop :=
  ∃ ψ : L.BoundedFormulaω Empty n, ψ.IsSigma η ∧
    ∀ b : Fin n → M, ψ.Realize default b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b

/-- Sanity: a definable orbit isolates the type (all members of the orbit have the type of `a`). -/
theorem OrbitDefinable.isIsolated {a : Fin n → M} (h : L.OrbitDefinable η a) :
    L.IsIsolated η a := by
  obtain ⟨ψ, hψ, e⟩ := h
  refine ⟨ψ, hψ, (e a).2 ⟨Equiv.refl L M, rfl⟩, fun b hb => ?_⟩
  obtain ⟨σ, rfl⟩ := (e b).1 hb
  exact PiTypeLE.of_equiv σ η a

theorem OrbitDefinable.mono {η' : Ordinal.{w₁}} {a : Fin n → M} (h : L.OrbitDefinable η a)
    (hle : η ≤ η') : L.OrbitDefinable η' a :=
  let ⟨ψ, hψ, e⟩ := h
  ⟨ψ, hψ.mono hle, e⟩

/-- Sanity: a tuple with a definable orbit is not free. -/
theorem OrbitDefinable.not_isFree {a : Fin n → M} (h : L.OrbitDefinable η a) :
    ¬L.IsFree η a :=
  not_not.2 h.isIsolated

/-- Sanity: every tuple is Montalbán-`0`-free (there is no `β < 0`). -/
theorem isMontalbanFree_zero (a : Fin n → M) : L.IsMontalbanFree (0 : Ordinal.{w₁}) a :=
  fun β hβ => absurd hβ (not_lt_bot (a := β))

/-- Montalbán-free tuples are free (`η ≠ 0`). Write an isolating formula in normal form
`⋁ᵢ ∃ȳ θᵢ` (`θᵢ ∈ Π_{βᵢ}`, `βᵢ < η`); a disjunct holds of `a` with a witness `b`; Montalbán's
condition at `βᵢ` and `b` gives `a'` satisfying the disjunct, hence the formula, but not the
`Π_η`-type of `a`. -/
theorem IsMontalbanFree.isFree (hη : η ≠ 0) {a : Fin n → M} (h : L.IsMontalbanFree η a) :
    L.IsFree η a := by
  rintro ⟨ψ, hψ, ha, hiso⟩
  obtain ⟨χ, hχ, e⟩ := (InClass.hasNF hψ : HasNF.{u, v, 0, w₁, w} _ _ _)
  obtain ⟨m, θ, β, hβ, hθ, rfl⟩ := hχ.sigma_data hη
  have ha' := (e M default a).2 ha
  simp only [realize_iSup, realize_exs] at ha'
  obtain ⟨i, ys, hys⟩ := ha'
  obtain ⟨a', b', hab, hne⟩ := h (β i) (hβ i) (m i) ys
  refine hne (hiso a' ((e M default a').1 ?_))
  simp only [realize_iSup, realize_exs]
  exact ⟨i, b', hab _ (hθ i).inClass hys⟩

end Isolation

end Language

end FirstOrder
