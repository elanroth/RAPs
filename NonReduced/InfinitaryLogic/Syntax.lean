/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.ModelTheory.Complexity

/-!
# Syntax of `L_{ω₁ω}` over a Mathlib first-order language

`L.BoundedFormulaω α n` is Mathlib's `L.BoundedFormula α n` with one more constructor, a
conjunction `iInf` of a family indexed by `ℕ`. Terms, languages and the de Bruijn treatment of bound
variables (`α` free variables, `Fin n` bound variables, `all` binds the last one) are Mathlib's.

Countable conjunctions are indexed by `ℕ`. A conjunction over a countable type `ι` is reindexed
through `Encodable` (`iInfOf`); an empty one becomes `⊤`. Disjunction, `∃`, negation, finite
connectives and blocks of quantifiers are defined from the six constructors.

Reference: Ash–Knight, *Computable Structures and the Hyperarithmetical Hierarchy*, §6.4 (Lemma 6.1,
Theorem 6.2), pp. 93–94;
[Sc, Section 2.4] ("Definability"); [M].

## Main definitions
* `FirstOrder.Language.BoundedFormulaω`, `Formulaω`, `Sentenceω`
* `BoundedFormulaω.not`, `ex`, `iSup`, `exs`, `alls`, `finInf`, `finSup`, `iInfOf`, `iSupOf`
* `BoundedFormula.toω`: the embedding of Mathlib's finitary formulas
* `BoundedFormulaω.IsQF`: finitary quantifier-free formulas (the class `Σ₀ = Π₀`)
-/

universe u v u'

namespace FirstOrder

namespace Language

variable (L : Language.{u, v}) (α : Type u')

/-- Formulas of `L_{ω₁ω}` with free variables indexed by `α` and `n` bound variables in scope
(indexed by `Fin n`), as in Mathlib's `BoundedFormula`. The constructors are Mathlib's five
(`falsum`, `equal`, `rel`, `imp`, `all`) and `iInf`, the conjunction of a sequence of formulas.
Every countable conjunction is an `iInf` after reindexing by `ℕ` (`iInfOf`); disjunctions,
negation and `∃` are derived.

Caveat: for an infinite type `α` of free variables, an `iInf` may mention infinitely
many free variables, which `L_{ω₁ω}` does not allow. Nothing in the project uses this: every
formula has `α = Empty` (free variables are bound variables `Fin n`, read at a tuple). -/
inductive BoundedFormulaω : ℕ → Type max u v u'
  | falsum {n} : BoundedFormulaω n
  | equal {n} (t₁ t₂ : L.Term (α ⊕ (Fin n))) : BoundedFormulaω n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ (Fin n))) : BoundedFormulaω n
  /-- Implication. -/
  | imp {n} (f₁ f₂ : BoundedFormulaω n) : BoundedFormulaω n
  /-- Universal quantifier over the last bound variable `n`. -/
  | all {n} (f : BoundedFormulaω (n + 1)) : BoundedFormulaω n
  /-- Countable conjunction of a sequence of formulas. -/
  | iInf {n} (fs : ℕ → BoundedFormulaω n) : BoundedFormulaω n

/-- `L_{ω₁ω}` formulas with free variables `α` and no bound variable in scope. -/
abbrev Formulaω :=
  L.BoundedFormulaω α 0

/-- `L_{ω₁ω}` sentences. -/
abbrev Sentenceω :=
  L.Formulaω Empty

variable {L α}

namespace BoundedFormulaω

variable {n : ℕ}

instance : Inhabited (L.BoundedFormulaω α n) :=
  ⟨falsum⟩

/-- Negation, `φ → ⊥`. -/
def not (φ : L.BoundedFormulaω α n) : L.BoundedFormulaω α n :=
  φ.imp falsum

instance : Bot (L.BoundedFormulaω α n) :=
  ⟨falsum⟩

instance : Top (L.BoundedFormulaω α n) :=
  ⟨(⊥ : L.BoundedFormulaω α n).not⟩

/-- Binary conjunction, `¬(φ → ¬ψ)`. -/
instance : Min (L.BoundedFormulaω α n) :=
  ⟨fun φ ψ => (φ.imp ψ.not).not⟩

/-- Binary disjunction, `¬φ → ψ`. -/
instance : Max (L.BoundedFormulaω α n) :=
  ⟨fun φ ψ => φ.not.imp ψ⟩

/-- Biconditional. -/
def iff (φ ψ : L.BoundedFormulaω α n) : L.BoundedFormulaω α n :=
  φ.imp ψ ⊓ ψ.imp φ

/-- Existential quantifier over the last bound variable, `¬∀¬`. -/
def ex (φ : L.BoundedFormulaω α (n + 1)) : L.BoundedFormulaω α n :=
  φ.not.all.not

/-- Countable disjunction of a sequence, `¬⋀ᵢ¬φᵢ`. -/
def iSup (fs : ℕ → L.BoundedFormulaω α n) : L.BoundedFormulaω α n :=
  (iInf fun i => (fs i).not).not

/-- A block of `m` existential quantifiers: binds the variables `n, …, n + m - 1`. -/
def exs : ∀ {n : ℕ} (m : ℕ), L.BoundedFormulaω α (n + m) → L.BoundedFormulaω α n
  | _, 0, φ => φ
  | _, m + 1, φ => exs m φ.ex

/-- A block of `m` universal quantifiers: binds the variables `n, …, n + m - 1`. -/
def alls : ∀ {n : ℕ} (m : ℕ), L.BoundedFormulaω α (n + m) → L.BoundedFormulaω α n
  | _, 0, φ => φ
  | _, m + 1, φ => alls m φ.all

/-- Finite conjunction of a list (`⊤` for the empty list). Finite conjunctions are kept apart from
`iInf` because `Σ_α` is closed under finite but not under countable conjunctions. -/
def finInf : List (L.BoundedFormulaω α n) → L.BoundedFormulaω α n
  | [] => ⊤
  | φ :: l => φ ⊓ finInf l

/-- Finite disjunction of a list (`⊥` for the empty list). -/
def finSup : List (L.BoundedFormulaω α n) → L.BoundedFormulaω α n
  | [] => ⊥
  | φ :: l => φ ⊔ finSup l

/-- Countable conjunction over a countable index type, reindexed by `ℕ` through `Encodable`;
indices that decode to nothing contribute `⊤`. -/
noncomputable def iInfOf {ι : Type*} [Countable ι] (f : ι → L.BoundedFormulaω α n) :
    L.BoundedFormulaω α n :=
  letI := Encodable.ofCountable ι
  iInf fun k => (Encodable.decode₂ ι k).elim ⊤ f

/-- Countable disjunction over a countable index type; indices that decode to nothing contribute
`⊥`, so the disjunction over an empty type is `⊥`. -/
noncomputable def iSupOf {ι : Type*} [Countable ι] (f : ι → L.BoundedFormulaω α n) :
    L.BoundedFormulaω α n :=
  letI := Encodable.ofCountable ι
  iSup fun k => (Encodable.decode₂ ι k).elim ⊥ f

/-- Finitary quantifier-free formulas: built from `⊥`, equations and relations by `→`. This is the
class `Σ₀ = Π₀` of Ash–Knight (§6.4, pp. 93–94) and of [M]. -/
inductive IsQF : L.BoundedFormulaω α n → Prop
  | falsum : IsQF falsum
  | equal (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsQF (equal t₁ t₂)
  | rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : IsQF (rel R ts)
  | imp {φ ψ : L.BoundedFormulaω α n} : IsQF φ → IsQF ψ → IsQF (φ.imp ψ)

namespace IsQF

variable {φ ψ : L.BoundedFormulaω α n}

theorem not (h : φ.IsQF) : φ.not.IsQF :=
  h.imp falsum

theorem bot : (⊥ : L.BoundedFormulaω α n).IsQF :=
  falsum

theorem top : (⊤ : L.BoundedFormulaω α n).IsQF :=
  falsum.not

theorem inf (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ ⊓ ψ).IsQF :=
  (hφ.imp hψ.not).not

theorem sup (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ ⊔ ψ).IsQF :=
  hφ.not.imp hψ

theorem finInf {l : List (L.BoundedFormulaω α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (BoundedFormulaω.finInf l).IsQF := by
  induction l with
  | nil => exact top
  | cons φ l ih =>
    exact inf (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem finSup {l : List (L.BoundedFormulaω α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (BoundedFormulaω.finSup l).IsQF := by
  induction l with
  | nil => exact bot
  | cons φ l ih =>
    exact sup (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- A finitary quantifier-free formula contains no `iInf`. -/
theorem not_iInf (fs : ℕ → L.BoundedFormulaω α n) : ¬(iInf fs).IsQF :=
  nofun

/-- A finitary quantifier-free formula contains no `all`. -/
theorem not_all (φ : L.BoundedFormulaω α (n + 1)) : ¬φ.all.IsQF :=
  nofun

end IsQF

end BoundedFormulaω

namespace BoundedFormula

/-- Mathlib's finitary formulas are `L_{ω₁ω}` formulas. -/
@[coe]
def toω : ∀ {n}, L.BoundedFormula α n → L.BoundedFormulaω α n
  | _, falsum => .falsum
  | _, equal t₁ t₂ => .equal t₁ t₂
  | _, rel R ts => .rel R ts
  | _, imp φ ψ => .imp φ.toω ψ.toω
  | _, all φ => .all φ.toω

instance {n : ℕ} : Coe (L.BoundedFormula α n) (L.BoundedFormulaω α n) :=
  ⟨toω⟩

theorem toω_injective {n : ℕ} : Function.Injective (toω : L.BoundedFormula α n → _) := by
  intro φ ψ h
  induction φ with
  | falsum => cases ψ <;> first | rfl | cases h
  | equal t₁ t₂ => cases ψ <;> first | (cases h; rfl) | cases h
  | rel R ts => cases ψ <;> first | (cases h; rfl) | cases h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> try cases h
    case imp ψ₁ ψ₂ =>
      simp only [toω, BoundedFormulaω.imp.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
  | all φ ih =>
    cases ψ <;> try cases h
    case all ψ =>
      simp only [toω, BoundedFormulaω.all.injEq] at h
      rw [ih h]

/-- Mathlib's quantifier-free formulas are exactly sent to quantifier-free formulas. -/
theorem IsQF.toω {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) : φ.toω.IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact .equal t₁ t₂
    | rel R ts => exact .rel R ts
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

end BoundedFormula

end Language

end FirstOrder
