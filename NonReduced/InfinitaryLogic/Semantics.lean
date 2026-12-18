/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Syntax
import InfinitaryLogic.ForMathlib.Fin
import Mathlib.ModelTheory.Semantics

/-!
# Satisfaction for `L_{ω₁ω}`

`φ.Realize v xs` is Tarski satisfaction in an `L.Structure M`, with `v : α → M` for the free and
`xs : Fin n → M` for the bound variables, exactly as Mathlib's `BoundedFormula.Realize`; `iInf` is
read as `∀ i`. Sentences are read with `default : Empty → M`, and a formula in `n` variables is a
`L.BoundedFormulaω Empty n` read at a tuple `a : Fin n → M` (`φ.Realize default a`).

Reference: Ash-Knight, Section 6.1; [Sc, Section 2.4].

## Main definitions
* `BoundedFormulaω.Realize`, `Formulaω.Realize`, `Sentenceω.Realize` (notation `M ⊨ω φ`)

## Main results
* `realize_*` for every derived connective, `realize_exs`, `realize_alls`, `realize_iInfOf`,
  `realize_iSupOf`
* `Sentenceω.realize_iff` (unfolding of `M ⊨ω φ`) and the `@[simp]` lemmas
  `Sentenceω.realize_ex`, `realize_all`, `realize_not`, `realize_imp`, `realize_inf`,
  `realize_iInf`;
  on a `Sentenceω`, dot notation `φ.Realize` resolves to `Sentenceω.Realize`, so write
  `BoundedFormulaω.Realize φ …` for the formula-level reading
* `BoundedFormula.realize_toω`: Mathlib's finitary formulas mean the same thing here
* `realize_equiv`: invariance under `M ≃[L] N`; `Sentenceω.realize_iff_of_equiv`
-/

universe u v w u' w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {α : Type u'} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

namespace BoundedFormulaω

/-- Satisfaction of an `L_{ω₁ω}` formula: `v` interprets the free variables and `xs` the bound
ones; `iInf fs` holds when every `fs i` holds. -/
def Realize : ∀ {l} (_φ : L.BoundedFormulaω α l) (_v : α → M) (_xs : Fin l → M), Prop
  | _, falsum, _v, _xs => False
  | _, equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, rel R ts, v, xs => Structure.RelMap R fun i => (ts i).realize (Sum.elim v xs)
  | _, imp φ ψ, v, xs => Realize φ v xs → Realize ψ v xs
  | _, all φ, v, xs => ∀ x : M, Realize φ v (Fin.snoc xs x)
  | _, iInf fs, v, xs => ∀ i, Realize (fs i) v xs

variable {n : ℕ} {φ ψ : L.BoundedFormulaω α n} {v : α → M} {xs : Fin n → M}

@[simp]
theorem realize_falsum : (falsum : L.BoundedFormulaω α n).Realize v xs ↔ False :=
  Iff.rfl

@[simp]
theorem realize_bot : (⊥ : L.BoundedFormulaω α n).Realize v xs ↔ False :=
  Iff.rfl

@[simp]
theorem realize_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  Iff.rfl

@[simp]
theorem realize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).Realize v xs ↔ Structure.RelMap R fun i => (ts i).realize (Sum.elim v xs) :=
  Iff.rfl

@[simp]
theorem realize_imp : (φ.imp ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) :=
  Iff.rfl

@[simp]
theorem realize_all (φ : L.BoundedFormulaω α (n + 1)) :
    φ.all.Realize v xs ↔ ∀ x : M, φ.Realize v (Fin.snoc xs x) :=
  Iff.rfl

@[simp]
theorem realize_iInf (fs : ℕ → L.BoundedFormulaω α n) :
    (iInf fs).Realize v xs ↔ ∀ i, (fs i).Realize v xs :=
  Iff.rfl

@[simp]
theorem realize_not : φ.not.Realize v xs ↔ ¬φ.Realize v xs :=
  Iff.rfl

@[simp]
theorem realize_top : (⊤ : L.BoundedFormulaω α n).Realize v xs ↔ True := by
  simp [Top.top]

@[simp]
theorem realize_inf : (φ ⊓ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  change ¬(φ.Realize v xs → ¬ψ.Realize v xs) ↔ _
  tauto

@[simp]
theorem realize_sup : (φ ⊔ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  change (¬φ.Realize v xs → ψ.Realize v xs) ↔ _
  tauto

@[simp]
theorem realize_iff : (φ.iff ψ).Realize v xs ↔ (φ.Realize v xs ↔ ψ.Realize v xs) := by
  simp only [iff, realize_inf, realize_imp]
  tauto

@[simp]
theorem realize_ex (φ : L.BoundedFormulaω α (n + 1)) :
    φ.ex.Realize v xs ↔ ∃ x : M, φ.Realize v (Fin.snoc xs x) := by
  simp [ex]

@[simp]
theorem realize_iSup (fs : ℕ → L.BoundedFormulaω α n) :
    (iSup fs).Realize v xs ↔ ∃ i, (fs i).Realize v xs := by
  simp [iSup]

/-- A block of existential quantifiers is realized by a tuple appended to the bound variables. -/
theorem realize_exs (m : ℕ) (φ : L.BoundedFormulaω α (n + m)) :
    (exs m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys) := by
  induction m generalizing n with
  | zero => simp [exs, Fin.append_right_eq_self]
  | succ m ih =>
    simp only [exs, ih, realize_ex]
    refine ⟨fun ⟨ys, z, h⟩ => ⟨Fin.snoc ys z, by rwa [Fin.append_snoc]⟩, fun ⟨ys, h⟩ => ?_⟩
    exact ⟨Fin.init ys, ys (Fin.last m), by rwa [← Fin.append_snoc, Fin.snoc_init_self]⟩

/-- A block of universal quantifiers is realized by every tuple appended to the bound variables. -/
theorem realize_alls (m : ℕ) (φ : L.BoundedFormulaω α (n + m)) :
    (alls m φ).Realize v xs ↔ ∀ ys : Fin m → M, φ.Realize v (Fin.append xs ys) := by
  induction m generalizing n with
  | zero => simp [alls, Fin.append_right_eq_self]
  | succ m ih =>
    simp only [alls, ih, realize_all]
    refine ⟨fun h ys => ?_, fun h ys z => by rw [← Fin.append_snoc]; exact h _⟩
    simpa only [← Fin.append_snoc, Fin.snoc_init_self] using h (Fin.init ys) (ys (Fin.last m))

@[simp]
theorem realize_finInf (l : List (L.BoundedFormulaω α n)) :
    (finInf l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l <;> simp [finInf, *]

@[simp]
theorem realize_finSup (l : List (L.BoundedFormulaω α n)) :
    (finSup l).Realize v xs ↔ ∃ φ ∈ l, φ.Realize v xs := by
  induction l <;> simp [finSup, *]

theorem realize_iInfOf {ι : Type*} [Countable ι] (f : ι → L.BoundedFormulaω α n) :
    (iInfOf f).Realize v xs ↔ ∀ i, (f i).Realize v xs := by
  let := Encodable.ofCountable ι
  simp only [iInfOf, realize_iInf]
  refine ⟨fun h i => by simpa [Encodable.decode₂_encode] using h (Encodable.encode i),
    fun h k => ?_⟩
  cases Encodable.decode₂ ι k with
  | none => simp
  | some i => simpa using h i

theorem realize_iSupOf {ι : Type*} [Countable ι] (f : ι → L.BoundedFormulaω α n) :
    (iSupOf f).Realize v xs ↔ ∃ i, (f i).Realize v xs := by
  let := Encodable.ofCountable ι
  simp only [iSupOf, realize_iSup]
  refine ⟨fun ⟨k, hk⟩ => ?_,
    fun ⟨i, hi⟩ => ⟨Encodable.encode i, by simpa [Encodable.decode₂_encode] using hi⟩⟩
  cases h : Encodable.decode₂ ι k with
  | none => simp [h] at hk
  | some i => exact ⟨i, by simpa [h] using hk⟩

/-- Satisfaction is invariant under isomorphism (more generally under any bijective strong
homomorphism class). -/
theorem realize_equiv (g : M ≃[L] N) (φ : L.BoundedFormulaω α n) {v : α → M}
    {xs : Fin n → M} : φ.Realize (g ∘ v) (g ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [realize_equal, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq g]
  | rel R ts =>
    simp only [realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel g _ _
  | imp φ ψ ih₁ ih₂ => simp only [realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [realize_all]
    refine ⟨fun h a => ?_, fun h a => ?_⟩
    · simpa only [← Fin.comp_snoc, ih] using h (g a)
    · have h' := h (g.symm a)
      rwa [← ih, Fin.comp_snoc, Equiv.apply_symm_apply] at h'
  | iInf fs ih => simp only [realize_iInf, ih]

end BoundedFormulaω

namespace BoundedFormula

/-- The `L_{ω₁ω}` reading of a finitary formula is Mathlib's. -/
@[simp]
theorem realize_toω {n : ℕ} (φ : L.BoundedFormula α n) {v : α → M} {xs : Fin n → M} :
    φ.toω.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => rfl
  | rel R ts => rfl
  | imp φ ψ ih₁ ih₂ => simp only [toω, BoundedFormulaω.realize_imp, ih₁, ih₂, realize_imp]
  | all φ ih => simp only [toω, BoundedFormulaω.realize_all, ih, realize_all]

end BoundedFormula

namespace Formulaω

/-- A formula with free variables `α` is read at an assignment `v : α → M`. -/
def Realize (φ : L.Formulaω α) (v : α → M) : Prop :=
  BoundedFormulaω.Realize φ v default

end Formulaω

variable (M) in
/-- A sentence holds in `M`. -/
def Sentenceω.Realize (φ : L.Sentenceω) : Prop :=
  Formulaω.Realize φ (default : Empty → M)

@[inherit_doc Sentenceω.Realize]
infixl:51 " ⊨ω " => Sentenceω.Realize

namespace Sentenceω

variable {φ ψ : L.Sentenceω}

/-- Unfolding of `M ⊨ω φ`. -/
theorem realize_iff :
    M ⊨ω φ ↔ BoundedFormulaω.Realize φ (default : Empty → M) (default : Fin 0 → M) :=
  Iff.rfl

theorem snoc_default (x : M) : (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) = ![x] := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

@[simp]
theorem realize_ex (φ : L.BoundedFormulaω Empty 1) :
    M ⊨ω φ.ex ↔ ∃ x : M, BoundedFormulaω.Realize φ default ![x] := by
  simp only [realize_iff, BoundedFormulaω.realize_ex, snoc_default]

@[simp]
theorem realize_all (φ : L.BoundedFormulaω Empty 1) :
    M ⊨ω φ.all ↔ ∀ x : M, BoundedFormulaω.Realize φ default ![x] := by
  simp only [realize_iff, BoundedFormulaω.realize_all, snoc_default]

@[simp]
theorem realize_not : M ⊨ω φ.not ↔ ¬M ⊨ω φ :=
  Iff.rfl

@[simp]
theorem realize_imp : M ⊨ω φ.imp ψ ↔ (M ⊨ω φ → M ⊨ω ψ) :=
  Iff.rfl

@[simp]
theorem realize_inf : M ⊨ω φ ⊓ ψ ↔ M ⊨ω φ ∧ M ⊨ω ψ :=
  BoundedFormulaω.realize_inf

@[simp]
theorem realize_iInf (fs : ℕ → L.Sentenceω) :
    M ⊨ω BoundedFormulaω.iInf fs ↔ ∀ i, M ⊨ω fs i :=
  Iff.rfl

/-- Sentences of `L_{ω₁ω}` cannot tell isomorphic structures apart. -/
theorem realize_iff_of_equiv (g : M ≃[L] N) (φ : L.Sentenceω) : M ⊨ω φ ↔ N ⊨ω φ := by
  rw [realize_iff, realize_iff, ← BoundedFormulaω.realize_equiv g φ,
    Subsingleton.elim (g ∘ (default : Empty → M)) default,
    Subsingleton.elim (g ∘ (default : Fin 0 → M)) default]

end Sentenceω

end Language

end FirstOrder
