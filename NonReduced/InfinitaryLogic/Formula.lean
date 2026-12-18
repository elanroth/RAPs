/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Semantics

/-!
# Operations on terms and `L_{ω₁ω}` formulas

Lifting a term past a new bound variable (`Term.liftBound`), used by every formula built as a
function of terms (Barker's `φ_β`), and the formula operations of Mathlib's
`BoundedFormula` (`relabel`, `liftAt`, `castLE`) extended to `L_{ω₁ω}` (the `iInf` case added).

All renamings of bound variables go through one operation, `BoundedFormulaω.mapBound f φ`, which
renames the bound variables `Fin k` in scope along `f : Fin k → Fin k'` and leaves variables bound
inside `φ` alone (they stay last). Its meaning is `realize_mapBound`: `mapBound f φ` holds at `xs`
iff `φ` holds at `xs ∘ f`. `castLE` and `liftAt` are instances of it; `relabel` (which also moves
free variables to bound ones) is defined by its own recursion, as in Mathlib.

Reference: Mathlib `ModelTheory/Syntax.lean`.

## Main definitions
* `FirstOrder.Language.Term.liftBound`: `t ↦ t` read with one more bound variable in scope
* `BoundedFormulaω.mapBound`, `BoundedFormulaω.liftFun`, `BoundedFormulaω.liftFunN`
* `BoundedFormulaω.castLE`, `BoundedFormulaω.liftAt`, `BoundedFormulaω.relabel`

## Main results
* `Term.realize_liftBound`: the lifted term does not see the new variable
* `realize_mapBound`, `realize_castLE`, `realize_castLE_of_eq`, `realize_liftAt`,
  `realize_liftAt_one_self`, `realize_relabel`
* `mapBound_exs`, `mapBound_alls`, `mapBound_iSup`, `mapBound_iInf`: `mapBound` commutes with
  quantifier blocks and countable connectives (syntactically); `IsQF.mapBound`
-/

universe u v u' w

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]

namespace Term

/-- A term over `α ⊕ Fin n` read over `α ⊕ Fin (n + 1)`: the bound variable `i` stays `i`
(`Fin.castSucc`), and the new variable `n` (the one bound by an `∃`/`∀` placed in front of the
term) does not occur. Convention: free variables are untouched. -/
def liftBound {n : ℕ} (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- The lifted term evaluated with one more value appended is the original term. -/
@[simp]
theorem realize_liftBound {n : ℕ} (t : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (x : M) :
    t.liftBound.realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  simp only [liftBound, realize_relabel]
  congr 1
  funext i
  rcases i with i | i <;> simp

/-- Sanity: a lifted bound variable is the same variable, cast. -/
theorem liftBound_var_inr {n : ℕ} (i : Fin n) :
    (var (Sum.inr i) : L.Term (α ⊕ Fin n)).liftBound = var (Sum.inr i.castSucc) :=
  rfl

end Term

namespace BoundedFormulaω

variable {k k' : ℕ}

/-- A map of bound variables extended past one new last variable (the one bound by `∀`): old
variables go where `f` sends them, the new last variable to the new last variable. -/
def liftFun (f : Fin k → Fin k') : Fin (k + 1) → Fin (k' + 1) :=
  Fin.snoc (α := fun _ => Fin (k' + 1)) (fun i => (f i).castSucc) (Fin.last k')

@[simp]
theorem liftFun_castSucc (f : Fin k → Fin k') (i : Fin k) :
    liftFun f i.castSucc = (f i).castSucc := by
  simp [liftFun]

@[simp]
theorem liftFun_last (f : Fin k → Fin k') : liftFun f (Fin.last k) = Fin.last k' := by
  simp [liftFun]

theorem snoc_comp_liftFun (f : Fin k → Fin k') (xs : Fin k' → M) (x : M) :
    (Fin.snoc xs x : Fin (k' + 1) → M) ∘ liftFun f = Fin.snoc (xs ∘ f) x := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- `liftFun` iterated `m` times: the extension of `f` past a block of `m` new variables. -/
def liftFunN : ∀ (m : ℕ), (Fin k → Fin k') → Fin (k + m) → Fin (k' + m)
  | 0, f => f
  | m + 1, f => liftFun (liftFunN m f)

/-- Rename the bound variables in scope along `f : Fin k → Fin k'`. Variables bound inside the
formula are not renamed (under `∀` the map is extended by `liftFun`); free variables `α` are
untouched. Meaning: `realize_mapBound`. -/
def mapBound : ∀ {k k' : ℕ}, (Fin k → Fin k') → L.BoundedFormulaω α k → L.BoundedFormulaω α k'
  | _, _, _, falsum => falsum
  | _, _, f, equal t₁ t₂ => equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, rel R ts => rel R fun i => (ts i).relabel (Sum.map id f)
  | _, _, f, imp φ ψ => imp (mapBound f φ) (mapBound f ψ)
  | _, _, f, all φ => all (mapBound (liftFun f) φ)
  | _, _, f, iInf fs => iInf fun i => mapBound f (fs i)

/-- `mapBound f φ` holds at `xs` iff `φ` holds at `xs ∘ f`. -/
@[simp]
theorem realize_mapBound (f : Fin k → Fin k') (φ : L.BoundedFormulaω α k) {v : α → M}
    {xs : Fin k' → M} : (mapBound f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing k' with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [mapBound, realize_equal, Term.realize_relabel, Sum.elim_comp_map,
      Function.comp_id]
  | rel R ts =>
    simp only [mapBound, realize_rel, Term.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  | imp φ ψ ih₁ ih₂ => simp only [mapBound, realize_imp, ih₁, ih₂]
  | all φ ih => simp only [mapBound, realize_all, ih, snoc_comp_liftFun]
  | iInf fs ih => simp only [mapBound, realize_iInf, ih]

/-- Sanity: renaming along the identity changes no truth value. -/
theorem realize_mapBound_id (φ : L.BoundedFormulaω α k) {v : α → M} {xs : Fin k → M} :
    (mapBound id φ).Realize v xs ↔ φ.Realize v xs :=
  realize_mapBound _ _

theorem mapBound_not (f : Fin k → Fin k') (φ : L.BoundedFormulaω α k) :
    mapBound f φ.not = (mapBound f φ).not :=
  rfl

theorem mapBound_ex (f : Fin k → Fin k') (φ : L.BoundedFormulaω α (k + 1)) :
    mapBound f φ.ex = (mapBound (liftFun f) φ).ex :=
  rfl

theorem mapBound_iInf (f : Fin k → Fin k') (fs : ℕ → L.BoundedFormulaω α k) :
    mapBound f (iInf fs) = iInf fun i => mapBound f (fs i) :=
  rfl

theorem mapBound_iSup (f : Fin k → Fin k') (fs : ℕ → L.BoundedFormulaω α k) :
    mapBound f (iSup fs) = iSup fun i => mapBound f (fs i) :=
  rfl

/-- Renaming commutes with a block of existential quantifiers. -/
theorem mapBound_exs (f : Fin k → Fin k') (m : ℕ) (φ : L.BoundedFormulaω α (k + m)) :
    mapBound f (exs m φ) = exs m (mapBound (liftFunN m f) φ) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih φ.ex

/-- Renaming commutes with a block of universal quantifiers. -/
theorem mapBound_alls (f : Fin k → Fin k') (m : ℕ) (φ : L.BoundedFormulaω α (k + m)) :
    mapBound f (alls m φ) = alls m (mapBound (liftFunN m f) φ) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih φ.all

theorem IsQF.mapBound {φ : L.BoundedFormulaω α k} (h : φ.IsQF) (f : Fin k → Fin k') :
    (φ.mapBound f).IsQF := by
  induction h with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel _ _
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

/-- Read a formula with `m` bound variables in scope as one with `n ≥ m` (the extra variables do
not occur). As Mathlib's `BoundedFormula.castLE`. -/
def castLE {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormulaω α m) : L.BoundedFormulaω α n :=
  mapBound (Fin.castLE h) φ

theorem realize_castLE {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormulaω α m) {v : α → M}
    {xs : Fin n → M} : (φ.castLE h).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castLE h) :=
  realize_mapBound _ _

/-- Mathlib's `BoundedFormula.realize_castLE_of_eq`. -/
theorem realize_castLE_of_eq {m n : ℕ} (h : m = n) {h' : m ≤ n} {φ : L.BoundedFormulaω α m}
    {v : α → M} {xs : Fin n → M} : (φ.castLE h').Realize v xs ↔ φ.Realize v (xs ∘ Fin.cast h) :=
  realize_mapBound _ _

/-- Insert `n'` new bound variables at position `m`: variable `i < m` stays, variable `i ≥ m`
becomes `i + n'`. Unlike Mathlib's `BoundedFormula.liftAt`, variables bound inside `φ` are never
shifted, so `realize_liftAt` needs no hypothesis `m ≤ n`; for `m ≤ n` the two agree in meaning. -/
def liftAt {n : ℕ} (n' m : ℕ) (φ : L.BoundedFormulaω α n) : L.BoundedFormulaω α (n + n') :=
  mapBound (fun i : Fin n => if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n') φ

theorem realize_liftAt {n n' m : ℕ} {φ : L.BoundedFormulaω α n} {v : α → M}
    {xs : Fin (n + n') → M} :
    (φ.liftAt n' m).Realize v xs ↔
      φ.Realize v (xs ∘ fun i => if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') :=
  realize_mapBound _ _

@[simp]
theorem realize_liftAt_one_self {n : ℕ} {φ : L.BoundedFormulaω α n} {v : α → M}
    {xs : Fin (n + 1) → M} : (φ.liftAt 1 n).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castSucc) := by
  rw [realize_liftAt]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  simp only [Function.comp_apply, i.is_lt, ite_true]
  rfl

/-- Relabel the free variables along `g : α → β ⊕ Fin m`: free variables sent to `Fin m` become
the first `m` bound variables, and the `k` bound variables in scope are shifted by `m`. As
Mathlib's `BoundedFormula.relabel`. -/
def relabel {β : Type*} {m : ℕ} (g : α → β ⊕ Fin m) :
    ∀ {k : ℕ}, L.BoundedFormulaω α k → L.BoundedFormulaω β (m + k)
  | _, falsum => falsum
  | k, equal t₁ t₂ =>
    equal (t₁.relabel (BoundedFormula.relabelAux g k)) (t₂.relabel (BoundedFormula.relabelAux g k))
  | k, rel R ts => rel R fun i => (ts i).relabel (BoundedFormula.relabelAux g k)
  | _, imp φ ψ => imp (relabel g φ) (relabel g ψ)
  | _, all φ => all (relabel g φ)
  | _, iInf fs => iInf fun i => relabel g (fs i)

/-- Mathlib's `BoundedFormula.realize_relabel`, with the `iInf` case. -/
@[simp]
theorem realize_relabel {β : Type*} {m k : ℕ} (g : α → β ⊕ Fin m) (φ : L.BoundedFormulaω α k)
    {v : β → M} {xs : Fin (m + k) → M} :
    (φ.relabel g).Realize v xs ↔
      φ.Realize (Sum.elim v (xs ∘ Fin.castAdd k) ∘ g) (xs ∘ Fin.natAdd m) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [relabel, realize_equal, Term.realize_relabel,
      BoundedFormula.sumElim_comp_relabelAux]
  | rel R ts =>
    simp only [relabel, realize_rel, Term.realize_relabel, BoundedFormula.sumElim_comp_relabelAux]
  | imp φ ψ ih₁ ih₂ => simp only [relabel, realize_imp, ih₁, ih₂]
  | all φ ih => simp only [relabel, realize_all, ih, Fin.snoc_comp_castAdd, Fin.snoc_comp_natAdd]
  | iInf fs ih => simp only [relabel, realize_iInf, ih]

end BoundedFormulaω

end Language

end FirstOrder
