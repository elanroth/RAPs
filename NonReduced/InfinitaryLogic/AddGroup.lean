/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Hierarchy
import InfinitaryLogic.BackForth
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The language of additive groups

`Language.addGroup` has a constant `0`, a unary `-` and a binary `+`, and no relation symbols.
Every `AddGroup` is an `addGroup`-structure (`addGroupStructure`, a global instance).

**Why this signature.** It is the language of groups of [M] (Sections 4-6) and
of Ash-Knight Chapter 15, written additively. With `0` and `-` as symbols the substructures of a
group are its subgroups, the group axioms are universal (`Π₁`), and the atomic type of a tuple is
the set of integer linear relations it satisfies (`AbelianPGroups/Targets/Scott.lean`,
`SameAtomicTypeIff`), which is the base case `≤₀` of `AbelianPGroups.BFRel`. With `+` alone
`x = 0` would not be atomic and `≤₀` would compare sub-semigroups. Scott complexity at low
levels depends on the signature, so this choice is part of the statements.

The instance is global and is not a `CompatibleRing`-style class: nothing here turns an
`addGroup`-structure back into an `AddGroup`, so no diamond can arise. A competitor in a Scott
sentence is an arbitrary `addGroup`-structure (bound by its own `[Structure]` binder), never a type
with both instances.

## Main definitions
* `FirstOrder.addGroupFunc`, `FirstOrder.Language.addGroup`, `addGroupStructure`
* term notation `0`, `+`, `-` on `Language.addGroup.Term α`, and `addGroup.smul k t` for the term
  `k • t` (`k : ℕ`; there is no `SMul` instance on terms), and `addGroup.zsmul k t` for `k : ℤ`
* `Language.addGroup.killedBy p` : the sentence `∀ x, p • x = 0`
* `addGroup.addEquivEquivLEquiv : (A ≃+ B) ≃ (A ≃[Language.addGroup] B)`

## Main results
* `funMap_zero`, `funMap_neg`, `funMap_add` (`@[simp]`); `Countable Language.addGroup.Symbols`;
  `Language.addGroup` is algebraic (no relation symbols)
* `realize_zero`, `realize_add`, `realize_neg`, `realize_smul`, `realize_zsmul`
* `addGroup.nonempty_lEquiv_iff`: `A ≃[Language.addGroup] B` exists iff `A ≃+ B` does
* `killedBy_isPi_one`, `realize_killedBy`, `killedBy_not_level_zero`: sanity of the hierarchy on a
  concrete sentence
-/

universe u

namespace FirstOrder

/-- Function symbols of the language of additive groups: `0`, `-`, `+`. -/
inductive addGroupFunc : ℕ → Type
  | zero : addGroupFunc 0
  | neg : addGroupFunc 1
  | add : addGroupFunc 2
  deriving DecidableEq

/-- The language of additive groups `{0, -, +}`; no relation symbols. -/
def Language.addGroup : Language :=
  { Functions := addGroupFunc
    Relations := fun _ => Empty }

namespace Language

namespace addGroup

instance (n : ℕ) : IsEmpty (Language.addGroup.Relations n) :=
  inferInstanceAs (IsEmpty Empty)

/-- The `addGroup`-structure of an additive group. -/
instance addGroupStructure (G : Type*) [AddGroup G] : Language.addGroup.Structure G where
  funMap := fun {n} f =>
    match n, f with
    | _, .zero => fun _ => 0
    | _, .neg => fun x => -x 0
    | _, .add => fun x => x 0 + x 1

@[simp]
theorem funMap_zero {G : Type*} [AddGroup G] (v : Fin 0 → G) :
    Structure.funMap (L := Language.addGroup) addGroupFunc.zero v = 0 :=
  rfl

@[simp]
theorem funMap_neg {G : Type*} [AddGroup G] (v : Fin 1 → G) :
    Structure.funMap (L := Language.addGroup) addGroupFunc.neg v = -v 0 :=
  rfl

@[simp]
theorem funMap_add {G : Type*} [AddGroup G] (v : Fin 2 → G) :
    Structure.funMap (L := Language.addGroup) addGroupFunc.add v = v 0 + v 1 :=
  rfl

instance (n : ℕ) : Subsingleton (addGroupFunc n) :=
  ⟨fun a b => by cases a <;> cases b <;> rfl⟩

/-- The language of groups is countable (it is finite); the classical targets that assume a
countable language apply to it. -/
instance : Countable Language.addGroup.Symbols :=
  inferInstanceAs (Countable ((Σ l, addGroupFunc l) ⊕ Σ _ : ℕ, Empty))

example : Language.addGroup.IsAlgebraic :=
  inferInstance

variable {α : Type*}

instance : Zero (Language.addGroup.Term α) :=
  ⟨Term.func (L := Language.addGroup) addGroupFunc.zero Fin.elim0⟩

instance : Neg (Language.addGroup.Term α) :=
  ⟨fun t => Term.func (L := Language.addGroup) addGroupFunc.neg ![t]⟩

instance : Add (Language.addGroup.Term α) :=
  ⟨fun t₁ t₂ => Term.func (L := Language.addGroup) addGroupFunc.add ![t₁, t₂]⟩

/-- The term `k • t` for `k : ℕ`, built as `((0 + t) + t) + ⋯` (a function, not an `SMul`
instance). -/
def smul : ℕ → Language.addGroup.Term α → Language.addGroup.Term α
  | 0, _ => 0
  | k + 1, t => smul k t + t

variable {G : Type*} [AddGroup G] (v : α → G)

@[simp]
theorem realize_zero : (0 : Language.addGroup.Term α).realize v = 0 :=
  rfl

@[simp]
theorem realize_neg (t : Language.addGroup.Term α) : (-t).realize v = -t.realize v :=
  rfl

@[simp]
theorem realize_add (t₁ t₂ : Language.addGroup.Term α) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v :=
  rfl

@[simp]
theorem realize_smul (k : ℕ) (t : Language.addGroup.Term α) :
    (smul k t).realize v = k • t.realize v := by
  induction k with
  | zero => simp [smul]
  | succ k ih => simp [smul, ih, succ_nsmul]

/-- The term `k • t` for `k : ℤ`: `addGroup.smul k t` for `k ≥ 0`, and
`-(addGroup.smul (k + 1) t)` for `Int.negSucc k = -(k + 1)`. There is no `SMul ℤ` instance on
terms; this is a function. -/
def zsmul : ℤ → Language.addGroup.Term α → Language.addGroup.Term α
  | .ofNat k, t => smul k t
  | .negSucc k, t => -(smul (k + 1) t)

@[simp]
theorem realize_zsmul (k : ℤ) (t : Language.addGroup.Term α) :
    (zsmul k t).realize v = k • t.realize v := by
  cases k with
  | ofNat k => simp [zsmul]
  | negSucc k => simp [zsmul, negSucc_zsmul]

/-- Sanity: `zsmul (-1) t` is the term `-(0 + t)`, so it realizes as `-t`. -/
example (t : Language.addGroup.Term α) :
    (zsmul (-1) t).realize v = -t.realize v := by
  simp

/-- The sentence `∀ x, p • x = 0`: every element has order dividing `p`. -/
def killedBy (p : ℕ) : Language.addGroup.Sentenceω :=
  (BoundedFormulaω.equal (smul p (Term.var (Sum.inr 0))) 0).all

/-- Sanity: `killedBy p` is `Π₁`. -/
theorem killedBy_isPi_one (p : ℕ) : (killedBy p).IsPi (1 : Ordinal.{0}) :=
  InClass.all one_ne_zero (InClass.qf (BoundedFormulaω.IsQF.equal _ _))

/-- Sanity: `killedBy p` is not quantifier-free, so it is in neither class at level `0`. -/
theorem killedBy_not_level_zero (p : ℕ) (s : Polarity) :
    ¬InClass s (0 : Ordinal.{0}) (killedBy p) :=
  fun h => BoundedFormulaω.IsQF.not_all _ h.isQF_of_level_zero

/-- Sanity: `killedBy p` holds in exactly the groups of exponent dividing `p`. -/
theorem realize_killedBy (p : ℕ) : G ⊨ω killedBy p ↔ ∀ x : G, p • x = 0 := by
  change (∀ x : G, _) ↔ _
  simp only [BoundedFormulaω.realize_equal, realize_smul, Term.realize_var, Sum.elim_inr,
    realize_zero]
  exact forall_congr' fun x => Iff.rfl

/-- Sanity: `ℤ` does not satisfy `killedBy 2`. -/
example : (ℤ ⊨ω killedBy 2) ↔ False := by
  rw [realize_killedBy]
  simpa using ⟨1, by decide⟩

/-- Sanity: `ZMod p` satisfies `killedBy p`. -/
example (p : ℕ) : ZMod p ⊨ω killedBy p := by
  rw [realize_killedBy]
  exact fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-! ### Isomorphisms in the language are group isomorphisms -/

section Equiv

variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- An additive isomorphism is an isomorphism of `addGroup`-structures. -/
def _root_.AddEquiv.toAddGroupLEquiv (e : A ≃+ B) : A ≃[Language.addGroup] B where
  toEquiv := e.toEquiv
  map_fun' := fun {n} f x => by
    cases f with
    | zero => exact map_zero e
    | neg => exact map_neg e (x 0)
    | add => exact map_add e (x 0) (x 1)
  map_rel' := fun {n} r => isEmptyElim r

/-- An isomorphism of `addGroup`-structures between groups is an additive isomorphism. -/
def _root_.FirstOrder.Language.Equiv.toAddEquiv (e : A ≃[Language.addGroup] B) : A ≃+ B where
  toEquiv := e.toEquiv
  map_add' x y := by
    have := e.map_fun (L := Language.addGroup) addGroupFunc.add ![x, y]
    simp only [funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] at this
    exact this

/-- `(A ≃+ B) ≃ (A ≃[Language.addGroup] B)` (compare Mathlib's
`languageEquivEquivRingEquiv` for rings). -/
@[simps]
def addEquivEquivLEquiv : (A ≃+ B) ≃ (A ≃[Language.addGroup] B) where
  toFun := AddEquiv.toAddGroupLEquiv
  invFun := Language.Equiv.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- Isomorphism in the language `{0, -, +}` is group isomorphism. -/
theorem nonempty_lEquiv_iff : Nonempty (A ≃[Language.addGroup] B) ↔ Nonempty (A ≃+ B) :=
  ⟨fun ⟨e⟩ => ⟨e.toAddEquiv⟩, fun ⟨e⟩ => ⟨e.toAddGroupLEquiv⟩⟩

end Equiv

end addGroup

end Language

end FirstOrder
