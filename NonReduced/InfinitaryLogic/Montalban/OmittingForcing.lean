/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.Reduction

/-!
# Montalbán's theorem, the isolation lemma, stage 1: conditions and their extension lemmas

Montalbán's theorem reduces to the isolation lemma (`Reduction.lean`). This file and the three
after it (`OmittingGeneric`, `OmittingModel`, `OmittingIsolation`) prove the **isolation lemma**
`Montalban.IsolationLemma` by a Henkin construction for one sentence: if a countable `M` has a
`Π_{η+1}` Scott sentence `φ` (`η ≠ 0`) and a tuple `a` were `η`-free, we build
a countable `B` with `B ⊨ φ` in which `a`'s `Π_η`-type is omitted; then `B ≅ M`, and the image of
`a` realizes the type. The construction needs only the countably many subformulas of one
sentence, so no countable fragment of the whole `Π_{η+1}`-theory of `M` is needed.

## Conditions
A *fact* `⟨m, χ, e⟩` is a formula `χ` with `m` free variables read at the "constants" with indices
`e : Fin m → ℕ`. A *state* is a number `k` of constants and a list of facts about them. A state is
*valid* if every fact is `Σ_η`, every index is `< k`, and some assignment `v : ℕ → M`, injective on
the constants `< k`, satisfies every fact in `M` (`State.Valid`). Keeping every fact `Σ_η` is what
lets the freeness of `a` be used: the facts of a state, projected to a tuple of constants, form one
`Σ_η` formula (`projFormula`).

## Extension lemmas (`exists_step`), one per kind of task
* a fact `χ = φ → ψ`: add `ψ`, or add `¬φ` and unfold it once (`NegDone`): for `φ = φ₁ → φ₂` add
  `φ₁` and `¬φ₂`; for `φ = ∀x φ'` add `¬φ'` at a constant; for `φ = ⋀ᵢ φᵢ` add some `¬φᵢ`;
* a fact `∀x φ` and a constant `r`: add `φ` at `r`; a fact `⋀ᵢ φᵢ` and `r`: add `φ_r`;
* a function symbol at constants: name its value by a constant (`closureFormula`);
* a relation symbol at constants: decide it (`relFormula`);
* a tuple of constants (**omitting**): add `¬π` for some `Π_η` formula `π` true of `a`
  (`exists_omit`, the one use of freeness);
* a conjunct `∀x̄ σᵢ` of the Scott sentence in normal form, at constants: add `σᵢ`.

Each step keeps the state valid: new constants are only added for new witnesses
(`exists_alloc`), and the satisfying assignment is updated accordingly.

## Also here
`InClass.imp_inv`, `InClass.all_inv`, `InClass.iInf_inv` (inversion of the closure classes) are
in `Hierarchy.lean`. `InClass.mapBound` (renaming bound variables) is in `NormalForm.lean`.
-/

universe u v w w₁ u'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω

namespace Montalban

namespace Henkin

/-! ### Facts and states -/

variable (L) in
/-- A fact: a formula with `m` free variables (bound variables in scope, read at a tuple), to be
read at the constants with indices `e : Fin m → ℕ`. -/
abbrev Fact : Type max u v :=
  Σ m : ℕ, L.BoundedFormulaω Empty m × (Fin m → ℕ)

variable (L) in
/-- A state of the construction: `k` constants (`0, …, k - 1`) and a list of facts about them. -/
structure State where
  /-- The number of constants in use. -/
  k : ℕ
  /-- The facts committed so far. -/
  facts : List (Fact L)

variable {M : Type w} [L.Structure M]

/-- A fact holds in `M` under the assignment `v` of the constants. -/
def Fact.Holds (v : ℕ → M) (f : Fact L) : Prop :=
  f.2.1.Realize default (v ∘ f.2.2)

/-- A state is satisfiable in `M`: an assignment, injective on the constants in use, makes every
fact true. -/
def State.Sat (M : Type w) [L.Structure M] (s : State L) : Prop :=
  ∃ v : ℕ → M, Set.InjOn v (Set.Iio s.k) ∧ ∀ f ∈ s.facts, f.Holds v

/-- A valid state: every fact is `Σ_η` and mentions only constants in use, and the state is
satisfiable in `M`. -/
def State.Valid (M : Type w) [L.Structure M] (η : Ordinal.{w₁}) (s : State L) : Prop :=
  (∀ f ∈ s.facts, f.2.1.IsSigma η ∧ ∀ i, f.2.2 i < s.k) ∧ s.Sat M

/-- `s'` extends `s`: no fewer constants, and the facts of `s` are a prefix of those of `s'` (so
the position of a fact never changes). -/
def State.Ext (s s' : State L) : Prop :=
  s.k ≤ s'.k ∧ s.facts <+: s'.facts

theorem State.Ext.refl (s : State L) : s.Ext s :=
  ⟨le_rfl, List.prefix_refl _⟩

theorem State.Ext.trans {s s' s'' : State L} (h : s.Ext s') (h' : s'.Ext s'') : s.Ext s'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The empty state is valid in a nonempty structure. -/
theorem State.valid_empty [Nonempty M] (η : Ordinal.{w₁}) :
    (⟨0, []⟩ : State L).Valid M η :=
  ⟨by simp, fun _ => Classical.arbitrary M, by simp, by simp⟩

/-- Changing the assignment outside the constants in use does not change the truth of the facts
of a state whose facts mention only those constants. -/
theorem Fact.holds_congr {v v' : ℕ → M} {f : Fact L} {k : ℕ} (hf : ∀ i, f.2.2 i < k)
    (h : ∀ j < k, v' j = v j) : f.Holds v' ↔ f.Holds v := by
  unfold Fact.Holds
  rw [show v' ∘ f.2.2 = v ∘ f.2.2 from funext fun i => h _ (hf i)]

/-- The basic way to extend a valid state: append facts, raise the number of constants, and give
an assignment satisfying the old facts and the new ones. -/
theorem State.valid_append {η : Ordinal.{w₁}} {s : State L} (hs : s.Valid M η) {k' : ℕ}
    (hk : s.k ≤ k') (new : List (Fact L)) (v : ℕ → M) (hv : Set.InjOn v (Set.Iio k'))
    (hold : ∀ f ∈ s.facts, f.Holds v)
    (hnew : ∀ f ∈ new, f.2.1.IsSigma η ∧ (∀ i, f.2.2 i < k') ∧ f.Holds v) :
    s.Ext ⟨k', s.facts ++ new⟩ ∧ (⟨k', s.facts ++ new⟩ : State L).Valid M η := by
  refine ⟨⟨hk, List.prefix_append _ _⟩, fun f hf => ?_, v, hv, fun f hf => ?_⟩ <;>
    rcases List.mem_append.1 hf with hf | hf
  · exact ⟨(hs.1 f hf).1, fun i => ((hs.1 f hf).2 i).trans_le hk⟩
  · exact ⟨(hnew f hf).1, (hnew f hf).2.1⟩
  · exact hold f hf
  · exact (hnew f hf).2.2

/-- `State.valid_append` for one new fact `⟨m, χ, e⟩`. -/
private theorem State.valid_append_one {η : Ordinal.{w₁}} {s : State L} (hs : s.Valid M η)
    {k' : ℕ} (hk : s.k ≤ k') (v : ℕ → M) (hv : Set.InjOn v (Set.Iio k'))
    (hold : ∀ f ∈ s.facts, f.Holds v) {m : ℕ} {χ : L.BoundedFormulaω Empty m} {e : Fin m → ℕ}
    (hχ : χ.IsSigma η) (he : ∀ i, e i < k') (hχv : χ.Realize default (v ∘ e)) :
    s.Ext ⟨k', s.facts ++ [⟨m, χ, e⟩]⟩ ∧ (⟨k', s.facts ++ [⟨m, χ, e⟩]⟩ : State L).Valid M η :=
  State.valid_append hs hk _ v hv hold (List.forall_mem_singleton.2 ⟨hχ, he, hχv⟩)

/-- The indices `Fin.snoc e d` are below `k` when those of `e` and `d` are. -/
private theorem snoc_lt {m k d : ℕ} {e : Fin m → ℕ} (he : ∀ i, e i < k) (hd : d < k) :
    ∀ i, (Fin.snoc e d : Fin (m + 1) → ℕ) i < k :=
  Fin.lastCases (by simpa using hd) fun i => by simpa using he i

/-- A new witness `x`: either it is already the value of a constant in use, or it becomes the
value of a new constant `k`. -/
theorem exists_alloc (v : ℕ → M) {k : ℕ} (hv : Set.InjOn v (Set.Iio k)) (x : M) :
    ∃ (k' d : ℕ) (v' : ℕ → M), k ≤ k' ∧ d < k' ∧ v' d = x ∧ Set.InjOn v' (Set.Iio k') ∧
      ∀ j < k, v' j = v j := by
  classical
  by_cases h : ∃ j < k, v j = x
  · obtain ⟨j, hj, hx⟩ := h
    exact ⟨k, j, v, le_rfl, hj, hx, hv, fun _ _ => rfl⟩
  · push Not at h
    refine ⟨k + 1, k, Function.update v k x, Nat.le_succ k, Nat.lt_succ_self k,
      Function.update_self .., ?_, fun j hj => Function.update_of_ne hj.ne _ _⟩
    intro i hi j hj hij
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne] at hij
      exact hv hi hj hij
    · rw [Function.update_of_ne hi.ne, Function.update_self] at hij
      exact absurd hij (h i hi)
    · rw [Function.update_of_ne hj.ne, Function.update_self] at hij
      exact absurd hij.symm (h j hj)
    · rfl

/-! ### The formulas naming function values and relations -/

/-- `f(x₀, …, x_{l-1}) = x_l`. -/
def closureFormula {l : ℕ} (f : L.Functions l) : L.BoundedFormulaω Empty (l + 1) :=
  equal (Term.func f fun i => Term.var (Sum.inr (Fin.castSucc i))) (Term.var (Sum.inr (Fin.last l)))

theorem realize_closureFormula {l : ℕ} (f : L.Functions l) (xs : Fin (l + 1) → M) :
    (closureFormula f).Realize default xs ↔
      Structure.funMap f (fun i => xs (Fin.castSucc i)) = xs (Fin.last l) := by
  simp [closureFormula, realize_equal, Term.realize]

theorem isQF_closureFormula {l : ℕ} (f : L.Functions l) : (closureFormula f).IsQF :=
  .equal _ _

/-- `R(x₀, …, x_{l-1})`. -/
def relFormula {l : ℕ} (R : L.Relations l) : L.BoundedFormulaω Empty l :=
  rel R fun i => Term.var (Sum.inr i)

theorem realize_relFormula {l : ℕ} (R : L.Relations l) (xs : Fin l → M) :
    (relFormula R).Realize default xs ↔ Structure.RelMap R xs := by
  simp [relFormula, realize_rel, Term.realize]

theorem isQF_relFormula {l : ℕ} (R : L.Relations l) : (relFormula R).IsQF :=
  .rel _ _

/-! ### Tasks -/

/-- What unfolding a committed negation `¬φ` once requires of a state `s`. -/
def NegDone : ∀ {m : ℕ}, L.BoundedFormulaω Empty m → (Fin m → ℕ) → State L → Prop
  | _, falsum, _, _ => True
  | _, equal _ _, _, _ => True
  | _, rel _ _, _, _ => True
  | m, imp φ ψ, e, s => ⟨m, φ, e⟩ ∈ s.facts ∧ ⟨m, ψ.not, e⟩ ∈ s.facts
  | m, all φ, e, s => ∃ d < s.k, ⟨m + 1, φ.not, (Fin.snoc e d : Fin (m + 1) → ℕ)⟩ ∈ s.facts
  | m, BoundedFormulaω.iInf fs, e, s => ∃ i, ⟨m, (fs i).not, e⟩ ∈ s.facts

/-- What processing the committed fact `⟨m, χ, e⟩` with parameter `r` requires of the step from
`s` to `s'`. -/
def FactDone : ∀ {m : ℕ}, L.BoundedFormulaω Empty m → (Fin m → ℕ) → ℕ → State L → State L → Prop
  | _, falsum, _, _, _, _ => True
  | _, equal _ _, _, _, _, _ => True
  | _, rel _ _, _, _, _, _ => True
  | m, imp φ ψ, e, _, _, s' =>
    (⟨m, φ.not, e⟩ ∈ s'.facts ∧ NegDone φ e s') ∨ ⟨m, ψ, e⟩ ∈ s'.facts
  | m, all φ, e, r, s, s' => r < s.k → ⟨m + 1, φ, (Fin.snoc e r : Fin (m + 1) → ℕ)⟩ ∈ s'.facts
  | m, BoundedFormulaω.iInf fs, e, r, _, s' => ⟨m, fs r, e⟩ ∈ s'.facts

variable (L) in
/-- The tasks: process a fact (by position, with a parameter); name a function value; decide a
relation; omit the type at a tuple of constants; a conjunct of the Scott sentence at a tuple. -/
abbrev Task (n : ℕ) (ms : ℕ → ℕ) : Type max u v :=
  (ℕ × ℕ) ⊕ (Σ l, L.Functions l × (Fin l → ℕ)) ⊕ (Σ l, L.Relations l × (Fin l → ℕ)) ⊕
    (Fin n → ℕ) ⊕ (Σ i, Fin (0 + ms i) → ℕ)

/-- In a countable language there are countably many tasks. -/
theorem countable_task (hL : Countable L.Symbols) (n : ℕ) (ms : ℕ → ℕ) :
    Countable (Task L n ms) := by
  -- `Σ l, L.Functions l` is countable by Mathlib's `Language.Countable.countable_functions`
  have : Countable (Σ l, L.Relations l) :=
    Function.Injective.countable (f := (Sum.inr : _ → L.Symbols)) Sum.inr_injective
  have : ∀ l, Countable (L.Functions l) := fun l =>
    Function.Injective.countable (f := Sigma.mk (β := L.Functions) l) sigma_mk_injective
  have : ∀ l, Countable (L.Relations l) := fun l =>
    Function.Injective.countable (f := Sigma.mk (β := L.Relations) l) sigma_mk_injective
  infer_instance

/-- What a task requires of the step from `s` to `s'`. -/
def Achieves {M : Type w} [L.Structure M] (η : Ordinal.{w₁}) {n : ℕ} (a : Fin n → M)
    {ms : ℕ → ℕ} (σ : ∀ i, L.BoundedFormulaω Empty (0 + ms i)) :
    Task L n ms → State L → State L → Prop
  | .inl (j, r), s, s' => ∀ f, s.facts[j]? = some f → FactDone f.2.1 f.2.2 r s s'
  | .inr (.inl ⟨l, f, d⟩), s, s' => (∀ i, d i < s.k) →
    ∃ c < s'.k, ⟨l + 1, closureFormula f, (Fin.snoc d c : Fin (l + 1) → ℕ)⟩ ∈ s'.facts
  | .inr (.inr (.inl ⟨l, R, d⟩)), s, s' => (∀ i, d i < s.k) →
    ⟨l, relFormula R, d⟩ ∈ s'.facts ∨ ⟨l, (relFormula R).not, d⟩ ∈ s'.facts
  | .inr (.inr (.inr (.inl e))), s, s' => (∀ i, e i < s.k) →
    ∃ π : L.BoundedFormulaω Empty n, π.IsPi η ∧ π.Realize default a ∧ ⟨n, π.not, e⟩ ∈ s'.facts
  | .inr (.inr (.inr (.inr ⟨i, e⟩))), s, s' => (∀ j, e j < s.k) → ⟨0 + ms i, σ i, e⟩ ∈ s'.facts

/-! ### The projection of a state to a tuple of constants, and the use of freeness -/

/-- Constant `j` as one of the `k + 1` quantified variables behind `n` free ones (constants
`≥ k + 1` wrap around; they are never used). -/
def projIdx (n k j : ℕ) : Fin (n + (k + 1)) :=
  Fin.natAdd n ⟨j % (k + 1), Nat.mod_lt _ k.succ_pos⟩

/-- The projection of the state `s` to the constants `e`: "there are values of the constants, the
ones in use pairwise distinct, satisfying every fact of `s`, with `e` taking the values `x̄`". -/
noncomputable def projFormula {n : ℕ} (s : State L) (e : Fin n → ℕ) : L.BoundedFormulaω Empty n :=
  exs (s.k + 1)
    (finInf (s.facts.map fun f => f.2.1.mapBound (projIdx n s.k ∘ f.2.2)) ⊓
      (distinct s.k).mapBound (fun i : Fin s.k => projIdx n s.k i) ⊓
      finInf (List.ofFn fun i : Fin n =>
        equal (Term.var (Sum.inr (Fin.castAdd (s.k + 1) i)))
          (Term.var (Sum.inr (projIdx n s.k (e i))))))

theorem projFormula_isSigma {η : Ordinal.{w₁}} (hη : η ≠ 0) {n : ℕ} {s : State L}
    (hs : ∀ f ∈ s.facts, f.2.1.IsSigma η) (e : Fin n → ℕ) : (projFormula s e).IsSigma η := by
  refine InClass.exs hη (InClass.inf (InClass.inf ?_ ?_) ?_)
  · refine InClass.finInf fun φ hφ => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hφ
    exact (hs f hf).mapBound _
  · exact InClass.qf ((isQF_distinct _).mapBound _)
  · refine InClass.finInf fun φ hφ => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
    exact InClass.qf (.equal _ _)

theorem append_projIdx {n k : ℕ} (x : Fin n → M) (ys : Fin (k + 1) → M) (j : ℕ) :
    Fin.append x ys (projIdx n k j) = ys ⟨j % (k + 1), Nat.mod_lt _ k.succ_pos⟩ :=
  Fin.append_right _ _ _

theorem realize_projFormula {n : ℕ} {s : State L} (hs : ∀ f ∈ s.facts, ∀ i, f.2.2 i < s.k)
    {e : Fin n → ℕ} (he : ∀ i, e i < s.k) (x : Fin n → M) :
    (projFormula s e).Realize default x ↔
      ∃ w : ℕ → M, Set.InjOn w (Set.Iio s.k) ∧ (∀ f ∈ s.facts, f.Holds w) ∧ w ∘ e = x := by
  have hmod : ∀ j, j < s.k → j % (s.k + 1) = j := fun j hj =>
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hj)
  rw [projFormula, realize_exs]
  constructor
  · rintro ⟨ys, h⟩
    simp only [realize_inf, realize_finInf, List.mem_map, List.mem_ofFn] at h
    obtain ⟨⟨hf, hd⟩, hx⟩ := h
    let w : ℕ → M := fun j => ys ⟨j % (s.k + 1), Nat.mod_lt _ s.k.succ_pos⟩
    have hw : ∀ j, Fin.append x ys (projIdx n s.k j) = w j := fun j => append_projIdx _ _ _
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [realize_mapBound, realize_distinct] at hd
      intro i hi j hj hij
      exact congrArg Fin.val
        (@hd ⟨i, hi⟩ ⟨j, hj⟩ (by simpa only [Function.comp_apply, hw] using hij))
    · intro f hf'
      have := hf _ ⟨f, hf', rfl⟩
      rw [realize_mapBound] at this
      simpa only [Fact.Holds, Function.comp_def, hw] using this
    · funext i
      have := hx _ ⟨i, rfl⟩
      simp only [realize_equal, Term.realize_var, Sum.elim_inr, Fin.append_left] at this
      rw [Function.comp_apply, ← hw, this]
  · rintro ⟨w, hinj, hf, rfl⟩
    refine ⟨fun i => w i, ?_⟩
    have hw : ∀ j < s.k, Fin.append (w ∘ e) (fun i : Fin (s.k + 1) => w i) (projIdx n s.k j) =
        w j := fun j hj => by rw [append_projIdx]; simp only [hmod j hj]
    simp only [realize_inf, realize_finInf, List.mem_map, List.mem_ofFn]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨f, hf', rfl⟩
      rw [realize_mapBound]
      have := hf f hf'
      unfold Fact.Holds at this
      convert this using 2
      funext i
      exact hw _ (hs f hf' i)
    · rw [realize_mapBound, realize_distinct]
      intro i j hij
      simp only [Function.comp_apply, hw _ i.2, hw _ j.2] at hij
      exact Fin.ext (hinj i.2 j.2 hij)
    · rintro _ ⟨i, rfl⟩
      simp only [realize_equal, Term.realize_var, Sum.elim_inr, Fin.append_left,
        Function.comp_apply, hw _ (he i)]

/-- **The use of freeness.** If `a` is `η`-free and `s` is a valid state, then for every tuple
`e` of constants some assignment satisfying `s` gives `e` a value that does not realize the
`Π_η`-type of `a`. Otherwise the projection of `s` to `e` (a `Σ_η` formula, true of `a` because
`Σ_η` formulas move down along `≤_η`) would isolate the type. -/
theorem exists_omit {η : Ordinal.{w₁}} (hη : η ≠ 0) {n : ℕ} {a : Fin n → M}
    (hfree : L.IsFree η a) {s : State L} (hs : s.Valid M η) {e : Fin n → ℕ}
    (he : ∀ i, e i < s.k) :
    ∃ w : ℕ → M, Set.InjOn w (Set.Iio s.k) ∧ (∀ f ∈ s.facts, f.Holds w) ∧
      ¬L.PiTypeLE η a (w ∘ e) := by
  by_contra hcon
  push Not at hcon
  have hidx : ∀ f ∈ s.facts, ∀ i, f.2.2 i < s.k := fun f hf => (hs.1 f hf).2
  have hSig := projFormula_isSigma hη (fun f hf => (hs.1 f hf).1) e
  obtain ⟨v, hv, hvf⟩ := hs.2
  refine hfree ⟨projFormula s e, hSig, ?_, fun b hb => ?_⟩
  · exact (hcon v hv hvf).realize_of_isSigma hSig
      ((realize_projFormula hidx he _).2 ⟨v, hv, hvf, rfl⟩)
  · obtain ⟨w, hw, hwf, rfl⟩ := (realize_projFormula hidx he b).1 hb
    exact hcon w hw hwf

/-! ### The extension lemma -/

section Step

variable {η : Ordinal.{w₁}}

/-- Committing `¬φ` (with `φ` false under a satisfying assignment) and unfolding it once. -/
theorem exists_negStep {s : State L} (hs : s.Valid M η) {m : ℕ} {φ : L.BoundedFormulaω Empty m}
    (hφ : φ.IsPi η) {e : Fin m → ℕ} (he : ∀ i, e i < s.k) (v : ℕ → M)
    (hv : Set.InjOn v (Set.Iio s.k)) (hvf : ∀ f ∈ s.facts, f.Holds v)
    (hn : ¬φ.Realize default (v ∘ e)) :
    ∃ s', s.Ext s' ∧ s'.Valid M η ∧ ⟨m, φ.not, e⟩ ∈ s'.facts ∧ NegDone φ e s' := by
  have hnot : φ.not.IsSigma η := InClass.not hφ
  have h0 : Fact.Holds v (⟨m, φ.not, e⟩ : Fact L) := realize_not.2 hn
  cases φ with
  | imp φ₁ φ₂ =>
    obtain ⟨hφ₁, hφ₂⟩ := hφ.imp_inv rfl
    rw [realize_imp, not_imp] at hn
    obtain ⟨h₁, h₂⟩ := State.valid_append hs le_rfl
      [⟨m, (φ₁.imp φ₂).not, e⟩, ⟨m, φ₁, e⟩, ⟨m, φ₂.not, e⟩] v hv hvf (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro f (rfl | rfl | rfl)
        · exact ⟨hnot, he, h0⟩
        · exact ⟨hφ₁, he, hn.1⟩
        · exact ⟨InClass.not hφ₂, he, realize_not.2 hn.2⟩)
    exact ⟨_, h₁, h₂, by simp, by simp [NegDone]⟩
  | all φ' =>
    obtain ⟨hφ', -⟩ := hφ.all_inv rfl
    rw [realize_all] at hn
    push Not at hn
    obtain ⟨x, hx⟩ := hn
    obtain ⟨k', d, v', hk, hd, hvd, hv', hagree⟩ := exists_alloc v hv x
    have hold : ∀ f ∈ s.facts, f.Holds v' := fun f hf =>
      (Fact.holds_congr (hs.1 f hf).2 hagree).2 (hvf f hf)
    have hve : v' ∘ e = v ∘ e := funext fun i => hagree _ (he i)
    obtain ⟨h₁, h₂⟩ := State.valid_append hs hk
      [⟨m, φ'.all.not, e⟩, ⟨m + 1, φ'.not, (Fin.snoc e d : Fin (m + 1) → ℕ)⟩] v' hv' hold (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro f (rfl | rfl)
        · refine ⟨hnot, fun i => (he i).trans_le hk, ?_⟩
          unfold Fact.Holds; rw [hve]; exact h0
        · refine ⟨InClass.not hφ', snoc_lt (fun i => (he i).trans_le hk) hd, ?_⟩
          unfold Fact.Holds
          rw [realize_not, Fin.comp_snoc, hve, hvd]
          exact hx)
    exact ⟨_, h₁, h₂, by simp, ⟨d, hd, by simp⟩⟩
  | iInf fs =>
    obtain ⟨hfs, -⟩ := hφ.iInf_inv rfl
    rw [realize_iInf] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    obtain ⟨h₁, h₂⟩ := State.valid_append hs le_rfl
      [⟨m, (iInf fs).not, e⟩, ⟨m, (fs i).not, e⟩] v hv hvf (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro f (rfl | rfl)
        · exact ⟨hnot, he, h0⟩
        · exact ⟨InClass.not (hfs i), he, realize_not.2 hi⟩)
    exact ⟨_, h₁, h₂, by simp, ⟨i, by simp⟩⟩
  | _ =>
    -- an atomic formula: commit its negation, nothing to unfold
    obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf hnot he h0
    exact ⟨_, h₁, h₂, by simp, trivial⟩

/-- Processing one committed fact. -/
theorem exists_factStep {s : State L} (hs : s.Valid M η) {m : ℕ} {χ : L.BoundedFormulaω Empty m}
    {e : Fin m → ℕ} (hχ : ⟨m, χ, e⟩ ∈ s.facts) (r : ℕ) :
    ∃ s', s.Ext s' ∧ s'.Valid M η ∧ FactDone χ e r s s' := by
  obtain ⟨hSig, he⟩ := hs.1 _ hχ
  obtain ⟨v, hv, hvf⟩ := hs.2
  have hχv : χ.Realize default (v ∘ e) := hvf _ hχ
  cases χ with
  | imp φ ψ =>
    obtain ⟨hφ, hψ⟩ := hSig.imp_inv rfl
    by_cases hψv : ψ.Realize default (v ∘ e)
    · obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf hψ he hψv
      exact ⟨_, h₁, h₂, Or.inr (by simp)⟩
    · have hφv : ¬φ.Realize default (v ∘ e) := fun h => hψv (hχv h)
      obtain ⟨s', h₁, h₂, h₃, h₄⟩ := exists_negStep hs hφ he v hv hvf hφv
      exact ⟨s', h₁, h₂, Or.inl ⟨h₃, h₄⟩⟩
  | all φ =>
    obtain ⟨-, hφ⟩ := hSig.all_inv rfl
    by_cases hr : r < s.k
    · obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf (hφ rfl) (snoc_lt he hr)
        (by rw [Fin.comp_snoc]; exact (realize_all _).1 hχv (v r))
      exact ⟨_, h₁, h₂, fun _ => by simp⟩
    · exact ⟨s, State.Ext.refl s, hs, fun h => absurd h hr⟩
  | iInf fs =>
    obtain ⟨-, hfs⟩ := hSig.iInf_inv rfl
    obtain ⟨h₁, h₂⟩ :=
      State.valid_append_one hs le_rfl v hv hvf (hfs rfl r) he ((realize_iInf _).1 hχv r)
    exact ⟨_, h₁, h₂, by simp [FactDone]⟩
  | _ =>
    -- `⊥` or an atomic formula: nothing to unfold
    exact ⟨s, State.Ext.refl s, hs, trivial⟩

/-- **The extension lemma**: every task can be carried out from every valid state. Hypotheses:
`a` is `η`-free (`η ≠ 0`), and the Scott conjuncts `σᵢ` are `Σ_η` and true in `M` at every
tuple. -/
theorem exists_step (hη : η ≠ 0) {n : ℕ} {a : Fin n → M} (hfree : L.IsFree η a) {ms : ℕ → ℕ}
    {σ : ∀ i, L.BoundedFormulaω Empty (0 + ms i)} (hσ : ∀ i, (σ i).IsSigma η)
    (hM : ∀ i (c : Fin (0 + ms i) → M), (σ i).Realize default c) (τ : Task L n ms) {s : State L}
    (hs : s.Valid M η) : ∃ s', s.Ext s' ∧ s'.Valid M η ∧ Achieves η a σ τ s s' := by
  obtain ⟨v, hv, hvf⟩ := hs.2
  rcases τ with ⟨j, r⟩ | ⟨l, f, d⟩ | ⟨l, R, d⟩ | e | ⟨i, e⟩
  · -- process a fact
    cases hj : s.facts[j]? with
    | none => exact ⟨s, State.Ext.refl s, hs, fun f hf => by simp_all⟩
    | some f =>
      obtain ⟨m, χ, e⟩ := f
      obtain ⟨s', h₁, h₂, h₃⟩ := exists_factStep hs (List.mem_of_getElem? hj) r (χ := χ)
      exact ⟨s', h₁, h₂, fun f hf => by cases hj.symm.trans hf; exact h₃⟩
  · -- name a function value
    by_cases hd : ∀ i, d i < s.k
    · obtain ⟨k', c, v', hk, hc, hvc, hv', hagree⟩ :=
        exists_alloc v hv (Structure.funMap f (v ∘ d))
      have hold : ∀ f ∈ s.facts, f.Holds v' := fun f hf =>
        (Fact.holds_congr (hs.1 f hf).2 hagree).2 (hvf f hf)
      obtain ⟨h₁, h₂⟩ := State.valid_append_one hs hk v' hv' hold
        (InClass.qf (isQF_closureFormula f)) (snoc_lt (fun i => (hd i).trans_le hk) hc) (by
          rw [realize_closureFormula]
          simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, hvc]
          exact congrArg _ (funext fun i => hagree _ (hd i)))
      exact ⟨_, h₁, h₂, fun _ => ⟨c, hc, by simp⟩⟩
    · exact ⟨s, State.Ext.refl s, hs, fun h => absurd h hd⟩
  · -- decide a relation
    by_cases hd : ∀ i, d i < s.k
    · by_cases hR : Structure.RelMap R (v ∘ d)
      · obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf
          (InClass.qf (isQF_relFormula R)) hd ((realize_relFormula R _).2 hR)
        exact ⟨_, h₁, h₂, fun _ => Or.inl (by simp)⟩
      · obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf
          (InClass.qf (isQF_relFormula R).not) hd (realize_not.2 (mt (realize_relFormula R _).1 hR))
        exact ⟨_, h₁, h₂, fun _ => Or.inr (by simp)⟩
    · exact ⟨s, State.Ext.refl s, hs, fun h => absurd h hd⟩
  · -- omit the type of `a` at a tuple of constants
    by_cases he : ∀ i, e i < s.k
    · obtain ⟨w, hw, hwf, hne⟩ := exists_omit hη hfree hs he
      simp only [PiTypeLE, not_forall] at hne
      obtain ⟨π, hπ, hπa, hπw⟩ := hne
      obtain ⟨h₁, h₂⟩ :=
        State.valid_append_one hs le_rfl w hw hwf (InClass.not hπ) he (realize_not.2 hπw)
      exact ⟨_, h₁, h₂, fun _ => ⟨π, hπ, hπa, by simp⟩⟩
    · exact ⟨s, State.Ext.refl s, hs, fun h => absurd h he⟩
  · -- a conjunct of the Scott sentence
    by_cases he : ∀ j, e j < s.k
    · obtain ⟨h₁, h₂⟩ := State.valid_append_one hs le_rfl v hv hvf (hσ i) he (hM i _)
      exact ⟨_, h₁, h₂, fun _ => by simp⟩
    · exact ⟨s, State.Ext.refl s, hs, fun h => absurd h he⟩

end Step

end Henkin

end Montalban

end Language

end FirstOrder
