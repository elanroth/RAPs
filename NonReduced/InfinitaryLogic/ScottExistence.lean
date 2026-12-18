/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.NormalForm
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Scott's theorem: every countable structure in a countable language has a Scott sentence

## Tools (also used by `InfinitaryLogic/LowLevels.lean`)
* `exists_equiv_of_surjective`, `nonempty_equiv_of_surjective`: two enumerations (by one index
  type) of `M` and `N` whose finite pieces have the same atomic types give an isomorphism `g`
  with `g (a i) = b i`.
* `exists_equiv_of_backForth`, `nonempty_equiv_of_backForth`: a back-and-forth system of pairs of
  tuples between countable structures, containing a pair `(a, b)` (the empty pair for the second),
  gives an isomorphism `g` with `g ∘ a = b` (the classical back-and-forth construction). The
  `nonempty_*` forms are corollaries of the `exists_*` forms.
* `Atom L n`, `diagram a`: the atomic formulas in `n` variables (a countable type in a countable
  language) and the atomic diagram of a tuple, a `Π₁` formula (`isPi_diagram`) satisfied exactly
  by the tuples with the same atomic type (`realize_diagram`).

## Scott's theorem
`scottFormula M β a` (the canonical Scott formulas, uniform at successors and limits): the diagram
of `a`, and, when `β` has countably many predecessors, for each `β' < β`
`⋀_{x ∈ M} ∃y φ^{β'}_{a x}(x̄ y) ∧ ∀y ⋁_{x ∈ M} φ^{β'}_{a x}(x̄ y)`. `realize_scottFormula`
gives its meaning. Read in `M`, the relations `φ^β_a(b)` decrease in `β`; a decreasing family of
subsets of the countable set of pairs of tuples of `M` cannot drop at every countable ordinal, so
it is constant from some countable `α` on (`exists_stable`). Then
`φ^α_∅ ∧ ⋀_a ∀x̄ (φ^α_a(x̄) → φ^{α+1}_a(x̄))` is a Scott sentence: a countable model `N` carries
the back-and-forth system `{(a, b) : N ⊨ φ^α_a(b)}`.
-/

universe u v w w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω

/-! ### Atomic types and isomorphisms -/

section Iso

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Two surjective enumerations `a` of `M` and `b` of `N` by one index type, all of whose finite
pieces have the same atomic type, give an isomorphism `g : M ≃[L] N` with `g (a i) = b i`. -/
theorem exists_equiv_of_surjective {ι : Type*} (a : ι → M) (b : ι → N)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ (k : ℕ) (σ : Fin k → ι), L.SameAtomicType (a ∘ σ) (b ∘ σ)) :
    ∃ g : M ≃[L] N, ∀ i, g (a i) = b i := by
  have key : ∀ i j, a i = a j ↔ b i = b j := by
    intro i j
    simpa [Term.realize_var] using (h 2 ![i, j]).1 (Term.var 0) (Term.var 1)
  choose fa hfa using ha
  choose fb hfb using hb
  let F : M → N := fun x => b (fa x)
  let G : N → M := fun y => a (fb y)
  have hF : ∀ i, F (a i) = b i := fun i => (key _ _).1 (hfa (a i))
  have hG : ∀ i, G (b i) = a i := fun i => (key _ _).2 (hfb (b i))
  have linv : Function.LeftInverse G F := fun x => (hG (fa x)).trans (hfa x)
  have rinv : Function.RightInverse G F := fun y => (hF (fb y)).trans (hfb y)
  have mfun : ∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → M),
      F (Structure.funMap f xs) = Structure.funMap f (F ∘ xs) := fun f xs => by
    simpa [F, hfa, Function.comp_def] using (h _ (Fin.cons (fa (Structure.funMap f xs))
      (fa ∘ xs))).1 (Term.var 0) (Term.func f fun r => Term.var r.succ)
  have mrel : ∀ {l : ℕ} (R : L.Relations l) (xs : Fin l → M),
      Structure.RelMap R (F ∘ xs) ↔ Structure.RelMap R xs := fun R xs => by
    simpa [F, hfa, Function.comp_def] using ((h _ (fa ∘ xs)).2 R fun r => Term.var r).symm
  exact ⟨⟨⟨F, G, linv, rinv⟩, mfun, mrel⟩, hF⟩

/-- Two surjective enumerations `a` of `M` and `b` of `N` by the same index type, all of whose
finite pieces have the same atomic type, give an isomorphism `M ≃[L] N` (sending `a i` to
`b i`). -/
theorem nonempty_equiv_of_surjective {ι : Type*} (a : ι → M) (b : ι → N)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ (k : ℕ) (σ : Fin k → ι), L.SameAtomicType (a ∘ σ) (b ∘ σ)) :
    Nonempty (M ≃[L] N) :=
  (exists_equiv_of_surjective (L := L) a b ha hb h).elim fun g _ => ⟨g⟩

/-- **Back and forth from a pair.** A family `R` of pairs of tuples of the countable structures
`M`, `N`, made of pairs with the same atomic type, along which every element of `M` can be matched
in `N` (forth) and every element of `N` in `M` (back), and containing the pair `(a, b)`, gives an
isomorphism `g : M ≃[L] N` with `g ∘ a = b`. -/
theorem exists_equiv_of_backForth [Countable M] [Countable N]
    (R : ∀ n : ℕ, (Fin n → M) → (Fin n → N) → Prop)
    (hat : ∀ n a b, R n a b → L.SameAtomicType a b)
    (forth : ∀ n a b, R n a b → ∀ x : M, ∃ y : N, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
    (back : ∀ n a b, R n a b → ∀ y : N, ∃ x : M, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
    {k : ℕ} (a : Fin k → M) (b : Fin k → N) (hab : R k a b) :
    ∃ g : M ≃[L] N, g ∘ a = b := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hN : IsEmpty N := ⟨fun y => (back k _ _ hab y).elim fun x _ => hM.false x⟩
    obtain ⟨g, hg⟩ := exists_equiv_of_surjective (L := L) a b (fun x => hM.elim x)
      (fun y => hN.elim y) fun m σ => (hat k _ _ hab).comp σ
    exact ⟨g, funext hg⟩
  obtain ⟨x₀⟩ := id hM
  obtain ⟨y₀, -⟩ := forth k _ _ hab x₀
  have : Nonempty N := ⟨y₀⟩
  obtain ⟨eM, heM⟩ := exists_surjective_nat M
  obtain ⟨eN, heN⟩ := exists_surjective_nat N
  -- states: a length and two sequences, of which the first `length` entries are in `R`
  let P : ℕ × (ℕ → M) × (ℕ → N) → Prop := fun s =>
    R s.1 (fun i : Fin s.1 => s.2.1 i) (fun i : Fin s.1 => s.2.2 i)
  have hP : ∀ (s : ℕ × (ℕ → M) × (ℕ → N)) x y,
      R (s.1 + 1) (Fin.snoc (fun i : Fin s.1 => s.2.1 i) x)
        (Fin.snoc (fun i : Fin s.1 => s.2.2 i) y) →
      P (s.1 + 1, Function.update s.2.1 s.1 x, Function.update s.2.2 s.1 y) := by
    intro s x y h
    change R (s.1 + 1) (fun i : Fin (s.1 + 1) => Function.update s.2.1 s.1 x i)
      (fun i : Fin (s.1 + 1) => Function.update s.2.2 s.1 y i)
    rwa [update_fin_eq_snoc, update_fin_eq_snoc]
  let St := {s // P s}
  let step₁ : ℕ → St → St := fun j s =>
    ⟨_, Classical.choose_spec ((forth _ _ _ s.2 (eM j)).imp fun y => hP s.1 _ y)⟩
  let step₂ : ℕ → St → St := fun j s =>
    ⟨_, Classical.choose_spec ((back _ _ _ s.2 (eN j)).imp fun x => hP s.1 x _)⟩
  let A₀ : ℕ → M := fun i => if h : i < k then a ⟨i, h⟩ else x₀
  let B₀ : ℕ → N := fun i => if h : i < k then b ⟨i, h⟩ else y₀
  have hA₀ : (fun i : Fin k => A₀ i) = a := by
    funext i; simp only [A₀, dite_eq_left i.2]
  have hB₀ : (fun i : Fin k => B₀ i) = b := by
    funext i; simp only [B₀, dite_eq_left i.2]
  let s₀ : St := ⟨(k, A₀, B₀), by
    change R k (fun i : Fin k => A₀ i) (fun i : Fin k => B₀ i)
    rwa [hA₀, hB₀]⟩
  let seq : ℕ → St := fun j => Nat.rec (motive := fun _ => St) s₀
    (fun j s => step₂ j (step₁ j s)) j
  have seq_succ : ∀ j, seq (j + 1) = step₂ j (step₁ j (seq j)) := fun j => rfl
  have len : ∀ j, (seq j).1.1 = k + 2 * j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => change (seq j).1.1 + 1 + 1 = _; omega
  have len₁ : ∀ j, (step₁ j (seq j)).1.1 = k + 2 * j + 1 := fun j => by
    change (seq j).1.1 + 1 = _; rw [len]
  -- one round does not change the entries below the length
  have stab₁ : ∀ j i, i < k + 2 * j →
      (seq (j + 1)).1.2.1 i = (seq j).1.2.1 i ∧ (seq (j + 1)).1.2.2 i = (seq j).1.2.2 i := by
    intro j i hi
    rw [seq_succ]
    have h1 : i ≠ (seq j).1.1 := by rw [len]; omega
    have h2 : i ≠ (seq j).1.1 + 1 := by rw [len]; omega
    exact ⟨(Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _),
      (Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _)⟩
  have stab : ∀ j i, i < k + 2 * j → ∀ j', j ≤ j' →
      (seq j').1.2.1 i = (seq j).1.2.1 i ∧ (seq j').1.2.2 i = (seq j).1.2.2 i := by
    intro j i hi j' hj'
    induction j', hj' using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ j' hj' ih =>
      have := stab₁ j' i (by omega)
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  let A : ℕ → M := fun i => (seq (i + 1)).1.2.1 i
  let B : ℕ → N := fun i => (seq (i + 1)).1.2.2 i
  have hAB : ∀ j i, i < k + 2 * j → (seq j).1.2.1 i = A i ∧ (seq j).1.2.2 i = B i := by
    intro j i hi
    have h1 := stab j i hi (max j (i + 1)) (le_max_left _ _)
    have h2 := stab (i + 1) i (by omega) (max j (i + 1)) (le_max_right _ _)
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hA : Function.Surjective A := by
    intro x
    obtain ⟨j, rfl⟩ := heM x
    refine ⟨k + 2 * j, ?_⟩
    rw [← (hAB (j + 1) (k + 2 * j) (by omega)).1, seq_succ]
    change Function.update (step₁ j (seq j)).1.2.1 (step₁ j (seq j)).1.1 _ (k + 2 * j) = eM j
    rw [Function.update_of_ne (by rw [len₁]; omega)]
    change Function.update (seq j).1.2.1 (seq j).1.1 _ (k + 2 * j) = eM j
    rw [len, Function.update_self]
  have hB : Function.Surjective B := by
    intro y
    obtain ⟨j, rfl⟩ := heN y
    refine ⟨k + 2 * j + 1, ?_⟩
    rw [← (hAB (j + 1) (k + 2 * j + 1) (by omega)).2, seq_succ]
    change Function.update (step₁ j (seq j)).1.2.2 (step₁ j (seq j)).1.1 _ (k + 2 * j + 1) = eN j
    rw [len₁, Function.update_self]
  obtain ⟨g, hg⟩ := exists_equiv_of_surjective (L := L) A B hA hB fun m σ => by
    obtain ⟨K, hK⟩ : ∃ K, ∀ j, σ j < k + 2 * K := ⟨Finset.univ.sup σ + 1, fun j => by
      have := Finset.le_sup (f := σ) (Finset.mem_univ j); omega⟩
    let σ' : Fin m → Fin (seq K).1.1 := fun j => ⟨σ j, by rw [len]; exact hK j⟩
    have := (hat _ _ _ (seq K).2).comp σ'
    have e₁ : (fun i : Fin (seq K).1.1 => (seq K).1.2.1 i) ∘ σ' = A ∘ σ :=
      funext fun j => (hAB K (σ j) (hK j)).1
    have e₂ : (fun i : Fin (seq K).1.1 => (seq K).1.2.2 i) ∘ σ' = B ∘ σ :=
      funext fun j => (hAB K (σ j) (hK j)).2
    rwa [e₁, e₂] at this
  refine ⟨g, funext fun i => ?_⟩
  have h0 := hAB 0 i (by have := i.2; omega)
  have ea : (seq 0).1.2.1 i = a i := congrFun hA₀ i
  have eb : (seq 0).1.2.2 i = b i := congrFun hB₀ i
  rw [Function.comp_apply, ← ea, h0.1, hg, ← h0.2, eb]

/-- **Back and forth.** A family `R` of pairs of tuples of the countable structures `M`, `N`,
containing the empty pair, made of pairs with the same atomic type, along which every element of
`M` can be matched in `N` (forth) and every element of `N` in `M` (back), gives `M ≃[L] N`. -/
theorem nonempty_equiv_of_backForth [Countable M] [Countable N]
    (R : ∀ n : ℕ, (Fin n → M) → (Fin n → N) → Prop) (h0 : R 0 Fin.elim0 Fin.elim0)
    (hat : ∀ n a b, R n a b → L.SameAtomicType a b)
    (forth : ∀ n a b, R n a b → ∀ x : M, ∃ y : N, R (n + 1) (Fin.snoc a x) (Fin.snoc b y))
    (back : ∀ n a b, R n a b → ∀ y : N, ∃ x : M, R (n + 1) (Fin.snoc a x) (Fin.snoc b y)) :
    Nonempty (M ≃[L] N) :=
  (exists_equiv_of_backForth R hat forth back Fin.elim0 Fin.elim0 h0).elim fun g _ => ⟨g⟩

end Iso

/-! ### Atomic formulas and atomic diagrams -/

variable (L) in
/-- The atomic formulas in `n` variables, as data: an equation between two terms, or a relation
symbol applied to terms. Countable in a countable language (`Atom.countable`). -/
abbrev Atom (n : ℕ) : Type (max u v) :=
  (L.Term (Fin n) × L.Term (Fin n)) ⊕ (Σ l, L.Relations l × (Fin l → L.Term (Fin n)))

namespace Atom

variable {n : ℕ}

/-- Truth of an atomic formula at a tuple. -/
def Holds {M : Type w} [L.Structure M] : L.Atom n → (Fin n → M) → Prop
  | Sum.inl p, a => p.1.realize a = p.2.realize a
  | Sum.inr ⟨_, R, ts⟩, a => Structure.RelMap R fun i => (ts i).realize a

/-- An atomic formula as an `L_{ω₁ω}` formula in `n` variables. -/
def formula : L.Atom n → L.BoundedFormulaω Empty n
  | Sum.inl p => equal (p.1.relabel Sum.inr) (p.2.relabel Sum.inr)
  | Sum.inr ⟨_, R, ts⟩ => rel R fun i => (ts i).relabel Sum.inr

theorem isQF_formula (x : L.Atom n) : (formula x).IsQF := by
  rcases x with p | ⟨l, R, ts⟩
  exacts [IsQF.equal _ _, IsQF.rel _ _]

theorem realize_formula {N : Type w'} [L.Structure N] (x : L.Atom n) (b : Fin n → N) :
    (formula x).Realize default b ↔ Holds x b := by
  rcases x with ⟨t₁, t₂⟩ | ⟨l, R, ts⟩ <;>
    simp only [formula, Holds, realize_equal, realize_rel, Term.realize_relabel, Sum.elim_comp_inr]

theorem sameAtomicType_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (a : Fin n → M) (b : Fin n → N) :
    L.SameAtomicType a b ↔ ∀ x : L.Atom n, Holds x a ↔ Holds x b :=
  ⟨by rintro h (⟨t₁, t₂⟩ | ⟨l, R, ts⟩); exacts [h.1 t₁ t₂, h.2 R ts],
    fun h => ⟨fun t₁ t₂ => h (Sum.inl (t₁, t₂)), fun R ts => h (Sum.inr ⟨_, R, ts⟩)⟩⟩

instance countable [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] :
    Countable (L.Atom n) := by
  have : ∀ l, Countable (L.Relations l) := fun l =>
    Function.Injective.countable (f := Sigma.mk (β := L.Relations) l) sigma_mk_injective
  infer_instance

end Atom

section Diagram

variable [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}

/-- The atomic diagram of a tuple `a`: the countable conjunction of the atomic formulas true of
`a` and the negations of those false of `a`. -/
noncomputable def diagram (a : Fin n → M) : L.BoundedFormulaω Empty n :=
  iInfOf fun x : L.Atom n => by
    classical exact if Atom.Holds x a then Atom.formula x else (Atom.formula x).not

/-- A tuple satisfies the diagram of `a` iff it has the atomic type of `a`. -/
theorem realize_diagram (a : Fin n → M) (b : Fin n → N) :
    (diagram (L := L) a).Realize default b ↔ L.SameAtomicType a b := by
  rw [diagram, realize_iInfOf, Atom.sameAtomicType_iff]
  refine forall_congr' fun x => ?_
  split_ifs with hx
  · simp only [Atom.realize_formula, hx, true_iff]
  · simp only [realize_not, Atom.realize_formula, hx, false_iff]

/-- The diagram is `Π_η` for every `η ≠ 0` (in particular `Π₁`). -/
theorem isPi_diagram {η : Ordinal.{w'}} (hη : η ≠ 0) (a : Fin n → M) :
    (diagram (L := L) a).IsPi η := by
  refine InClass.iInfOf hη fun x => InClass.qf ?_
  split_ifs
  · exact Atom.isQF_formula x
  · exact (Atom.isQF_formula x).not

end Diagram

/-! ### A block of universal quantifiers in front of a formula in `n` variables -/

/-- `∀x̄ φ(x̄)` for `φ` in `n` variables, as a sentence. -/
def allsZero {n : ℕ} (φ : L.BoundedFormulaω Empty n) : L.Sentenceω :=
  alls n (castLE (Nat.le_of_eq (Nat.zero_add n).symm) φ)

theorem realize_allsZero {N : Type w'} [L.Structure N] {n : ℕ} (φ : L.BoundedFormulaω Empty n) :
    BoundedFormulaω.Realize (allsZero φ) (default : Empty → N) default ↔
      ∀ ys : Fin n → N, φ.Realize default ys := by
  rw [allsZero, realize_alls]
  refine forall_congr' fun ys => ?_
  rw [realize_castLE]
  congr!
  funext i
  rw [Function.comp_apply, show Fin.castLE _ i = Fin.natAdd 0 i from Fin.ext (by simp),
    Fin.append_right]

theorem isPi_allsZero {η : Ordinal.{w'}} (hη : η ≠ 0) {n : ℕ} {φ : L.BoundedFormulaω Empty n}
    (h : φ.IsPi η) : (allsZero φ).IsPi η :=
  InClass.alls hη (h.mapBound _)

/-! ### Canonical Scott formulas -/

section Scott

variable [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
variable (M : Type w) [L.Structure M] [Countable M]

open Classical in
/-- The canonical Scott formula `φ^β_a`: the diagram of `a`, and, if `β` has countably many
predecessors, for every `β' < β`, `⋀_{x ∈ M} ∃y φ^{β'}_{a x}` and `∀y ⋁_{x ∈ M} φ^{β'}_{a x}`.
(For `β` with uncountably many predecessors the second part is `⊤`; it is never used there.) -/
noncomputable def scottFormula (β : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    L.BoundedFormulaω Empty n :=
  diagram a ⊓
    (if h : Countable (Set.Iio β) then
      haveI := h
      iInfOf fun β' : Set.Iio β =>
        iInfOf (fun x : M => (scottFormula β'.1 (Fin.snoc a x)).ex) ⊓
          (iSupOf fun x : M => scottFormula β'.1 (Fin.snoc a x)).all
    else ⊤)
termination_by β
decreasing_by all_goals exact β'.2

variable {M}

/-- The meaning of `φ^β_a`, in any structure `N`. -/
theorem realize_scottFormula {N : Type w'} [L.Structure N] (β : Ordinal.{0}) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) :
    (scottFormula (L := L) M β a).Realize default b ↔ L.SameAtomicType a b ∧
      (Countable (Set.Iio β) → ∀ β' < β,
        (∀ x : M, ∃ y : N,
          (scottFormula (L := L) M β' (Fin.snoc a x)).Realize default (Fin.snoc b y)) ∧
        ∀ y : N, ∃ x : M,
          (scottFormula (L := L) M β' (Fin.snoc a x)).Realize default (Fin.snoc b y)) := by
  rw [scottFormula, realize_inf, realize_diagram]
  refine and_congr Iff.rfl ?_
  split_ifs with h
  · simp only [realize_iInfOf, realize_inf, realize_ex, realize_all, realize_iSupOf]
    exact ⟨fun H _ β' hβ' => H ⟨β', hβ'⟩, fun H β' => H h β'.1 β'.2⟩
  · simp only [realize_top, true_iff]
    exact fun h' => absurd h' h

/-- `M ⊨ φ^β_a(a)`: every tuple satisfies its own Scott formulas. -/
theorem realize_scottFormula_self (β : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    (scottFormula (L := L) M β a).Realize default a := by
  induction β using WellFoundedLT.induction generalizing n with
  | _ β ih =>
    rw [realize_scottFormula]
    exact ⟨SameAtomicType.refl a, fun _ β' hβ' =>
      ⟨fun x => ⟨x, ih β' hβ' _⟩, fun y => ⟨y, ih β' hβ' _⟩⟩⟩

/-- The Scott formulas decrease in `β` (below a level with countably many predecessors). -/
theorem realize_scottFormula_mono {N : Type w'} [L.Structure N] {β₁ β₂ : Ordinal.{0}}
    (hle : β₁ ≤ β₂) (hc : Countable (Set.Iio β₂)) {n : ℕ} (a : Fin n → M) (b : Fin n → N)
    (h : (scottFormula (L := L) M β₂ a).Realize default b) :
    (scottFormula (L := L) M β₁ a).Realize default b := by
  rw [realize_scottFormula] at h ⊢
  exact ⟨h.1, fun _ β' hβ' => h.2 hc β' (hβ'.trans_le hle)⟩

/-- An ordinal below `ω₁` has countably many predecessors. -/
theorem countable_Iio_of_lt_omega_one {α : Ordinal.{0}} (h : α < (Cardinal.aleph 1).ord) :
    Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    ← Cardinal.lt_aleph_one_iff]
  exact Cardinal.lt_ord.1 h

/-- `ω₁` has uncountably many predecessors. -/
theorem not_countable_Iio_omega_one : ¬Countable (Set.Iio (Cardinal.aleph 1).ord) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    Cardinal.card_ord, not_le]
  exact Cardinal.aleph0_lt_aleph_one

variable (M) in
/-- **Stabilization.** Read in `M`, the Scott formulas stop changing at some countable level `α`:
`φ^α_a(b) → φ^{α+1}_a(b)` for all tuples `a`, `b` of `M`. Otherwise choosing, for each `α < ω₁`,
a pair of tuples that drops out at `α + 1` would inject `ω₁` into the countable set of pairs. -/
theorem exists_stable : ∃ α : Ordinal.{0}, Countable (Set.Iio (α + 1)) ∧
    ∀ (n : ℕ) (a b : Fin n → M), (scottFormula (L := L) M α a).Realize default b →
      (scottFormula (L := L) M (α + 1) a).Realize default b := by
  by_contra hne
  push Not at hne
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1).ord
  have hlim : Order.IsSuccLimit ω₁ :=
    Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le
  have hc : ∀ α < ω₁, Countable (Set.Iio (α + 1)) := fun α hα =>
    countable_Iio_of_lt_omega_one (by rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hα)
  have hne' : ∀ α : Set.Iio ω₁, ∃ t : Σ n, (Fin n → M) × (Fin n → M),
      (scottFormula (L := L) M α.1 t.2.1).Realize default t.2.2 ∧
        ¬(scottFormula (L := L) M (α.1 + 1) t.2.1).Realize default t.2.2 := fun α =>
    let ⟨n, a, b, h⟩ := hne α.1 (hc α.1 α.2); ⟨⟨n, a, b⟩, h⟩
  choose g hg using hne'
  have hinj : Function.Injective g := Function.Injective.of_lt_imp_ne fun α₁ α₂ hlt he => by
    have h1 := (hg α₁).2
    rw [he] at h1
    exact h1 (realize_scottFormula_mono (Order.add_one_le_of_lt (show α₁.1 < α₂.1 from hlt))
      (countable_Iio_of_lt_omega_one α₂.2) _ _ (hg α₂).1)
  exact not_countable_Iio_omega_one hinj.countable

variable (M) in
/-- The Scott sentence `φ^α_∅ ∧ ⋀_a ∀x̄ (φ^α_a(x̄) → φ^{α+1}_a(x̄))`. -/
noncomputable def scottSentence (α : Ordinal.{0}) : L.Sentenceω :=
  scottFormula M α (Fin.elim0 : Fin 0 → M) ⊓
    iInfOf fun p : Σ n, Fin n → M =>
      allsZero ((scottFormula M α p.2).imp (scottFormula M (α + 1) p.2))

theorem realize_scottSentence {N : Type w'} [L.Structure N] (α : Ordinal.{0}) :
    N ⊨ω scottSentence (L := L) M α ↔
      (scottFormula (L := L) M α (Fin.elim0 : Fin 0 → M)).Realize default
        (Fin.elim0 : Fin 0 → N) ∧
      ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N),
        (scottFormula (L := L) M α a).Realize default b →
          (scottFormula (L := L) M (α + 1) a).Realize default b := by
  rw [Sentenceω.realize_iff, scottSentence, realize_inf, realize_iInfOf,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0]
  refine and_congr Iff.rfl ⟨fun h n a b => ?_, fun h p => ?_⟩
  · exact (realize_allsZero _).1 (h ⟨n, a⟩) b
  · exact (realize_allsZero _).2 fun b => h p.1 p.2 b

/-- With `α` from `exists_stable`, `scottSentence M α` is a Scott sentence for `M`. -/
theorem isScottSentence_scottSentence {α : Ordinal.{0}} (hα : Countable (Set.Iio (α + 1)))
    (hst : ∀ (n : ℕ) (a b : Fin n → M), (scottFormula (L := L) M α a).Realize default b →
      (scottFormula (L := L) M (α + 1) a).Realize default b) :
    IsScottSentence (scottSentence (L := L) M α) M := by
  have hM : M ⊨ω scottSentence (L := L) M α :=
    (realize_scottSentence α).2 ⟨realize_scottFormula_self α _, hst⟩
  intro N _ _
  refine ⟨fun hN => ?_, fun ⟨g⟩ => (Sentenceω.realize_iff_of_equiv g _).1 hM⟩
  rw [realize_scottSentence] at hN
  obtain ⟨h0, hstep⟩ := hN
  have hαlt : α < α + 1 := Order.lt_add_one_iff.2 le_rfl
  refine nonempty_equiv_of_backForth
    (fun n a b => (scottFormula (L := L) M α a).Realize default b) h0
    (fun n a b h => ((realize_scottFormula α a b).1 h).1)
    (fun n a b h x => ?_) (fun n a b h y => ?_)
  · exact (((realize_scottFormula (α + 1) a b).1 (hstep n a b h)).2 hα α hαlt).1 x
  · exact (((realize_scottFormula (α + 1) a b).1 (hstep n a b h)).2 hα α hαlt).2 y

end Scott

/-- **`ScottExistence.Statement` is proved** (Scott's theorem). -/
theorem ScottExistence.statement : ScottExistence.Statement.{u, v, w} L := by
  intro hL M _ _
  -- function symbols: Mathlib's instance `Language.Countable.countable_functions`
  have : Countable (Σ l, L.Relations l) :=
    Function.Injective.countable (f := (Sum.inr : _ → L.Symbols)) Sum.inr_injective
  obtain ⟨α, hα, hst⟩ := exists_stable (L := L) M
  exact ⟨_, isScottSentence_scottSentence hα hst⟩

end Language

end FirstOrder
