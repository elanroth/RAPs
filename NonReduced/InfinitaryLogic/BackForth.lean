/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Hierarchy
import InfinitaryLogic.ForMathlib.Fin
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The asymmetric back-and-forth relations `(M, a) ≤_γ (N, b)`

For `L`-structures `M`, `N` (same universe) and tuples `a : Fin n → M`, `b : Fin n → N`:

* `(M, a) ≤_0 (N, b)` iff `a` and `b` satisfy the same finitary quantifier-free formulas
  (`SameAtomicType`; stated with terms and relation symbols);
* for `γ > 0`, `(M, a) ≤_γ (N, b)` iff for every `γ' < γ` and every tuple `d` in `N` there is a
  tuple `c` in `M` with `(N, b d) ≤_{γ'} (M, a c)`.

**Orientation (fixed, do not re-derive from letters).** The challenge `d` is chosen on the right,
in `N`, and answered on the left, in `M`; the recursive call has the sides swapped. With this
orientation `Σ_γ` formulas true of `b` in `N` are true of `a` in `M`, and `Π_γ` formulas true of
`a` in `M` are true of `b` in `N` (transfer lemma T1, `InfinitaryLogic/Targets.lean`). This is
[M, Definition 5.1] (= [ACM26, Definition 1.1]), [Sc, Section 2.1],
and, for `γ ≥ 1`, Ash-Knight Section 15.1 (whose base case `≤₁` uses finitary `Σ₁` formulas
instead; the two agree for torsion abelian groups, [M] after Definition 5.1, but not for
every language: see `InfinitaryLogic/Targets.lean`, `KarpConverse`).

The definition carries the atomic clause at every level. For `γ > 0` it is implied by the game
clause (take `d` empty and `γ' = 0`), so this is the paper's relation (`bf_iff_of_ne_zero`); keeping
it makes the case `γ = 0` uniform.

## Main definitions
* `FirstOrder.Language.SameAtomicType`, `FirstOrder.Language.BF` (`L.BF γ a b`)

## Main results
* `SameAtomicType.of_equiv`, `SameAtomicType.of_embedding`, `SameAtomicType.comp` (reindexing),
  `SameAtomicType.eq_iff` (equal entries)
* `bf_iff`, `bf_zero_iff`, `bf_iff_of_ne_zero` (the paper's form), `bf_add_one_iff` (successor),
  `bf_iff_of_isSuccLimit` (limit: all smaller levels), `BF.sameAtomicType`
* `BF.mono` and `BF.swap_of_lt` (fact (B1) of [Sc], first two parts)
* `BF.of_equiv`, `BF.refl`: isomorphic pointed structures are `≤_γ`-related for every `γ`;
  `BF.map_equiv`: transport along isomorphisms on both sides
* `BF.trans` (B1, third part) and `BF.comp` (reindexing tuples)
* tuple plumbing for (T1): `BF.restrict_left`, `BF.restrict_skip`, `BF.append_assoc`,
  `BF.of_append_assoc`, `BF.snoc_iff` (`Realize` uses `Fin.snoc`, `BF` uses `Fin.append`)
* the quantifier-free base case of (T1): `Term.dropEmpty`, `IsQF.realize_iff_of_sameAtomicType`,
  `BF.realize_iff_of_level_zero`

## Universes
`M` and `N` share a universe `w` (the recursion swaps them), and the levels are `Ordinal.{w}`, the
same universe, as in `AbelianPGroups.BFRel` (groups in `Type u`, levels in `Ordinal.{u}`).
-/

universe u v w w'

namespace FirstOrder

namespace Language

variable (L : Language.{u, v})

/-- `a` and `b` have the same atomic (equivalently, quantifier-free) type: every equation between
terms and every relational atomic formula has the same truth value at `a` in `M` and at `b` in `N`.
For the empty tuple this compares closed atomic sentences. -/
def SameAtomicType {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) : Prop :=
  (∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b) ∧
    ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i => (ts i).realize a) ↔
        Structure.RelMap R (fun i => (ts i).realize b)

/-- The asymmetric back-and-forth relation `(M, a) ≤_γ (N, b)` of [M, Definition 5.1]:
the atomic types agree, and for every `γ' < γ`, every `m` and every challenge `d : Fin m → N`
there is an answer `c : Fin m → M` with `(N, b ++ d) ≤_{γ'} (M, a ++ c)`.
Challenges are chosen in `N` (the right) and answered in `M` (the left).
`M` and `N` live in the same universe `w` because the recursion swaps them; the levels are in
`Ordinal.{w}` too. -/
def BF {M N : Type w} [L.Structure M] [L.Structure N] (γ : Ordinal.{w}) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) : Prop :=
  L.SameAtomicType a b ∧
    ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M,
      BF γ' (Fin.append b d) (Fin.append a c)
termination_by γ

variable {L}

namespace SameAtomicType

variable {M : Type w} {N : Type w'} {P : Type*} [L.Structure M] [L.Structure N] [L.Structure P]
  {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}

@[refl]
theorem refl (a : Fin n → M) : L.SameAtomicType a a :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

@[symm]
theorem symm (h : L.SameAtomicType a b) : L.SameAtomicType b a :=
  ⟨fun t₁ t₂ => (h.1 t₁ t₂).symm, fun R ts => (h.2 R ts).symm⟩

theorem trans (h₁ : L.SameAtomicType a b) (h₂ : L.SameAtomicType b c) : L.SameAtomicType a c :=
  ⟨fun t₁ t₂ => (h₁.1 t₁ t₂).trans (h₂.1 t₁ t₂), fun R ts => (h₁.2 R ts).trans (h₂.2 R ts)⟩

/-- An embedding preserves atomic types. -/
theorem of_embedding {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (a : Fin n → M) : L.SameAtomicType a (f ∘ a) := by
  refine ⟨fun t₁ t₂ => ?_, fun R ts => ?_⟩
  · simp only [HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq]
  · simp only [HomClass.realize_term]
    exact (StrongHomClass.map_rel f R _).symm

/-- An isomorphism preserves atomic types. -/
theorem of_equiv {M N : Type*} [L.Structure M] [L.Structure N] (g : M ≃[L] N) (a : Fin n → M) :
    L.SameAtomicType a (g ∘ a) :=
  of_embedding g.toEmbedding a

/-- Reindexing tuples keeps the atomic type. -/
theorem comp {k : ℕ} (h : L.SameAtomicType a b) (σ : Fin k → Fin n) :
    L.SameAtomicType (a ∘ σ) (b ∘ σ) :=
  ⟨fun t₁ t₂ => by simpa only [Term.realize_relabel] using h.1 (t₁.relabel σ) (t₂.relabel σ),
    fun R ts => by simpa only [Term.realize_relabel] using h.2 R fun i => (ts i).relabel σ⟩

/-- Equal entries are equal in tuples of the same atomic type. -/
theorem eq_iff (h : L.SameAtomicType a b) (i j : Fin n) : a i = a j ↔ b i = b j := by
  simpa only [Term.realize_var] using h.1 (Term.var i) (Term.var j)

end SameAtomicType

section BF

variable {M N : Type w} [L.Structure M] [L.Structure N] {γ γ' : Ordinal.{w}} {n : ℕ}
  {a : Fin n → M} {b : Fin n → N}

/-- Unfolding equation of `BF`. -/
theorem bf_iff : L.BF γ a b ↔ L.SameAtomicType a b ∧
    ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M,
      L.BF γ' (Fin.append b d) (Fin.append a c) := by
  rw [BF]

theorem BF.sameAtomicType (h : L.BF γ a b) : L.SameAtomicType a b :=
  (bf_iff.1 h).1

/-- `≤₀` is having the same atomic type. -/
theorem bf_zero_iff : L.BF (0 : Ordinal.{w}) a b ↔ L.SameAtomicType a b := by
  rw [bf_iff]
  exact ⟨And.left, fun h => ⟨h, fun _ hγ' => absurd hγ' not_lt_bot⟩⟩

/-- Answer a challenge. -/
theorem BF.exists_answer (h : L.BF γ a b) (hγ' : γ' < γ) {m : ℕ} (d : Fin m → N) :
    ∃ c : Fin m → M, L.BF γ' (Fin.append b d) (Fin.append a c) :=
  (bf_iff.1 h).2 γ' hγ' m d

/-- (B1) `≤_γ` implies `≤_{γ'}` for `γ' ≤ γ`. -/
theorem BF.mono (h : L.BF γ a b) (hle : γ' ≤ γ) : L.BF γ' a b := by
  rw [bf_iff] at h ⊢
  exact ⟨h.1, fun γ'' hγ'' => h.2 γ'' (hγ''.trans_le hle)⟩

/-- (B1) If `(M, a) ≤_γ (N, b)` and `γ' < γ` then `(N, b) ≤_{γ'} (M, a)` (empty challenge). -/
theorem BF.swap_of_lt (h : L.BF γ a b) (hlt : γ' < γ) : L.BF γ' b a := by
  obtain ⟨c, hc⟩ := h.exists_answer hlt (Fin.elim0 : Fin 0 → N)
  rwa [Fin.append_right_eq_self, Fin.append_right_eq_self] at hc

/-- For `γ ≠ 0` the atomic clause is redundant: this is [M, Definition 5.1] verbatim. -/
theorem bf_iff_of_ne_zero (hγ : γ ≠ 0) : L.BF γ a b ↔
    ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M,
      L.BF γ' (Fin.append b d) (Fin.append a c) := by
  rw [bf_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨c, hc⟩ := h 0 (pos_iff_ne_zero.2 hγ) 0 Fin.elim0
  rw [Fin.append_right_eq_self, Fin.append_right_eq_self] at hc
  exact hc.sameAtomicType.symm

/-- Successor unfolding: `(M, a) ≤_{γ+1} (N, b)` iff the atomic types agree and every challenge
has an answer at level `γ`. -/
theorem bf_add_one_iff (γ : Ordinal.{w}) :
    L.BF (γ + 1) a b ↔ L.SameAtomicType a b ∧
      ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M, L.BF γ (Fin.append b d) (Fin.append a c) := by
  rw [bf_iff]
  refine and_congr Iff.rfl ⟨fun h m d => h γ (Order.lt_add_one_iff.2 le_rfl) m d,
    fun h γ' hγ' m d => ?_⟩
  obtain ⟨c, hc⟩ := h m d
  exact ⟨c, hc.mono (Order.lt_add_one_iff.1 hγ')⟩

/-- Limit unfolding: at a limit level, `≤_γ` is `≤_{γ'}` for every `γ' < γ`. -/
theorem bf_iff_of_isSuccLimit (hγ : Order.IsSuccLimit γ) :
    L.BF γ a b ↔ ∀ γ' < γ, L.BF γ' a b := by
  refine ⟨fun h γ' hγ' => h.mono hγ'.le, fun h => ?_⟩
  rw [bf_iff]
  refine ⟨(h 0 hγ.bot_lt).sameAtomicType, fun γ' hγ' m d => ?_⟩
  exact (h (γ' + 1) (hγ.add_one_lt hγ')).exists_answer (Order.lt_add_one_iff.2 le_rfl) d

/-- Isomorphic pointed structures are `≤_γ`-related at every level ([M], after
Definition 5.1). -/
theorem BF.of_equiv (g : M ≃[L] N) (γ : Ordinal.{w}) (a : Fin n → M) : L.BF γ a (g ∘ a) := by
  induction γ using WellFoundedLT.induction generalizing M N n with
  | _ γ ih =>
    rw [bf_iff]
    refine ⟨SameAtomicType.of_equiv g a, fun γ' hγ' m d => ⟨g.symm ∘ d, ?_⟩⟩
    have key := ih γ' hγ' g.symm (Fin.append (g ∘ a) d)
    have e : (g.symm ∘ g) ∘ a = a := by funext i; simp
    rwa [Fin.comp_append, ← Function.comp_assoc, e] at key

/-- (B1) Transitivity: `(M, a) ≤_γ (N, b) ≤_γ (P, c)` gives `(M, a) ≤_γ (P, c)`. -/
theorem BF.trans {P : Type w} [L.Structure P] {c : Fin n → P} (h₁ : L.BF γ a b)
    (h₂ : L.BF γ b c) : L.BF γ a c := by
  induction γ using WellFoundedLT.induction generalizing M N P n with
  | _ γ ih =>
    rw [bf_iff] at h₁ h₂ ⊢
    refine ⟨h₁.1.trans h₂.1, fun γ' hγ' m e => ?_⟩
    obtain ⟨d, hd⟩ := h₂.2 γ' hγ' m e
    obtain ⟨f, hf⟩ := h₁.2 γ' hγ' m d
    exact ⟨f, ih γ' hγ' hd hf⟩

/-- Reindexing a tuple (dropping, repeating or permuting entries) preserves `≤_γ`. This is the
case "terms are variables" of the terms lemma ([Sc, Lemma 2.6]). -/
theorem BF.comp {k : ℕ} (σ : Fin k → Fin n) (h : L.BF γ a b) : L.BF γ (a ∘ σ) (b ∘ σ) := by
  induction γ using WellFoundedLT.induction generalizing M N n k with
  | _ γ ih =>
    rw [bf_iff] at h ⊢
    refine ⟨h.1.comp σ, fun γ' hγ' m d => ?_⟩
    obtain ⟨c, hc⟩ := h.2 γ' hγ' m d
    refine ⟨c, ?_⟩
    let σ' : Fin (k + m) → Fin (n + m) := Fin.append (Fin.castAdd m ∘ σ) (Fin.natAdd n)
    have key : ∀ {X : Type w} (x : Fin n → X) (y : Fin m → X),
        Fin.append x y ∘ σ' = Fin.append (x ∘ σ) y := by
      intro X x y
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [σ']
    simpa only [key] using ih γ' hγ' σ' hc

/-- Reflexivity of `≤_γ` on a single structure. -/
theorem BF.refl (γ : Ordinal.{w}) (a : Fin n → M) : L.BF γ a a :=
  BF.of_equiv (Equiv.refl L M) γ a

/-- Transport along isomorphisms on both sides. -/
theorem BF.map_equiv {M' N' : Type w} [L.Structure M'] [L.Structure N'] (e : M ≃[L] M')
    (f : N ≃[L] N') (h : L.BF γ a b) : L.BF γ (e ∘ a) (f ∘ b) := by
  have h₁ : L.BF γ (e ∘ a) a := by
    have := BF.of_equiv e.symm γ (e ∘ a)
    have e' : e.symm ∘ (e ∘ a) = a := by funext i; simp
    rwa [e'] at this
  exact h₁.trans (h.trans (BF.of_equiv f γ b))

section Tuples

variable {m m₁ m₂ : ℕ}

/-- Restriction to an initial segment of the tuples. -/
theorem BF.restrict_left {c : Fin m → M} {d : Fin m → N}
    (h : L.BF γ (Fin.append a c) (Fin.append b d)) : L.BF γ a b := by
  simpa only [Fin.append_comp_castAdd] using h.comp (Fin.castAdd m)

/-- Restriction to the base and the second of two appended blocks, skipping the middle block
(the finite-`∧` case of (T1)). -/
theorem BF.restrict_skip {c₁ : Fin m₁ → M} {c₂ : Fin m₂ → M} {d₁ : Fin m₁ → N}
    {d₂ : Fin m₂ → N}
    (h : L.BF γ (Fin.append (Fin.append a c₁) c₂) (Fin.append (Fin.append b d₁) d₂)) :
    L.BF γ (Fin.append a c₂) (Fin.append b d₂) := by
  let σ : Fin (n + m₂) → Fin (n + m₁ + m₂) :=
    Fin.append (Fin.castAdd m₂ ∘ Fin.castAdd m₁) (Fin.natAdd (n + m₁))
  have key : ∀ {X : Type w} (x : Fin n → X) (y₁ : Fin m₁ → X) (y₂ : Fin m₂ → X),
      Fin.append (Fin.append x y₁) y₂ ∘ σ = Fin.append x y₂ := by
    intro X x y₁ y₂
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [σ]
  simpa only [key] using h.comp σ

/-- Reassociation of appended blocks, right-nested to left-nested. -/
theorem BF.append_assoc {c₁ : Fin m₁ → M} {c₂ : Fin m₂ → M} {d₁ : Fin m₁ → N}
    {d₂ : Fin m₂ → N}
    (h : L.BF γ (Fin.append a (Fin.append c₁ c₂)) (Fin.append b (Fin.append d₁ d₂))) :
    L.BF γ (Fin.append (Fin.append a c₁) c₂) (Fin.append (Fin.append b d₁) d₂) := by
  have := h.comp (Fin.cast (Nat.add_assoc n m₁ m₂))
  rwa [← Fin.append_assoc, ← Fin.append_assoc] at this

/-- Reassociation of appended blocks, left-nested to right-nested (converse of
`BF.append_assoc`). -/
theorem BF.of_append_assoc {c₁ : Fin m₁ → M} {c₂ : Fin m₂ → M} {d₁ : Fin m₁ → N}
    {d₂ : Fin m₂ → N}
    (h : L.BF γ (Fin.append (Fin.append a c₁) c₂) (Fin.append (Fin.append b d₁) d₂)) :
    L.BF γ (Fin.append a (Fin.append c₁ c₂)) (Fin.append b (Fin.append d₁ d₂)) := by
  have key : ∀ {X : Type w} (x : Fin n → X) (y₁ : Fin m₁ → X) (y₂ : Fin m₂ → X),
      Fin.append (Fin.append x y₁) y₂ ∘ Fin.cast (Nat.add_assoc n m₁ m₂).symm =
        Fin.append x (Fin.append y₁ y₂) := by
    intro X x y₁ y₂
    rw [Fin.append_assoc]
    funext i
    simp
  simpa only [key] using h.comp (Fin.cast (Nat.add_assoc n m₁ m₂).symm)

/-- `Realize` extends tuples by `Fin.snoc` (`∀`, `∃`), `BF` by `Fin.append`; they agree. -/
theorem BF.snoc_iff (x : M) (y : N) :
    L.BF γ (Fin.snoc a x : Fin (n + 1) → M) (Fin.snoc b y : Fin (n + 1) → N) ↔
      L.BF γ (Fin.append a ![x]) (Fin.append b ![y]) := by
  rw [Fin.snoc_eq_append, Fin.snoc_eq_append]
  rfl

end Tuples

end BF

/-! ### The quantifier-free base case of (T1) -/

section QF

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}

/-- A term in the formula variables `Empty ⊕ Fin n` as a term in `Fin n` (the variables of
`SameAtomicType`). -/
def Term.dropEmpty (t : L.Term (Empty ⊕ Fin n)) : L.Term (Fin n) :=
  t.relabel (Sum.elim Empty.elim id)

@[simp]
theorem Term.realize_dropEmpty {X : Type*} [L.Structure X] (t : L.Term (Empty ⊕ Fin n))
    (xs : Fin n → X) : t.dropEmpty.realize xs = t.realize (Sum.elim default xs) := by
  rw [Term.dropEmpty, Term.realize_relabel]
  congr 1
  ext (i | i)
  exacts [i.elim, rfl]

/-- A finitary quantifier-free formula has the same truth value at tuples with the same atomic
type. -/
theorem BoundedFormulaω.IsQF.realize_iff_of_sameAtomicType {φ : L.BoundedFormulaω Empty n}
    (hφ : φ.IsQF) {a : Fin n → M} {b : Fin n → N} (h : L.SameAtomicType a b) :
    φ.Realize default a ↔ φ.Realize default b := by
  induction hφ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormulaω.realize_equal, ← Term.realize_dropEmpty]
    exact h.1 _ _
  | rel R ts =>
    simp only [BoundedFormulaω.realize_rel, ← Term.realize_dropEmpty]
    exact h.2 R _
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormulaω.realize_imp, ih₁, ih₂]

/-- **(T1) at level `0`**, in both directions: `≤₀` is agreement on quantifier-free formulas. -/
theorem BF.realize_iff_of_level_zero {M N : Type w} [L.Structure M] [L.Structure N]
    {a : Fin n → M} {b : Fin n → N} (h : L.BF (0 : Ordinal.{w}) a b) {s : Polarity}
    {φ : L.BoundedFormulaω Empty n} (hφ : InClass s (0 : Ordinal.{w'}) φ) :
    φ.Realize default a ↔ φ.Realize default b :=
  hφ.isQF_of_level_zero.realize_iff_of_sameAtomicType h.sameAtomicType

end QF

end Language

end FirstOrder
