/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Hierarchy
import InfinitaryLogic.BackForth
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.ModelTheory.Substructures
import Mathlib.Basic.Countable.Small

/-!
# Scott sentences and Scott complexity

* `IsScottSentence φ M`: the countable models of the `L_{ω₁ω}` sentence `φ` are exactly the
  countable `L`-structures isomorphic to `M`. "Countable models" ranges over **all** countable
  `L`-structures `N : Type w'` in the universe of `M` (finite ones included), not only over
  groups: this is the standard notion (Scott; AGHT Definition 1.5; [M]).
  Finite competitors are necessary: the `γ = 0` lower bounds use them. The universe does not
  matter for countable structures (`InfinitaryLogic/Targets.lean`, `ScottSentenceUniverse`).
* **Uncountable `M`**: the definition is only meaningful for countable `M`. If `M` is
  uncountable, no countable structure is isomorphic to `M`, so `⊥` is a Scott sentence for `M`
  and `IsScottComplexity L M c` holds for every class `c` of level `0`. Every statement of the
  project that uses these notions assumes `[Countable M]` (all group statements carry
  `[Countable G]`); the hypothesis is not built into the definitions.
* `ComplexityClass`: the classes `Σ_η`, `Π_η`, d-`Σ_η` of [M], with the preorder used
  there: different levels are ordered by level; at one level `Σ_η, Π_η ≤ d-Σ_η`, and `Σ_η`,
  `Π_η` are incomparable for `η ≥ 1`; at level `0` all three are the finitary quantifier-free
  formulas and are identified (so `≤` is a preorder, not a partial order).
* `HasScottSentenceIn L c M` and `IsScottComplexity L M c`: `M` has a Scott sentence in class `c`,
  and `c` is least (in the preorder) among the classes that contain a Scott sentence for `M`
  (AGHT Definition 1.5; [M]).

## Main results
* `ComplexityClass.Mem.mono`, `HasScottSentenceIn.mono`: the classes are upward closed
* `isScottComplexity_pi_succ_iff`, `isScottComplexity_dSigma_iff`: exact complexity in the form
  used by the proofs ("has a `Π_{η+1}` one, none in d-`Σ_η`, none in `Σ_{η+1}`"; "has a
  d-`Σ_η` one, none in `Π_η`, none in `Σ_η`")
* `eq_of_isScottComplexity`: a Scott complexity `Π_η` or d-`Σ_η` (`η ≠ 0`) is the only one
* `IsScottSentence.realize_self`, `.congr`, `.of_equiv`; `.of_equiv_universe` (across universes)

## Also defined here
* `Substructure.SigmaElementary η h`: `S ⪯_{Σ_η} T` for substructures `S ≤ T` of one structure
  ([M]), the hypothesis of Alvir's chain theorem, with
  `sigmaElementary_refl`, `SigmaElementary.trans`, `SigmaElementary.mono`.
-/

universe u v u' w w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

/-- `φ` is a Scott sentence for `M`: a countable `L`-structure in the universe of `M` satisfies
`φ` exactly when it is isomorphic to `M`. For countable `M` this includes `M ⊨ω φ`
(`IsScottSentence.realize_self`). Competitors are arbitrary `L`-structures, not only models of
some theory: a Scott sentence for a group must itself say that its models are groups.
Meaningful only for countable `M`: for uncountable `M`, `⊥` is a Scott sentence (see the module
docstring); every use assumes `[Countable M]`. -/
def IsScottSentence (φ : L.Sentenceω) (M : Type w') [L.Structure M] : Prop :=
  ∀ (N : Type w') [L.Structure N] [Countable N], N ⊨ω φ ↔ Nonempty (M ≃[L] N)

namespace IsScottSentence

variable {φ ψ : L.Sentenceω} {M M' : Type w'} [L.Structure M] [L.Structure M']

theorem realize_self [Countable M] (h : IsScottSentence φ M) : M ⊨ω φ :=
  (h M).2 ⟨Equiv.refl L M⟩

theorem nonempty_equiv {N : Type w'} [L.Structure N] [Countable N] (h : IsScottSentence φ M)
    (hN : N ⊨ω φ) : Nonempty (M ≃[L] N) :=
  (h N).1 hN

/-- A sentence with the same countable models is also a Scott sentence. -/
theorem congr (h : IsScottSentence φ M)
    (e : ∀ (N : Type w') [L.Structure N] [Countable N], N ⊨ω φ ↔ N ⊨ω ψ) :
    IsScottSentence ψ M :=
  fun N _ _ => (e N).symm.trans (h N)

/-- Scott sentences only depend on the isomorphism type. -/
theorem of_equiv (g : M ≃[L] M') (h : IsScottSentence φ M) : IsScottSentence φ M' := by
  intro N _ _
  rw [h N]
  exact ⟨fun ⟨f⟩ => ⟨f.comp g.symm⟩, fun ⟨f⟩ => ⟨f.comp g⟩⟩

end IsScottSentence

/-- A Scott sentence for `M` is a Scott sentence for every structure isomorphic to `M`, in any
universe: a countable competitor in the new universe has a copy in the old one
(`Shrink`, with the induced structure). -/
theorem IsScottSentence.of_equiv_universe {M : Type w} {M' : Type w'} [L.Structure M]
    [L.Structure M'] (g : M ≃[L] M') {φ : L.Sentenceω} (h : IsScottSentence φ M) :
    IsScottSentence φ M' := by
  intro N _ _
  have : Small.{w} N := Countable.toSmall N
  let e : N ≃ Shrink.{w} N := equivShrink N
  let : L.Structure (Shrink.{w} N) := e.inducedStructure
  let f : N ≃[L] Shrink.{w} N := e.inducedStructureEquiv
  have : Countable (Shrink.{w} N) := Countable.of_equiv _ e
  rw [Sentenceω.realize_iff_of_equiv f, h (Shrink.{w} N)]
  exact ⟨fun ⟨k⟩ => ⟨(f.symm.comp k).comp g.symm⟩, fun ⟨k⟩ => ⟨(f.comp k).comp g⟩⟩

/-- The complexity classes of [M]: `Σ_η`, `Π_η` and d-`Σ_η`. -/
inductive ComplexityClass : Type (w + 1)
  | sigma (η : Ordinal.{w})
  | pi (η : Ordinal.{w})
  | dSigma (η : Ordinal.{w})

namespace ComplexityClass

/-- The level `η` of `Σ_η`, `Π_η`, d-`Σ_η`. -/
def level : ComplexityClass.{w} → Ordinal.{w}
  | sigma η => η
  | pi η => η
  | dSigma η => η

@[simp] theorem level_sigma (η : Ordinal.{w}) : (sigma η).level = η := rfl
@[simp] theorem level_pi (η : Ordinal.{w}) : (pi η).level = η := rfl
@[simp] theorem level_dSigma (η : Ordinal.{w}) : (dSigma η).level = η := rfl

/-- The order of [M]: `c ≤ c'` if `c` has a smaller level, or the levels are
equal and either `c = c'`, or `c'` is the d-`Σ` class, or the level is `0` (where the three classes
coincide). -/
def Le (c c' : ComplexityClass.{w}) : Prop :=
  c.level < c'.level ∨
    (c.level = c'.level ∧ (c = c' ∨ c' = dSigma c'.level ∨ c.level = 0))

theorem Le.refl (c : ComplexityClass.{w}) : c.Le c :=
  Or.inr ⟨rfl, Or.inl rfl⟩

theorem Le.trans {a b c : ComplexityClass.{w}} (h₁ : a.Le b) (h₂ : b.Le c) : a.Le c := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (e₂ ▸ h₁)
  · exact Or.inl (e₁ ▸ h₂)
  · refine Or.inr ⟨e₁.trans e₂, ?_⟩
    rcases h₁ with rfl | hb | ha <;> rcases h₂ with rfl | hc | hb0
    exacts [Or.inl rfl, Or.inr (Or.inl hc), Or.inr (Or.inr hb0), Or.inr (Or.inl hb),
      Or.inr (Or.inl hc), Or.inr (Or.inr (e₁.trans hb0)), Or.inr (Or.inr ha), Or.inr (Or.inr ha),
      Or.inr (Or.inr ha)]

instance : Preorder ComplexityClass.{w} where
  le := Le
  le_refl := Le.refl
  le_trans _ _ _ := Le.trans

theorem le_def {c c' : ComplexityClass.{w}} : c ≤ c' ↔ c.Le c' :=
  Iff.rfl

theorem le_of_level_lt {c c' : ComplexityClass.{w}} (h : c.level < c'.level) : c ≤ c' :=
  Or.inl h

theorem sigma_le_dSigma (η : Ordinal.{w}) : sigma η ≤ dSigma η :=
  Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩

theorem pi_le_dSigma (η : Ordinal.{w}) : pi η ≤ dSigma η :=
  Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩

theorem dSigma_le_sigma_succ (η : Ordinal.{w}) : dSigma η ≤ sigma (η + 1) :=
  le_of_level_lt (by simp)

theorem dSigma_le_pi_succ (η : Ordinal.{w}) : dSigma η ≤ pi (η + 1) :=
  le_of_level_lt (by simp)

/-- At one level `η ≠ 0`, `c ≤ c'` only if `c = c'` or `c'` is the d-`Σ` class. -/
private theorem not_le_of_level_eq {c c' : ComplexityClass.{w}} (e : c.level = c'.level)
    (h0 : c.level ≠ 0) (h₁ : c ≠ c') (h₂ : c' ≠ dSigma c'.level) : ¬c ≤ c' := by
  rintro (h | ⟨-, h | h | h⟩)
  exacts [h.ne e, h₁ h, h₂ h, h0 h]

/-- Sanity: `Σ_η` and `Π_η` are incomparable for `η ≠ 0`. -/
theorem not_sigma_le_pi {η : Ordinal.{w}} (hη : η ≠ 0) : ¬sigma η ≤ pi η :=
  not_le_of_level_eq rfl hη (by simp) (by simp)

theorem not_pi_le_sigma {η : Ordinal.{w}} (hη : η ≠ 0) : ¬pi η ≤ sigma η :=
  not_le_of_level_eq rfl hη (by simp) (by simp)

/-- Sanity: d-`Σ_η` is strictly above `Σ_η` for `η ≠ 0`. -/
theorem not_dSigma_le_sigma {η : Ordinal.{w}} (hη : η ≠ 0) : ¬dSigma η ≤ sigma η :=
  not_le_of_level_eq rfl hη (by simp) (by simp)

theorem not_dSigma_le_pi {η : Ordinal.{w}} (hη : η ≠ 0) : ¬dSigma η ≤ pi η :=
  not_le_of_level_eq rfl hη (by simp) (by simp)

/-- The level is monotone: `c ≤ c'` gives `c.level ≤ c'.level`. -/
private theorem level_le_of_le {c c' : ComplexityClass.{w}} (h : c ≤ c') :
    c.level ≤ c'.level := by
  rcases h with h | h
  exacts [h.le, h.1.le]

variable {α : Type u'} {n : ℕ}

/-- Membership of a formula in a class. -/
def Mem (c : ComplexityClass.{w}) (φ : L.BoundedFormulaω α n) : Prop :=
  match c with
  | sigma η => φ.IsSigma η
  | pi η => φ.IsPi η
  | dSigma η => IsDSigma η φ

@[simp] theorem mem_sigma {η : Ordinal.{w}} {φ : L.BoundedFormulaω α n} :
    (sigma η).Mem φ ↔ φ.IsSigma η := Iff.rfl
@[simp] theorem mem_pi {η : Ordinal.{w}} {φ : L.BoundedFormulaω α n} :
    (pi η).Mem φ ↔ φ.IsPi η := Iff.rfl
@[simp] theorem mem_dSigma {η : Ordinal.{w}} {φ : L.BoundedFormulaω α n} :
    (dSigma η).Mem φ ↔ IsDSigma η φ := Iff.rfl

theorem IsDSigma.isQF_of_level_zero {φ : L.BoundedFormulaω α n}
    (h : IsDSigma (0 : Ordinal.{w}) φ) : φ.IsQF := by
  induction h with
  | sigma h => exact h.isQF_of_level_zero
  | pi h => exact h.isQF_of_level_zero
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂

theorem Mem.isQF_of_level_zero {c : ComplexityClass.{w}} {φ : L.BoundedFormulaω α n}
    (h : c.Mem φ) (h0 : c.level = 0) : φ.IsQF := by
  cases c with
  | sigma η => cases h0; exact InClass.isQF_of_level_zero h
  | pi η => cases h0; exact InClass.isQF_of_level_zero h
  | dSigma η => cases h0; exact IsDSigma.isQF_of_level_zero h

theorem mem_of_isQF (c : ComplexityClass.{w}) {φ : L.BoundedFormulaω α n} (h : φ.IsQF) :
    c.Mem φ := by
  cases c with
  | sigma η => exact InClass.qf h
  | pi η => exact InClass.qf h
  | dSigma η => exact IsDSigma.sigma (InClass.qf h)

theorem Mem.inClass_of_level_lt {c : ComplexityClass.{w}} {φ : L.BoundedFormulaω α n}
    (h : c.Mem φ) {η : Ordinal.{w}} (hlt : c.level < η) (s : Polarity) : InClass s η φ := by
  cases c with
  | sigma β => exact InClass.lift h hlt
  | pi β => exact InClass.lift h hlt
  | dSigma β => exact IsDSigma.inClass_of_lt h hlt s

theorem Mem.dSigma_level {c : ComplexityClass.{w}} {φ : L.BoundedFormulaω α n} (h : c.Mem φ) :
    IsDSigma c.level φ := by
  cases c with
  | sigma β => exact IsDSigma.sigma h
  | pi β => exact IsDSigma.pi h
  | dSigma β => exact h

/-- The classes are upward closed in the order of [M]. -/
theorem Mem.mono {c c' : ComplexityClass.{w}} (hle : c ≤ c') {φ : L.BoundedFormulaω α n}
    (h : c.Mem φ) : c'.Mem φ := by
  rcases hle with hlt | ⟨e, rfl | hd | h0⟩
  · cases c' with
    | sigma η => exact h.inClass_of_level_lt hlt .sigma
    | pi η => exact h.inClass_of_level_lt hlt .pi
    | dSigma η => exact IsDSigma.sigma (h.inClass_of_level_lt hlt .sigma)
  · exact h
  · rw [hd]
    simpa [← e] using h.dSigma_level
  · exact mem_of_isQF c' (h.isQF_of_level_zero h0)

end ComplexityClass

open ComplexityClass

variable (L) in
/-- `M` has a Scott sentence in the class `c`. Meaningful for countable `M` only (for uncountable
`M` it holds for every `c`, witnessed by `⊥`); every statement using it assumes `[Countable M]`. -/
def HasScottSentenceIn (c : ComplexityClass.{w}) (M : Type w') [L.Structure M] : Prop :=
  ∃ φ : L.Sentenceω, c.Mem φ ∧ IsScottSentence φ M

variable (L) in
/-- `M` has Scott complexity `c` (AGHT Definition 1.5, [M]): `M` has a Scott
sentence in `c`, and `c` is below every class in which `M` has a Scott sentence. -/
def IsScottComplexity (M : Type w') [L.Structure M] (c : ComplexityClass.{w}) : Prop :=
  L.HasScottSentenceIn c M ∧ ∀ c' : ComplexityClass.{w}, L.HasScottSentenceIn c' M → c ≤ c'

variable {M : Type w'} [L.Structure M]

theorem HasScottSentenceIn.mono {c c' : ComplexityClass.{w}} (hle : c ≤ c')
    (h : L.HasScottSentenceIn c M) : L.HasScottSentenceIn c' M :=
  let ⟨φ, hφ, hs⟩ := h
  ⟨φ, hφ.mono hle, hs⟩

/-- Exact complexity `Π_{η+1}`: a `Π_{η+1}` Scott sentence, none in d-`Σ_η`, none in `Σ_{η+1}`.
This is the form in which [Sc] proves it (after (B4)). -/
theorem isScottComplexity_pi_succ_iff (η : Ordinal.{w}) :
    L.IsScottComplexity M (pi (η + 1)) ↔
      L.HasScottSentenceIn (pi (η + 1)) M ∧ ¬L.HasScottSentenceIn (dSigma η) M ∧
        ¬L.HasScottSentenceIn (sigma (η + 1)) M := by
  have hlt : η < η + 1 := Order.lt_add_one_iff.2 le_rfl
  constructor
  · rintro ⟨h, hmin⟩
    exact ⟨h, fun hd => hlt.not_ge (level_le_of_le (hmin _ hd)),
      fun hs => not_pi_le_sigma (InClass.add_one_ne_zero η) (hmin _ hs)⟩
  · rintro ⟨h, hd, hs⟩
    refine ⟨h, fun c' hc' => ?_⟩
    rcases lt_trichotomy (η + 1) c'.level with hlt' | heq | hgt
    · exact le_of_level_lt hlt'
    · -- cases: Σ, Π, d-Σ
      cases c' <;> simp only [level_sigma, level_pi, level_dSigma] at heq <;> subst heq
      exacts [absurd hc' hs, le_rfl, pi_le_dSigma _]
    · refine absurd (hc'.mono ?_) hd
      rcases (Order.lt_add_one_iff.1 hgt).lt_or_eq with hlt' | heq
      · exact le_of_level_lt hlt'
      · -- cases: Σ, Π, d-Σ
        cases c' <;> simp only [level_sigma, level_pi, level_dSigma] at heq <;> subst heq
        exacts [sigma_le_dSigma _, pi_le_dSigma _, le_rfl]

/-- Exact complexity d-`Σ_η` (`η ≠ 0`): a d-`Σ_η` Scott sentence, none in `Π_η`, none in `Σ_η`. -/
theorem isScottComplexity_dSigma_iff {η : Ordinal.{w}} (hη : η ≠ 0) :
    L.IsScottComplexity M (dSigma η) ↔
      L.HasScottSentenceIn (dSigma η) M ∧ ¬L.HasScottSentenceIn (pi η) M ∧
        ¬L.HasScottSentenceIn (sigma η) M := by
  constructor
  · rintro ⟨h, hmin⟩
    exact ⟨h, fun hp => not_dSigma_le_pi hη (hmin _ hp),
      fun hs => not_dSigma_le_sigma hη (hmin _ hs)⟩
  · rintro ⟨h, hp, hs⟩
    refine ⟨h, fun c' hc' => ?_⟩
    rcases lt_trichotomy η c'.level with hlt | heq | hgt
    · exact le_of_level_lt hlt
    · -- cases: Σ, Π, d-Σ
      cases c' <;> simp only [level_sigma, level_pi, level_dSigma] at heq <;> subst heq
      exacts [absurd hc' hs, absurd hc' hp, le_rfl]
    · exact absurd (hc'.mono (le_of_level_lt (c' := sigma η) hgt)) hs

/-- **Uniqueness of the Scott complexity.** If `M` has Scott complexity `c`, a class `Π_η` or
d-`Σ_η` with `η ≠ 0`, then `c` is its only Scott complexity. -/
theorem eq_of_isScottComplexity {c c' : ComplexityClass.{w}}
    (h : L.IsScottComplexity M c) (h' : L.IsScottComplexity M c')
    {η : Ordinal.{w}} (hη : η ≠ 0) (hc : c = pi η ∨ c = dSigma η) : c' = c := by
  have h1 : c ≤ c' := h.2 c' h'.1
  have h2 : c' ≤ c := h'.2 c h.1
  rcases hc with rfl | rfl
  · rcases h2 with hlt | ⟨e, h2 | h2 | h2⟩
    · exact absurd (hlt.trans_le (level_le_of_le h1)) (lt_irrefl _)
    · exact h2
    · cases h2
    · exact absurd (e.symm.trans h2) hη
  · rcases h1 with hlt | ⟨e, h1 | h1 | h1⟩
    · exact absurd (hlt.trans_le (level_le_of_le h2)) (lt_irrefl _)
    · exact h1.symm
    · exact h1.trans (congrArg dSigma e.symm)
    · exact absurd h1 hη

namespace Substructure

variable {P : Type w} [L.Structure P]

/-- `S ⪯_{Σ_η} T` ([M]), for substructures `S ≤ T` of one structure `P`:
every tuple `a` of `S` satisfies `(S, a) ≤_η (T, a)`. The smaller structure is on the left, so
`Σ_η` formulas true of `a` in `T` are true of `a` in `S` (T1). The level `η` is in the universe of
`P`, as for `L.BF`. -/
def SigmaElementary (η : Ordinal.{w}) {S T : L.Substructure P} (h : S ≤ T) : Prop :=
  ∀ (n : ℕ) (a : Fin n → S), L.BF η a (Substructure.inclusion h ∘ a)

/-- Sanity: every substructure is `Σ_η`-elementary in itself. -/
theorem sigmaElementary_refl (η : Ordinal.{w}) (S : L.Substructure P) :
    SigmaElementary η (le_refl S) :=
  fun _ a => BF.refl η a

/-- Transitivity of `Σ_η`-elementary substructure: `S ⪯_{Σ_η} T ⪯_{Σ_η} U` gives
`S ⪯_{Σ_η} U`. -/
theorem SigmaElementary.trans {η : Ordinal.{w}} {S T U : L.Substructure P} {hST : S ≤ T}
    {hTU : T ≤ U} (h₁ : SigmaElementary η hST) (h₂ : SigmaElementary η hTU) :
    SigmaElementary η (hST.trans hTU) :=
  fun n a => (h₁ n a).trans (h₂ n (inclusion hST ∘ a))

/-- `Σ_η`-elementary substructure is monotone in the level. -/
theorem SigmaElementary.mono {η η' : Ordinal.{w}} {S T : L.Substructure P} {h : S ≤ T}
    (hS : SigmaElementary η h) (hle : η' ≤ η) : SigmaElementary η' h :=
  fun n a => (hS n a).mono hle

end Substructure

end Language

end FirstOrder
