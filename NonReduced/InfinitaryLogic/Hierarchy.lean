/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Semantics
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The classes `Σ_η`, `Π_η` and d-`Σ_η` of `L_{ω₁ω}` formulas

Ash-Knight (§6.4, Lemma 6.1 and Theorem 6.2, pp. 93–94) define the classes in normal form: `Σ₀ = Π₀`
are the finitary quantifier-free formulas; for `η ≥ 1` a `Σ_η` formula is a countable disjunction of
formulas `∃x̄ ψ` with `ψ ∈ Π_β` for some `β < η`, and `Π_η` is dual. Counting the complexity of a
sentence written with ordinary connectives (as the upper bounds of [Sc, Section 3] do) then
needs the closure facts listed in [M, Section 4] ("each up to logical equivalence").

This file defines both:

* `InClass s η φ` (`φ.IsSigma η`, `φ.IsPi η`): the **closure class**. It is the least family of
  predicates that contains the finitary quantifier-free formulas at every level, lifts any class at
  level `β` into both classes at every `η > β`, and is closed under `→` (the antecedent in the dual
  class), and, for `Π_η` with `η ≠ 0`, under `∀` and countable `⋀`. All the closure facts of
  [M, Section 4] are then lemmas with one-line proofs (`InClass.inf`, `.sup`, `.ex`, `.iSup`,
  `.not`, `.mono`, ...), so complexity counting is by `apply`.
* `InClassNF s η φ`: the **normal form** of Ash-Knight, as a syntactic predicate.

`InClassNF ⊆ InClass` is proved here (`InClassNF.inClass`). The converse up to logical equivalence
is the normal form theorem `NormalForm.Statement`, proved in `InfinitaryLogic/NormalForm.lean`
(`NormalForm.statement`, from `InClass.hasNF`).
Nothing in the project needs it for lower bounds: the transfer lemma (T1) is stated and proved
for the closure class directly. Upper bounds stated with `InClass` are read as normal-form
statements through it.

* `IsDSigma η φ`: the closure of `Σ_η ∪ Π_η` under finite conjunction; every member is equivalent
  to `σ ⊓ π` with `σ ∈ Σ_η`, `π ∈ Π_η` (`IsDSigma.exists_inf`), which is the definition of
  d-`Σ_η` in [M, Section 4].

Levels are `Ordinal.{w}` in a universe of their own. A formula has countable rank, so levels above
`ω₁` add nothing, but no countability hypothesis is needed in the definitions.

## Main definitions
* `Polarity`, `Polarity.dual`
* `InClass`, `BoundedFormulaω.IsSigma`, `BoundedFormulaω.IsPi`, `IsDSigma`, `InClassNF`

## Main results
* closure API: `InClass.of_isQF`, `mono`, `lift`, `not`, `inf`, `sup`, `finInf`, `finSup`, `ex`,
  `exs`, `iSup`, `iSupOf`, `all`, `alls`, `iInf`, `iInfOf`; `IsDSigma.inClass_of_lt`,
  `IsDSigma.mono`
* varying levels: `InClass.iInf_of_forall_lt`, `iSup_of_forall_lt`, `iInfOf_of_forall_lt`,
  `iSupOf_of_forall_lt`; `InClass.lift_succ`, `InClass.add_one_ne_zero`
* `InClass.isQF_of_level_zero`: level `0` is exactly the finitary quantifier-free formulas
* inversion: `InClass.imp_inv`, `InClass.all_inv`, `InClass.iInf_inv` (what a member of a class
  that is an implication, a `∀`, or a countable `⋀` says about its parts)
* `IsDSigma.exists_inf`; `InClassNF.inClass`
-/

universe u v u' w w'

namespace FirstOrder

namespace Language

/-- The two sides of the hierarchy. -/
inductive Polarity
  | sigma
  | pi
  deriving DecidableEq

/-- `Σ ↔ Π`. -/
def Polarity.dual : Polarity → Polarity
  | .sigma => .pi
  | .pi => .sigma

@[simp]
theorem Polarity.dual_dual (s : Polarity) : s.dual.dual = s := by
  cases s <;> rfl

@[simp] theorem Polarity.dual_sigma : Polarity.sigma.dual = .pi := rfl

@[simp] theorem Polarity.dual_pi : Polarity.pi.dual = .sigma := rfl

variable {L : Language.{u, v}} {α : Type u'}

open BoundedFormulaω

/-- The closure classes `Σ_η` (`s = .sigma`) and `Π_η` (`s = .pi`) of `L_{ω₁ω}` formulas.
Rules:
* `qf`: a finitary quantifier-free formula is in both classes at every level;
* `lift`: a formula in either class at level `β` is in both classes at every level `η > β`;
* `imp`: `φ → ψ` (that is `¬φ ∨ ψ`) is in class `s` if `φ` is in the dual class and `ψ` in `s`;
* `all`, `iInf`: for `η ≠ 0`, `Π_η` is closed under `∀` and countable `⋀`.
Everything else (`¬`, finite `∧`/`∨`, `∃` and countable `⋁` for `Σ_η`) is derived.
Reference: Ash–Knight §6.4 (Lemma 6.1, Theorem 6.2), pp. 93–94; [M, Section 4] (the list
of closure facts). -/
inductive InClass : Polarity → Ordinal.{w} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  | qf {s : Polarity} {η : Ordinal.{w}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsQF) :
      InClass s η φ
  | lift {s t : Polarity} {β η : Ordinal.{w}} {n : ℕ} {φ : L.BoundedFormulaω α n}
      (h : InClass t β φ) (hβ : β < η) : InClass s η φ
  | imp {s : Polarity} {η : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}
      (hφ : InClass s.dual η φ) (hψ : InClass s η ψ) : InClass s η (φ.imp ψ)
  | all {η : Ordinal.{w}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} (hη : η ≠ 0)
      (h : InClass .pi η φ) : InClass .pi η φ.all
  | iInf {η : Ordinal.{w}} {n : ℕ} {fs : ℕ → L.BoundedFormulaω α n} (hη : η ≠ 0)
      (h : ∀ i, InClass .pi η (fs i)) : InClass .pi η (BoundedFormulaω.iInf fs)

namespace BoundedFormulaω

/-- `φ` is `Σ_η` (closure class). -/
abbrev IsSigma {n : ℕ} (φ : L.BoundedFormulaω α n) (η : Ordinal.{w}) : Prop :=
  InClass .sigma η φ

/-- `φ` is `Π_η` (closure class). -/
abbrev IsPi {n : ℕ} (φ : L.BoundedFormulaω α n) (η : Ordinal.{w}) : Prop :=
  InClass .pi η φ

end BoundedFormulaω

namespace InClass

variable {s t : Polarity} {η ζ : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}

theorem of_isQF (h : φ.IsQF) : InClass s η φ :=
  qf h

theorem mono (h : InClass s η φ) (hle : η ≤ ζ) : InClass s ζ φ :=
  hle.lt_or_eq.elim (lift h) fun e => e ▸ h

/-- Negation swaps the classes. -/
theorem not (h : InClass s.dual η φ) : InClass s η φ.not :=
  imp h (qf IsQF.falsum)

/-- Negation of a member of class `s` lies in the dual class. -/
theorem not_dual (h : InClass s η φ) : InClass s.dual η φ.not :=
  not (by rwa [Polarity.dual_dual])

theorem bot : InClass s η (⊥ : L.BoundedFormulaω α n) :=
  qf IsQF.falsum

theorem top : InClass s η (⊤ : L.BoundedFormulaω α n) :=
  qf IsQF.top

/-- Each class is closed under finite conjunction. -/
theorem inf (hφ : InClass s η φ) (hψ : InClass s η ψ) : InClass s η (φ ⊓ ψ) := by
  cases s <;> exact not (imp hφ (not hψ))

/-- Each class is closed under finite disjunction. -/
theorem sup (hφ : InClass s η φ) (hψ : InClass s η ψ) : InClass s η (φ ⊔ ψ) :=
  imp (not_dual hφ) hψ

theorem finInf {l : List (L.BoundedFormulaω α n)} (h : ∀ φ ∈ l, InClass s η φ) :
    InClass s η (BoundedFormulaω.finInf l) := by
  induction l with
  | nil => exact top
  | cons φ l ih =>
    exact inf (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem finSup {l : List (L.BoundedFormulaω α n)} (h : ∀ φ ∈ l, InClass s η φ) :
    InClass s η (BoundedFormulaω.finSup l) := by
  induction l with
  | nil => exact bot
  | cons φ l ih =>
    exact sup (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- `Σ_η` (`η ≠ 0`) is closed under `∃`. -/
theorem ex {φ : L.BoundedFormulaω α (n + 1)} (hη : η ≠ 0) (h : φ.IsSigma η) : φ.ex.IsSigma η :=
  not (all hη (not h))

/-- `Σ_η` (`η ≠ 0`) is closed under blocks of `∃`. -/
theorem exs {m : ℕ} {φ : L.BoundedFormulaω α (n + m)} (hη : η ≠ 0) (h : φ.IsSigma η) :
    (BoundedFormulaω.exs m φ).IsSigma η := by
  induction m generalizing n with
  | zero => exact h
  | succ m ih => exact ih (ex hη h)

/-- `Π_η` (`η ≠ 0`) is closed under blocks of `∀`. -/
theorem alls {m : ℕ} {φ : L.BoundedFormulaω α (n + m)} (hη : η ≠ 0) (h : φ.IsPi η) :
    (BoundedFormulaω.alls m φ).IsPi η := by
  induction m generalizing n with
  | zero => exact h
  | succ m ih => exact ih (all hη h)

/-- `Σ_η` (`η ≠ 0`) is closed under countable disjunction. -/
theorem iSup {fs : ℕ → L.BoundedFormulaω α n} (hη : η ≠ 0) (h : ∀ i, (fs i).IsSigma η) :
    (BoundedFormulaω.iSup fs).IsSigma η :=
  not (iInf hη fun i => not (h i))

/-- `Π_η` (`η ≠ 0`) is closed under countable conjunction over a countable type. -/
theorem iInfOf {ι : Type*} [Countable ι] {f : ι → L.BoundedFormulaω α n} (hη : η ≠ 0)
    (h : ∀ i, (f i).IsPi η) : (BoundedFormulaω.iInfOf f).IsPi η := by
  let := Encodable.ofCountable ι
  refine iInf hη fun k => ?_
  cases Encodable.decode₂ ι k with
  | none => exact top
  | some i => exact h i

/-- `Σ_η` (`η ≠ 0`) is closed under countable disjunction over a countable type. -/
theorem iSupOf {ι : Type*} [Countable ι] {f : ι → L.BoundedFormulaω α n} (hη : η ≠ 0)
    (h : ∀ i, (f i).IsSigma η) : (BoundedFormulaω.iSupOf f).IsSigma η := by
  let := Encodable.ofCountable ι
  refine iSup hη fun k => ?_
  cases Encodable.decode₂ ι k with
  | none => exact bot
  | some i => exact h i

/-- A countable conjunction of `Σ_β` formulas, `β < η`, is `Π_η` ([M, Section 4]: "a
countable conjunction of `Σ_η` formulas is `Π_{η+1}`"). -/
theorem iInf_of_lt {β : Ordinal.{w}} {fs : ℕ → L.BoundedFormulaω α n} (hβ : β < η)
    (h : ∀ i, InClass t β (fs i)) : (BoundedFormulaω.iInf fs).IsPi η :=
  iInf (ne_bot_of_gt hβ) fun i => lift (h i) hβ

/-- A countable disjunction of `Π_β` formulas, `β < η`, is `Σ_η`. -/
theorem iSup_of_lt {β : Ordinal.{w}} {fs : ℕ → L.BoundedFormulaω α n} (hβ : β < η)
    (h : ∀ i, InClass t β (fs i)) : (BoundedFormulaω.iSup fs).IsSigma η :=
  iSup (ne_bot_of_gt hβ) fun i => lift (h i) hβ

/-- Countable conjunction with conjuncts at **different** levels, all below `η` (Barker's limit
step, `Ulm_{<ω·γ}`): `⋀ᵢ φᵢ` with `φᵢ ∈ Σ_{βᵢ} ∪ Π_{βᵢ}`, `βᵢ < η`, is `Π_η`. -/
theorem iInf_of_forall_lt {β : ℕ → Ordinal.{w}} {t : ℕ → Polarity}
    {fs : ℕ → L.BoundedFormulaω α n} (hβ : ∀ i, β i < η) (h : ∀ i, InClass (t i) (β i) (fs i)) :
    (BoundedFormulaω.iInf fs).IsPi η :=
  iInf (ne_bot_of_gt (hβ 0)) fun i => lift (h i) (hβ i)

/-- Countable disjunction with disjuncts at different levels, all below `η`, is `Σ_η`. -/
theorem iSup_of_forall_lt {β : ℕ → Ordinal.{w}} {t : ℕ → Polarity}
    {fs : ℕ → L.BoundedFormulaω α n} (hβ : ∀ i, β i < η) (h : ∀ i, InClass (t i) (β i) (fs i)) :
    (BoundedFormulaω.iSup fs).IsSigma η :=
  iSup (ne_bot_of_gt (hβ 0)) fun i => lift (h i) (hβ i)

/-- `iInf_of_forall_lt` over a countable index type (possibly empty, hence `hη`). -/
theorem iInfOf_of_forall_lt {ι : Type*} [Countable ι] {β : ι → Ordinal.{w}} {t : ι → Polarity}
    {f : ι → L.BoundedFormulaω α n} (hη : η ≠ 0) (hβ : ∀ i, β i < η)
    (h : ∀ i, InClass (t i) (β i) (f i)) : (BoundedFormulaω.iInfOf f).IsPi η :=
  iInfOf hη fun i => lift (h i) (hβ i)

/-- `iSup_of_forall_lt` over a countable index type (possibly empty, hence `hη`). -/
theorem iSupOf_of_forall_lt {ι : Type*} [Countable ι] {β : ι → Ordinal.{w}} {t : ι → Polarity}
    {f : ι → L.BoundedFormulaω α n} (hη : η ≠ 0) (hβ : ∀ i, β i < η)
    (h : ∀ i, InClass (t i) (β i) (f i)) : (BoundedFormulaω.iSupOf f).IsSigma η :=
  iSupOf hη fun i => lift (h i) (hβ i)

/-- Either class at level `η` lies in both classes at level `η + 1`; saves the level arithmetic
at uses such as `2 * γ + 1 < 2 * γ + 2`. -/
theorem lift_succ (h : InClass t η φ) : InClass s (η + 1) φ :=
  lift h (Order.lt_add_one_iff.2 le_rfl)

/-- `η + 1 ≠ 0`, the side condition of `all`, `iInf`, `ex`, `iSup` at successor levels. -/
theorem add_one_ne_zero (η : Ordinal.{w}) : η + 1 ≠ 0 :=
  ne_bot_of_gt (Order.lt_add_one_iff.2 (bot_le (a := η)))

private theorem isQF_of_eq_zero (h : InClass s η φ) (hη : η = 0) : φ.IsQF := by
  induction h with
  | qf h => exact h
  | lift _ hβ _ => exact absurd (hη ▸ hβ) (not_lt_bot)
  | imp _ _ ih₁ ih₂ => exact (ih₁ hη).imp (ih₂ hη)
  | all hη' _ _ => exact absurd hη hη'
  | iInf hη' _ _ => exact absurd hη hη'

/-- Level `0` of either class is exactly the finitary quantifier-free formulas. -/
theorem isQF_of_level_zero (h : InClass s 0 φ) : φ.IsQF :=
  isQF_of_eq_zero h rfl

theorem level_zero_iff : InClass s (0 : Ordinal.{w}) φ ↔ φ.IsQF :=
  ⟨isQF_of_level_zero, qf⟩

/-- Sanity: a countable conjunction is never `Π₀`. -/
theorem not_iInf_level_zero (fs : ℕ → L.BoundedFormulaω α n) :
    ¬InClass s (0 : Ordinal.{w}) (BoundedFormulaω.iInf fs) :=
  fun h => IsQF.not_iInf fs h.isQF_of_level_zero

/-! #### Inversion lemmas -/

/-- An implication in class `s`: the premise is in the dual class, the conclusion in `s`. -/
theorem imp_inv {n : ℕ} {χ : L.BoundedFormulaω α n} (h : InClass s ζ χ) :
    ∀ {φ ψ : L.BoundedFormulaω α n}, χ = φ.imp ψ → InClass s.dual ζ φ ∧ InClass s ζ ψ := by
  induction h with
  | qf h => rintro φ ψ rfl; cases h with | imp h₁ h₂ => exact ⟨.qf h₁, .qf h₂⟩
  | lift _ hβ ih => exact fun e => ⟨.lift (ih e).1 hβ, .lift (ih e).2 hβ⟩
  | imp h₁ h₂ _ _ => rintro φ ψ ⟨⟩; exact ⟨h₁, h₂⟩
  | all _ _ _ | iInf _ _ _ => rintro φ ψ ⟨⟩

/-- A universal formula is `Π` of the same level, and if it is `Σ_ζ` its matrix is `Σ_ζ`. -/
theorem all_inv {n : ℕ} {χ : L.BoundedFormulaω α n} (h : InClass s ζ χ) :
    ∀ {φ : L.BoundedFormulaω α (n + 1)}, χ = φ.all →
      InClass .pi ζ φ ∧ (s = .sigma → InClass .sigma ζ φ) := by
  induction h with
  | qf h => rintro φ rfl; cases h
  | lift _ hβ ih => exact fun e => ⟨.lift (ih e).1 hβ, fun _ => .lift (ih e).1 hβ⟩
  | all _ h _ => rintro φ ⟨⟩; exact ⟨h, nofun⟩
  | imp _ _ _ _ | iInf _ _ _ => rintro φ ⟨⟩

/-- A countable conjunction: each conjunct is `Π` of the same level, and `Σ_ζ` if the conjunction
is. -/
theorem iInf_inv {n : ℕ} {χ : L.BoundedFormulaω α n} (h : InClass s ζ χ) :
    ∀ {fs : ℕ → L.BoundedFormulaω α n}, χ = BoundedFormulaω.iInf fs →
      (∀ i, InClass .pi ζ (fs i)) ∧ (s = .sigma → ∀ i, InClass .sigma ζ (fs i)) := by
  induction h with
  | qf h => rintro fs rfl; cases h
  | lift _ hβ ih =>
    exact fun e => ⟨fun i => .lift ((ih e).1 i) hβ, fun _ i => .lift ((ih e).1 i) hβ⟩
  | iInf _ h _ => rintro fs ⟨⟩; exact ⟨h, nofun⟩
  | imp _ _ _ _ | all _ _ _ => rintro fs ⟨⟩

end InClass

/-- d-`Σ_η`: the closure of `Σ_η ∪ Π_η` under finite conjunction. Every member is logically
equivalent to `σ ⊓ π` with `σ ∈ Σ_η`, `π ∈ Π_η` (`IsDSigma.exists_inf`), which is the definition
of [M, Section 4] ("a conjunction of a `Σ_η` and a `Π_η` formula"). At `η = 0` it is the
finitary quantifier-free formulas. -/
inductive IsDSigma (η : Ordinal.{w}) : ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  | sigma {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma η) : IsDSigma η φ
  | pi {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsPi η) : IsDSigma η φ
  | inf {n : ℕ} {φ ψ : L.BoundedFormulaω α n} (hφ : IsDSigma η φ) (hψ : IsDSigma η ψ) :
      IsDSigma η (φ ⊓ ψ)

namespace IsDSigma

variable {η ζ : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}

/-- d-`Σ_η` lies in both classes at every higher level. -/
theorem inClass_of_lt (h : IsDSigma η φ) (hlt : η < ζ) (s : Polarity) : InClass s ζ φ := by
  induction h with
  | sigma h => exact InClass.lift h hlt
  | pi h => exact InClass.lift h hlt
  | inf _ _ ih₁ ih₂ => exact InClass.inf ih₁ ih₂

theorem mono (h : IsDSigma η φ) (hle : η ≤ ζ) : IsDSigma ζ φ := by
  induction h with
  | sigma h => exact sigma (h.mono hle)
  | pi h => exact pi (h.mono hle)
  | inf _ _ ih₁ ih₂ => exact inf ih₁ ih₂

theorem finInf {l : List (L.BoundedFormulaω α n)} (h : ∀ φ ∈ l, IsDSigma η φ) :
    IsDSigma η (BoundedFormulaω.finInf l) := by
  induction l with
  | nil => exact sigma InClass.top
  | cons φ l ih =>
    exact inf (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- Every d-`Σ_η` formula is equivalent, in every structure, to `σ ⊓ π` with `σ ∈ Σ_η` and
`π ∈ Π_η`. -/
theorem exists_inf (h : IsDSigma η φ) :
    ∃ σ π : L.BoundedFormulaω α n, σ.IsSigma η ∧ π.IsPi η ∧
      ∀ (M : Type w') [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔ σ.Realize v xs ∧ π.Realize v xs := by
  induction h with
  | sigma h => exact ⟨_, ⊤, h, InClass.top, fun M _ v xs => by simp⟩
  | pi h => exact ⟨⊤, _, InClass.top, h, fun M _ v xs => by simp⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, π₁, hσ₁, hπ₁, e₁⟩ := ih₁
    obtain ⟨σ₂, π₂, hσ₂, hπ₂, e₂⟩ := ih₂
    refine ⟨σ₁ ⊓ σ₂, π₁ ⊓ π₂, hσ₁.inf hσ₂, hπ₁.inf hπ₂, fun M _ v xs => ?_⟩
    simp only [realize_inf, e₁, e₂]
    tauto

end IsDSigma

/-- The normal-form classes of Ash–Knight §6.4 (Lemma 6.1, Theorem 6.2), pp. 93–94: `Σ₀ = Π₀` are
the finitary quantifier-free formulas; for `η ≥ 1`, a `Σ_η` formula is `⋁ᵢ ∃ x̄ᵢ ψᵢ` with
`ψᵢ ∈ Π_{βᵢ}`, `βᵢ < η` (the block `∃ x̄ᵢ` has `mᵢ` variables, possibly none), and `Π_η` is
`⋀ᵢ ∀ x̄ᵢ ψᵢ` with `ψᵢ ∈ Σ_{βᵢ}`. An empty disjunction is written with `⊥` disjuncts. -/
inductive InClassNF : Polarity → Ordinal.{w} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  | qf {s : Polarity} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsQF) : InClassNF s 0 φ
  | sigma {η : Ordinal.{w}} {n : ℕ} (m : ℕ → ℕ) (ψ : ∀ i, L.BoundedFormulaω α (n + m i))
      (β : ℕ → Ordinal.{w}) (hβ : ∀ i, β i < η) (hψ : ∀ i, InClassNF .pi (β i) (ψ i)) :
      InClassNF .sigma η (BoundedFormulaω.iSup fun i => BoundedFormulaω.exs (m i) (ψ i))
  | pi {η : Ordinal.{w}} {n : ℕ} (m : ℕ → ℕ) (ψ : ∀ i, L.BoundedFormulaω α (n + m i))
      (β : ℕ → Ordinal.{w}) (hβ : ∀ i, β i < η) (hψ : ∀ i, InClassNF .sigma (β i) (ψ i)) :
      InClassNF .pi η (BoundedFormulaω.iInf fun i => BoundedFormulaω.alls (m i) (ψ i))

/-- Normal-form formulas are in the closure classes. -/
theorem InClassNF.inClass {s : Polarity} {η : Ordinal.{w}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : InClassNF s η φ) : InClass s η φ := by
  induction h with
  | qf h => exact InClass.qf h
  | sigma m ψ β hβ _ ih =>
    exact InClass.iSup (ne_bot_of_gt (hβ 0)) fun i =>
      InClass.exs (ne_bot_of_gt (hβ i)) (InClass.lift (ih i) (hβ i))
  | pi m ψ β hβ _ ih =>
    exact InClass.iInf (ne_bot_of_gt (hβ 0)) fun i =>
      InClass.alls (ne_bot_of_gt (hβ i)) (InClass.lift (ih i) (hβ i))

end Language

end FirstOrder
