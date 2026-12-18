/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Formula
import InfinitaryLogic.Targets
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.Nat.Pairing

/-!
# The normal form theorem for the closure classes

Every formula of the closure class `Σ_η` / `Π_η` (`InClass`) is logically equivalent, in every
structure, to one in Ash-Knight normal form at the same level (`InClassNF`). With
`InClassNF.inClass` this proves the target `NormalForm.Statement`: the closure classes are the
standard classes up to equivalence. As a corollary, `NoSigmaLimit.Statement`: a `Σ_λ` Scott
sentence, `λ` a limit, can be replaced by one of lower level.

Reference: Ash–Knight §6.4 (Lemma 6.1, Theorem 6.2), pp. 93–94; [M] (the closure
facts, "up to logical equivalence"); AGHT, proof of Theorem 2.5 (limit case; see also the proof of
Theorem 2.6).

## Proof

`HasNF s η φ` says that `φ` has a normal-form equivalent in class `s` at level `η` (equivalence over
all `L`-structures in one universe `w'`). It is closed under every rule of `InClass`:
* `qf`, `lift`: a normal form at level `β < η` is wrapped in a one-term `⋁∃⁰` or `⋀∀⁰`
  (`InClassNF.sigma_single`, `pi_single`); at the same polarity the bounds just weaken.
* negation swaps the normal forms (`InClassNF.hasNF_not`, de Morgan through the blocks).
* `imp`: `φ → ψ` is `¬φ ∨ ψ`. In `Σ_η`, `∨` of two normal forms is the union of the
  disjunctions (reindexed by `ℕ ⊕ ℕ ≃ ℕ`, `InClassNF.sigma_sup`). In `Π_η`,
  `(⋀ᵢ ∀x̄ᵢ aᵢ) ∨ (⋀ⱼ ∀ȳⱼ bⱼ)` is `⋀_{(i,j)} ∀x̄ᵢȳⱼ (aᵢ ∨ bⱼ)` (reindexed by `ℕ × ℕ ≃ ℕ`, the
  pairing `Nat.pair`), with the bound variables of `bⱼ` moved behind those of `aᵢ` by `mapBound`
  and `aᵢ ∨ bⱼ` in `Σ_{max βᵢ β'ⱼ}` by the `Σ` case (`InClassNF.pi_sup`).
* `all`: `∀x ⋀ᵢ ∀ȳ aᵢ` is `⋀ᵢ ∀(x ȳ) aᵢ`, the variable `x` renumbered by `Fin.cast`.
* `iInf`: `⋀ᵢ ⋀ⱼ ∀ȳ aᵢⱼ` is one conjunction over `ℕ × ℕ ≃ ℕ`.
Level `0` is handled once: a closure formula at level `0` is quantifier-free.

## Main definitions
* `HasNF s η φ`

## Main results
* `InClass.hasNF`, `NormalForm.statement : NormalForm.Statement L`
* `NoSigmaLimit.statement : NoSigmaLimit.Statement L`
* `InClassNF.mapBound` (renaming bound variables keeps the normal form), `InClassNF.hasNF_not`,
  `InClassNF.isQF_of_level_zero`, `InClassNF.sigma_data`, `InClassNF.pi_data`
* `InClass.mapBound` (renaming bound variables keeps the class); `InClass.lift_level`,
  `InClass.of_lift_level`, `InClass.ulevel` (the class does not depend on the universe of the
  level)
-/

universe u v u' w w'

namespace FirstOrder

namespace Language

open BoundedFormulaω

/-- `φ` has a normal-form equivalent: some `ψ` in Ash-Knight normal form in class `s` at level `η`
with the same truth value as `φ` in every `L`-structure in `Type w₀'` at every assignment. This is
the body of `NormalForm.Statement`. -/
def HasNF.{u₀, v₀, u₀', w₀, w₀'} {L : Language.{u₀, v₀}} {α : Type u₀'} (s : Polarity)
    (η : Ordinal.{w₀}) {n : ℕ} (φ : L.BoundedFormulaω α n) : Prop :=
  ∃ ψ : L.BoundedFormulaω α n, InClassNF s η ψ ∧
    ∀ (M : Type w₀') [L.Structure M] (v : α → M) (xs : Fin n → M),
      ψ.Realize v xs ↔ φ.Realize v xs

variable {L : Language.{u, v}} {α : Type u'}

namespace HasNF

variable {s : Polarity} {η : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}

/-- `HasNF` is invariant under logical equivalence. -/
theorem congr (h : HasNF.{u, v, u', w, w'} s η φ)
    (e : ∀ (M : Type w') [L.Structure M] (v : α → M) (xs : Fin n → M),
      φ.Realize v xs ↔ ψ.Realize v xs) : HasNF.{u, v, u', w, w'} s η ψ :=
  let ⟨χ, hχ, eχ⟩ := h
  ⟨χ, hχ, fun M _ v xs => (eχ M v xs).trans (e M v xs)⟩

end HasNF

namespace InClassNF

variable {s t : Polarity} {η β : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}

/-- A normal-form formula is its own normal form. -/
theorem hasNF (h : InClassNF s η φ) : HasNF.{u, v, u', w, w'} s η φ :=
  ⟨φ, h, fun _ _ _ _ => Iff.rfl⟩

/-- Level `0` of the normal form is the finitary quantifier-free formulas. -/
theorem isQF_of_level_zero (h : InClassNF s 0 φ) : φ.IsQF :=
  h.inClass.isQF_of_level_zero

/-- Sanity: a normal-form formula at a level `η ≠ 0` is never quantifier-free (it is a countable
`⋁` or `⋀`), so level `0` and the levels `η ≠ 0` do not overlap syntactically. -/
theorem not_isQF (h : InClassNF s η φ) (hη : η ≠ 0) : ¬φ.IsQF := by
  cases h with
  | qf _ => exact absurd rfl hη
  | sigma _ _ _ _ _ => exact fun h' => by cases h' with | imp h₁ _ => exact IsQF.not_iInf _ h₁
  | pi _ _ _ _ _ => exact IsQF.not_iInf _

/-- Renaming bound variables keeps the normal form, with the same levels. -/
theorem mapBound {k k' : ℕ} {φ : L.BoundedFormulaω α k} (h : InClassNF s η φ)
    (f : Fin k → Fin k') : InClassNF s η (φ.mapBound f) := by
  induction h generalizing k' with
  | qf h => exact .qf (h.mapBound f)
  | sigma m ψ β hβ _ ih =>
    simp only [mapBound_iSup, mapBound_exs]
    exact .sigma m _ β hβ fun i => ih i _
  | pi m ψ β hβ _ ih =>
    simp only [mapBound_iInf, mapBound_alls]
    exact .pi m _ β hβ fun i => ih i _

/-- The shape of a `Σ_η` normal form, `η ≠ 0`. -/
theorem sigma_data (h : InClassNF .sigma η φ) (hη : η ≠ 0) :
    ∃ (m : ℕ → ℕ) (ψ : ∀ i, L.BoundedFormulaω α (n + m i)) (β : ℕ → Ordinal.{w}),
      (∀ i, β i < η) ∧ (∀ i, InClassNF .pi (β i) (ψ i)) ∧
        φ = iSup fun i => exs (m i) (ψ i) := by
  cases h with
  | qf _ => exact absurd rfl hη
  | sigma m ψ β hβ hψ => exact ⟨m, ψ, β, hβ, hψ, rfl⟩

/-- The shape of a `Π_η` normal form, `η ≠ 0`. -/
theorem pi_data (h : InClassNF .pi η φ) (hη : η ≠ 0) :
    ∃ (m : ℕ → ℕ) (ψ : ∀ i, L.BoundedFormulaω α (n + m i)) (β : ℕ → Ordinal.{w}),
      (∀ i, β i < η) ∧ (∀ i, InClassNF .sigma (β i) (ψ i)) ∧
        φ = iInf fun i => alls (m i) (ψ i) := by
  cases h with
  | qf _ => exact absurd rfl hη
  | pi m ψ β hβ hψ => exact ⟨m, ψ, β, hβ, hψ, rfl⟩

/-- A `Π_β` normal form as a one-term disjunction with an empty block, `Σ_η` for `β < η`. -/
theorem sigma_single (h : InClassNF .pi β φ) (hβ : β < η) :
    InClassNF .sigma η (iSup fun _ => exs 0 φ) :=
  .sigma (fun _ => 0) (fun _ => φ) (fun _ => β) (fun _ => hβ) fun _ => h

/-- A `Σ_β` normal form as a one-term conjunction with an empty block, `Π_η` for `β < η`. -/
theorem pi_single (h : InClassNF .sigma β φ) (hβ : β < η) :
    InClassNF .pi η (iInf fun _ => alls 0 φ) :=
  .pi (fun _ => 0) (fun _ => φ) (fun _ => β) (fun _ => hβ) fun _ => h

end InClassNF

/-! ### The classes `InClass`: renaming bound variables, universes of levels -/

section InClassMisc

/-- Renaming the bound variables in scope keeps the class. -/
theorem InClass.mapBound {α : Type*} {s : Polarity} {η : Ordinal.{w}} {k k' : ℕ}
    {φ : L.BoundedFormulaω α k} (h : InClass s η φ) (f : Fin k → Fin k') :
    InClass s η (φ.mapBound f) := by
  induction h generalizing k' with
  | qf h => exact .qf (h.mapBound f)
  | lift _ hβ ih => exact .lift (ih f) hβ
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ f) (ih₂ f)
  | all hη _ ih => exact .all hη (ih _)
  | iInf hη _ ih => exact .iInf hη fun i => ih i f

variable {s : Polarity} {n : ℕ} {φ : L.BoundedFormulaω α n}

/-- Lifting the level to a higher universe keeps the class. -/
theorem InClass.lift_level {η : Ordinal.{w}} (h : InClass s η φ) :
    InClass s (Ordinal.lift.{w'} η) φ := by
  induction h with
  | qf h => exact .qf h
  | lift _ hβ ih => exact .lift ih (Ordinal.lift_lt.2 hβ)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all hη _ ih =>
    exact .all (fun h => hη (Ordinal.lift_inj.1 (h.trans Ordinal.lift_zero.symm))) ih
  | iInf hη _ ih =>
    exact .iInf (fun h => hη (Ordinal.lift_inj.1 (h.trans Ordinal.lift_zero.symm))) ih

/-- Converse of `InClass.lift_level`. -/
theorem InClass.of_lift_level {η : Ordinal.{w}} (h : InClass s (Ordinal.lift.{w'} η) φ) :
    InClass s η φ := by
  generalize hη' : Ordinal.lift.{w'} η = η' at h
  induction h generalizing η with
  | qf h => exact .qf h
  | lift _ hβ ih =>
    subst hη'
    obtain ⟨β', rfl⟩ := Ordinal.mem_range_lift_of_le hβ.le
    exact .lift (ih rfl) (Ordinal.lift_lt.1 hβ)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ hη') (ih₂ hη')
  | all hη _ ih =>
    refine .all ?_ (ih hη')
    rintro rfl; exact hη (by rw [← hη', Ordinal.lift_zero])
  | iInf hη _ ih =>
    refine .iInf ?_ fun i => ih i hη'
    rintro rfl; exact hη (by rw [← hη', Ordinal.lift_zero])

/-- Change of the universe of the level, for levels that are the same ordinal. -/
theorem InClass.ulevel {η : Ordinal.{w}} {η' : Ordinal.{w'}}
    (e : Ordinal.lift.{w'} η = Ordinal.lift.{w} η') (h : InClass s η φ) : InClass s η' φ :=
  InClass.of_lift_level (by rw [← e]; exact h.lift_level)

end InClassMisc

section Single

variable {M : Type*} [L.Structure M] {n : ℕ} {φ : L.BoundedFormulaω α n} {v : α → M}
  {xs : Fin n → M}

theorem realize_iSup_exs_zero : (iSup fun _ : ℕ => exs 0 φ).Realize v xs ↔ φ.Realize v xs := by
  simp [exs]

theorem realize_iInf_alls_zero : (iInf fun _ : ℕ => alls 0 φ).Realize v xs ↔ φ.Realize v xs := by
  simp [alls]

end Single

variable {s t : Polarity} {η β γ : Ordinal.{w}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n}

/-- A finitary quantifier-free formula has a normal form at every level and polarity. -/
theorem hasNF_of_isQF (h : φ.IsQF) : HasNF.{u, v, u', w, w'} s η φ := by
  rcases eq_or_ne η 0 with rfl | hη
  · exact ⟨φ, .qf h, fun _ _ _ _ => Iff.rfl⟩
  · have h0 : (0 : Ordinal.{w}) < η := pos_iff_ne_zero.2 hη
    cases s
    · exact ⟨_, InClassNF.sigma_single (.qf h) h0, fun _ _ _ _ => realize_iSup_exs_zero⟩
    · exact ⟨_, InClassNF.pi_single (.qf h) h0, fun _ _ _ _ => realize_iInf_alls_zero⟩

namespace InClassNF

/-- Monotonicity of the normal form in the level. -/
theorem hasNF_of_le (h : InClassNF s β φ) (hle : β ≤ η) : HasNF.{u, v, u', w, w'} s η φ := by
  cases h with
  | qf h => exact hasNF_of_isQF h
  | sigma m ψ β' hβ hψ =>
    exact ⟨_, .sigma m ψ β' (fun i => (hβ i).trans_le hle) hψ, fun _ _ _ _ => Iff.rfl⟩
  | pi m ψ β' hβ hψ =>
    exact ⟨_, .pi m ψ β' (fun i => (hβ i).trans_le hle) hψ, fun _ _ _ _ => Iff.rfl⟩

/-- A normal form of either polarity at level `β < η` has a normal form of both polarities at
level `η` (the rule `lift`). -/
theorem hasNF_of_lt (h : InClassNF t β φ) (hβ : β < η) : HasNF.{u, v, u', w, w'} s η φ := by
  cases s <;> cases t
  · exact h.hasNF_of_le hβ.le
  · exact ⟨_, sigma_single h hβ, fun _ _ _ _ => realize_iSup_exs_zero⟩
  · exact ⟨_, pi_single h hβ, fun _ _ _ _ => realize_iInf_alls_zero⟩
  · exact h.hasNF_of_le hβ.le

/-- Negation swaps the normal forms (de Morgan through the quantifier blocks). -/
theorem hasNF_not (h : InClassNF s η φ) : HasNF.{u, v, u', w, w'} s.dual η φ.not := by
  induction h with
  | qf h => exact ⟨_, .qf h.not, fun _ _ _ _ => Iff.rfl⟩
  | sigma m ψ β hβ _ ih =>
    choose χ hχ e using ih
    refine ⟨iInf fun i => alls (m i) (χ i), .pi m χ β hβ hχ, fun M _ v xs => ?_⟩
    simp [realize_alls, realize_exs, e]
  | pi m ψ β hβ _ ih =>
    choose χ hχ e using ih
    refine ⟨iSup fun i => exs (m i) (χ i), .sigma m χ β hβ hχ, fun M _ v xs => ?_⟩
    simp [realize_alls, realize_exs, e]

/-- `Σ_η` normal forms are closed under `∨` (`η ≠ 0`): the union of the two disjunctions. -/
theorem sigma_sup (hφ : InClassNF .sigma η φ) (hψ : InClassNF .sigma η ψ) (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} .sigma η (φ ⊔ ψ) := by
  obtain ⟨m, a, β, hβ, ha, rfl⟩ := hφ.sigma_data hη
  obtain ⟨m', b, β', hβ', hb, rfl⟩ := hψ.sigma_data hη
  let F : ℕ ⊕ ℕ → (Σ j, L.BoundedFormulaω α (n + j)) :=
    Sum.elim (fun i => ⟨m i, a i⟩) (fun i => ⟨m' i, b i⟩)
  let B : ℕ ⊕ ℕ → Ordinal.{w} := Sum.elim β β'
  have hB : ∀ x, B x < η := by rintro (i | i); exacts [hβ i, hβ' i]
  have hF : ∀ x, InClassNF .pi (B x) (F x).2 := by rintro (i | i); exacts [ha i, hb i]
  let e := Equiv.natSumNatEquivNat
  refine ⟨iSup fun k => exs (F (e.symm k)).1 (F (e.symm k)).2,
    .sigma (fun k => (F (e.symm k)).1) (fun k => (F (e.symm k)).2) (fun k => B (e.symm k))
      (fun k => hB _) (fun k => hF _), fun M _ v xs => ?_⟩
  simp only [realize_iSup, realize_sup]
  exact (e.exists_congr_left (p := fun x => (exs (F x).1 (F x).2).Realize v xs)).symm.trans
    Sum.exists

end InClassNF

namespace HasNF

/-- `Σ_γ` (any `γ`) has normal forms closed under `∨`. -/
theorem sigma_sup (hφ : HasNF.{u, v, u', w, w'} .sigma γ φ)
    (hψ : HasNF.{u, v, u', w, w'} .sigma γ ψ) :
    HasNF.{u, v, u', w, w'} .sigma γ (φ ⊔ ψ) := by
  obtain ⟨φ', hφ', eφ⟩ := hφ
  obtain ⟨ψ', hψ', eψ⟩ := hψ
  refine HasNF.congr (φ := φ' ⊔ ψ') ?_ fun M _ v xs => by simp only [realize_sup, eφ, eψ]
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact hasNF_of_isQF (hφ'.isQF_of_level_zero.sup hψ'.isQF_of_level_zero)
  · exact hφ'.sigma_sup hψ' hγ

end HasNF

namespace InClassNF

/-- `Π_η` normal forms are closed under `∨` (`η ≠ 0`), by distributing:
`(⋀ᵢ ∀x̄ᵢ aᵢ) ∨ (⋀ⱼ ∀ȳⱼ bⱼ) ≡ ⋀_{(i,j)} ∀x̄ᵢȳⱼ (aᵢ ∨ bⱼ)`. -/
theorem pi_sup (hφ : InClassNF .pi η φ) (hψ : InClassNF .pi η ψ) (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} .pi η (φ ⊔ ψ) := by
  obtain ⟨m, a, β, hβ, ha, rfl⟩ := hφ.pi_data hη
  obtain ⟨m', b, β', hβ', hb, rfl⟩ := hψ.pi_data hη
  have H : ∀ i j, HasNF.{u, v, u', w, w'} .sigma (max (β i) (β' j))
      ((a i).mapBound (Fin.embL n (m i) (m' j)) ⊔ (b j).mapBound (Fin.embR n (m i) (m' j))) :=
    fun i j => HasNF.sigma_sup (((ha i).mapBound _).hasNF_of_le (le_max_left _ _))
      (((hb j).mapBound _).hasNF_of_le (le_max_right _ _))
  choose c hc ec using H
  refine ⟨iInf fun k => alls (m k.unpair.1 + m' k.unpair.2) (c k.unpair.1 k.unpair.2),
    .pi (fun k => m k.unpair.1 + m' k.unpair.2) (fun k => c _ _)
      (fun k => max (β k.unpair.1) (β' k.unpair.2)) (fun k => max_lt (hβ _) (hβ' _))
      (fun k => hc _ _), fun M _ v xs => ?_⟩
  simp only [realize_iInf, realize_alls, ec, realize_sup, realize_mapBound, Fin.append_comp_embL,
    Fin.append_comp_embR]
  refine ⟨fun h => ?_, by rintro (h | h) k zs <;> simp only [h, true_or, or_true]⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, us, hi⟩, ⟨j, ws, hj⟩⟩ := hc
  have h' := h (Nat.pair i j)
  rw [Nat.unpair_pair] at h'
  have h'' := h' (Fin.append us ws)
  rw [Fin.append_comp_castAdd, Fin.append_comp_natAdd] at h''
  exact h''.elim hi hj

end InClassNF

namespace HasNF

/-- `Π_η` (`η ≠ 0`) has normal forms closed under `∨`. -/
theorem pi_sup (hφ : HasNF.{u, v, u', w, w'} .pi η φ) (hψ : HasNF.{u, v, u', w, w'} .pi η ψ)
    (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} .pi η (φ ⊔ ψ) := by
  obtain ⟨φ', hφ', eφ⟩ := hφ
  obtain ⟨ψ', hψ', eψ⟩ := hψ
  exact (hφ'.pi_sup hψ' hη).congr fun M _ v xs => by simp only [realize_sup, eφ, eψ]

/-- The rule `imp` (`η ≠ 0`): `φ → ψ` is `¬φ ∨ ψ`. -/
theorem imp (hφ : HasNF.{u, v, u', w, w'} s.dual η φ) (hψ : HasNF.{u, v, u', w, w'} s η ψ)
    (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} s η (φ.imp ψ) := by
  obtain ⟨φ', hφ', eφ⟩ := hφ
  have hn : HasNF.{u, v, u', w, w'} s η φ'.not := s.dual_dual ▸ hφ'.hasNF_not
  refine HasNF.congr (φ := φ'.not ⊔ ψ) ?_ fun M _ v xs => ?_
  · cases s
    · exact hn.sigma_sup hψ
    · exact hn.pi_sup hψ hη
  · simp only [realize_sup, realize_not, realize_imp, eφ]
    tauto

/-- The rule `all` (`η ≠ 0`): `∀x ⋀ᵢ ∀ȳ aᵢ ≡ ⋀ᵢ ∀(x ȳ) aᵢ`. -/
theorem all {φ : L.BoundedFormulaω α (n + 1)} (h : HasNF.{u, v, u', w, w'} .pi η φ)
    (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} .pi η φ.all := by
  obtain ⟨φ', hφ', e⟩ := h
  obtain ⟨m, a, β, hβ, ha, rfl⟩ := hφ'.pi_data hη
  have hc : ∀ i, n + 1 + m i = n + (m i + 1) := fun i => by omega
  refine ⟨iInf fun i => alls (m i + 1) ((a i).mapBound (Fin.cast (hc i))),
    .pi (fun i => m i + 1) _ β hβ fun i => (ha i).mapBound _, fun M _ v xs => ?_⟩
  simp only [realize_all, ← e, realize_iInf, realize_alls, realize_mapBound, Fin.append_left_snoc]
  refine ⟨fun h x i ys => h i (Fin.cons x ys), fun h i zs => ?_⟩
  simpa only [Fin.cons_self_tail] using h (zs 0) i (Fin.tail zs)

/-- The rule `iInf` (`η ≠ 0`): `⋀ᵢ ⋀ⱼ ∀ȳ aᵢⱼ` is one conjunction over `ℕ × ℕ ≃ ℕ`. -/
theorem iInf {fs : ℕ → L.BoundedFormulaω α n} (h : ∀ i, HasNF.{u, v, u', w, w'} .pi η (fs i))
    (hη : η ≠ 0) :
    HasNF.{u, v, u', w, w'} .pi η (BoundedFormulaω.iInf fs) := by
  choose φ' hφ' e using h
  choose m a β hβ ha he using fun i => (hφ' i).pi_data hη
  refine ⟨BoundedFormulaω.iInf fun k => alls (m k.unpair.1 k.unpair.2) (a k.unpair.1 k.unpair.2),
    .pi (fun k => m k.unpair.1 k.unpair.2) (fun k => a _ _) (fun k => β k.unpair.1 k.unpair.2)
      (fun k => hβ _ _) (fun k => ha _ _), fun M _ v xs => ?_⟩
  simp only [realize_iInf, ← e, he, realize_alls]
  refine ⟨fun h i j => ?_, fun h k => h _ _⟩
  have := h (Nat.pair i j)
  rwa [Nat.unpair_pair] at this

end HasNF

/-- **Normal form theorem** for the closure classes: every `InClass s η` formula has an
equivalent in Ash-Knight normal form at the same level and polarity. -/
theorem InClass.hasNF (h : InClass s η φ) : HasNF.{u, v, u', w, w'} s η φ := by
  induction h with
  | qf h => exact hasNF_of_isQF h
  | lift _ hβ ih =>
    obtain ⟨ψ, hψ, e⟩ := ih
    exact (hψ.hasNF_of_lt hβ).congr e
  | @imp s η n φ ψ hφ hψ ih₁ ih₂ =>
    rcases eq_or_ne η 0 with rfl | hη
    · exact hasNF_of_isQF (InClass.imp hφ hψ).isQF_of_level_zero
    · exact ih₁.imp ih₂ hη
  | all hη _ ih => exact ih.all hη
  | iInf hη _ ih => exact HasNF.iInf ih hη

/-- `NormalForm.Statement`: the closure classes `InClass` agree with the Ash-Knight normal-form
classes `InClassNF` up to logical equivalence (the converse inclusion is `InClassNF.inClass`). -/
theorem NormalForm.statement : NormalForm.Statement.{u, v, u', w, w'} L := by
  intro _ _ _ _ _ h
  exact h.hasNF

/-- `NoSigmaLimit.Statement` (AGHT, proof of Theorem 2.5, limit case; see also the proof of
Theorem 2.6): a `Σ_λ` Scott sentence, `λ` a limit, has a disjunct of its normal form that is
a Scott sentence of class `Σ_{β+1}`, `β + 1 < λ`. -/
theorem NoSigmaLimit.statement : NoSigmaLimit.Statement.{u, v, w, w'} L := by
  intro M _ _ lam hlam ⟨φ, hφ, hscott⟩
  obtain ⟨ψ, hψ, e⟩ := (InClass.hasNF hφ : HasNF.{u, v, 0, w, w'} _ _ _)
  obtain ⟨m, a, β, hβ, ha, rfl⟩ := hψ.sigma_data hlam.ne_bot
  obtain ⟨i, hi⟩ := (realize_iSup _).1 ((e M default default).2 hscott.realize_self)
  refine ⟨β i + 1, ?_, exs (m i) (a i), ?_, fun N _ _ => ⟨fun hN => ?_, fun ⟨g⟩ => ?_⟩⟩
  · exact hlam.add_one_lt (hβ i)
  · exact InClass.exs (InClass.add_one_ne_zero _) (InClass.lift_succ (ha i).inClass)
  · exact (hscott N).1 ((e N default default).1 ((realize_iSup _).2 ⟨i, hN⟩))
  · exact (Sentenceω.realize_iff_of_equiv g _).1 hi

end Language

end FirstOrder
