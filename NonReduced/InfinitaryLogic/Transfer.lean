/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.LowerBound

/-!
# The transfer lemma (T1) and the unconditional lower-bound lemma

If `(M, a) ≤_γ (N, b)` (`L.BF γ a b`: challenges in `N`, the right, answered in `M`, the left), then
every `Σ_γ` formula true of `b` in `N` is true of `a` in `M`, and every `Π_γ` formula true of `a` in
`M` is true of `b` in `N`. This is fact (B2) of [Sc] and the direction
(1 ⇒ 2) of Ash-Knight Proposition 15.1. Here `Σ_γ`, `Π_γ` are the closure classes `InClass`.

## The invariant

For a polarity `s` say that `s` *holds* of a proposition `p` if `p` (for `Σ`) or `¬p` (for `Π`)
(`Polarity.Holds`). `φ.HasTransferWitness s γ` says: whenever `s` holds of `φ` at `b` in `N`, there
are a tuple `d` in `N` and a level `β < γ` such that `s` holds of `φ` at `a` in `M` for every
`(M, a, c)` with `(N, b d) ≤_β (M, a c)`. Answering the challenge `d` turns this into transfer
(`HasTransferWitness.transfer`). One induction on `InClass` (polarity, level, number of variables
and formula all general) proves that every member of `InClass s γ` with `γ ≠ 0` has the invariant
(`InClass.hasTransferWitness`). The rule `lift` from level `β < γ` is split into three cases:
* same polarity: the witness of the induction hypothesis, at a level `β' < β < γ`;
* polarity changes: the empty witness at level `β`, and transfer at level `β` with the sides
  swapped (from the induction hypothesis);
* `β = 0`: the formula is quantifier-free.

## Main results
* `TransferWitness.statement : TransferWitness.Statement L`
* `Transfer.statement : Transfer.Statement L`
* `BF.realize_of_isSigma`, `BF.realize_of_isPi`: (T1) in dot-notation form
* `no_pi_scottSentence_of_bf'`, `no_sigma_scottSentence_of_bf'`: the lower-bound lemma with the
  transfer hypothesis discharged: if `A ≤_γ B` (empty tuples) and `A ≇ B`, both countable, then
  `A` has no `Π_γ` and `B` has no `Σ_γ` Scott sentence.
-/

universe u v w

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open ComplexityClass

/-- The reading of a polarity on a proposition: `Σ` keeps it, `Π` negates it. "A `Π` formula is
`Π`-true" means that it fails; this is what the transfer invariant moves from right to left. -/
def Polarity.Holds : Polarity → Prop → Prop
  | .sigma, p => p
  | .pi, p => ¬p

namespace Polarity

@[simp]
theorem holds_sigma (p : Prop) : Polarity.sigma.Holds p ↔ p :=
  Iff.rfl

@[simp]
theorem holds_pi (p : Prop) : Polarity.pi.Holds p ↔ ¬p :=
  Iff.rfl

theorem holds_dual (s : Polarity) (p : Prop) : s.dual.Holds p ↔ ¬s.Holds p := by
  cases s <;> simp

theorem holds_congr (s : Polarity) {p q : Prop} (h : p ↔ q) : s.Holds p ↔ s.Holds q := by
  cases s <;> simp [h]

/-- Two distinct polarities are dual to each other (used in the `lift` case of (T1)). -/
theorem eq_dual_of_ne {s t : Polarity} (h : t ≠ s) : t = s.dual := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

end Polarity

namespace BoundedFormulaω

/-- **The witness invariant of (T1)** for polarity `s` at level `γ`: whenever `s` holds of `φ` at
`b` in `N`, there are a tuple `d` in `N` and a level `β < γ` such that `s` holds of `φ` at `a` in
`M` for every `(M, a, c)` with `(N, b d) ≤_β (M, a c)`. For `s = .sigma` and `s = .pi` these are
the two conjuncts of `TransferWitness.Statement`. Structures and levels share the universe `w`,
as in `L.BF`. At `γ = 0` there is no `β < 0`: the invariant then says that `s` holds of `φ` at no
`(N, b)` (so it is not the invariant of anything); it is used only for `γ ≠ 0`. -/
def HasTransferWitness (s : Polarity) (γ : Ordinal.{w}) {n : ℕ} (φ : L.BoundedFormulaω Empty n) :
    Prop :=
  ∀ (N : Type w) [L.Structure N] (b : Fin n → N), s.Holds (φ.Realize default b) →
    ∃ (m : ℕ) (d : Fin m → N) (β : Ordinal.{w}), β < γ ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin n → M) (c : Fin m → M),
        L.BF β (Fin.append b d) (Fin.append a c) → s.Holds (φ.Realize default a)

variable {s : Polarity} {β γ : Ordinal.{w}} {n : ℕ} {φ : L.BoundedFormulaω Empty n}

/-- The invariant gives transfer: if `(M, a) ≤_γ (N, b)` and `s` holds of `φ` at `b` in `N`, then
`s` holds of `φ` at `a` in `M` (answer the witness challenge). -/
theorem HasTransferWitness.transfer (h : φ.HasTransferWitness s γ) {M N : Type w}
    [L.Structure M] [L.Structure N] {a : Fin n → M} {b : Fin n → N} (hab : L.BF γ a b)
    (hb : s.Holds (φ.Realize default b)) : s.Holds (φ.Realize default a) := by
  obtain ⟨m, d, β, hβ, H⟩ := h N b hb
  obtain ⟨c, hc⟩ := hab.exists_answer hβ d
  exact H M a c hc

/-- The invariant is monotone in the level. -/
theorem HasTransferWitness.mono (h : φ.HasTransferWitness s β) (hle : β ≤ γ) :
    φ.HasTransferWitness s γ := by
  intro N _ b hb
  obtain ⟨m, d, β', hβ', H⟩ := h N b hb
  exact ⟨m, d, β', hβ'.trans_le hle, H⟩

/-- A quantifier-free formula has the invariant at every level `γ ≠ 0`, with the empty witness at
level `0`. -/
theorem IsQF.hasTransferWitness (hφ : φ.IsQF) (hγ : γ ≠ 0) : φ.HasTransferWitness s γ := by
  intro N _ b hb
  refine ⟨0, Fin.elim0, 0, pos_iff_ne_zero.2 hγ, fun M _ a c h => ?_⟩
  rw [Fin.append_right_eq_self, Fin.append_right_eq_self] at h
  exact (s.holds_congr (hφ.realize_iff_of_sameAtomicType h.sameAtomicType)).1 hb

end BoundedFormulaω

open BoundedFormulaω

/-- **The witness invariant holds for the closure classes**: every member of `InClass s γ` with
`γ ≠ 0` has `HasTransferWitness s γ`. One induction on `InClass`, with polarity, level, number of
variables and formula all general. -/
theorem InClass.hasTransferWitness {s : Polarity} {γ : Ordinal.{w}} {n : ℕ}
    {φ : L.BoundedFormulaω Empty n} (h : InClass s γ φ) (hγ : γ ≠ 0) :
    φ.HasTransferWitness s γ := by
  induction h with
  | qf hφ => exact hφ.hasTransferWitness hγ
  | @lift s t β η n φ h hβη ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · exact h.isQF_of_level_zero.hasTransferWitness hγ
    have W := ih hβ
    by_cases hts : t = s
    · -- same polarity: the witness of the induction hypothesis, at a level below `β`
      subst hts
      exact W.mono hβη.le
    · -- polarity changes: the empty witness at level `β`, and transfer at `β` with sides swapped
      obtain rfl := Polarity.eq_dual_of_ne hts
      intro N _ b hb
      refine ⟨0, Fin.elim0, β, hβη, fun M _ a c hc => ?_⟩
      rw [Fin.append_right_eq_self, Fin.append_right_eq_self] at hc
      -- `hc : (N, b) ≤_β (M, a)`; the dual polarity moves from `M` to `N`
      by_contra hna
      exact (s.holds_dual _).1 (W.transfer hc ((s.holds_dual _).2 hna)) hb
  | @imp s η n φ ψ hφ hψ ihφ ihψ =>
    cases s with
    | sigma =>
      intro N _ b hb
      simp only [Polarity.holds_sigma, realize_imp] at hb ⊢
      by_cases hφb : φ.Realize default b
      · obtain ⟨m, d, β, hβ, H⟩ := ihψ hγ N b (hb hφb)
        exact ⟨m, d, β, hβ, fun M _ a c hc _ => H M a c hc⟩
      · obtain ⟨m, d, β, hβ, H⟩ := ihφ hγ N b hφb
        exact ⟨m, d, β, hβ, fun M _ a c hc ha => absurd ha (H M a c hc)⟩
    | pi =>
      intro N _ b hb
      simp only [Polarity.holds_pi, realize_imp, Classical.not_imp] at hb ⊢
      obtain ⟨m₁, d₁, β₁, hβ₁, H₁⟩ := ihφ hγ N b hb.1
      obtain ⟨m₂, d₂, β₂, hβ₂, H₂⟩ := ihψ hγ N b hb.2
      refine ⟨m₁ + m₂, Fin.append d₁ d₂, max β₁ β₂, max_lt hβ₁ hβ₂, fun M _ a c hc => ?_⟩
      rw [← Fin.append_castAdd_natAdd (f := c)] at hc
      have hc' := hc.append_assoc
      exact ⟨H₁ M a _ (hc'.restrict_left.mono (le_max_left _ _)),
        H₂ M a _ (hc'.restrict_skip.mono (le_max_right _ _))⟩
  | @all η n φ hη hφ ih =>
    intro N _ b hb
    simp only [Polarity.holds_pi, realize_all, not_forall] at hb ⊢
    obtain ⟨x, hx⟩ := hb
    obtain ⟨m, d, β, hβ, H⟩ := ih hγ N (Fin.snoc b x) hx
    refine ⟨1 + m, Fin.append (Fin.cons x Fin.elim0) d, β, hβ, fun M _ a c hc => ?_⟩
    rw [← Fin.append_castAdd_natAdd (f := c)] at hc
    have hc' := hc.append_assoc
    rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc] at hc'
    exact ⟨_, H M _ _ hc'⟩
  | @iInf η n fs hη hfs ih =>
    intro N _ b hb
    simp only [Polarity.holds_pi, realize_iInf, not_forall] at hb ⊢
    obtain ⟨i, hi⟩ := hb
    obtain ⟨m, d, β, hβ, H⟩ := ih i hγ N b hi
    exact ⟨m, d, β, hβ, fun M _ a c hc => ⟨i, H M a c hc⟩⟩

/-- **`TransferWitness.Statement` is proved.** -/
theorem TransferWitness.statement : TransferWitness.Statement.{u, v, w} L :=
  fun _φ _γ hγ => ⟨fun h => h.hasTransferWitness hγ, fun h => h.hasTransferWitness hγ⟩

section Transfer

variable {M N : Type w} [L.Structure M] [L.Structure N] {γ : Ordinal.{w}} {n : ℕ}
  {a : Fin n → M} {b : Fin n → N} {φ : L.BoundedFormulaω Empty n}

/-- **(T1), `Σ` half.** If `(M, a) ≤_γ (N, b)`, a `Σ_γ` formula true of `b` in `N` is true of `a`
in `M`. -/
theorem BF.realize_of_isSigma (h : L.BF γ a b) (hφ : φ.IsSigma γ)
    (hb : φ.Realize default b) : φ.Realize default a := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact (h.realize_iff_of_level_zero hφ).2 hb
  · exact (InClass.hasTransferWitness hφ hγ).transfer h hb

/-- **(T1), `Π` half.** If `(M, a) ≤_γ (N, b)`, a `Π_γ` formula true of `a` in `M` is true of `b`
in `N`. -/
theorem BF.realize_of_isPi (h : L.BF γ a b) (hφ : φ.IsPi γ)
    (ha : φ.Realize default a) : φ.Realize default b := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact (h.realize_iff_of_level_zero hφ).1 ha
  · by_contra hb
    exact (InClass.hasTransferWitness hφ hγ).transfer h hb ha

end Transfer

/-- **`Transfer.Statement` (T1) is proved.** -/
theorem Transfer.statement : Transfer.Statement.{u, v, w} L := by
  intro M N _ _ γ n a b h
  exact ⟨fun _ hφ hb => h.realize_of_isSigma hφ hb, fun _ hφ ha => h.realize_of_isPi hφ ha⟩

section LowerBound

variable {A B : Type w} [L.Structure A] [L.Structure B] [Countable A] [Countable B]
  {γ : Ordinal.{w}}

/-- **Lower-bound lemma, `Π` half, unconditional.** If `(A, ∅) ≤_γ (B, ∅)` and `A ≇ B` (both
countable), then `A` (the left) has no `Π_γ` Scott sentence. -/
theorem no_pi_scottSentence_of_bf'
    (h : L.BF γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) (hne : IsEmpty (A ≃[L] B)) :
    ¬L.HasScottSentenceIn (pi γ) A :=
  no_pi_scottSentence_of_bf Transfer.statement h hne

/-- **Lower-bound lemma, `Σ` half, unconditional.** If `(A, ∅) ≤_γ (B, ∅)` and `A ≇ B` (both
countable), then `B` (the right) has no `Σ_γ` Scott sentence. -/
theorem no_sigma_scottSentence_of_bf'
    (h : L.BF γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) (hne : IsEmpty (A ≃[L] B)) :
    ¬L.HasScottSentenceIn (sigma γ) B :=
  no_sigma_scottSentence_of_bf Transfer.statement h hne

end LowerBound

end Language

end FirstOrder
