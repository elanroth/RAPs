/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.OmittingForcing

/-!
# Montalbán's theorem, the isolation lemma, stage 2: the generic sequence

A *generic sequence* (`Henkin.Generic`) is a sequence of valid states, each extending the one
before, such that every task is carried out at arbitrarily late stages. It exists
(`Henkin.Generic.nonempty`) when there are countably many tasks: enumerate the tasks by a
surjection `e : ℕ → Task`, and at stage `t` carry out the task `e (unpair t).1` with the extension
lemma `exists_step` (dependent choice); the task `e q` comes back at every stage `pair q t₀`.

Also: monotonicity along the sequence (`Generic.ext_of_le`, `Generic.k_mono`, `Generic.mem_mono`,
`Generic.getElem?_mono`).
-/

universe u v w w₁

namespace FirstOrder

namespace Language

namespace Montalban

namespace Henkin

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {η : Ordinal.{w₁}} {n : ℕ}
  {ms : ℕ → ℕ}

/-- A generic sequence of states for the tuple `a` and the Scott conjuncts `σ`: valid states,
each extending the previous one, every task carried out at arbitrarily late stages. -/
structure Generic (M : Type w) [L.Structure M] (η : Ordinal.{w₁}) (a : Fin n → M)
    (σ : ∀ i, L.BoundedFormulaω Empty (0 + ms i)) where
  /-- The states. -/
  seq : ℕ → State L
  valid : ∀ t, (seq t).Valid M η
  ext : ∀ t, (seq t).Ext (seq (t + 1))
  achieve : ∀ (τ : Task L n ms) (t₀ : ℕ), ∃ t ≥ t₀, Achieves η a σ τ (seq t) (seq (t + 1))

variable {a : Fin n → M} {σ : ∀ i, L.BoundedFormulaω Empty (0 + ms i)}

/-- **Existence of a generic sequence** (dependent choice over an enumeration of the tasks). -/
theorem Generic.nonempty [Nonempty M] (hη : η ≠ 0) (hfree : L.IsFree η a)
    (hσ : ∀ i, (σ i).IsSigma η) (hM : ∀ i (c : Fin (0 + ms i) → M), (σ i).Realize default c)
    [Countable (Task L n ms)] : Nonempty (Generic M η a σ) := by
  have : Nonempty (Task L n ms) := ⟨Sum.inl (0, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Task L n ms)
  choose next hnext using fun (τ : Task L n ms) (s : {s : State L // s.Valid M η}) =>
    exists_step hη hfree hσ hM τ s.2
  let seq' : ℕ → {s : State L // s.Valid M η} := fun t =>
    Nat.rec ⟨⟨0, []⟩, State.valid_empty η⟩ (fun t s => ⟨next (e t.unpair.1) s, (hnext _ s).2.1⟩) t
  refine ⟨⟨fun t => (seq' t).1, fun t => (seq' t).2, fun t => (hnext _ (seq' t)).1,
    fun τ t₀ => ?_⟩⟩
  obtain ⟨q, rfl⟩ := he τ
  refine ⟨Nat.pair q t₀, Nat.right_le_pair q t₀, ?_⟩
  have key : (seq' (Nat.pair q t₀ + 1)).1 = next (e q) (seq' (Nat.pair q t₀)) := by
    show next (e (Nat.pair q t₀).unpair.1) _ = _
    rw [Nat.unpair_pair]
  rw [key]
  exact (hnext (e q) (seq' (Nat.pair q t₀))).2.2

namespace Generic

variable (G : Generic M η a σ)

theorem ext_of_le {t t' : ℕ} (h : t ≤ t') : (G.seq t).Ext (G.seq t') := by
  induction t', h using Nat.le_induction with
  | base => exact State.Ext.refl _
  | succ t' _ ih => exact ih.trans (G.ext t')

theorem k_mono {t t' : ℕ} (h : t ≤ t') : (G.seq t).k ≤ (G.seq t').k :=
  (G.ext_of_le h).1

theorem mem_mono {t t' : ℕ} (h : t ≤ t') {f : Fact L} (hf : f ∈ (G.seq t).facts) :
    f ∈ (G.seq t').facts :=
  (G.ext_of_le h).2.subset hf

theorem getElem?_mono {t t' : ℕ} (h : t ≤ t') {j : ℕ} {f : Fact L}
    (hf : (G.seq t).facts[j]? = some f) : (G.seq t').facts[j]? = some f := by
  obtain ⟨l, hl⟩ := (G.ext_of_le h).2
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1, hf]

end Generic

end Henkin

end Montalban

end Language

end FirstOrder
