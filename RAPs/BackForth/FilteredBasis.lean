/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Bases adapted to a finite filtration

Let `X_0 ≤ X_1 ≤ ⋯ ≤ X_n` be an increasing chain of subspaces of a vector space `V`. This file
constructs one linearly independent set `b` with `span b = X_n` that contains, for every
`k ≤ n`, a subset spanning `X_k`: start with a basis of `X_0` and extend it inside each
successive `X_{k+1}`. When `X_n = V` and `V` is finite-dimensional this gives a finite basis of
`V` adapted to the filtration.

In the odd case of the main theorem, `RAPs.BackForth.FiniteEmbedding` applies this to a finite
height filtration: each vector of the adapted basis gets a level, and the level determines the
set of admissible images of that vector in the Rado selection (`RAPs.BackForth.FiniteRado`).

## Main statements

* `FilteredBasis.exists_compatible_set`: a linearly independent set spanning `X_n` with a
  spanning subset for every `X_k`, `k ≤ n`.
* `FilteredBasis.exists_basis_set`: the same, when `X_n = V`.
* `FilteredBasis.exists_compatible_basis`: a finite basis of a finite-dimensional `V` whose
  sub-families span the `X_k`.
-/
noncomputable section

open Function Module Set Submodule

universe u v

namespace FilteredBasis

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For an increasing sequence of subspaces `X_0 ≤ X_1 ≤ ⋯` and any `n`, there is a linearly
independent set `b ⊆ X_n` spanning `X_n` that contains, for every `k ≤ n`, a subset spanning
`X_k`. -/
theorem exists_compatible_set (X : ℕ → Submodule K V) (hX : Monotone X)
    (n : ℕ) :
    ∃ b : Set V,
      b ⊆ X n ∧
      LinearIndepOn K id b ∧
      span K b = X n ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k := by
  induction n with
  | zero =>
      obtain ⟨b, hbX, hbspan, hbind⟩ := exists_linearIndependent K (X 0 : Set V)
      have hb : span K b = X 0 := by simpa using hbspan
      exact ⟨b, hbX, linearIndependent_subtype_iff.mp hbind, hb,
        fun k hk ↦ ⟨b, subset_rfl, by rwa [Nat.le_zero.1 hk]⟩⟩
  | succ n ih =>
      obtain ⟨b, hbX, hbind, -, hbcompat⟩ := ih
      obtain ⟨b', hb'X, hbb', hXspan, hb'ind⟩ :=
        exists_linearIndepOn_id_extension hbind (hbX.trans (SetLike.coe_mono (hX n.le_succ)))
      have hb' : span K b' = X (n + 1) := le_antisymm (span_le.mpr hb'X) fun _ hx ↦ hXspan hx
      refine ⟨b', hb'X, hb'ind, hb', fun k hk ↦ ?_⟩
      rcases hk.eq_or_lt with rfl | hkn
      · exact ⟨b', subset_rfl, hb'⟩
      · obtain ⟨c, hcb, hcspan⟩ := hbcompat k (Nat.le_of_lt_succ hkn)
        exact ⟨c, hcb.trans hbb', hcspan⟩

/-- If `X_n = V`, the set of `exists_compatible_set` is a linearly independent spanning set of
`V`, that is, the underlying set of a basis, with a subset spanning each `X_k`, `k ≤ n`. -/
theorem exists_basis_set (X : ℕ → Submodule K V) (hX : Monotone X)
    (n : ℕ) (hTop : X n = ⊤) :
    ∃ b : Set V,
      LinearIndepOn K id b ∧
      span K b = ⊤ ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k :=
  let ⟨b, _, hbind, hbspan, hbcompat⟩ := exists_compatible_set X hX n
  ⟨b, hbind, hbspan.trans hTop, hbcompat⟩

/-- A finite-dimensional space `V` with an increasing chain `X_0 ≤ ⋯ ≤ X_n = V` has a finite
basis `b`, indexed by a set `s ⊆ V`, such that every `X_k` with `k ≤ n` is spanned by the
basis vectors indexed by some `I ⊆ s`. -/
theorem exists_compatible_basis [FiniteDimensional K V]
    (X : ℕ → Submodule K V) (hX : Monotone X)
    (n : ℕ) (hTop : X n = ⊤) :
    ∃ (s : Set V) (b : Basis s K V),
      Finite s ∧
      ∀ k ≤ n, ∃ I : Set s, span K (b '' I) = X k := by
  obtain ⟨s, hsli, hsspan, hscompat⟩ := exists_basis_set X hX n hTop
  have hli : LinearIndependent K (Subtype.val : s → V) := linearIndependent_subtype_iff.mpr hsli
  refine ⟨s, Basis.mk hli (by rw [Subtype.range_coe, hsspan]), hli.finite, fun k hk ↦ ?_⟩
  obtain ⟨c, hcs, hcspan⟩ := hscompat k hk
  refine ⟨Subtype.val ⁻¹' c, ?_⟩
  rw [Basis.coe_mk, Subtype.image_preimage_coe, inter_eq_right.2 hcs, hcspan]

end FilteredBasis
