import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bases compatible with a finite filtration

The height--Rado argument needs a basis which simultaneously spans every
member of a finite nested filtration by a subset.  This file constructs that
basis set by repeatedly extending a linearly independent spanning set inside
the next subspace.
-/

noncomputable section

open Function Module Set Submodule

universe u v

namespace FilteredBasis

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Up to any finite stage of an increasing filtration, there is one linearly
independent set spanning the last subspace and containing a spanning subset
for every earlier subspace. -/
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

/-- If the final filtration member is the whole space, the compatible set is
a basis set of the ambient space. -/
theorem exists_basis_set (X : ℕ → Submodule K V) (hX : Monotone X)
    (n : ℕ) (hTop : X n = ⊤) :
    ∃ b : Set V,
      LinearIndepOn K id b ∧
      span K b = ⊤ ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k :=
  let ⟨b, _, hbind, hbspan, hbcompat⟩ := exists_compatible_set X hX n
  ⟨b, hbind, hbspan.trans hTop, hbcompat⟩

/-- A finite increasing filtration ending at the whole space admits an actual
basis whose suitable subfamilies span every filtration level.  The index type
is finite when the ambient space is finite-dimensional. -/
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
