/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.FilteredBasis
import RAPs.BackForth.HeightRado

/-!
# Rado's theorem and filtered bases

This file pins the linear algebra used to choose the image of a socle basis in the
sufficiency proof: Rado's theorem for independent transversals in a finite-dimensional
vector space (both directions, also on a subfamily), its affine version along a filtration
(`HeightRado.hasInjectiveRealization_affineAccess_iff`), and the existence of a basis that
spans every member of a finite filtration. The test fails if any of these is weakened to
one direction or its hypotheses change.
-/

noncomputable section

open Set Submodule Module

universe u v w x y

variable {K : Type u} {V : Type v} {ι : Type w}
variable [DivisionRing K] [AddCommGroup V] [Module K V]
variable [Fintype ι] [FiniteDimensional K V]

/-- **Rado's theorem**: a family of subsets has an independent transversal iff every
subfamily spans at least as many dimensions as it has members. -/
example (D : ι → Set V) :
    FiniteRado.HasIndependentTransversal (K := K) D ↔
      FiniteRado.Condition (K := K) D :=
  FiniteRado.finite_linear_rado D

/-- Necessity of Rado's condition, on a subfamily. -/
example (D : ι → Set V) (s : Finset ι)
    (h : FiniteRado.HasIndependentTransversalOn (K := K) D s) :
    FiniteRado.ConditionOn (K := K) D s :=
  FiniteRado.conditionOn_of_hasIndependentTransversalOn h

/-- Sufficiency of Rado's condition, on a subfamily. -/
example (D : ι → Set V) (s : Finset ι)
    (h : FiniteRado.ConditionOn (K := K) D s) :
    FiniteRado.HasIndependentTransversalOn (K := K) D s :=
  FiniteRado.hasIndependentTransversalOn_of_conditionOn h

variable {Q : Type x} [AddCommGroup Q] [Module K Q]
variable [SMulCommClass K K V]

/-- Over a fixed source basis, an injective linear map sending each basis vector into its
access set exists iff Rado's condition holds. -/
example (b : Basis ι K Q) (D : ι → Set V) :
    FiniteRado.HasInjectiveRealization b D ↔
      FiniteRado.Condition (K := K) D :=
  FiniteRado.hasInjectiveRealization_iff b D

variable {Λ : Type y} [LinearOrder Λ]
variable [FiniteDimensional K Q]

/-- For a basis compatible with the reach filtration, the kernel bounds
`dim ker (residue map at β) ≤ dim Z β` give an injective map into the affine access sets. -/
example (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : HeightRado.CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.finrank K
        (LinearMap.ker (HeightRado.residueMap Φ X Z β)) ≤
      Module.finrank K (Z β)) :
    FiniteRado.HasInjectiveRealization b
      (HeightRado.affineAccess Φ Z b r) :=
  HeightRado.hasInjectiveRealization_affineAccess
    Φ X Z b r hcompat hbudget

/-- For an antitone target filtration `Z`, the kernel bounds are also necessary. -/
example (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : HeightRado.CompatibleWithReach b r X)
    (hZ : Antitone Z) :
    FiniteRado.HasInjectiveRealization b
        (HeightRado.affineAccess Φ Z b r) ↔
      ∀ β, Module.finrank K
        (LinearMap.ker (HeightRado.residueMap Φ X Z β)) ≤
          Module.finrank K (Z β) :=
  HeightRado.hasInjectiveRealization_affineAccess_iff
    Φ X Z b r hcompat hZ

/-- A finite increasing filtration has a basis containing a spanning set of every member. -/
example (X : ℕ → Submodule K V) (hX : Monotone X) (n : ℕ)
    (hTop : X n = ⊤) :
    ∃ b : Set V,
      LinearIndepOn K id b ∧
      span K b = ⊤ ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k :=
  FilteredBasis.exists_basis_set X hX n hTop

/-- The same, as a basis indexed by a finite set. -/
example (X : ℕ → Submodule K V) (hX : Monotone X) (n : ℕ)
    (hTop : X n = ⊤) :
    ∃ (s : Set V) (b : Basis s K V),
      Finite s ∧
      ∀ k ≤ n, ∃ I : Set s, span K (b '' I) = X k :=
  FilteredBasis.exists_compatible_basis X hX n hTop
