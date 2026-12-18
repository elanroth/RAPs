/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Scott.AlgebraicTail

/-!
# Comparisons of socle dimensions and tail invariants

Inequalities between the invariants of `RAPs.Scott.AlgebraicTail` for two groups, stated
height by height (*pointwise*) or for the sums from a height on (*cumulative*): socle
dimensions `dim P_k` and Ulm invariants at finite heights, and the tail invariants
`f_{ω·γ+i}` and their sums, absolute and relative to subgroups. Pointwise domination of the tail
implies cumulative domination. The characterization of the back-and-forth relations does not
use these definitions.

## Main definitions

* `CumulativeDom p`, `PointwiseDom p`: comparisons at finite heights.
* `AdjustedSocleDomination p F E`: comparison of socle dimensions corrected by subgroups.
* `TailCumulativeDom p γ`, `TailPointwiseDom p γ`: comparisons of the tails from `ω·γ` on.
* `RelativeTailCumulativeDom p γ C D`, `RelativeTailPointwiseDom p γ C D`: the same for the
  Hill invariants relative to subgroups.

## Main statements

* `pointwise_imp_cumulative`, `relPointwise_imp_relCumulative`: pointwise domination of the tail
  implies cumulative domination.
-/
open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

section FiniteDomination

variable {C D : Type u} [AddCommGroup C] [AddCommGroup D]

/-- `dim P_k(C) ≤ dim P_k(D)` for every finite `k`, where `P_k(X) = X[p] ∩ p^k X`. -/
def CumulativeDom : Prop :=
  ∀ k : ℕ, socleDim p (G := C) k ≤ socleDim p (G := D) k

/-- `f_i(C) ≤ f_i(D)` for the Ulm invariants at every finite height `i`. -/
def PointwiseDom : Prop :=
  ∀ i : ℕ, ulmInvariant p (i : Ordinal.{0}) (G := C) ≤ ulmInvariant p (i : Ordinal.{0}) (G := D)

/-- For subgroups `F ≤ C` and `E ≤ D`:
`dim P_k(C) + dim (E ∩ P_k(D)) ≤ dim P_k(D) + dim (F ∩ P_k(C))` for every finite `k`. -/
def AdjustedSocleDomination (F : AddSubgroup C) (E : AddSubgroup D) : Prop :=
  ∀ k : ℕ,
    socleDim p (G := C) k + ambientSocleDim p E k ≤
      socleDim p (G := D) k + ambientSocleDim p F k

end FiniteDomination

section TailDomination

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- `∑_{i ≥ k} f_{ω·γ+i}(H) ≤ ∑_{i ≥ k} f_{ω·γ+i}(G)` for every `k < ω`. -/
def TailCumulativeDom (γ : Ordinal) : Prop :=
  ∀ k : ℕ, tailSum p (G := H) γ k ≤ tailSum p (G := G) γ k

/-- `f_{ω·γ+i}(H) ≤ f_{ω·γ+i}(G)` for every `i < ω`. -/
def TailPointwiseDom (γ : Ordinal) : Prop :=
  ∀ i : ℕ, tailInvariant p (G := H) γ i ≤ tailInvariant p (G := G) γ i

/-- For subgroups `C ≤ H` and `D ≤ G`, the Hill invariants satisfy
`∑_{i ≥ k} f_{ω·γ+i}(H, C) ≤ ∑_{i ≥ k} f_{ω·γ+i}(G, D)` for every `k < ω`. -/
def RelativeTailCumulativeDom (γ : Ordinal) (C : AddSubgroup H) (D : AddSubgroup G) : Prop :=
  ∀ k : ℕ, tailRelSum p (G := H) γ C k ≤ tailRelSum p (G := G) γ D k

/-- For subgroups `C ≤ H` and `D ≤ G`, the Hill invariants satisfy
`f_{ω·γ+i}(H, C) ≤ f_{ω·γ+i}(G, D)` for every `i < ω`. -/
def RelativeTailPointwiseDom (γ : Ordinal) (C : AddSubgroup H) (D : AddSubgroup G) : Prop :=
  ∀ i : ℕ, tailRelInvariant p (G := H) γ C i ≤ tailRelInvariant p (G := G) γ D i

/-- Pointwise domination of the tail implies cumulative domination. -/
lemma pointwise_imp_cumulative (γ : Ordinal) :
    TailPointwiseDom p (G := G) (H := H) γ → TailCumulativeDom p (G := G) (H := H) γ :=
  fun h k ↦ Cardinal.sum_le_sum _ _ fun i ↦ h (i + k)

/-- Pointwise domination of the relative tail implies cumulative domination. -/
lemma relPointwise_imp_relCumulative (γ : Ordinal) (C : AddSubgroup H) (D : AddSubgroup G) :
    RelativeTailPointwiseDom p (G := G) (H := H) γ C D →
      RelativeTailCumulativeDom p (G := G) (H := H) γ C D :=
  fun h k ↦ Cardinal.sum_le_sum _ _ fun i ↦ h (i + k)

end TailDomination
