/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Bridge
import InfinitaryLogic.Karp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.OrderOfElement

/-!
# The base case of Karp's converse for torsion groups

[M] (after Definition 5.1): for torsion abelian groups, if every `Σ₁` formula true of `ȳ`
in `B` is true of `x̄` in `A`, then `(A, x̄) ≤₁ (B, ȳ)`. This is the target `KarpBaseTorsion`
(`Targets/Scott.lean`), the hypothesis `base` of `KarpConverse.Statement`.

## Proof
Let a challenge `d̄` in `B` be given and put `z̄ = ȳ d̄`, a tuple of length `n`. Since `B` is
torsion, `N • zᵢ = 0` for `N = ∏ᵢ ord(zᵢ) > 0`. The **finite diagram** `θ_z̄` is the finite
conjunction, over the coefficient vectors `c ∈ [0, N)ⁿ` and the vectors `N • eᵢ`, of the literal
`∑ cᵢ vᵢ = 0` or its negation, as `z̄` decides it (`diagram`). It is finitary and quantifier-free.
If `w̄` satisfies `θ_z̄` then `N • wᵢ = 0` (the literals at `N • eᵢ`), so every coefficient vector
may be reduced mod `N` on both sides, and `w̄` and `z̄` satisfy the same relations
(`qfEquiv_of_realize_diagram`). The `Σ₁` formula `∃ v̄_d. θ_z̄(x̄, v̄_d)` is true of `ȳ`, hence of
`x̄`, and its witness answers the challenge. Only `B` needs to be torsion.

## Main results
* `karpBaseTorsion : KarpBaseTorsion`
* `karpConverse_torsion`: Karp's converse for countable torsion abelian groups at every level
  `γ ≥ 1`, with no hypothesis (`KarpConverse.statement` with `base := karpBaseTorsion`).
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.addGroup

namespace AbelianPGroups

namespace KarpBase

variable {B : Type u} [AddCommGroup B] {n : ℕ}

/-- The formula `∑ cᵢ vᵢ = 0` in the bound variables `Fin n`. -/
def eqZero (c : Fin n → ℤ) : Language.addGroup.BoundedFormulaω Empty n :=
  BoundedFormulaω.equal ((comb c).relabel Sum.inr) 0

theorem realize_eqZero {G : Type u} [AddCommGroup G] (c : Fin n → ℤ) (w : Fin n → G) :
    (eqZero c).Realize default w ↔ tupleComb w c = 0 := by
  rw [eqZero, BoundedFormulaω.realize_equal, Term.realize_relabel, realize_zero,
    show Sum.elim (default : Empty → G) w ∘ Sum.inr = w from rfl, realize_comb]

/-- The literal of `z̄` at `c`: `∑ cᵢ vᵢ = 0` if `z̄` satisfies it, its negation otherwise. -/
noncomputable def lit (z : Fin n → B) (c : Fin n → ℤ) :
    Language.addGroup.BoundedFormulaω Empty n :=
  haveI := Classical.dec (tupleComb z c = 0)
  if tupleComb z c = 0 then eqZero c else (eqZero c).not

theorem isQF_lit (z : Fin n → B) (c : Fin n → ℤ) : (lit z c).IsQF := by
  unfold lit
  split_ifs
  exacts [BoundedFormulaω.IsQF.equal _ _, (BoundedFormulaω.IsQF.equal _ _).not]

theorem realize_lit {G : Type u} [AddCommGroup G] (z : Fin n → B) (c : Fin n → ℤ)
    (w : Fin n → G) : (lit z c).Realize default w ↔ (tupleComb w c = 0 ↔ tupleComb z c = 0) := by
  unfold lit
  split_ifs with h
  · rw [realize_eqZero]; simp [h]
  · rw [BoundedFormulaω.realize_not, realize_eqZero]; simp [h]

/-- The coefficient vectors with entries in `[0, N)`. -/
noncomputable def box (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N

/-- The finite diagram of `z̄` modulo `N`. -/
noncomputable def diagram (z : Fin n → B) (N : ℕ) : Language.addGroup.BoundedFormulaω Empty n :=
  BoundedFormulaω.finInf
    (((box n N).toList ++ (List.finRange n).map fun i => Pi.single i (N : ℤ)).map (lit z))

theorem isQF_diagram (z : Fin n → B) (N : ℕ) : (diagram z N).IsQF := by
  refine BoundedFormulaω.IsQF.finInf fun φ hφ => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hφ
  exact isQF_lit z c

theorem realize_diagram_iff {G : Type u} [AddCommGroup G] (z : Fin n → B) (N : ℕ)
    (w : Fin n → G) :
    (diagram z N).Realize default w ↔
      (∀ c ∈ box n N, (tupleComb w c = 0 ↔ tupleComb z c = 0)) ∧
        ∀ i, ((N : ℤ) • w i = 0 ↔ (N : ℤ) • z i = 0) := by
  rw [diagram, BoundedFormulaω.realize_finInf]
  simp only [List.mem_map, List.mem_append, Finset.mem_toList, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨fun c hc => (realize_lit z c w).1 (h _ ⟨c, Or.inl hc, rfl⟩), fun i => ?_⟩
    have := (realize_lit z _ w).1 (h _ ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩)
    rwa [tupleComb_single_zsmul, tupleComb_single_zsmul] at this
  · rintro ⟨h₁, h₂⟩ φ ⟨c, hc | ⟨i, rfl⟩, rfl⟩
    · exact (realize_lit z c w).2 (h₁ c hc)
    · rw [realize_lit, tupleComb_single_zsmul, tupleComb_single_zsmul]
      exact h₂ i

/-- Reducing the coefficients mod `N` does not change a combination of a tuple killed by `N`. -/
theorem tupleComb_emod {G : Type u} [AddCommGroup G] {N : ℕ} (w : Fin n → G)
    (hw : ∀ i, (N : ℤ) • w i = 0) (c : Fin n → ℤ) :
    tupleComb w c = tupleComb w (fun i => c i % (N : ℤ)) := by
  rw [tupleComb_apply, tupleComb_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Int.emod_add_ediv_mul (c i) N]
  rw [add_smul, mul_smul, hw i, smul_zero, add_zero]

theorem emod_mem_box {N : ℕ} (hN : 0 < N) (c : Fin n → ℤ) :
    (fun i => c i % (N : ℤ)) ∈ box n N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  exact Fintype.mem_piFinset.2 fun i =>
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩

theorem realize_diagram_self (z : Fin n → B) (N : ℕ) : (diagram z N).Realize default z :=
  (realize_diagram_iff z N z).2 ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A tuple satisfying the finite diagram of `z̄` modulo a positive `N` killing `z̄` satisfies the
same relations as `z̄`. -/
theorem qfEquiv_of_realize_diagram {G : Type u} [AddCommGroup G] (z : Fin n → B) {N : ℕ}
    (hN : 0 < N) (hz : ∀ i, (N : ℤ) • z i = 0) {w : Fin n → G}
    (hw : (diagram z N).Realize default w) : QFEquiv z w := by
  obtain ⟨h₁, h₂⟩ := (realize_diagram_iff z N w).1 hw
  have hw' : ∀ i, (N : ℤ) • w i = 0 := fun i => (h₂ i).2 (hz i)
  intro c
  rw [tupleComb_emod z hz c, tupleComb_emod w hw' c]
  exact (h₁ _ (emod_mem_box hN c)).symm

/-- A tuple of a torsion group is killed by a positive integer. -/
theorem exists_pos_zsmul_eq_zero (hB : IsAddTorsion B) (z : Fin n → B) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, (N : ℤ) • z i = 0 := by
  refine ⟨∏ i, addOrderOf (z i), Finset.prod_pos fun i _ => (hB (z i)).addOrderOf_pos,
    fun i => ?_⟩
  rw [natCast_zsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1
    (Finset.dvd_prod_of_mem (fun i => addOrderOf (z i)) (Finset.mem_univ i))

end KarpBase

open KarpBase

/-- **Target `KarpBaseTorsion`**, proved ([M], after Definition 5.1). Only the right-hand
group `B` needs to be torsion. -/
theorem karpBaseTorsion : KarpBaseTorsion.{u} := by
  intro A B _ _ _ hB k x y H
  rw [bf_iff_bfRel, ← zero_add (1 : Ordinal.{u}), bfRel_add_one_iff]
  intro m d
  simp only [bfRel_zero_iff]
  obtain ⟨N, hN, hz⟩ := exists_pos_zsmul_eq_zero hB (Fin.append y d)
  let φ : Language.addGroup.BoundedFormulaω Empty k :=
    BoundedFormulaω.exs m (diagram (Fin.append y d) N)
  have hφ : φ.IsSigma (1 : Ordinal.{u}) :=
    InClass.exs one_ne_zero (InClass.qf (isQF_diagram _ N))
  have hy : φ.Realize default y :=
    (BoundedFormulaω.realize_exs m _).2 ⟨d, realize_diagram_self _ N⟩
  obtain ⟨c, hc⟩ := (BoundedFormulaω.realize_exs m _).1 (H φ hφ hy)
  exact ⟨c, qfEquiv_of_realize_diagram _ hN hz hc⟩

/-- **Karp's converse for countable torsion abelian groups**, with no hypothesis: for `γ ≥ 1`, if
every `Σ_γ` formula true of `b̄` in `B` is true of `ā` in `A`, then `(A, ā) ≤_γ (B, b̄)`. -/
theorem karpConverse_torsion (A B : Type u) [AddCommGroup A] [AddCommGroup B] [Countable A]
    [Countable B] (hA : IsAddTorsion A) (hB : IsAddTorsion B) (γ : Ordinal.{u}) (hγ : 1 ≤ γ)
    {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ φ : Language.addGroup.BoundedFormulaω Empty n, φ.IsSigma γ →
      φ.Realize default b → φ.Realize default a) :
    Language.addGroup.BF γ a b :=
  KarpConverse.statement (L := Language.addGroup) A B
    (fun k x y => ⟨karpBaseTorsion A B hA hB k x y, karpBaseTorsion B A hB hA k y x⟩) γ hγ a b h

end AbelianPGroups
