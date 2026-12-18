/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Tuples.Basic
import AbelianPGroups.Basic.PPrimary
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Tuples: the isomorphism `⟨b̄⟩ ≃ ⟨ā⟩`, finiteness of spans, terms

This file is the tuple-level API on top of `Tuples/Basic.lean`.

`QFEquiv a b` (same quantifier-free type, the base case `≤_0` of `BFRel`) is stated through
coefficient vectors. [M] and [BF] state it as "`b i ↦ a i` extends to an
isomorphism `⟨b̄⟩ → ⟨ā⟩`" (clause (a) of Theorem W, [BF, Section 1]). The adapter
between the two forms is `qfEquiv_iff_exists_addEquiv`.

## Main definitions
* `QFEquiv.addEquiv h : tupleSpan b ≃+ tupleSpan a`, the isomorphism `g` of Theorem W.

## Main results
* `QFEquiv.exists_addEquiv`, `qfEquiv_of_addEquiv`, `qfEquiv_iff_exists_addEquiv` (and the
  primed versions in the direction `⟨ā⟩ → ⟨b̄⟩`): the two forms of clause (a) agree.
* `tupleSpan_addMonoidHom_ext`, `QFEquiv.addEquiv_unique`: such an isomorphism is unique.
* `QFEquiv.addEquiv_tupleComb`: `g (∑ c • b) = ∑ c • a`.
* `tupleSpan_finite_of_nsmul_eq_zero`, `tupleSpan_finite`: in a `p`-group (`p ≠ 0`) the span of
  a finite tuple is finite.
* `exists_tupleSpan_eq`: every finite subgroup is the span of a finite tuple.
* `qfEquiv_zsmul_of_iff`: tuples of multiples of two elements with the same annihilator have
  the same quantifier-free type.
* Spans: `mem_tupleSpan_self`, `tupleSpan_le_iff`, `tupleSpan_append`, `tupleSpan_comp_le`,
  `tupleSpan_map`, `tupleSpan_snoc`, `tupleSpan_le_tupleSpan_snoc`, `mem_tupleSpan_snoc_self`.
* Terms: `tupleComb_tupleComb` (combinations of combinations), `tupleComb_map`,
  `QFEquiv.terms`, `QFEquiv.trans`, `QFEquiv.map_addEquiv`, `qfEquiv_map_of_injective`.
* `QFEquiv.append_iff`: `QFEquiv` of concatenations, by blocks,
  and `QFEquiv.append_right_iff`, `QFEquiv.nsmul_eq_zero_of_append`,
  `QFEquiv.nsmul_eq_tupleComb`.
* Quantifier-free facts read through (a):
  `QFEquiv.nsmul_tupleComb_eq_zero_iff`, `QFEquiv.nsmul_apply_eq_zero_iff`,
  `QFEquiv.nsmul_apply_eq_iff`, `QFEquiv.addEquiv_coe_of_eq`, `QFEquiv.mem_iff_addEquiv`.
-/

universe u

open Finset

namespace AbelianPGroups

section OneGroup

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- Each entry of a tuple lies in its span. -/
theorem mem_tupleSpan_self (a : Fin n → A) (i : Fin n) : a i ∈ tupleSpan a :=
  AddSubgroup.subset_closure (Set.mem_range_self i)

/-- `⟨ā⟩ ≤ H` iff every entry of `ā` lies in `H`. -/
theorem tupleSpan_le_iff {a : Fin n → A} {H : AddSubgroup A} :
    tupleSpan a ≤ H ↔ ∀ i, a i ∈ H := by
  rw [tupleSpan, AddSubgroup.closure_le, Set.range_subset_iff]
  rfl

/-- The span of a concatenation is the join of the spans. -/
theorem tupleSpan_append {m : ℕ} (a : Fin n → A) (a' : Fin m → A) :
    tupleSpan (Fin.append a a') = tupleSpan a ⊔ tupleSpan a' := by
  refine le_antisymm (tupleSpan_le_iff.2 fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
    (sup_le (tupleSpan_le_iff.2 fun i => ?_) (tupleSpan_le_iff.2 fun i => ?_))
  · simpa only [Fin.append_left] using mem_tupleSpan_self (Fin.append a a') (Fin.castAdd m i)
  · simpa only [Fin.append_right] using mem_tupleSpan_self (Fin.append a a') (Fin.natAdd n i)
  · rw [Fin.append_left]
    exact AddSubgroup.mem_sup_left (mem_tupleSpan_self a i)
  · rw [Fin.append_right]
    exact AddSubgroup.mem_sup_right (mem_tupleSpan_self a' i)

/-- Reindexing can only shrink the span. -/
theorem tupleSpan_comp_le {k : ℕ} (a : Fin n → A) (f : Fin k → Fin n) :
    tupleSpan (a ∘ f) ≤ tupleSpan a :=
  tupleSpan_le_iff.2 fun i => mem_tupleSpan_self a (f i)

/-- **Combinations of combinations.** If `t j = ∑ i, s j i • a i`, then
`∑ j, c j • t j = ∑ i, (∑ j, c j * s j i) • a i`. This is the algebra behind the terms lemma
([Sc, Lemma 2.6]): a term in terms of `ā` is a term in `ā`. -/
theorem tupleComb_tupleComb {m : ℕ} (a : Fin n → A) (s : Fin m → Fin n → ℤ) (c : Fin m → ℤ) :
    tupleComb (fun j => tupleComb a (s j)) c = tupleComb a (fun i => ∑ j, c j * s j i) := by
  simp only [tupleComb_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- The span of a tuple of combinations of `ā` lies in `⟨ā⟩`. -/
theorem tupleSpan_tupleComb_le {m : ℕ} (a : Fin n → A) (s : Fin m → Fin n → ℤ) :
    tupleSpan (fun j => tupleComb a (s j)) ≤ tupleSpan a :=
  tupleSpan_le_iff.2 fun j => tupleComb_mem_tupleSpan a (s j)

/-- A combination of a concatenation, with coefficients `c` on the first block and `0` on the
second, is the combination of the first block. -/
theorem tupleComb_append_zero {m : ℕ} (a : Fin n → A) (a' : Fin m → A) (c : Fin n → ℤ) :
    tupleComb (Fin.append a a') (Fin.append c 0) = tupleComb a c := by
  simp [tupleComb_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Every element of `⟨ā⟩` is `∑ c i • a i` inside the subgroup `⟨ā⟩` itself. -/
theorem tupleSpan_mk_tupleComb (a : Fin n → A) (c : Fin n → ℤ) :
    (⟨tupleComb a c, tupleComb_mem_tupleSpan a c⟩ : tupleSpan a) =
      ∑ i, c i • (⟨a i, mem_tupleSpan_self a i⟩ : tupleSpan a) :=
  Subtype.ext <| by simp [tupleComb_apply]

/-- An additive map out of `⟨ā⟩` is determined by its values on the generators:
`φ (∑ c • a) = ∑ c i • φ (a i)`. -/
theorem map_tupleSpan_mk_tupleComb {M : Type*} [AddCommGroup M] (a : Fin n → A)
    (φ : tupleSpan a →+ M) (c : Fin n → ℤ) :
    φ ⟨tupleComb a c, tupleComb_mem_tupleSpan a c⟩ =
      ∑ i, c i • φ ⟨a i, mem_tupleSpan_self a i⟩ := by
  simp only [tupleSpan_mk_tupleComb, map_sum, map_zsmul]

/-- **Uniqueness.** Two additive maps out of `⟨ā⟩` that agree on the entries of `ā` are equal. -/
theorem tupleSpan_addMonoidHom_ext {M : Type*} [AddCommGroup M] {a : Fin n → A}
    {φ ψ : tupleSpan a →+ M}
    (h : ∀ i, φ ⟨a i, mem_tupleSpan_self a i⟩ = ψ ⟨a i, mem_tupleSpan_self a i⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hx
  simp only [map_tupleSpan_mk_tupleComb, h]

/-- A homomorphism commutes with combinations: `∑ c i • φ (a i) = φ (∑ c i • a i)`. -/
theorem tupleComb_map {M : Type*} [AddCommGroup M] (φ : A →+ M) (a : Fin n → A)
    (c : Fin n → ℤ) : tupleComb (fun i => φ (a i)) c = φ (tupleComb a c) := by
  simp [tupleComb_apply, map_sum, map_zsmul]

/-- The span of the image of a tuple is the image of the span. -/
theorem tupleSpan_map {M : Type*} [AddCommGroup M] (φ : A →+ M) (a : Fin n → A) :
    tupleSpan (fun i => φ (a i)) = (tupleSpan a).map φ := by
  rw [tupleSpan, tupleSpan, AddMonoidHom.map_closure, ← Set.range_comp]
  rfl

/-! ### Finiteness of spans in torsion groups -/

/-- If `N ≠ 0` kills every entry of `ā`, then `⟨ā⟩` is finite (it is an image of
`(Fin N)^n`). -/
theorem tupleSpan_finite_of_nsmul_eq_zero {N : ℕ} (hN : N ≠ 0) {a : Fin n → A}
    (h : ∀ i, N • a i = 0) : Finite (tupleSpan a) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine Finite.of_surjective (fun c : Fin n → Fin N =>
    (⟨tupleComb a (fun i => ((c i : ℕ) : ℤ)), tupleComb_mem_tupleSpan a _⟩ : tupleSpan a)) ?_
  rintro ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hx
  have h0 i : 0 ≤ c i % N := Int.emod_nonneg (c i) hN'.ne'
  refine ⟨fun i => ⟨(c i % N).toNat, by have := Int.emod_lt_of_pos (c i) hN'; have := h0 i; omega⟩,
    Subtype.ext ?_⟩
  change tupleComb a _ = tupleComb a c
  simp only [tupleComb_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `c i = c i % N + N * (c i / N)`, and `N` kills `a i`
  rw [Int.toNat_of_nonneg (h0 i)]
  conv_rhs => rw [← Int.emod_add_mul_ediv (c i) N]
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul, h i, smul_zero, add_zero]

/-- **Spans are finite in a `p`-group** (`p ≠ 0`): a finitely generated `p`-primary group is
finite. (For `p = 0` the hypothesis `IsPPrimary 0 A` holds for every group, so `p ≠ 0` is
needed.) -/
theorem tupleSpan_finite (p : ℕ) [IsPPrimary p A] (hp : p ≠ 0) (a : Fin n → A) :
    Finite (tupleSpan a) := by
  choose k hk using fun i => IsPPrimary.exists_pow_nsmul_eq_zero (p := p) (a i)
  refine tupleSpan_finite_of_nsmul_eq_zero (N := p ^ ∑ i, k i) (pow_ne_zero _ hp) fun i => ?_
  obtain ⟨e, he⟩ : p ^ k i ∣ p ^ ∑ i, k i :=
    pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [he, mul_nsmul, hk i, smul_zero]

/-- Every finite subgroup is the span of a finite tuple (its elements, enumerated). -/
theorem exists_tupleSpan_eq {M : Type u} [AddCommGroup M] (Γ : AddSubgroup M) [Finite Γ] :
    ∃ (n : ℕ) (z : Fin n → M), tupleSpan z = Γ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  refine ⟨n, fun i => (e.symm i : M), ?_⟩
  have hr : Set.range (fun i => (e.symm i : M)) = (Γ : Set M) :=
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  rw [tupleSpan, hr, AddSubgroup.closure_eq]

/-- `⟨ā, w⟩ = ⟨ā⟩ + ⟨w⟩`. -/
theorem tupleSpan_snoc (a : Fin n → A) (w : A) :
    tupleSpan (Fin.snoc a w : Fin (n + 1) → A) = tupleSpan a ⊔ AddSubgroup.zmultiples w := by
  refine le_antisymm (fun y hy => ?_)
    (sup_le (tupleSpan_le_iff.2 fun i => ?_) (AddSubgroup.zmultiples_le.2 ?_))
  · obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hy
    rw [tupleComb_snoc]
    exact AddSubgroup.add_mem_sup (tupleComb_mem_tupleSpan a _)
      (AddSubgroup.zsmul_mem_zmultiples w _)
  · simpa only [Fin.snoc_castSucc] using
      mem_tupleSpan_self (Fin.snoc a w : Fin (n + 1) → A) (Fin.castSucc i)
  · simpa only [Fin.snoc_last] using
      mem_tupleSpan_self (Fin.snoc a w : Fin (n + 1) → A) (Fin.last n)

theorem tupleSpan_le_tupleSpan_snoc (a : Fin n → A) (w : A) :
    tupleSpan a ≤ tupleSpan (Fin.snoc a w : Fin (n + 1) → A) := by
  rw [tupleSpan_snoc]
  exact le_sup_left

theorem mem_tupleSpan_snoc_self (a : Fin n → A) (w : A) :
    w ∈ tupleSpan (Fin.snoc a w : Fin (n + 1) → A) := by
  rw [tupleSpan_snoc]
  exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples w)

end OneGroup

section TwoGroups

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℕ}

/-- Tuples of multiples of two elements with the same annihilator have the same
quantifier-free type. -/
theorem qfEquiv_zsmul_of_iff {m : ℕ} {gX : A} {gY : B} (h : ∀ z : ℤ, z • gX = 0 ↔ z • gY = 0)
    (n : Fin m → ℤ) : QFEquiv (fun i => n i • gX) (fun i => n i • gY) := by
  intro c
  simp only [tupleComb_apply, smul_smul, ← Finset.sum_smul]
  exact h _

/-! ### The isomorphism `g : ⟨b̄⟩ ≃ ⟨ā⟩` -/

/-- **The isomorphism `g` of Theorem W** ([BF, Section 1], clause (a)): under
`QFEquiv a b`, the map `∑ c i • b i ↦ ∑ c i • a i` is a well-defined isomorphism
`⟨b̄⟩ ≃+ ⟨ā⟩`. Built as `⟨b̄⟩ = range ≃ ℤⁿ / ker = ℤⁿ / ker ≃ range = ⟨ā⟩` (the two kernels are
equal by `qfEquiv_iff_ker_eq`). Its values are given by `QFEquiv.addEquiv_tupleComb`. -/
noncomputable def QFEquiv.addEquiv {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) :
    tupleSpan b ≃+ tupleSpan a :=
  (AddEquiv.addSubgroupCongr (tupleSpan_eq_range b)).trans <|
    (QuotientAddGroup.quotientKerEquivRange (tupleComb b)).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq (qfEquiv_iff_ker_eq.1 h).symm).trans <|
        (QuotientAddGroup.quotientKerEquivRange (tupleComb a)).trans <|
          AddEquiv.addSubgroupCongr (tupleSpan_eq_range a).symm

/-- `g (∑ c i • b i) = ∑ c i • a i`. -/
theorem QFEquiv.addEquiv_tupleComb {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (c : Fin n → ℤ) :
    h.addEquiv ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ =
      ⟨tupleComb a c, tupleComb_mem_tupleSpan a c⟩ := by
  have key : (QuotientAddGroup.quotientKerEquivRange (tupleComb b)).symm
      ⟨tupleComb b c, c, rfl⟩ = (c : (Fin n → ℤ) ⧸ (tupleComb b).ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  have e : AddEquiv.addSubgroupCongr (tupleSpan_eq_range b)
      ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ = ⟨tupleComb b c, c, rfl⟩ := rfl
  apply Subtype.ext
  simp only [QFEquiv.addEquiv, AddEquiv.trans_apply]
  rw [e, key]
  rfl

/-- `g (b i) = a i`. -/
theorem QFEquiv.addEquiv_apply {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) (i : Fin n) :
    h.addEquiv ⟨b i, mem_tupleSpan_self b i⟩ = ⟨a i, mem_tupleSpan_self a i⟩ := by
  simpa only [tupleComb_single] using h.addEquiv_tupleComb (Pi.single i 1)

/-- **Clause (a), forward**: `QFEquiv a b` gives an
isomorphism `⟨b̄⟩ ≃+ ⟨ā⟩` with `b i ↦ a i`. -/
theorem QFEquiv.exists_addEquiv {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) :
    ∃ g : tupleSpan b ≃+ tupleSpan a,
      ∀ i, g ⟨b i, mem_tupleSpan_self b i⟩ = ⟨a i, mem_tupleSpan_self a i⟩ :=
  ⟨h.addEquiv, h.addEquiv_apply⟩

/-- **Clause (a), backward**: an isomorphism `⟨b̄⟩ ≃+ ⟨ā⟩` with `b i ↦ a i` gives
`QFEquiv a b`. -/
theorem qfEquiv_of_addEquiv {a : Fin n → A} {b : Fin n → B} (g : tupleSpan b ≃+ tupleSpan a)
    (hg : ∀ i, g ⟨b i, mem_tupleSpan_self b i⟩ = ⟨a i, mem_tupleSpan_self a i⟩) :
    QFEquiv a b := by
  intro c
  have hgc : g ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ =
      ⟨tupleComb a c, tupleComb_mem_tupleSpan a c⟩ := by
    rw [← AddEquiv.coe_toAddMonoidHom, map_tupleSpan_mk_tupleComb, tupleSpan_mk_tupleComb]
    simp only [AddEquiv.coe_toAddMonoidHom, hg]
  simpa only [hgc, Subtype.ext_iff, ZeroMemClass.coe_zero] using
    g.map_eq_zero_iff (x := ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩)

/-- **The two forms of clause (a) agree**: `QFEquiv a b` iff `b i ↦ a i` extends to an
isomorphism `⟨b̄⟩ ≃+ ⟨ā⟩`. -/
theorem qfEquiv_iff_exists_addEquiv {a : Fin n → A} {b : Fin n → B} :
    QFEquiv a b ↔ ∃ g : tupleSpan b ≃+ tupleSpan a,
      ∀ i, g ⟨b i, mem_tupleSpan_self b i⟩ = ⟨a i, mem_tupleSpan_self a i⟩ :=
  ⟨QFEquiv.exists_addEquiv, fun ⟨g, hg⟩ => qfEquiv_of_addEquiv g hg⟩

/-- The same, in the direction `⟨ā⟩ ≃+ ⟨b̄⟩`, `a i ↦ b i`. -/
theorem qfEquiv_iff_exists_addEquiv' {a : Fin n → A} {b : Fin n → B} :
    QFEquiv a b ↔ ∃ g : tupleSpan a ≃+ tupleSpan b,
      ∀ i, g ⟨a i, mem_tupleSpan_self a i⟩ = ⟨b i, mem_tupleSpan_self b i⟩ :=
  ⟨fun h => h.symm.exists_addEquiv, fun ⟨g, hg⟩ => (qfEquiv_of_addEquiv g hg).symm⟩

/-- **Uniqueness of `g`**: any isomorphism `⟨b̄⟩ ≃+ ⟨ā⟩` with `b i ↦ a i` is `QFEquiv.addEquiv`. -/
theorem QFEquiv.addEquiv_unique {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (g : tupleSpan b ≃+ tupleSpan a)
    (hg : ∀ i, g ⟨b i, mem_tupleSpan_self b i⟩ = ⟨a i, mem_tupleSpan_self a i⟩) :
    g = h.addEquiv := by
  have := tupleSpan_addMonoidHom_ext (φ := g.toAddMonoidHom) (ψ := h.addEquiv.toAddMonoidHom)
    (fun i => by simp only [AddEquiv.coe_toAddMonoidHom, hg, h.addEquiv_apply])
  exact AddEquiv.ext fun x => DFunLike.congr_fun this x

/-! ### Transport and terms for `QFEquiv` -/

/-- `QFEquiv` is transitive. -/
theorem QFEquiv.trans {a : Fin n → A} {b : Fin n → B} {c : Fin n → C} (h : QFEquiv a b)
    (h' : QFEquiv b c) : QFEquiv a c :=
  fun v => (h v).trans (h' v)

/-- **Terms, at level 0**: `QFEquiv` passes to tuples of combinations taken with the same
coefficients on both sides. -/
theorem QFEquiv.terms {m : ℕ} {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (s : Fin m → Fin n → ℤ) :
    QFEquiv (fun j => tupleComb a (s j)) (fun j => tupleComb b (s j)) := by
  intro c
  rw [tupleComb_tupleComb, tupleComb_tupleComb]
  exact h _

/-- `QFEquiv` is invariant under injective homomorphisms of either group. -/
theorem QFEquiv.map_of_injective {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (φ : A →+ C) (hφ : Function.Injective φ) : QFEquiv (fun i => φ (a i)) b := by
  intro c
  rw [tupleComb_map, ← h c, map_eq_zero_iff φ hφ]

/-- A tuple and its image under an injective homomorphism have the same quantifier-free type. -/
theorem qfEquiv_map_of_injective (a : Fin n → A) (φ : A →+ B) (hφ : Function.Injective φ) :
    QFEquiv a (fun i => φ (a i)) :=
  (QFEquiv.map_of_injective (fun _ => Iff.rfl : QFEquiv a a) φ hφ).symm

/-- `QFEquiv` is invariant under isomorphisms of both groups. -/
theorem QFEquiv.map_addEquiv {A' B' : Type u} [AddCommGroup A'] [AddCommGroup B']
    {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) (e : A ≃+ A') (f : B ≃+ B') :
    QFEquiv (fun i => e (a i)) (fun i => f (b i)) :=
  ((h.map_of_injective e.toAddMonoidHom e.injective).symm.map_of_injective f.toAddMonoidHom
    f.injective).symm

/-- `QFEquiv` of concatenations, with the coefficient vector split into the two blocks. -/
theorem QFEquiv.append_iff {m : ℕ} {a : Fin n → A} {a' : Fin m → A} {b : Fin n → B}
    {b' : Fin m → B} :
    QFEquiv (Fin.append a a') (Fin.append b b') ↔ ∀ (c : Fin n → ℤ) (c' : Fin m → ℤ),
      (tupleComb a c + tupleComb a' c' = 0 ↔ tupleComb b c + tupleComb b' c' = 0) := by
  refine ⟨fun h c c' => ?_, fun h v => ?_⟩
  · rw [← tupleComb_append, ← tupleComb_append]
    exact h _
  · rw [← Fin.append_castAdd_natAdd (f := v), tupleComb_append, tupleComb_append]
    exact h _ _

/-- `QFEquiv` of concatenations restricts to the appended blocks. -/
theorem QFEquiv.append_right_iff {m : ℕ} {a : Fin n → A} {a' : Fin m → A} {b : Fin n → B}
    {b' : Fin m → B} (h : QFEquiv (Fin.append a a') (Fin.append b b')) (e : Fin m → ℤ) :
    tupleComb a' e = 0 ↔ tupleComb b' e = 0 := by
  simpa using QFEquiv.append_iff.1 h 0 e

/-- Under (a), killing by `m` is read the same on both sides. -/
theorem QFEquiv.nsmul_tupleComb_eq_zero_iff {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (m : ℕ) (c : Fin n → ℤ) : m • tupleComb b c = 0 ↔ m • tupleComb a c = 0 := by
  rw [← map_nsmul, ← map_nsmul]
  exact (h _).symm

/-- `m • x_i = 0` is quantifier-free. -/
theorem QFEquiv.nsmul_apply_eq_zero_iff {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    (m : ℕ) (i : Fin n) : m • a i = 0 ↔ m • b i = 0 := by
  simpa only [tupleComb_single] using (h.nsmul_tupleComb_eq_zero_iff m (Pi.single i 1)).symm

/-- `m • x_j = x_i` is quantifier-free. -/
theorem QFEquiv.nsmul_apply_eq_iff {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) (m : ℕ)
    (i j : Fin n) : m • a j = a i ↔ m • b j = b i := by
  have key : ∀ {X : Type u} [AddCommGroup X] (x : Fin n → X),
      tupleComb x (m • Pi.single j 1 - Pi.single i 1) = m • x j - x i := by
    intro X _ x
    rw [map_sub, map_nsmul, tupleComb_single, tupleComb_single]
  rw [← sub_eq_zero, ← key, h, key, sub_eq_zero]

/-- `k • y_i = 0` transfers along `QFEquiv` of concatenations (the appended block). -/
theorem QFEquiv.nsmul_eq_zero_of_append {m : ℕ} {a : Fin n → A} {b : Fin n → B} {c : Fin m → A}
    {d : Fin m → B} (hq : QFEquiv (Fin.append b d) (Fin.append a c)) (k : ℕ) (i : Fin m)
    (h : k • d i = 0) : k • c i = 0 := by
  simpa only [Fin.append_right] using
    (hq.nsmul_apply_eq_zero_iff k (Fin.natAdd n i)).1 (by rwa [Fin.append_right])

/-- A relation `k • y_i = ∑ c₀ • b` transfers along `QFEquiv` of concatenations. -/
theorem QFEquiv.nsmul_eq_tupleComb {m : ℕ} {a : Fin n → A} {b : Fin n → B} {c : Fin m → A}
    {d : Fin m → B} (hq : QFEquiv (Fin.append b d) (Fin.append a c)) (k : ℕ) (i : Fin m)
    (c₀ : Fin n → ℤ) (h : k • d i = tupleComb b c₀) : k • c i = tupleComb a c₀ := by
  have := (QFEquiv.append_iff.1 hq (-c₀) ((k : ℤ) • Pi.single i 1)).1 (by
    rw [map_neg, map_zsmul, tupleComb_single, natCast_zsmul, h, neg_add_cancel])
  rw [map_neg, map_zsmul, tupleComb_single, natCast_zsmul] at this
  exact (neg_add_eq_zero.1 this).symm

/-- `g y = tupleComb a c` when `y = tupleComb b c`. -/
theorem QFEquiv.addEquiv_coe_of_eq {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    {y : tupleSpan b} {c : Fin n → ℤ} (hc : tupleComb b c = y) :
    (h.addEquiv y : A) = tupleComb a c := by
  obtain rfl : y = ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ := Subtype.ext hc.symm
  rw [h.addEquiv_tupleComb]

/-- Membership statements on coefficient vectors pass to the isomorphism `g` of clause (a). -/
theorem QFEquiv.mem_iff_addEquiv {a : Fin n → A} {b : Fin n → B} (hq : QFEquiv a b)
    {S : AddSubgroup B} {T : AddSubgroup A} (h : ∀ c, tupleComb b c ∈ S ↔ tupleComb a c ∈ T)
    (y : tupleSpan b) : (y : B) ∈ S ↔ (hq.addEquiv y : A) ∈ T := by
  obtain ⟨c, hc⟩ := mem_tupleSpan.1 y.2
  rw [hq.addEquiv_coe_of_eq hc, ← hc]
  exact h c

end TwoGroups

end AbelianPGroups
