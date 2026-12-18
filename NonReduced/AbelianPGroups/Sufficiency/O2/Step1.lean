/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.O2.Setup
import AbelianPGroups.Sufficiency.O2.Extend

/-!
# Theorem O2, Step 1: the simultaneous matching

[M], odd middle case, Step 1 (all items); [BF, Theorem 6.2], case (O2), "Step 1 with the
truncated reach". `exists_realization` builds a
`Realization` (`Sufficiency/O2/Extend.lean`) from:

* `g : ⟨b̄⟩ → ⟨ā⟩` an isomorphism, height nondecreasing below `δ` with `λ_A + 1 ≤ δ`;
* `θ ≤ λ_A`;
* clause 1(d) at every level `β ∈ [θ, λ_A]`: `dim R_β(B, F_b) + dim ker ḡ_β ≤ dim R_β(A, E)`.

The proof follows the paper. `V = sB / F_b` carries the reach filtration `W_β = levelSub … β`;
a compatible basis `v_j` with representatives `z_j` (of height `≥ r_j`, `p z_j = p ∑ c_j b̄`) is
fixed; roots `ζ_j` of `g(p z_j)` with `h(ζ_j) ≥ h(z_j)` give the first guess
`Φ(v_j) = [ζ_j - ∑ c_j ā] ∈ Z = A[p] / (E ∩ A[p])`; the target levels are `Z_β = levelSub … β`.
The demand-supply inequality (`fpDim_stSub_le` and 1(d), at `β' = min r_j λ_A`) is the budget
of affine Height-Rado (`Classical/HeightRado.lean`), which gives an injective `L` with
`L v_j - Φ v_j ∈ Z_{r_j}`; the corrections `u_j ∈ A[p]`, `h(u_j) ≥ r_j`, give `w_j = ζ_j + u_j`.

**Truncation.** [BF, Theorem 6.2], case (O2), truncates the reach at `μ = max λ_A λ_B`;
[M], which assumes reduced groups, needs no truncation. Here the
reach is not truncated (it may be `⊤`); instead the room `Z_β` at a level `β > λ_A` is the room at
`λ_A` (every element of `A_{λ_A}` has height `⊤`), and the demand at `β` is bounded by the demand
at `β' = min β λ_A`. This is the same repair, read on the target side, and it needs only
`λ_A < θ + ω`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency.O2

open Classical.HeightRado

section Linear

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] {s : Type u} [Fintype s]

/-- Integer coefficients of an independent family that sum to `0` are divisible by `p`. -/
theorem dvd_of_sum_eq_zero {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (v : Module.Basis s (ZMod p) V)
    (m : s → ℤ) (h : ∑ j, (m j : ZMod p) • v j = 0) (j : s) : (p : ℤ) ∣ m j :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    (Fintype.linearIndependent_iff.1 v.linearIndependent _ h j)

/-- If `∑ m_j • v_j` lies in the span of the `v_j`, `j ∈ I`, then `p ∣ m_j` for `j ∉ I`. -/
theorem dvd_of_sum_mem_span {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (v : Module.Basis s (ZMod p) V) (m : s → ℤ) {I : Set s}
    (h : ∑ j, (m j : ZMod p) • v j ∈ Submodule.span (ZMod p) (v '' I)) (j : s) (hj : j ∉ I) :
    (p : ℤ) ∣ m j := by
  rw [Module.Basis.mem_span_image] at h
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (not_not.1 fun hne => hj (h ?_))
  rwa [Finset.mem_coe, Finsupp.mem_support_iff, v.repr_sum_self]

end Linear

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- **Step 1** ([M], odd middle case, Step 1; [BF, Theorem 6.2]): the order-`p`
elements of `D_hi` are matched all at once. -/
theorem exists_realization [Fact p.Prime] {a : Fin n → A} {b : Fin n → B} {F : AddSubgroup B}
    [Finite F] {θ δ : Ordinal.{u}} (hnd : HtNondecBelow p a b δ)
    (hlen : reducedLength p A + 1 ≤ δ) (hθ : θ ≤ reducedLength p A)
    (hroom : ∀ β : Ordinal.{u}, θ ≤ β → β ≤ reducedLength p A →
      roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β)
    (hbF : tupleSpan b ≤ F) : Nonempty (Realization p a b F θ) := by
  classical
  set Fb := tupleSpan b
  set E := tupleSpan a
  set S := sB p b F θ
  set lA := reducedLength p A
  have : Finite S := finite_addSubgroup_of_le (sB_le hbF θ)
  have : Finite (FpQuot p S Fb) := Finite.of_surjective _ (FpQuot.mk_surjective S Fb)
  have : FiniteDimensional (ZMod p) (FpQuot p S Fb) := Module.Finite.of_finite
  set X := levelSub p S Fb
  have hX : ∀ β q, q ∈ X β ↔ β ≤ reach S Fb q := fun _ _ => le_reach_iff.symm
  obtain ⟨s, _, v, hv⟩ :=
    Classical.FilteredBasis.exists_basis_compatibleWithReach_of_height X (reach S Fb) hX
  set r : s → WithTop Ordinal.{u} := fun j => reach S Fb (v j)
  -- representatives of the basis vectors, at their reach
  choose z hz hzr using fun j => (le_reach_iff (q := v j) (β := r j)).1 le_rfl
  have hc : ∀ j, ∃ c : Fin n → ℤ, p • ((z j : S) : B) = p • tupleComb b c := fun j => by
    obtain ⟨t, ht, hpt⟩ := mem_mulP.1 (mem_sB.1 (z j).2).2
    obtain ⟨c, rfl⟩ := mem_tupleSpan.1 ht
    exact ⟨c, hpt.symm⟩
  choose c hc using hc
  choose ζ hζp hζh using fun j => exists_root_ulmHeight_le hnd hlen (x := ((z j : S) : B))
    (s := p • c j) (by rw [map_nsmul, hc j])
  simp only [map_nsmul] at hζp
  -- the target space `Z = A[p] / (E ∩ A[p])` and its levels
  set PA := socle p A 0
  have hPA : ∀ (x : A), p • x = 0 → x ∈ PA := fun x hx =>
    mem_socle.2 ⟨by rw [ulmSubgroup_zero]; exact AddSubgroup.mem_top x, hx⟩
  have hpPA : mulP p A PA ≤ E := mulP_socle_le 0 E
  set Z := levelSub p PA E
  let w0 : s → PA := fun j =>
    ⟨ζ j - tupleComb a (c j), hPA _ (by rw [smul_sub, hζp, _root_.sub_self])⟩
  let Φ : FpQuot p S Fb →ₗ[ZMod p] FpQuot p PA E :=
    v.constr (ZMod p) fun j => FpQuot.mk p PA E (w0 j)
  have hΦv : ∀ j, Φ (v j) = FpQuot.mk p PA E (w0 j) := fun j => v.constr_basis _ _ _
  -- every vector of `W_β` comes with a representative, a root and a value of `Φ` ([M] items
  -- "extend" and the description of `ker Φ'`)
  have triple : ∀ (β : WithTop Ordinal.{u}) (q : FpQuot p S Fb), q ∈ X β →
      ∃ (y : S) (ζ' : A) (c' : Fin n → ℤ) (w' : PA), FpQuot.mk p S Fb y = q ∧
        β ≤ ulmHeight p B y ∧ β ≤ ulmHeight p A ζ' ∧ p • (y : B) = p • tupleComb b c' ∧
        (w' : A) = ζ' - tupleComb a c' ∧ Φ q = FpQuot.mk p PA E w' := by
    intro β q hq
    rw [hv β] at hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨z j, ζ j, c j, w0 j, hz j, hj.trans (hzr j), (hj.trans (hzr j)).trans (hζh j),
        hc j, rfl, hΦv j⟩
    | zero =>
      exact ⟨0, 0, 0, 0, map_zero _, by simp [ulmHeight_zero], by simp [ulmHeight_zero],
        by simp, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨y₁, ζ₁, c₁, w₁, h1, h2, h3, h4, h5, h6⟩ := hx
      obtain ⟨y₂, ζ₂, c₂, w₂, k1, k2, k3, k4, k5, k6⟩ := hy
      refine ⟨y₁ + y₂, ζ₁ + ζ₂, c₁ + c₂, w₁ + w₂, by rw [map_add, h1, k1], ?_, ?_, ?_, ?_, ?_⟩
      · rw [AddSubgroup.coe_add]
        exact (le_min h2 k2).trans (min_ulmHeight_le_ulmHeight_add _ _)
      · exact (le_min h3 k3).trans (min_ulmHeight_le_ulmHeight_add _ _)
      · rw [AddSubgroup.coe_add, smul_add, h4, k4, map_add, smul_add]
      · rw [AddSubgroup.coe_add, h5, k5, map_add]
        abel
      · rw [map_add, h6, k6, map_add]
    | smul k x _ hx =>
      obtain ⟨y₁, ζ₁, c₁, w₁, h1, h2, h3, h4, h5, h6⟩ := hx
      refine ⟨k.val • y₁, k.val • ζ₁, k.val • c₁, k.val • w₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← FpQuot.smul_mk, h1]
      · rw [AddSubgroup.coe_nsmul]
        exact h2.trans (ulmHeight_le_ulmHeight_nsmul _ _)
      · exact h3.trans (ulmHeight_le_ulmHeight_nsmul _ _)
      · rw [AddSubgroup.coe_nsmul, smul_comm, h4, map_nsmul, smul_comm]
      · rw [AddSubgroup.coe_nsmul, h5, map_nsmul, smul_sub]
      · rw [map_smul, h6, FpQuot.smul_mk]
  -- the kernel of the residue map at `β` consists of classes of `T_{β'}` ([M] items "kroom",
  -- "demand" and `ker Φ'_γ' = Y ∩ T_γ'`)
  have hker : ∀ (β : WithTop Ordinal.{u}) (β' : Ordinal.{u}), (β' : WithTop Ordinal.{u}) ≤ β →
      ∀ q ∈ X β, Φ q ∈ Z β → ∃ y : stSub p a b F θ β',
        FpQuot.mk p S Fb ⟨y, stSub_le_sB a b F θ β' y.2⟩ = q := by
    intro β β' hβ' q hq hΦq
    obtain ⟨y, ζ', c', w', h1, h2, h3, h4, h5, h6⟩ := triple β q hq
    obtain ⟨u, hu, huβ⟩ := hΦq
    rw [h6, FpQuot.mk_eq_mk_iff, mem_den_iff_of_mulP_le hpPA (AddSubgroup.sub_mem _ u.2 w'.2)] at hu
    have hyβ' : (y : B) ∈ ulmSubgroup p B β' := coe_le_ulmHeight_iff.1 (hβ'.trans h2)
    have hζ' : p • ζ' = p • tupleComb a c' :=
      sub_eq_zero.1 (by rw [← smul_sub, ← h5]; exact (mem_socle.1 w'.2).2)
    refine ⟨⟨y, mem_stSub.2 ⟨y.2, hyβ', mem_tupleJumpKer.2 ⟨p • c', ?_, ?_, ?_⟩⟩⟩, h1⟩
    · rw [map_nsmul, ← h4]
      exact AddSubgroup.mem_inf.2 ⟨(mem_sB.1 y.2).2, nsmul_mem_ulmSubgroup_add_one hyβ'⟩
    · rw [map_nsmul]
      refine mem_mulP.2 ⟨ζ' - u, AddSubgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · rw [show ζ' - (u : A) = tupleComb a c' - ((u : A) - w') by rw [h5]; abel]
        exact AddSubgroup.sub_mem _ (tupleComb_mem_tupleSpan a c') hu
      · exact AddSubgroup.sub_mem _ (coe_le_ulmHeight_iff.1 (hβ'.trans h3))
          (coe_le_ulmHeight_iff.1 (hβ'.trans huβ))
      · rw [smul_sub, (mem_socle.1 u.2).2, _root_.sub_zero, hζ']
    · rw [map_nsmul, h4]
  -- the budget of affine Height-Rado: demand `≤` supply at every reach ([M] item "supply")
  have hbudget : ∀ j, Module.rank (ZMod p) (LinearMap.ker (residueMap Φ X Z (r j))) ≤
      Module.rank (ZMod p) (Z (r j)) := by
    intro j
    set β := r j
    have hθβ : (θ : WithTop Ordinal.{u}) ≤ β := (hX _ _).1 (mem_levelSub_theta b F θ (v j))
    obtain ⟨β', hβ'⟩ : ∃ β' : Ordinal.{u}, (β' : WithTop Ordinal.{u}) = min β lA :=
      WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
    have hβ'β : (β' : WithTop Ordinal.{u}) ≤ β := hβ' ▸ min_le_left _ _
    have hβ'l : β' ≤ lA := WithTop.coe_le_coe.1 (hβ' ▸ min_le_right _ _)
    have hθβ' : θ ≤ β' := WithTop.coe_le_coe.1 (hβ' ▸ le_min hθβ (WithTop.coe_le_coe.2 hθ))
    -- demand
    have hdem : Module.rank (ZMod p) (LinearMap.ker (residueMap Φ X Z β)) ≤
        fpDim p (stSub p a b F θ β') Fb := by
      rw [(Submodule.equivMapOfInjective (X β).subtype (X β).injective_subtype
        (LinearMap.ker (residueMap Φ X Z β))).rank_eq]
      refine rank_le_fpDim_of_le_range (stSub_le_sB a b F θ β') _ fun q hq => ?_
      obtain ⟨x, hx, rfl⟩ := hq
      exact hker β β' hβ'β x x.2 ((residueMap_eq_zero_iff x).1 hx)
    -- supply
    have hsup : roomDim p E β' ≤ Module.rank (ZMod p) (Z β) := by
      refine fpDim_le_rank_levelSub (socle_antitone zero_le) hpPA fun x hx => ?_
      have hxβ' := (mem_socle.1 hx).1
      rcases le_total β (lA : WithTop Ordinal.{u}) with hle | hle
      · rw [min_eq_left hle] at hβ'
        exact hβ' ▸ coe_le_ulmHeight_iff.2 hxβ'
      · rw [min_eq_right hle, WithTop.coe_eq_coe] at hβ'
        rw [hβ', ulmSubgroup_reducedLength, ← ulmHeight_eq_top_iff] at hxβ'
        exact hxβ' ▸ le_top
    exact hdem.trans ((fpDim_stSub_le a b F θ β').trans ((hroom β' hθβ' hβ'l).trans hsup))
  obtain ⟨L, hL, hacc⟩ :=
    hasInjectiveRealization_affineAccess_of_rank_reach_budget Φ X Z v r hv hbudget
  -- the corrections `u_j`
  choose u hu hur using fun j => mem_levelSub.1 (mem_affineAccess.1 (hacc j))
  set w : s → A := fun j => ζ j + u j
  set wl : s → PA := fun j => w0 j + u j
  have hwl : ∀ j, (wl j : A) = w j - tupleComb a (c j) := fun j => by
    simp only [wl, w, w0, AddSubgroup.coe_add]
    abel
  have hLv : ∀ j, L (v j) = FpQuot.mk p PA E (wl j) := fun j => by
    rw [map_add, ← hΦv, hu, _root_.add_sub_cancel]
  -- the three independence facts and the cover, over `s`
  have hzv : ∀ m : s → ℤ, FpQuot.mk p S Fb (∑ j, m j • z j) = ∑ j, (m j : ZMod p) • v j :=
    fun m => by simp only [mk_sum_zsmul, hz]
  have indepB : ∀ m : s → ℤ, ∑ j, m j • ((z j : S) : B) ∈ Fb → ∀ j, (p : ℤ) ∣ m j := by
    intro m hm
    refine dvd_of_sum_eq_zero v m ?_
    have hmem : ∑ j, m j • (z j : S) ∈ fpDen p S Fb := by
      rw [mem_fpDen_of_mulP_le (mulP_sB_le b F θ)]
      simpa using hm
    rwa [← FpQuot.mk_eq_zero_iff, hzv] at hmem
  have levelB : ∀ (β : Ordinal.{u}) (e : Fin n → ℤ) (m : s → ℤ),
      tupleComb b e + ∑ j, m j • ((z j : S) : B) ∈ ulmSubgroup p B β →
        ∀ j, ¬ ((β : WithTop Ordinal.{u}) ≤ r j) → (p : ℤ) ∣ m j := by
    intro β e m hm j hj
    have hyS : tupleComb b e + ∑ j, m j • ((z j : S) : B) ∈ S :=
      AddSubgroup.add_mem _ (tupleSpan_le_sB b F θ (tupleComb_mem_tupleSpan b e))
        (AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (z j).2 _)
    have hcls : FpQuot.mk p S Fb ⟨_, hyS⟩ = ∑ j, (m j : ZMod p) • v j := by
      rw [show (⟨_, hyS⟩ : S) = ⟨tupleComb b e, tupleSpan_le_sB b F θ
          (tupleComb_mem_tupleSpan b e)⟩ + ∑ j, m j • z j from Subtype.ext (by simp),
        map_add, hzv, FpQuot.mk_eq_zero_iff.2 ((mem_fpDen_of_mulP_le
          (mulP_sB_le b F θ)).2 (tupleComb_mem_tupleSpan b e)), zero_add]
    have hX' : ∑ j, (m j : ZMod p) • v j ∈ X β := ⟨⟨_, hyS⟩, hcls, coe_le_ulmHeight_iff.2 hm⟩
    rw [hv] at hX'
    exact dvd_of_sum_mem_span v m hX' j hj
  have indepA : ∀ m : s → ℤ, ∑ j, m j • w j ∈ E → ∀ j, (p : ℤ) ∣ m j := by
    intro m hm
    refine dvd_of_sum_eq_zero v m (hL ?_)
    rw [map_zero, map_sum]
    simp only [map_smul, hLv]
    rw [← mk_sum_zsmul (T := E) wl m, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpPA]
    have : ((∑ j, m j • wl j : PA) : A) =
        ∑ j, m j • w j - tupleComb a (∑ j, m j • c j) := by
      rw [AddSubgroup.val_finsetSum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [AddSubgroup.coe_zsmul, hwl, smul_sub, map_zsmul]
    rw [this]
    exact AddSubgroup.sub_mem _ hm (tupleComb_mem_tupleSpan a _)
  have cover : ∀ y ∈ F, y ∈ ulmSubgroup p B θ → p • y = 0 →
      ∃ (e : Fin n → ℤ) (m : s → ℤ), y = tupleComb b e + ∑ j, m j • ((z j : S) : B) := by
    intro y hyF hyθ hy
    have hyS : y ∈ S := mem_sB_of_mem hyF hyθ hy
    let m : s → ℤ := fun j => ((v.repr (FpQuot.mk p S Fb ⟨y, hyS⟩) j).val : ℤ)
    have hcls : FpQuot.mk p S Fb (∑ j, m j • z j) = FpQuot.mk p S Fb ⟨y, hyS⟩ := by
      simp only [hzv, m, Int.cast_natCast, ZMod.natCast_zmod_val, v.sum_repr]
    rw [FpQuot.mk_eq_mk_iff] at hcls
    have hcls' := (mem_den_iff_of_mulP_le (mulP_sB_le b F θ)
      (AddSubgroup.sub_mem _ (∑ j, m j • z j).2 hyS)).1 hcls
    obtain ⟨e, he⟩ := mem_tupleSpan.1 (AddSubgroup.neg_mem _ hcls')
    refine ⟨e, m, ?_⟩
    rw [he]
    simp only [AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul, neg_sub]
    abel
  -- reindex along `s ≃ Fin k` and assemble
  set eq := Fintype.equivFin s
  refine ⟨{ k := Fintype.card s
            z := (fun j => ((z j : S) : B)) ∘ eq.symm
            w := w ∘ eq.symm
            c := c ∘ eq.symm
            r := r ∘ eq.symm
            z_mem := fun i => sB_le hbF θ (z (eq.symm i)).2
            pz := fun i => hc (eq.symm i)
            pw := fun i => by
              simp only [Function.comp_apply, w, smul_add, hζp, (mem_socle.1 (u _).2).2,
                add_zero]
            r_ge := fun i => (hX _ _).1 (mem_levelSub_theta b F θ (v (eq.symm i)))
            r_le_z := fun i => hzr (eq.symm i)
            r_le_w := fun i => (le_min ((hzr _).trans (hζh _)) (hur _)).trans
              (min_ulmHeight_le_ulmHeight_add _ _)
            indepB := fun m hm i => by
              simpa using indepB (m ∘ eq) (by rwa [tupleComb_comp_symm] at hm) (eq.symm i)
            levelB := fun β e m hm i hi => by
              simpa using levelB β e (m ∘ eq) (by rwa [tupleComb_comp_symm] at hm) (eq.symm i) hi
            indepA := fun m hm i => by
              simpa using indepA (m ∘ eq) (by rwa [tupleComb_comp_symm] at hm) (eq.symm i)
            cover := fun y hyF hyθ hy => by
              obtain ⟨e, m, he⟩ := cover y hyF hyθ hy
              refine ⟨e, fun i => m (eq.symm i), ?_⟩
              rw [tupleComb_comp_symm, he]
              simp }⟩

end AbelianPGroups.Sufficiency.O2
