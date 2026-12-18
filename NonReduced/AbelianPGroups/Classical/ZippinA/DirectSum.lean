/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.Reduction
import AbelianPGroups.Invariants.Socle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Ordinal.Family

/-!
# Ulm invariants and lengths of direct sums (input (i) of the reduction)

For a family `H : ι → Type u` of abelian groups and `G = ⨁ i, H i`:

* `mem_ulmSubgroup_directSum` : `x ∈ G_β ↔ ∀ i, x i ∈ (H i)_β` (induction on `β`; the successor
  step chooses preimages on the finite support of `x`);
* `mem_socle_directSum`, `ulmSubgroup_directSum_eq_bot_iff`;
* `ulmDim_directSum` : `u_G(β) = Σ_i u_{H i}(β)` (an additive isomorphism
  `P_β(G)/P_{β+1}(G) ≃+ ⨁ i, P_β(H i)/P_{β+1}(H i)` and `rank_directSum`);
* `isReduced_directSum`, `reducedLength_directSum` : for reduced `H i`, `G` is reduced of length
  `⨆ i, λ_{H i}`;
* `directSumUlm : DirectSumUlm p`, and so `zippinA_of_topBlockExistence'` : `TopBlockExistence p`
  alone implies `Targets.ZippinA p`.

No countability and no `p`-primarity is assumed.
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ} {ι : Type u} {H : ι → Type u} [∀ i, AddCommGroup (H i)]

theorem directSum_nsmul_apply (n : ℕ) (x : ⨁ i, H i) (i : ι) : (n • x) i = n • x i :=
  DFinsupp.nsmul_apply n x i

/-- **`(⨁ H_i)_β = ⨁ (H_i)_β`.** -/
theorem mem_ulmSubgroup_directSum {β : Ordinal.{u}} {x : ⨁ i, H i} :
    x ∈ ulmSubgroup p (⨁ i, H i) β ↔ ∀ i, x i ∈ ulmSubgroup p (H i) β := by
  classical
  induction β using WellFoundedLT.induction generalizing x with
  | ind β ih =>
    rw [mem_ulmSubgroup_iff]
    constructor
    · rintro hx i
      refine mem_ulmSubgroup_iff.2 fun γ hγ => ?_
      obtain ⟨y, hy, rfl⟩ := hx γ hγ
      exact ⟨y i, (ih γ hγ).1 hy i, (directSum_nsmul_apply p y i).symm⟩
    · intro hx γ hγ
      choose z hz hzx using fun i => mem_ulmSubgroup_iff.1 (hx i) γ hγ
      let y : ⨁ i, H i := DFinsupp.mk x.support fun i => z i.1
      have hy : ∀ i, y i = if i ∈ x.support then z i else 0 := fun i => by
        simp only [y, DFinsupp.mk_apply]
        split_ifs <;> rfl
      refine ⟨y, (ih γ hγ).2 fun i => ?_, DirectSum.ext fun i => ?_⟩
      · rw [hy]
        split_ifs
        exacts [hz i, zero_mem _]
      · rw [directSum_nsmul_apply, hy]
        split_ifs with hi
        · exact hzx i
        · rw [DFinsupp.notMem_support_iff.1 hi, smul_zero]

theorem mem_socle_directSum {β : Ordinal.{u}} {x : ⨁ i, H i} :
    x ∈ socle p (⨁ i, H i) β ↔ ∀ i, x i ∈ socle p (H i) β := by
  simp only [mem_socle, mem_ulmSubgroup_directSum, DirectSum.ext_iff, directSum_nsmul_apply,
    DirectSum.zero_apply, forall_and]

theorem ulmSubgroup_directSum_eq_bot_iff {β : Ordinal.{u}} :
    ulmSubgroup p (⨁ i, H i) β = ⊥ ↔ ∀ i, ulmSubgroup p (H i) β = ⊥ := by
  classical
  constructor
  · refine fun h i => eq_bot_iff.2 fun a ha => ?_
    have hof := map_ulmSubgroup_le (p := p) (DirectSum.of H i) β ⟨a, ha, rfl⟩
    rw [h, AddSubgroup.mem_bot] at hof
    exact (AddSubgroup.mem_bot).2 (DirectSum.of_injective i (hof.trans (map_zero _).symm))
  · exact fun h => eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 <| DirectSum.ext fun i => by
      simpa [h i] using mem_ulmSubgroup_directSum.1 hx i

/-! ### Ulm invariants -/

section UlmDim

variable (p) in
/-- The `i`-th coordinate, as a map of socles. -/
def socleComp (β : Ordinal.{u}) (i : ι) : socle p (⨁ i, H i) β →+ socle p (H i) β where
  toFun x := ⟨(x : ⨁ i, H i) i, mem_socle_directSum.1 x.2 i⟩
  map_zero' := Subtype.ext (DirectSum.zero_apply _)
  map_add' _ _ := Subtype.ext (DirectSum.add_apply _ _ _)

/-- The Ulm factor of a coordinate. -/
abbrev UlmQ (p : ℕ) (H : ι → Type u) [∀ i, AddCommGroup (H i)] (β : Ordinal.{u}) (i : ι) :
    Type u :=
  FpQuot p (socle p (H i) β) (socle p (H i) (β + 1))

open scoped Classical in
variable (p) in
/-- `P_β(⨁ H) → ⨁ i, P_β(H i)/P_{β+1}(H i)`, as a function. -/
noncomputable def ulmProjFun (β : Ordinal.{u}) (x : socle p (⨁ i, H i) β) :
    ⨁ i, UlmQ p H β i :=
  DFinsupp.mk (x : ⨁ i, H i).support fun i => FpQuot.mk p _ _ (socleComp p β i.1 x)

theorem ulmProjFun_apply (β : Ordinal.{u}) (x : socle p (⨁ i, H i) β) (i : ι) :
    ulmProjFun p β x i = FpQuot.mk p _ _ (socleComp p β i x) := by
  classical
  unfold ulmProjFun
  rw [DFinsupp.mk_apply]
  split_ifs with hz
  · rfl
  · rw [show socleComp p β i x = 0 from Subtype.ext (DFinsupp.notMem_support_iff.1 hz), map_zero]

variable (p) in
/-- `P_β(⨁ H) → ⨁ i, P_β(H i)/P_{β+1}(H i)`. -/
noncomputable def ulmProj (β : Ordinal.{u}) : socle p (⨁ i, H i) β →+ ⨁ i, UlmQ p H β i where
  toFun := ulmProjFun p β
  map_zero' := DirectSum.ext fun i => by
    rw [ulmProjFun_apply, map_zero, map_zero, DirectSum.zero_apply]
  map_add' x y := DirectSum.ext fun i => by
    rw [DirectSum.add_apply, ulmProjFun_apply, ulmProjFun_apply, ulmProjFun_apply, map_add,
      map_add]

theorem ulmProj_apply (β : Ordinal.{u}) (x : socle p (⨁ i, H i) β) (i : ι) :
    ulmProj p β x i = FpQuot.mk p _ _ (socleComp p β i x) :=
  ulmProjFun_apply β x i

theorem ulmProj_surjective (β : Ordinal.{u}) : Function.Surjective (ulmProj p (H := H) β) := by
  classical
  intro q
  choose a ha using fun i => FpQuot.mk_surjective _ _ (q i)
  let x : ⨁ i, H i := DFinsupp.mk q.support fun i => (a i.1 : H i.1)
  have hx : ∀ i, x i = if i ∈ q.support then (a i : H i) else 0 := fun i => by
    simp only [x, DFinsupp.mk_apply]
    split_ifs <;> rfl
  have hxs : x ∈ socle p (⨁ i, H i) β := mem_socle_directSum.2 fun i => by
    rw [hx]
    split_ifs
    exacts [(a i).2, zero_mem _]
  refine ⟨⟨x, hxs⟩, DirectSum.ext fun i => ?_⟩
  have hc : socleComp p β i ⟨x, hxs⟩ = if i ∈ q.support then a i else 0 := by
    split_ifs with hi <;> exact Subtype.ext (by simp [socleComp, hx, hi])
  rw [ulmProj_apply, hc]
  split_ifs with hi
  · exact ha i
  · rw [map_zero, DFinsupp.notMem_support_iff.1 hi]

theorem ker_ulmProj [Fact p.Prime] (β : Ordinal.{u}) :
    (ulmProj p (H := H) β).ker =
      fpDen p (socle p (⨁ i, H i) β) (socle p (⨁ i, H i) (β + 1)) := by
  ext x
  rw [AddMonoidHom.mem_ker, fpDen_eq_of_mulP_le (mulP_socle_le β _),
    AddSubgroup.mem_addSubgroupOf, mem_socle_directSum, DirectSum.ext_iff]
  refine forall_congr' fun i => ?_
  rw [ulmProj_apply, DirectSum.zero_apply, FpQuot.mk_eq_zero_iff,
    fpDen_eq_of_mulP_le (mulP_socle_le β _), AddSubgroup.mem_addSubgroupOf]
  rfl

/-- **Ulm invariants add over direct sums**: `u_{⨁ H}(β) = Σ_i u_{H i}(β)`. -/
theorem ulmDim_directSum [Fact p.Prime] (β : Ordinal.{u}) :
    ulmDim p (⨁ i, H i) β = Cardinal.sum fun i => ulmDim p (H i) β := by
  let e₁ : FpQuot p (socle p (⨁ i, H i) β) (socle p (⨁ i, H i) (β + 1)) ≃+
      _ ⧸ (ulmProj p (H := H) β).ker :=
    QuotientAddGroup.quotientAddEquivOfEq (ker_ulmProj β).symm
  let e := e₁.trans (QuotientAddGroup.quotientKerEquivOfSurjective _ (ulmProj_surjective β))
  rw [ulmDim, fpDim_eq_rank_of_addEquiv e, rank_directSum]
  rfl

end UlmDim

/-! ### Reducedness and length -/

theorem bddAbove_range_reducedLength :
    BddAbove (Set.range fun i => reducedLength p (H i)) :=
  Ordinal.bddAbove_of_small

theorem ulmSubgroup_directSum_iSup_eq_bot (hR : ∀ i, IsReduced p (H i)) :
    ulmSubgroup p (⨁ i, H i) (⨆ i, reducedLength p (H i)) = ⊥ :=
  ulmSubgroup_directSum_eq_bot_iff.2 fun i => le_bot_iff.1 <|
    (ulmSubgroup_le_of_le (le_ciSup bddAbove_range_reducedLength i)).trans
      (hR i).ulmSubgroup_reducedLength.le

theorem isReduced_directSum (hR : ∀ i, IsReduced p (H i)) : IsReduced p (⨁ i, H i) :=
  isReduced_iff_exists_ulmSubgroup_eq_bot.2 ⟨_, ulmSubgroup_directSum_iSup_eq_bot hR⟩

/-- **The length of a direct sum of reduced groups is the supremum of the lengths.** -/
theorem reducedLength_directSum (hR : ∀ i, IsReduced p (H i)) :
    reducedLength p (⨁ i, H i) = ⨆ i, reducedLength p (H i) := by
  have hG := isReduced_directSum hR
  refine le_antisymm ?_ (ciSup_le' fun i => ?_)
  · exact ulmSubgroup_eq_divisiblePart_iff.1 ((ulmSubgroup_directSum_iSup_eq_bot hR).trans hG.symm)
  · exact ulmSubgroup_eq_divisiblePart_iff.1
      ((ulmSubgroup_directSum_eq_bot_iff.1 hG.ulmSubgroup_reducedLength i).trans (hR i).symm)

/-- **Input (i) of the reduction.** -/
theorem directSumUlm [Fact p.Prime] : DirectSumUlm.{u} p := fun _ _ _ hR =>
  ⟨isReduced_directSum hR, reducedLength_directSum hR, ulmDim_directSum⟩

/-- **`ZippinA` from `TopBlockExistence` alone.** -/
theorem zippinA_of_topBlockExistence' [Fact p.Prime] (hT : TopBlockExistence.{u} p) :
    Targets.ZippinA.{u} p :=
  zippinA_of_topBlockExistence directSumUlm hT

end AbelianPGroups.ZippinA
