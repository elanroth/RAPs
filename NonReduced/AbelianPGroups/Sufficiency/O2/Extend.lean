/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.O2.Basic

/-!
# Theorem O2, Step 1: the extended pair from a realization

[M], odd middle case, Step 1, items "extend" and "rado" (the last paragraph); [BF, Theorem 6.2],
case (O2).

Step 1 adjoins to `g : ⟨b̄⟩ → ⟨ā⟩` finitely many elements at once: `z_j ↦ w_j`. This file isolates
the group computation from the linear algebra. A `Realization` records the elements together with
the facts that the linear algebra (`Sufficiency/O2/Step1.lean`) provides: the paper's
representatives `z_j = x_j + b_j` of a reach-compatible basis of `V`, of reach `r_j`, their images
`w_j = z_j' + u_j` (root `z_j'` of `g(p b_j)` corrected by the Rado choice `u_j`), and the
independence statements that come from the basis on the `B` side and from the injectivity of the
Rado realization on the `A` side. From these, `Realization.qfEquiv`, `Realization.respectsI` and
`Realization.cover` give: the extension is an isomorphism, it respects `I(θ, δ)` (the invariant
`⋆` of the paper, with `δ = θ + ω`), and every order-`p` element of `F ∩ B_θ` is now in the domain.

The only computation is `tupleComb_decomp` (in `Tuples/Basic.lean`): a coefficient divisible by
`p` turns `m • z_j` into `m • ∑ c_j • b̄`, because `p • z_j = p • ∑ c_j • b̄`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency.O2

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- Keeping only the coefficients where `P` holds, and `x_j ∈ G_γ` for those, the combination
is in `G_γ`. -/
private theorem tupleComb_ite_mem {G : Type u} [AddCommGroup G] {k : ℕ} (x : Fin k → G)
    (P : Fin k → Prop) [DecidablePred P] {γ : Ordinal.{u}}
    (hx : ∀ j, P j → x j ∈ ulmSubgroup p G γ) (m : Fin k → ℤ) :
    tupleComb x (fun j => if P j then m j else 0) ∈ ulmSubgroup p G γ := by
  rw [tupleComb_apply]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  split_ifs with hj
  · exact AddSubgroup.zsmul_mem _ (hx j hj) _
  · simp

/-- **The data of Step 1.** Elements `z_j ∈ F` (the paper's `x_j + b_j`, of reach `r_j ≥ θ`) and
their images `w_j`, with `p • z_j = p • ∑ c_j • b̄` and `p • w_j = p • ∑ c_j • ā` (so `z_j ↦ w_j`
is compatible with `g` on `p`-multiples), heights `≥ r_j` on both sides, and the three
independence facts that Step 1's linear algebra provides. -/
structure Realization (p : ℕ) (a : Fin n → A) (b : Fin n → B) (F : AddSubgroup B)
    (θ : Ordinal.{u}) where
  /-- The number of adjoined elements. -/
  k : ℕ
  /-- The adjoined elements of `B`. -/
  z : Fin k → B
  /-- Their images in `A`. -/
  w : Fin k → A
  /-- `p • z_j` and `p • w_j` are the same combination `c_j` of `p • b̄` and `p • ā`. -/
  c : Fin k → Fin n → ℤ
  /-- The reaches. -/
  r : Fin k → WithTop Ordinal.{u}
  z_mem : ∀ j, z j ∈ F
  pz : ∀ j, p • z j = p • tupleComb b (c j)
  pw : ∀ j, p • w j = p • tupleComb a (c j)
  r_ge : ∀ j, (θ : WithTop Ordinal.{u}) ≤ r j
  r_le_z : ∀ j, r j ≤ ulmHeight p B (z j)
  r_le_w : ∀ j, r j ≤ ulmHeight p A (w j)
  /-- The classes of the `z_j` modulo `⟨b̄⟩` are independent. -/
  indepB : ∀ m : Fin k → ℤ, tupleComb z m ∈ tupleSpan b → ∀ j, (p : ℤ) ∣ m j
  /-- The filtration: an element of height `≥ β` uses only `z_j` of reach `≥ β`, modulo `p`. -/
  levelB : ∀ (β : Ordinal.{u}) (e : Fin n → ℤ) (m : Fin k → ℤ),
    tupleComb b e + tupleComb z m ∈ ulmSubgroup p B β →
      ∀ j, ¬ ((β : WithTop Ordinal.{u}) ≤ r j) → (p : ℤ) ∣ m j
  /-- The classes of the `w_j` modulo `⟨ā⟩` are independent (injectivity of the Rado choice). -/
  indepA : ∀ m : Fin k → ℤ, tupleComb w m ∈ tupleSpan a → ∀ j, (p : ℤ) ∣ m j
  /-- Every order-`p` element of `F ∩ B_θ` is in `⟨b̄, z̄⟩`. -/
  cover : ∀ y ∈ F, y ∈ ulmSubgroup p B θ → p • y = 0 →
    ∃ (e : Fin n → ℤ) (m : Fin k → ℤ), y = tupleComb b e + tupleComb z m

namespace Realization

variable {a : Fin n → A} {b : Fin n → B} {F : AddSubgroup B} {θ : Ordinal.{u}}
  (R : Realization p a b F θ)

/-- If all coefficients are divisible by `p`, the combinations of `z̄`, `w̄` are the same
combination of `b̄`, `ā`. -/
theorem comb_of_dvd (m : Fin R.k → ℤ) (hm : ∀ j, (p : ℤ) ∣ m j) :
    tupleComb R.z m = tupleComb b (∑ j, m j • R.c j) ∧
      tupleComb R.w m = tupleComb a (∑ j, m j • R.c j) := by
  classical
  have hB := tupleComb_decomp b R.z R.c R.pz (fun _ => False) m (fun j _ => hm j)
  have hA := tupleComb_decomp a R.w R.c R.pw (fun _ => False) m (fun j _ => hm j)
  simp only [ite_false] at hB hA
  rw [show (fun _ : Fin R.k => (0 : ℤ)) = 0 from rfl, map_zero, add_zero] at hB hA
  exact ⟨hB, hA⟩

/-- **The extension is an isomorphism** ([M], Step 1, last paragraph of item "rado"). -/
theorem qfEquiv (hab : QFEquiv a b) :
    QFEquiv (Fin.append a R.w) (Fin.append b R.z) := by
  intro c
  rw [tupleComb_append', tupleComb_append']
  set e := fun i => c (Fin.castAdd R.k i)
  set m := fun j => c (Fin.natAdd n j)
  constructor
  · intro h
    have hw : tupleComb R.w m ∈ tupleSpan a := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact AddSubgroup.neg_mem _ (tupleComb_mem_tupleSpan a e)
    obtain ⟨hB, hA⟩ := R.comb_of_dvd m (R.indepA m hw)
    rw [hA, ← map_add] at h
    rw [hB, ← map_add]
    exact (hab _).1 h
  · intro h
    have hz : tupleComb R.z m ∈ tupleSpan b := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact AddSubgroup.neg_mem _ (tupleComb_mem_tupleSpan b e)
    obtain ⟨hB, hA⟩ := R.comb_of_dvd m (R.indepB m hz)
    rw [hB, ← map_add] at h
    rw [hA, ← map_add]
    exact (hab _).2 h

/-- The adjoined elements have height `≥ θ`, so the extension is height preserving below `θ`
([M], Step 1, item "extend", first half). -/
theorem htPresBelow (hpres : HtPresBelow p a b θ) :
    HtPresBelow p (Fin.append a R.w) (Fin.append b R.z) θ := by
  intro c
  rw [tupleComb_append', tupleComb_append']
  have hz : (θ : WithTop Ordinal.{u}) ≤
      ulmHeight p B (tupleComb R.z fun j => c (Fin.natAdd n j)) := by
    rw [tupleComb_apply]
    exact le_ulmHeight_sum _ _ fun j _ =>
      ((R.r_ge j).trans (R.r_le_z j)).trans (ulmHeight_le_ulmHeight_zsmul _ _)
  have hw : (θ : WithTop Ordinal.{u}) ≤
      ulmHeight p A (tupleComb R.w fun j => c (Fin.natAdd n j)) := by
    rw [tupleComb_apply]
    exact le_ulmHeight_sum _ _ fun j _ =>
      ((R.r_ge j).trans (R.r_le_w j)).trans (ulmHeight_le_ulmHeight_zsmul _ _)
  rw [min_ulmHeight_add_of_le hz, min_ulmHeight_add_of_le hw]
  exact hpres _

/-- **The extension is height nondecreasing below `δ`** ([M], Step 1, item "extend", second
half). Above `λ_A` every level of `A` is `D_A` (Fact T), so a level `γ` is read
at `γ' = min γ λ_A`; there only the `z_j` of reach `≥ γ'` occur (`levelB`), the others are
absorbed into `⟨b̄⟩` (`tupleComb_decomp`), and `g` itself is nondecreasing. -/
theorem htNondecBelow {δ : Ordinal.{u}} (hnd : HtNondecBelow p a b δ) :
    HtNondecBelow p (Fin.append a R.w) (Fin.append b R.z) δ := by
  classical
  rw [htNondecBelow_iff_forall_mem] at hnd ⊢
  intro γ hγ c hc
  rw [tupleComb_append'] at hc ⊢
  set e := fun i => c (Fin.castAdd R.k i)
  set m := fun j => c (Fin.natAdd n j)
  set γ' := min γ (reducedLength p A) with hγ'def
  have hγ'γ : γ' ≤ γ := min_le_left _ _
  have hc' : tupleComb b e + tupleComb R.z m ∈ ulmSubgroup p B γ' :=
    ulmSubgroup_antitone hγ'γ hc
  let P : Fin R.k → Prop := fun j => (γ' : WithTop Ordinal.{u}) ≤ R.r j
  have hdvd : ∀ j, ¬ P j → (p : ℤ) ∣ m j := R.levelB γ' e m hc'
  have hB := tupleComb_decomp b R.z R.c R.pz P m hdvd
  have hA := tupleComb_decomp a R.w R.c R.pw P m hdvd
  set ê := ∑ j, if P j then 0 else m j • R.c j
  have hzγ := tupleComb_ite_mem R.z P (fun j hj => coe_le_ulmHeight_iff.1 (hj.trans (R.r_le_z j))) m
  have hwγ := tupleComb_ite_mem R.w P (fun j hj => coe_le_ulmHeight_iff.1 (hj.trans (R.r_le_w j))) m
  have hb' : tupleComb b (e + ê) ∈ ulmSubgroup p B γ' := by
    rw [hB, ← add_assoc, ← map_add] at hc'
    simpa using AddSubgroup.sub_mem _ hc' hzγ
  have ha' : tupleComb a (e + ê) ∈ ulmSubgroup p A γ' := hnd γ' (hγ'γ.trans hγ) _ hb'
  have hres : tupleComb a e + tupleComb R.w m ∈ ulmSubgroup p A γ' := by
    rw [hA, ← add_assoc, ← map_add]
    exact AddSubgroup.add_mem _ ha' hwγ
  rcases le_total γ (reducedLength p A) with hle | hle
  · rwa [hγ'def, min_eq_left hle] at hres
  · rw [hγ'def, min_eq_right hle, ulmSubgroup_reducedLength] at hres
    exact divisiblePart_le_ulmSubgroup γ hres

/-- The extension respects `I(θ, δ)` ([M], Step 1, item "extend": "`g_1` satisfies `⋆`"). -/
theorem respectsI {δ : Ordinal.{u}} (hR : RespectsI p a b θ δ) :
    RespectsI p (Fin.append a R.w) (Fin.append b R.z) θ δ :=
  ⟨R.htPresBelow hR.1, R.htNondecBelow hR.2⟩

/-- Every order-`p` element of `F ∩ B_θ` lies in the new domain. -/
theorem cover_mem {y : B} (hyF : y ∈ F) (hyθ : y ∈ ulmSubgroup p B θ) (hy : p • y = 0) :
    y ∈ tupleSpan (Fin.append b R.z) := by
  obtain ⟨e, m, rfl⟩ := R.cover y hyF hyθ hy
  rw [← tupleComb_append]
  exact tupleComb_mem_tupleSpan _ _

/-- The new domain stays inside `F`. -/
theorem tupleSpan_le (hbF : tupleSpan b ≤ F) : tupleSpan (Fin.append b R.z) ≤ F :=
  tupleSpan_le_iff.2 fun i => Fin.addCases (fun i => by simpa using hbF (mem_tupleSpan_self b i))
    (fun j => by simpa using R.z_mem j) i

end Realization

end AbelianPGroups.Sufficiency.O2
