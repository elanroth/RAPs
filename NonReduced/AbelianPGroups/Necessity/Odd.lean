/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Characterization.Clauses
import AbelianPGroups.BackForth.Transfer
import AbelianPGroups.Targets.TheoremW

/-!
# Theorem W, part 1, necessity (odd levels `2α + 1`)

[BF, Theorem 3.1], part 1: if `(A, ā) ≤_{2α+1} (B, b̄)` then the clauses
(a), (b*), (c), (d), (e) of Theorem W part 1 hold (`OddClauses p α a b`).

[BF] argues through formula transfer ((T1), (T2)) with Barker's formulas. Here every transfer
is a direct game argument from `BackForth/Transfer.lean` (heights:
`BFRel.tupleComb_mem_ulmSubgroup`, answers inside a level: `BFRel.exists_answer_mem`,
dimensions: `socleDim_eq_of_bfRel`, `ulmDim_eq_of_bfRel`), so no formulas are used.

Orientation (`BackForth/Defs.lean`): in `BFRel γ a b` challenges are played in the right-hand group
`B` and answered in the left-hand group `A`.

Dimension clauses are proved through `natCast_le_fpDim_iff_of_mulP_le` (a natural number `m` is
`≤` a dimension iff there are `m` independent elements) and `Cardinal.le_of_forall_natCast_le`;
dimensions are cardinals and are never subtracted.

## Main results
* `TheoremW.oddNecessity : TheoremW.OddNecessity p` (the target), and `BFRel.oddClauses` (the same
  for one pair; it needs neither `α < ω₁` nor `IsPPrimary`).
* One lemma per clause: `BFRel.oddNec_a`, `BFRel.oddNec_bstar`, `BFRel.oddNec_c`,
  `BFRel.oddNec_d`, `BFRel.oddNec_e`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### The clauses, one lemma each -/

section Clauses

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
  {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}

/-- **Clause (a)** of part 1: `g` extends to an isomorphism `⟨b̄⟩ → ⟨ā⟩`. -/
theorem BFRel.oddNec_a (h : BFRel (2 * α + 1) a b) : QFEquiv a b :=
  h.qfEquiv

/-- Heights at levels `γ < ω α + ω` pass from right to left under `≤_{2α+1}`. -/
theorem BFRel.coe_le_ulmHeight_of_odd (h : BFRel (2 * α + 1) a b) (c : Fin n → ℤ)
    {γ : Ordinal.{u}} (hγ : γ < ω * α + ω)
    (hy : (γ : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c)) :
    (γ : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c) :=
  h.coe_le_ulmHeight le_rfl hγ c hy

/-- Heights at levels `γ < ω α` pass from left to right under `≤_{2α+1}`. -/
theorem BFRel.coe_le_ulmHeight_of_odd_swap (h : BFRel (2 * α + 1) a b) (c : Fin n → ℤ)
    {γ : Ordinal.{u}} (hγ : γ < ω * α)
    (hx : (γ : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c)) :
    (γ : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) := by
  have hδ : γ / ω < α := (lt_mul_iff_div_lt omega0_ne_zero).1 hγ
  exact (h.swap_of_lt (two_mul_add_one_lt_two_mul_add_one hδ)).coe_le_ulmHeight le_rfl
    (lt_omega0_mul_div_add γ) c hx

/-- **Clause (e)** of part 1: `h(b') = h(a') < θ`, or (`h(b') ≥ θ` and `h(a') ≥ min (h(b'), θ+ω)`).
[BF]: "if `h(b) = ∞`, the countably many `φ_{θ+k+1}` transfer one at a time". -/
theorem BFRel.oddNec_e (h : BFRel (2 * α + 1) a b) (c : Fin n → ℤ) :
    (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
        ulmHeight p B (tupleComb b c) < ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
      (((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
        min (ulmHeight p B (tupleComb b c)) ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
          ulmHeight p A (tupleComb a c)) := by
  rcases lt_or_ge (ulmHeight p B (tupleComb b c)) ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})
    with hlt | hge
  · refine Or.inl ⟨?_, hlt⟩
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hβ] at hlt ⊢
    have hβθ : β < ω * α := WithTop.coe_lt_coe.1 hlt
    have hα : α ≠ 0 := by rintro rfl; simp at hβθ
    refine le_antisymm (h.coe_le_ulmHeight_of_odd c (hβθ.trans_le le_self_add) hβ.le) ?_
    by_contra hne
    rw [not_le, coe_lt_ulmHeight_iff, ← coe_le_ulmHeight_iff] at hne
    have := h.coe_le_ulmHeight_of_odd_swap c ((isSuccLimit_omega0_mul hα).add_one_lt hβθ) hne
    rw [← hβ, WithTop.coe_le_coe] at this
    exact (Order.lt_add_one_iff.2 le_rfl : β < β + 1).not_ge this
  · refine Or.inr ⟨hge, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨η, hη⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hη] at hlt
    have h1 : η < ω * α + ω := WithTop.coe_lt_coe.1 (hlt.trans_le (min_le_right _ _))
    have h2 : (η : WithTop Ordinal.{u}) < ulmHeight p B (tupleComb b c) :=
      hlt.trans_le (min_le_left _ _)
    rw [coe_lt_ulmHeight_iff, ← coe_le_ulmHeight_iff] at h2
    have := h.coe_le_ulmHeight_of_odd c
      ((Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0).add_one_lt h1) h2
    rw [← hη, WithTop.coe_le_coe] at this
    exact (Order.lt_add_one_iff.2 le_rfl : η < η + 1).not_ge this

variable [Fact p.Prime]

/-- `β < ω·α` gives `(A, ā) ≤_{2δ+2} (B, b̄)` and `(B, b̄) ≤_{2δ+2} (A, ā)` for `δ = β / ω`. -/
theorem BFRel.bfRel_two_mul_div_add_two (h : BFRel (2 * α + 1) a b) {β : Ordinal.{u}}
    (hβ : β < ω * α) :
    BFRel (2 * (β / ω) + 2) a b ∧ BFRel (2 * (β / ω) + 2) b a := by
  have hle := two_mul_add_two_le ((lt_mul_iff_div_lt omega0_ne_zero).1 hβ)
  exact ⟨h.mono (hle.trans le_self_add),
    h.swap_of_lt (hle.trans_lt (Order.lt_add_one_iff.2 le_rfl))⟩

/-- **Clause (b*)** of part 1: `dim P^A_β = dim P^B_β` for every `β < θ` (new in the non-reduced
case; the formula is the sentence "`dim P_β ≥ m`", of class `< 2α + 1`, transferred both ways). -/
theorem BFRel.oddNec_bstar [Countable A] [Countable B] (h : BFRel (2 * α + 1) a b) (β : Ordinal.{u})
    (hβ : β < ω * α) : socleDim p A β = socleDim p B β :=
  socleDim_eq_of_bfRel (h.bfRel_two_mul_div_add_two hβ).1 (h.bfRel_two_mul_div_add_two hβ).2
    ((two_mul_add_one_lt_two_mul_add_two _).trans' (Order.lt_add_one_iff.2 le_rfl))
    (lt_omega0_mul_div_add β)

/-- **Clause (c)** of part 1: `dim f_β(B) = dim f_β(A)` for every `β < θ`. -/
theorem BFRel.oddNec_c [Countable A] [Countable B] (h : BFRel (2 * α + 1) a b) (β : Ordinal.{u})
    (hβ : β < ω * α) : ulmDim p B β = ulmDim p A β :=
  ulmDim_eq_of_bfRel (h.bfRel_two_mul_div_add_two hβ).1 (h.bfRel_two_mul_div_add_two hβ).2
    (two_mul_add_one_lt_two_mul_add_two _) (lt_omega0_mul_div_add β)

/-- **Clause (d)** of part 1: `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` on the window.
The game form of [BF]'s `ρ̂^m_β(b̄; ū)`: room elements `uᵢ ∈ P^B_β` independent modulo `F`
and kernel elements `w_j = p t_j` (`t_j ∈ B_β`) independent modulo `p(F ∩ B_β)` are challenged
as `ū t̄`; the answers `u'ᵢ`, `t'_j - e_j` (with `g(w_j) = p e_j`, `e_j ∈ E ∩ A_β`) are independent
elements of `P^A_β` modulo `E`. Only cardinals are added. -/
theorem BFRel.oddNec_d [Countable A] [Countable B] (h : BFRel (2 * α + 1) a b) (β : Ordinal.{u})
    (hβ1 : ω * α ≤ β) (hβ2 : β < ω * α + ω) :
    roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β := by
  obtain ⟨k, rfl⟩ := exists_natCast_of_le_of_lt hβ1 hβ2
  refine Cardinal.le_of_forall_natCast_le
    (Cardinal.add_le_aleph0.2 ⟨fpDim_le_aleph0 _ _, fpDim_le_aleph0 _ _⟩) fun m hm => ?_
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := Cardinal.exists_natCast_split hm
  rw [roomDim, natCast_le_fpDim_iff_of_mulP_le (mulP_socle_le _ _)] at h₁
  rw [tupleJumpKerDim, natCast_le_fpDim_iff_of_mulP_le (mulP_tupleJumpKer_le _ _ _)] at h₂
  obtain ⟨u, hu, hu_ind⟩ := h₁
  obtain ⟨w, hw, hw_ind⟩ := h₂
  set β := ω * α + (k : Ordinal.{u}) with hβ
  choose c hcnum hcden hcw using fun j => mem_tupleJumpKer.1 (hw j)
  choose t ht htw using fun j => mem_ulmSubgroup_add_one.1 (AddSubgroup.mem_inf.1 (hcnum j)).2
  choose e he hec using fun j => mem_mulP.1 (hcden j)
  have huβ : ∀ i, u i ∈ ulmSubgroup p B β := fun i => (mem_socle.1 (hu i)).1
  have hup : ∀ i, p • u i = 0 := fun i => (mem_socle.1 (hu i)).2
  obtain ⟨v, hv, hbv⟩ := h.exists_answer_mem le_rfl k (Fin.append u t)
    (Fin.addCases (fun i => by simpa using huβ i) fun j => by simpa using ht j)
  have hq := hbv.qfEquiv
  set u' : Fin m₁ → A := fun i => v (Fin.castAdd m₂ i)
  set t' : Fin m₂ → A := fun j => v (Fin.natAdd m₁ j)
  have hv' : v = Fin.append u' t' := Fin.append_castAdd_natAdd.symm
  rw [hv'] at hq hv
  have hu'p : ∀ i, p • u' i = 0 := fun i => by
    simpa using hq.nsmul_eq_zero_of_append p (Fin.castAdd m₂ i) (by simpa using hup i)
  have ht'p : ∀ j, p • t' j = tupleComb a (c j) := fun j => by
    simpa using hq.nsmul_eq_tupleComb p (Fin.natAdd m₁ j) (c j) (by simpa using htw j)
  have hu'β : ∀ i, u' i ∈ ulmSubgroup p A β := fun i => by simpa using hv (Fin.castAdd m₂ i)
  have ht'β : ∀ j, t' j ∈ ulmSubgroup p A β := fun j => by simpa using hv (Fin.natAdd m₁ j)
  have heE : ∀ j, e j ∈ tupleSpan a := fun j => (AddSubgroup.mem_inf.1 (he j)).1
  have heβ : ∀ j, e j ∈ ulmSubgroup p A β := fun j => (AddSubgroup.mem_inf.1 (he j)).2
  have hwF : ∀ j, w j ∈ tupleSpan b := fun j => hcw j ▸ tupleComb_mem_tupleSpan b (c j)
  -- the room witnesses in `A`
  rw [roomDim, natCast_le_fpDim_iff_of_mulP_le (mulP_socle_le _ _)]
  have hr : ∀ l, Fin.append u' (fun j => t' j - e j) l ∈ socle p A β := Fin.addCases
    (fun i => by rw [Fin.append_left]; exact mem_socle.2 ⟨hu'β i, hu'p i⟩)
    (fun j => by
      rw [Fin.append_right]
      exact mem_socle.2 ⟨sub_mem (ht'β j) (heβ j),
        by rw [smul_sub, ht'p j, hec j, _root_.sub_self]⟩)
  refine ⟨Fin.append u' (fun j => t' j - e j), hr, fun g hg => ?_⟩
  -- independence modulo `E`
  set g₁ : Fin m₁ → ℤ := fun i => g (Fin.castAdd m₂ i)
  set g₂ : Fin m₂ → ℤ := fun j => g (Fin.natAdd m₁ j)
  have hg' : g = Fin.append g₁ g₂ := Fin.append_castAdd_natAdd.symm
  rw [← tupleComb_apply, hg', tupleComb_append, tupleComb_sub_tuple] at hg
  have hYA : tupleComb u' g₁ + tupleComb t' g₂ ∈ tupleSpan a := by
    have := add_mem hg (tupleComb_mem heE g₂)
    rwa [add_assoc, sub_add_cancel] at this
  obtain ⟨c₀, hc₀⟩ := mem_tupleSpan.1 hYA
  have hYB : tupleComb u g₁ + tupleComb t g₂ = tupleComb b c₀ := by
    have := (QFEquiv.append_iff.1 hq (-c₀) (Fin.append g₁ g₂)).2 (by
      rw [map_neg, tupleComb_append, hc₀, neg_add_cancel])
    rw [map_neg, tupleComb_append] at this
    exact (neg_add_eq_zero.1 this).symm
  have hYβ : tupleComb u g₁ + tupleComb t g₂ ∈ ulmSubgroup p B β :=
    add_mem (tupleComb_mem huβ g₁) (tupleComb_mem ht g₂)
  have hpY : p • (tupleComb u g₁ + tupleComb t g₂) = tupleComb w g₂ := by
    rw [smul_add, nsmul_tupleComb, nsmul_tupleComb, funext hup,
      funext fun j => (htw j).trans (hcw j)]
    simp [tupleComb_apply]
  have hg₂ : ∀ j, (p : ℤ) ∣ g₂ j := hw_ind g₂ (by
    rw [← tupleComb_apply, ← hpY]
    exact mem_mulP.2 ⟨_, AddSubgroup.mem_inf.2 ⟨hYB ▸ tupleComb_mem_tupleSpan b c₀, hYβ⟩, rfl⟩)
  choose q hq₂ using hg₂
  have htw' : tupleComb t g₂ = tupleComb w q := by
    simp only [tupleComb_apply, g₂] at hq₂ ⊢
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq₂ j, ← hcw j, ← htw j, mul_comm, mul_smul, natCast_zsmul, smul_comm]
  have hg₁ : ∀ i, (p : ℤ) ∣ g₁ i := hu_ind g₁ (by
    rw [← tupleComb_apply, show tupleComb u g₁ = tupleComb b c₀ - tupleComb w q by
      rw [← hYB, htw', add_sub_cancel_right]]
    exact sub_mem (tupleComb_mem_tupleSpan b c₀) (tupleComb_mem hwF q))
  rw [hg']
  exact Fin.addCases (fun i => by rw [Fin.append_left]; exact hg₁ i)
    (fun j => by rw [Fin.append_right]; exact ⟨q j, hq₂ j⟩)

/-- **Theorem W, part 1, necessity**, for one pair: `(A, ā) ≤_{2α+1} (B, b̄)` gives all the clauses
(a), (b*), (c), (d), (e). No countability of `α` is needed. -/
theorem BFRel.oddClauses (p : ℕ) [Fact p.Prime] [Countable A] [Countable B]
    (h : BFRel (2 * α + 1) a b) : OddClauses p α a b where
  a_iso := h.oddNec_a
  c_ulm := h.oddNec_c
  d_room := h.oddNec_d
  e_height := h.oddNec_e
  bstar_socle := h.oddNec_bstar

end Clauses

namespace TheoremW

/-- **Target `TheoremW.OddNecessity`** ([BF, Theorem 3.1], part 1), proved:
`(A, ā) ≤_{2α+1} (B, b̄)` implies `OddClauses p α a b`. -/
theorem oddNecessity (p : ℕ) [Fact p.Prime] : OddNecessity.{u} p :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.oddClauses p

end TheoremW

end AbelianPGroups
