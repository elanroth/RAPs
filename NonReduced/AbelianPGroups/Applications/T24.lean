/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.Remaining.Realizability

/-!
# Stabilisation of the back-and-forth relations (graded Ulm theorem)

If one of two countable `p`-groups has reduced length below `θ = ω * (δ + 1)`, then the
back-and-forth relation at level `2 (δ + 1) + 1` (or any higher level) between tuples `ā` of `A`
and `b̄` of `B` already gives an isomorphism `B ≃+ A` carrying `b̄` to `ā`.

## Main results
* `exists_addEquiv_of_bfRel_of_reducedLength_lt` : the stabilisation theorem.
* `exists_addEquiv_of_bfRel_of_reducedLength_lt'` : the same with the length bound on `B`.
* `exists_bfRel_even_not_addEquiv` : sharpness (with `d = 0`): for every `δ < ω₁` there are
  countable reduced `A ≇ B` of length `ω * δ + 2` with `A ≤_{2δ+2} B` (empty tuples), and then
  `A ≤_{2(δ+1)+1} B` fails.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T24

variable {p : ℕ} [Fact p.Prime]

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
  [Countable A] [Countable B]

/-- Auxiliary: from the odd clauses at `α ≥ 1` and `λ_B < ω * α`, the isomorphism case. -/
theorem exists_addEquiv_of_oddClauses_of_reducedLength_lt_right {α : Ordinal.{u}}
    (hα : α < ω₁) {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : OddClauses p α a b)
    (hlB : reducedLength p B < ω * α) : ∃ Ψ : B ≃+ A, ∀ i, Ψ (b i) = a i := by
  have h1 : 1 ≤ α := Order.one_le_iff_pos.2 <| pos_iff_ne_zero.2 fun h => by simp [h] at hlB
  exact (Unconditional.isoCase p α hα h1 hlB a b h.a_iso h.bstar_socle h.c_ulm
    (Or.inl h.e_height)).1

/-- **Stabilisation, length bound on `B`.** Let `A`, `B` be countable `p`-groups,
`ā`, `b̄` `n`-tuples, `δ` an ordinal with `δ + 1 < ω₁`, and suppose the reduced length of `B` is
below `ω * (δ + 1)`. If `(A, ā) ≤_γ (B, b̄)` for some `γ ≥ 2 (δ + 1) + 1`, then there is an
isomorphism `Ψ : B ≃+ A` with `Ψ (b i) = a i` for every `i`. -/
theorem exists_addEquiv_of_bfRel_of_reducedLength_lt' {δ γ : Ordinal.{u}} (hδ : δ + 1 < ω₁)
    (hlB : reducedLength p B < ω * (δ + 1)) (hγ : 2 * (δ + 1) + 1 ≤ γ) {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b) :
    ∃ Ψ : B ≃+ A, ∀ i, Ψ (b i) = a i :=
  exists_addEquiv_of_oddClauses_of_reducedLength_lt_right hδ
    ((TheoremW.oddPart p (δ + 1) hδ a b).1 (h.mono hγ)) hlB

/-- **Stabilisation.** Let `A`, `B` be countable `p`-groups, `ā`, `b̄` `n`-tuples, `δ`
an ordinal with `δ + 1 < ω₁`, and suppose the reduced length of `A` or of `B` is below
`θ = ω * (δ + 1)`. If `(A, ā) ≤_γ (B, b̄)` for some `γ ≥ 2 (δ + 1) + 1` (`BFRel γ a b`), then
there is an isomorphism `Ψ : B ≃+ A` with `Ψ (b i) = a i` for every `i`: the back-and-forth
relation has stabilised to isomorphism of pairs. When the bound is on `A`, [BF, Lemma 4.2]
(clause (c) of the odd clauses) moves it to `B`. -/
theorem exists_addEquiv_of_bfRel_of_reducedLength_lt {δ γ : Ordinal.{u}} (hδ : δ + 1 < ω₁)
    (hl : reducedLength p A < ω * (δ + 1) ∨ reducedLength p B < ω * (δ + 1))
    (hγ : 2 * (δ + 1) + 1 ≤ γ) {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b) :
    ∃ Ψ : B ≃+ A, ∀ i, Ψ (b i) = a i := by
  have hc : OddClauses p (δ + 1) a b :=
    (TheoremW.oddPart p (δ + 1) hδ a b).1 (h.mono hγ)
  exact exists_addEquiv_of_oddClauses_of_reducedLength_lt_right hδ hc
    (hl.elim ((Unconditional.lemmaShort p (δ + 1) hδ hc.c_ulm).1).1 id)

/-! ### Sharpness (`d = 0`) -/

section Sharpness

/-- The Ulm function of the model groups: `1` below `θ = ω * δ`, `a` at `θ`, `ℵ₀` at `θ + 1`,
`0` from `θ + 2` on. -/
noncomputable def modelFun (δ : Ordinal.{u}) (a : Cardinal.{u}) (β : Ordinal.{u}) :
    Cardinal.{u} := by
  classical
  exact if β < ω * δ then 1 else if β = ω * δ then a else if β = ω * δ + 1 then ℵ₀ else 0

theorem modelFun_of_lt {δ β : Ordinal.{u}} (a : Cardinal.{u}) (h : β < ω * δ) :
    modelFun δ a β = 1 := by
  simp [modelFun, h]

theorem modelFun_self (δ : Ordinal.{u}) (a : Cardinal.{u}) : modelFun δ a (ω * δ) = a := by
  simp [modelFun]

theorem modelFun_add_one (δ : Ordinal.{u}) (a : Cardinal.{u}) :
    modelFun δ a (ω * δ + 1) = ℵ₀ := by
  have hne : ω * δ + 1 ≠ ω * δ := (Order.lt_add_one_iff.2 le_rfl).ne'
  have hlt : ¬ ω * δ + 1 < ω * δ := not_lt.2 (le_self_add)
  simp [modelFun, hne, hlt]

/-- `ω * δ + 2 = (ω * δ + 1) + 1`. -/
theorem omega0_mul_add_two (δ : Ordinal.{u}) :
    ω * δ + ((2 : ℕ) : Ordinal.{u}) = (ω * δ + 1) + 1 := by
  rw [add_assoc]; norm_num

theorem modelFun_of_ge {δ β : Ordinal.{u}} (a : Cardinal.{u})
    (h : ω * δ + ((2 : ℕ) : Ordinal.{u}) ≤ β) : modelFun δ a β = 0 := by
  rw [omega0_mul_add_two] at h
  have h1 : ω * δ + 1 < β := Order.add_one_le_iff.1 h
  have h0 : ω * δ < β := (Order.lt_add_one_iff.2 le_rfl).trans h1
  simp [modelFun, not_lt.2 h0.le, h0.ne', h1.ne']

theorem modelFun_le_aleph0 (δ : Ordinal.{u}) {a : Cardinal.{u}} (ha : a ≤ ℵ₀) (β : Ordinal.{u}) :
    modelFun δ a β ≤ ℵ₀ := by
  unfold modelFun
  split_ifs <;> simp [ha, Cardinal.one_le_aleph0]

/-- **The model groups** (Zippin's existence theorem `Classical.zippinA`): for countable `δ` and
`a ≤ ℵ₀`, a countable reduced `p`-group of length `ω * δ + 2` whose Ulm function is
`modelFun δ a`. -/
theorem exists_model {δ : Ordinal.{u}} (hδ : δ < ω₁) {a : Cardinal.{u}} (ha : a ≤ ℵ₀) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : IsPPrimary p G) (_ : Countable G),
      IsReduced p G ∧ reducedLength p G = ω * δ + ((2 : ℕ) : Ordinal.{u}) ∧
        ∀ β, ulmDim p G β = modelFun δ a β := by
  have hδc : δ.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 hδ)
  refine Classical.zippinA (p := p) (ω * δ + ((2 : ℕ) : Ordinal.{u})) (modelFun δ a)
    (ReducedScott.omega0_mul_add_lt_omega_one hδc 2) (modelFun_le_aleph0 δ ha)
    (fun β hβ => modelFun_of_ge a hβ) (fun β hβ => ?_) (fun ε hε => ?_)
  · have hβ' := ReducedScott.add_omega0_le_of_le_add hβ
    have hall : ∀ i : ℕ, modelFun δ a (β + i) = 1 := fun i =>
      modelFun_of_lt a (((add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 i)).trans_le hβ')
    simpa [hall] using Set.infinite_univ
  · rw [omega0_mul_add_two, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one ε] at hε
    rw [← Order.succ_injective hε, modelFun_add_one]
    exact Cardinal.aleph0_ne_zero

/-- The socle dimensions of a model group: `ℵ₀` up to `θ + 1`, `0` from `θ + 2` on. -/
theorem socleDim_model {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]
    {δ : Ordinal.{u}} {a : Cardinal.{u}} (hR : IsReduced p G)
    (hl : reducedLength p G = ω * δ + ((2 : ℕ) : Ordinal.{u}))
    (hu : ∀ β, ulmDim p G β = modelFun δ a β) (β : Ordinal.{u}) :
    socleDim p G β = if β ≤ ω * δ + 1 then ℵ₀ else 0 := by
  split_ifs with h
  · refine le_antisymm (socleDim_le_aleph0 β) ?_
    calc ℵ₀ = ulmDim p G (ω * δ + 1) := by rw [hu, modelFun_add_one]
      _ ≤ socleDim p G (ω * δ + 1) := ulmDim_le_socleDim _
      _ ≤ socleDim p G β := socleDim_antitone h
  · have h2 : reducedLength p G ≤ β := by
      rw [hl, omega0_mul_add_two]
      exact Order.add_one_le_of_lt (not_le.1 h)
    rw [socleDim_of_reducedLength_le h2, divisibleRank_eq_zero_of_isReduced hR]

/-- **Sharpness of the stabilisation level (`d = 0`).** For every countable ordinal
`δ` there are countable reduced `p`-groups `A`, `B`, both of reduced length `ω * δ + 2`, such that
`A ≤_{2δ+2} B` (the back-and-forth relation between the empty tuples), `A` and `B` are not
isomorphic, and consequently `A ≤_{2(δ+1)+1} B` fails. So the level `2(δ+1)+1 = 2δ+3` of
`exists_addEquiv_of_bfRel_of_reducedLength_lt` cannot be lowered to `2δ+2`, even with empty
tuples. `A` has Ulm function `1` below `ω * δ`, `1` at `ω * δ`, `ℵ₀` at `ω * δ + 1`; `B` the same
with `0` at `ω * δ`. -/
theorem exists_bfRel_even_not_addEquiv {δ : Ordinal.{u}} (hδ : δ < ω₁) :
    ∃ (A B : Type u) (_ : AddCommGroup A) (_ : AddCommGroup B) (_ : IsPPrimary p A)
      (_ : IsPPrimary p B) (_ : Countable A) (_ : Countable B),
      IsReduced p A ∧ IsReduced p B ∧
      reducedLength p A = ω * δ + ((2 : ℕ) : Ordinal.{u}) ∧
      reducedLength p B = ω * δ + ((2 : ℕ) : Ordinal.{u}) ∧
      BFRel (2 * δ + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
      IsEmpty (A ≃+ B) ∧
      ¬ BFRel (2 * (δ + 1) + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  obtain ⟨A, _, _, _, hRA, hlA, huA⟩ :=
    exists_model (p := p) hδ (a := 1) Cardinal.one_lt_aleph0.le
  obtain ⟨B, _, _, _, hRB, hlB, huB⟩ := exists_model (p := p) hδ (a := 0) zero_le
  have hS : ∀ β, socleDim p A β = socleDim p B β := fun β => by
    rw [socleDim_model hRA hlA huA, socleDim_model hRB hlB huB]
  have hle : ∀ β, modelFun δ 0 β ≤ modelFun δ 1 β := fun β => by
    unfold modelFun
    split_ifs <;> simp
  have hC : CEvenClauses p A B δ :=
    { a_ulm := fun β hβ => by rw [huA, huB, modelFun_of_lt _ hβ, modelFun_of_lt _ hβ]
      c_socle := fun β _ => hS β
      b2_ulm := fun β _ _ => by rw [huA, huB]; exact hle β
      b2_socle := fun β _ _ => (hS β).symm }
  have hbf := (TheoremC.evenPart p δ hδ).2 hC
  have hne : IsEmpty (A ≃+ B) := ⟨fun e => by
    have := ulmDim_map_equiv e (ω * δ) (p := p)
    rw [huA, huB, modelFun_self, modelFun_self] at this
    exact one_ne_zero this⟩
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hRA, hRB, hlA, hlB, hbf, hne, fun h => ?_⟩
  have hδ1 : δ + 1 < ω₁ := by
    rw [← Order.succ_eq_add_one]
    exact (Cardinal.isSuccLimit_omega 1).succ_lt hδ
  have hlt : reducedLength p A < ω * (δ + 1) := by
    rw [hlA, mul_add_one]
    exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 2)
  obtain ⟨Ψ, -⟩ := exists_addEquiv_of_bfRel_of_reducedLength_lt hδ1 (Or.inl hlt) le_rfl h
  exact hne.false Ψ.symm

end Sharpness

end AbelianPGroups.Applications.T24
