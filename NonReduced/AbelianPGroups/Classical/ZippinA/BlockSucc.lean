/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.BlockReal

/-!
# Zippin's existence theorem: the successor step

`blockReal_succ` : if every block with top `≤ δ` is realized (`BlockReal`, every order of the
top), then so is every block `(δ + 1, m, S)`.

Construction. Decompose `(δ + 1, f)` with `f = 1_S + 1_{δ}` (an admissible sequence, `f(δ) ≥ 1`)
into top blocks (`exists_topBlock_decomposition`); one of them, `i₁`, has top `δ`. Take
`K` realizing `(δ, m + 1, S i₁)` (top `⟨s⟩` of order `p^(m+2)`, so `u_K(δ) = 0`), the top-block
groups `H i` of the other blocks, and `G = K × ⨁_{i ≠ i₁} H i`. Then `G_{δ+1} = ⟨(p s, 0)⟩` has
order `p^(m+1)`, and below `δ + 1` the invariants count the blocks, minus the top of `i₁` at
`δ`: `u_G = f - 1_{δ} = 1_S`.
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The successor step.** -/
theorem blockReal_succ {δ : Ordinal.{u}} (hδ : δ + 1 < ω₁)
    (ih : ∀ t ≤ δ, ∀ (m : ℕ) (S : Set Ordinal.{u}), IsTopBlock t S → BlockReal p t m S)
    (m : ℕ) (S : Set Ordinal.{u}) (hS : IsTopBlock (δ + 1) S) : BlockReal p (δ + 1) m S := by
  classical
  let f : Ordinal.{u} → Cardinal.{u} := fun γ =>
    (if γ ∈ S then 1 else 0) + (if γ = δ then 1 else 0)
  have hite : ∀ (P : Prop) [Decidable P], (if P then (1 : Cardinal.{u}) else 0) < ℵ₀ := by
    intro P _
    split_ifs
    exacts [one_lt_aleph0, aleph0_pos]
  have hf : Admissible (δ + 1) f :=
    { lt_omega_one := hδ
      le_aleph0 := fun γ => (add_lt_aleph0 (hite _) (hite _)).le
      eq_zero := fun γ hγ => by
        have h1 : γ ∉ S := fun h => (not_lt.2 hγ) (hS.1 h)
        have h2 : γ ≠ δ := by
          rintro rfl
          exact (not_lt.2 hγ) (Order.lt_add_one_iff.2 le_rfl)
        simp [f, h1, h2]
      infinite := fun γ hγ => (hS.2 γ hγ).mono fun j hj => by
        simp only [Set.mem_ofPred_eq] at hj ⊢
        simp [f, hj]
      ne_zero := fun δ' hδ' => by
        have : δ' = δ := Order.succ_injective (by simpa [Order.succ_eq_add_one] using hδ'.symm)
        subst this
        simp [f] }
  obtain ⟨ι, hι, t, S', htl, hS', hcount, -⟩ := exists_topBlock_decomposition hf
  have htle : ∀ i, t i ≤ δ := fun i => Order.lt_add_one_iff.1 (htl i)
  -- a block with top `δ`
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, t i₁ = δ := by
    have h : #{i // δ ∈ insert (t i) (S' i)} ≠ 0 := by
      rw [hcount]
      simp [f]
    obtain ⟨⟨i₁, h | h⟩⟩ := Cardinal.mk_ne_zero_iff.1 h
    · exact ⟨i₁, h.symm⟩
    · exact absurd ((hS' i₁).1 h) (not_lt.2 (htle i₁))
  -- the main piece
  obtain ⟨K, iK, iKP, iKC, s, hKs, hK1, hK0, hKu⟩ :=
    ih δ le_rfl (m + 1) (S' i₁) (hi₁ ▸ hS' i₁)
  -- the other blocks
  have hrest : ∀ i : ↥({i₁} : Set ι)ᶜ, ∃ (H : Type u) (_ : AddCommGroup H)
      (_ : IsPPrimary p H) (_ : Countable H), IsReduced p H ∧ reducedLength p H = t i + 1 ∧
        ∀ γ, ulmDim p H γ = if γ ∈ insert (t i) (S' i) then 1 else 0 :=
    fun i => topBlock_of_blockReal (ih (t i) (htle i) 0 (S' i) (hS' i)) (hS' i).1
  choose H iH iHP iHC hHR hHlen hHu using hrest
  obtain ⟨hR0, hRu⟩ := directSum_topBlocks (p := p) H (fun i => t i) (fun i => S' i)
    (μ := δ + 1) hHR hHlen hHu fun i => Order.add_one_le_of_lt (htl i)
  have hC : Countable (K × ⨁ i, H i) := inferInstanceAs (Countable (K × Π₀ i, H i))
  refine ⟨K × ⨁ i, H i, inferInstance, inferInstance, hC, (p • s, 0), ?_, ?_, ?_,
    fun γ hγ => ?_⟩
  · exact ulmSubgroup_prod_of_zmultiples (ulmSubgroup_add_one_of_zmultiples hKs) hR0
  · rw [Prod.smul_mk, smul_zero, smul_smul, ← pow_succ, hK1, Prod.mk_zero_zero]
  · rw [Prod.smul_mk, smul_zero, smul_smul, ← pow_succ, Ne, Prod.mk_eq_zero, not_and_or]
    exact Or.inl hK0
  · -- the invariants below `δ + 1`
    have hγδ : γ ≤ δ := Order.lt_add_one_iff.1 hγ
    have hK' : ulmDim p K γ + (if γ = δ then 1 else 0) =
        #{i : ({i₁} : Set ι) // γ ∈ insert (t i) (S' i)} := by
      rw [mk_singleton_subtype i₁ (fun i => γ ∈ insert (t i) (S' i)), hi₁]
      rcases hγδ.lt_or_eq with hlt | rfl
      · rw [hKu γ hlt]
        simp [hlt.ne]
      · rw [ulmDim_eq_zero_of_zmultiples hKs hK1 hK0]
        simp
    have h := hcount γ
    rw [mk_subtype_eq_add _ ({i₁} : Set ι), ← hK'] at h
    rw [ulmDim_prod_eq, hRu]
    exact add_right_cancel_of_lt_aleph0 (hite (γ = δ)) (by rwa [add_right_comm])

end AbelianPGroups.ZippinA
