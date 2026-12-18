/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.BlockReal

/-!
# Zippin's existence theorem: the limit step

`blockReal_limit` : for a countable limit `l`, if every block with top `< l` is realized
(`BlockReal`, every order of the top), then so is every block `(l, m, S)`.

Construction. Decompose `(l, 1_S)` (admissible since `S` is a top block below the limit `l`) into
top blocks `(t i, S i)` (`exists_topBlock_decomposition`); the tops are cofinal in `l`. Choose
`e : ℕ → ι` with `t ∘ e` strictly increasing and cofinal (`exists_cofinal_seq`). For each `n`
take `K n` realizing `(t (e n), m + 1, S (e n))`, with top `⟨s n⟩` of order `p^(m+2)`, and
amalgamate the elements `y n = p s n` (height `t (e n) + 1`, order `p^(m+1)`): the amalgam has
top `⟨t⟩` of order `p^(m+1)` at `l` (`ulmSubgroup_amalg_top`), and below `l` the invariants of
`⨁ n, K n / ⟨y n⟩` (`ulmDim_amalg_eq_sum`), which are `Σ_n 1_{insert (t (e n)) (S (e n))}`
(`ulmDim_quot_of_blockReal`). The blocks not in the sequence are added as a direct summand of
top-block groups, which vanishes at `l`. The invariants then count all the blocks: `1_S`.
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ}

/-- **A cofinal sequence of tops.** If `t : ι → Ordinal` (`ι` countable) takes values below the
limit `l` and is unbounded in `l`, then some `e : ℕ → ι` makes `t ∘ e` strictly increasing and
unbounded in `l`. -/
theorem exists_cofinal_seq {ι : Type u} [Countable ι] {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (t : ι → Ordinal.{u}) (ht : ∀ i, t i < l)
    (hgt : ∀ ε < l, ∃ i, ε < t i) :
    ∃ e : ℕ → ι, StrictMono (t ∘ e) ∧ ∀ ε < l, ∃ n, ε < t (e n) := by
  obtain ⟨i₀, -⟩ := hgt 0 hl.bot_lt
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  have hgt' := hgt
  choose nxt hnxt using hgt'
  let e : ℕ → ι := fun n => Nat.rec (g 0)
    (fun k i => nxt (max (t i) (t (g (k + 1)))) (max_lt (ht i) (ht _))) n
  have he : ∀ k, e (k + 1) = nxt (max (t (e k)) (t (g (k + 1))))
      (max_lt (ht (e k)) (ht _)) := fun k => rfl
  have hstep : ∀ k, t (e k) < t (e (k + 1)) ∧ t (g (k + 1)) < t (e (k + 1)) := by
    intro k
    have h := hnxt _ (max_lt (ht (e k)) (ht (g (k + 1))))
    rw [← he] at h
    exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
  have hge : ∀ n, t (g n) ≤ t (e n) := by
    rintro (_ | k)
    · exact le_rfl
    · exact (hstep k).2.le
  refine ⟨e, strictMono_nat_of_lt_succ fun k => (hstep k).1, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hgt ε hε
  obtain ⟨n, rfl⟩ := hg i
  exact ⟨n, hi.trans_le (hge n)⟩

variable [hp : Fact p.Prime]

/-- **The limit step.** -/
theorem blockReal_limit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (hlω : l < ω₁)
    (ih : ∀ t < l, ∀ (m : ℕ) (S : Set Ordinal.{u}), IsTopBlock t S → BlockReal p t m S)
    (m : ℕ) (S : Set Ordinal.{u}) (hS : IsTopBlock l S) : BlockReal p l m S := by
  classical
  let f : Ordinal.{u} → Cardinal.{u} := fun γ => if γ ∈ S then 1 else 0
  have hf : Admissible l f :=
    { lt_omega_one := hlω
      le_aleph0 := fun γ => by
        simp only [f]
        split_ifs
        exacts [one_le_aleph0, aleph0_pos.le]
      eq_zero := fun γ hγ => by
        have h1 : γ ∉ S := fun h => (not_lt.2 hγ) (hS.1 h)
        simp [f, h1]
      infinite := fun γ hγ => (hS.2 γ hγ).mono fun j hj => by
        simp only [Set.mem_ofPred_eq] at hj ⊢
        simp [f, hj]
      ne_zero := fun δ hδ => (hl.succ_ne δ (by rw [Order.succ_eq_add_one, hδ])).elim }
  obtain ⟨ι, hι, t, S', htl, hS', hcount, hsup⟩ := exists_topBlock_decomposition hf
  -- the tops are cofinal
  have hgt : ∀ ε < l, ∃ i, ε < t i := by
    intro ε hε
    have h : ε + 1 < ⨆ i, (t i + 1) := hsup ▸ hl.add_one_lt hε
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 h
    exact ⟨i, Order.add_one_le_iff.1 (Order.lt_add_one_iff.1 hi)⟩
  obtain ⟨e, he, hecof⟩ := exists_cofinal_seq hl t htl hgt
  have heinj : Function.Injective e := he.injective.of_comp
  -- the pieces of the amalgam
  have hpiece : ∀ n, BlockReal p (t (e n)) (m + 1) (S' (e n)) :=
    fun n => ih _ (htl _) _ _ (hS' _)
  choose K iK iKP iKC s hKs hK1 hK0 hKu using hpiece
  let y : ∀ n, K n := fun n => p • s n
  let β : ℕ → Ordinal.{u} := fun n => t (e n) + 1
  have hβl : ∀ n, β n < l := fun n => hl.add_one_lt (htl _)
  have hKβ : ∀ n, ulmSubgroup p (K n) (β n) = AddSubgroup.zmultiples (y n) :=
    fun n => ulmSubgroup_add_one_of_zmultiples (hKs n)
  have hyβ : ∀ n, y n ∈ ulmSubgroup p (K n) (β n) := fun n => by
    rw [hKβ n]; exact AddSubgroup.mem_zmultiples _
  have hcyc : ∀ n, ulmSubgroup p (K n) (β n) ≤ AddSubgroup.zmultiples (y n) :=
    fun n => (hKβ n).le
  have hfin : ∀ ε < l, {n | β n < ε}.Finite := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hecof ε hε
    refine (Set.finite_lt_nat n₀).subset fun n hn => ?_
    by_contra hle
    have h1 : t (e n₀) ≤ t (e n) := he.monotone (not_lt.1 hle)
    exact (not_lt.2 ((hn₀.trans_le h1).le.trans le_self_add)) hn
  have htop := ulmSubgroup_amalg_top y hl β hβl hyβ hcyc hfin
  -- the blocks outside the sequence
  have hrest : ∀ i : ↥(Set.range e)ᶜ, ∃ (H : Type u) (_ : AddCommGroup H)
      (_ : IsPPrimary p H) (_ : Countable H), IsReduced p H ∧ reducedLength p H = t i + 1 ∧
        ∀ γ, ulmDim p H γ = if γ ∈ insert (t i) (S' i) then 1 else 0 :=
    fun i => topBlock_of_blockReal (ih (t i) (htl i) 0 (S' i) (hS' i)) (hS' i).1
  choose H iH iHP iHC hHR hHlen hHu using hrest
  obtain ⟨hR0, hRu⟩ := directSum_topBlocks (p := p) H (fun i => t i) (fun i => S' i)
    (μ := l) hHR hHlen hHu fun i => Order.add_one_le_of_lt (htl i)
  have hCA : Countable (Amalg y) := by
    have : Countable (⨁ n, K n) := inferInstanceAs (Countable (Π₀ n, K n))
    exact (amalgMk_surjective y).countable
  have hC : Countable (Amalg y × ⨁ i, H i) :=
    @instCountableProd _ _ hCA (inferInstanceAs (Countable (Π₀ i, H i)))
  refine ⟨Amalg y × ⨁ i, H i, inferInstance, inferInstance, hC, (amalgTop y, 0), ?_, ?_, ?_,
    fun γ hγ => ?_⟩
  · exact ulmSubgroup_prod_of_zmultiples htop hR0
  · have h0 : p ^ (m + 1) • y 0 = 0 := by
      simp only [y]
      rw [smul_smul, ← pow_succ, hK1]
    rw [Prod.smul_mk, smul_zero, pow_nsmul_amalgTop_eq_zero y h0, Prod.mk_zero_zero]
  · rw [Prod.smul_mk, smul_zero, Ne, Prod.mk_eq_zero, not_and_or]
    exact Or.inl (pow_nsmul_amalgTop_ne_zero y fun n z =>
      zsmul_nsmul_eq_zero_iff (hK1 n) (hK0 n) z)
  · -- the invariants below `l`
    rw [ulmDim_prod_eq, hRu, ulmDim_amalg_eq_sum y hl β hβl hyβ hcyc hfin hγ]
    have hq : ∀ i : ULift.{u} ℕ, ulmDim p (AmalgPiece y i.down) γ =
        if γ ∈ insert (t (e i.down)) (S' (e i.down)) then 1 else 0 := fun i =>
      ulmDim_quot_of_blockReal (hS' _).1 (hKs _) (hK1 _) (hK0 _) (hKu _) γ
    simp only [hq]
    rw [sum_ite_eq_mk, mk_range_eq heinj (fun i => γ ∈ insert (t i) (S' i)),
      ← mk_subtype_eq_add (fun i => γ ∈ insert (t i) (S' i)), hcount]

end AbelianPGroups.ZippinA
