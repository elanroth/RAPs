/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.DirectSum
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Dimension.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Zippin's existence theorem: amalgamating tops

The limit step of the classical construction of Zippin's groups (generalized Prüfer groups,
[F, Ch. 11, §1]; Zippin 1935, §9). Given groups `K n` (`n : ℕ`) and elements `y n ∈ K n`,
the **amalgam** is
`Amalg y = (⨁ n, K n) / N`, `N = ⟨of n (y n) - of 0 (y 0) | n⟩`,
in which all the `y n` become one element `t = amalgTop y`.

## Main results
* `ulmSubgroup_eq_map_of_surjective` : for a surjection `π : A → G` with kernel `N`, if at every
  limit `δ ≤ γ` the intersection `⋂_{ε<δ} (A_ε + N)` is `A_δ + N`, then `G_γ = π(A_γ)`.
* `mem_ulmSubgroup_sup_of_finite` : that limit condition holds when `N ≤ A_δ + F` for a finite
  `F ≤ N` (pigeonhole over `F`).
* `ulmSubgroup_amalg_eq_map` : **heights in the amalgam.** If only finitely many `y n` lie outside
  `(K n)_γ` (and at least one lies inside), then `(Amalg y)_γ = π((⨁ K n)_γ)`.
* `ulmSubgroup_amalg_top` : **the top.** If `y n ∈ (K n)_{β n} ≤ ⟨y n⟩` with `β n < l`, `l` a limit,
  and only finitely many `β n` below each `ε < l`, then `(Amalg y)_l = ⟨t⟩`.
* `pow_nsmul_amalgTop_ne_zero` : if every `y n` has order exactly `p^(m+1)` then so has `t`.
* `amalg_of_order_p` : with `m = 0`: the amalgam is countable, `p`-primary and reduced, of length
  `l + 1`, and `u(l) = 1` (given the same for the pieces).

Not here: the Ulm invariants of the amalgam below `l` and the bookkeeping that turns this into
`TopBlockExistence`. Both are done elsewhere: the invariants below the top through a
quotient (`ulmDim_amalg_eq_sum`, `BlockAmalg.lean`: they are those of `⨁ n, K n / ⟨y n⟩`), and
the induction in `BlockInduction.lean` (`topBlockExistence`).
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

/-! ### Heights in a quotient -/

section Surjective

variable {p : ℕ} {A G : Type u} [AddCommGroup A] [AddCommGroup G]

/-- **Heights in a quotient.** For a surjection `π : A → G`, if at every limit `δ ≤ γ` an element
lying in `A_ε + ker π` for all `ε < δ` lies in `A_δ + ker π`, then `G_γ = π(A_γ)`. -/
theorem ulmSubgroup_eq_map_of_surjective {π : A →+ G} (hπ : Function.Surjective π)
    (γ : Ordinal.{u})
    (hlim : ∀ δ ≤ γ, Order.IsSuccLimit δ → ∀ a : A,
      (∀ ε < δ, a ∈ ulmSubgroup p A ε ⊔ π.ker) → a ∈ ulmSubgroup p A δ ⊔ π.ker) :
    ulmSubgroup p G γ = (ulmSubgroup p A γ).map π := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨δ, rfl⟩ | hγ
    · rw [ulmSubgroup_zero, ulmSubgroup_zero, AddSubgroup.map_top_of_surjective π hπ]
    · have ihδ := ih δ (Order.lt_succ δ) fun ε hε => hlim ε (hε.trans (Order.le_succ δ))
      rw [Order.succ_eq_add_one, ulmSubgroup_add_one, ulmSubgroup_add_one, ihδ, map_mulP]
    · refine le_antisymm (fun x hx => ?_) (map_ulmSubgroup_le (p := p) π γ)
      obtain ⟨a, rfl⟩ := hπ x
      have h2 := hlim γ le_rfl hγ a fun ε hε => by
        have h1 := (mem_ulmSubgroup_of_isSuccLimit hγ).1 hx ε hε
        rw [ih ε hε (fun δ hδ => hlim δ (hδ.trans hε.le))] at h1
        rwa [← AddSubgroup.comap_map_eq]
      rwa [← AddSubgroup.comap_map_eq] at h2

/-- **The limit condition from a finite piece of the kernel.** If `N ≤ A_δ + F` for a finite
`F ≤ N` and `δ` is a limit, then an element of `A_ε + N` for every `ε < δ` lies in `A_δ + N`
(some `f ∈ F` serves for cofinally many `ε`, hence for all). -/
theorem mem_ulmSubgroup_sup_of_finite {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    {N F : AddSubgroup A} [Finite F] (hFN : F ≤ N) (hN : N ≤ ulmSubgroup p A δ ⊔ F) {a : A}
    (ha : ∀ ε < δ, a ∈ ulmSubgroup p A ε ⊔ N) : a ∈ ulmSubgroup p A δ ⊔ N := by
  classical
  have ha' : ∀ ε < δ, ∃ f ∈ F, a - f ∈ ulmSubgroup p A ε := by
    intro ε hε
    have h1 : N ≤ ulmSubgroup p A ε ⊔ F :=
      hN.trans (sup_le_sup_right (ulmSubgroup_le_of_le hε.le) F)
    have h2 : a ∈ ulmSubgroup p A ε ⊔ F := (sup_le le_sup_left h1) (ha ε hε)
    obtain ⟨b, hb, f, hf, rfl⟩ := AddSubgroup.mem_sup.1 h2
    exact ⟨f, hf, by rwa [add_sub_cancel_right]⟩
  obtain ⟨f, hf, hfa⟩ : ∃ f ∈ F, ∀ ε < δ, a - f ∈ ulmSubgroup p A ε := by
    by_contra hcon
    push Not at hcon
    choose g hgδ hg using fun f : F => hcon f f.2
    have : Fintype F := Fintype.ofFinite F
    have hδ0 : (⊥ : Ordinal.{u}) < δ := hδ.bot_lt
    have hb : Finset.univ.sup g < δ := (Finset.sup_lt_iff hδ0).2 fun f _ => hgδ f
    obtain ⟨f, hf, hfb⟩ := ha' _ hb
    exact hg ⟨f, hf⟩ (ulmSubgroup_le_of_le (Finset.le_sup (Finset.mem_univ _)) hfb)
  have h3 : a - f ∈ ulmSubgroup p A δ := (mem_ulmSubgroup_of_isSuccLimit hδ).2 hfa
  have h4 := AddSubgroup.add_mem_sup h3 (hFN hf)
  rwa [sub_add_cancel] at h4

end Surjective

/-! ### The amalgam -/

section Amalgam

variable {p : ℕ} {K : ℕ → Type u} [∀ n, AddCommGroup (K n)] (y : ∀ n, K n)

/-- The relator `of n (y n) - of 0 (y 0)`. -/
def amalgGen (n : ℕ) : ⨁ n, K n := DirectSum.of K n (y n) - DirectSum.of K 0 (y 0)

/-- The relations of the amalgam: all `y n` are identified. -/
def amalgRel : AddSubgroup (⨁ n, K n) := AddSubgroup.closure (Set.range (amalgGen y))

/-- **The amalgam** `(⨁ n, K n) / ⟨of n (y n) - of 0 (y 0)⟩`. -/
abbrev Amalg : Type u := (⨁ n, K n) ⧸ amalgRel y

/-- The quotient map onto the amalgam. -/
def amalgMk : (⨁ n, K n) →+ Amalg y := QuotientAddGroup.mk' (amalgRel y)

theorem amalgMk_surjective : Function.Surjective (amalgMk y) :=
  QuotientAddGroup.mk'_surjective _

theorem ker_amalgMk : (amalgMk y).ker = amalgRel y :=
  QuotientAddGroup.ker_mk' _

/-- The common image `t` of the `y n`. -/
def amalgTop : Amalg y := amalgMk y (DirectSum.of K 0 (y 0))

/-- Sanity: every `y n` maps to `t`. -/
theorem amalgMk_of (n : ℕ) : amalgMk y (DirectSum.of K n (y n)) = amalgTop y := by
  rw [amalgTop, ← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker, ker_amalgMk]
  exact AddSubgroup.subset_closure ⟨n, rfl⟩

theorem of_mem_ulmSubgroup {n : ℕ} {x : K n} {β : Ordinal.{u}}
    (hx : x ∈ ulmSubgroup p (K n) β) : DirectSum.of K n x ∈ ulmSubgroup p (⨁ n, K n) β :=
  map_ulmSubgroup_le (p := p) (DirectSum.of K n) β ⟨x, hx, rfl⟩

/-- The relations lie in `A_δ + F`, where `F` is generated by the finitely many relators of the
indices `n` with `y n ∉ (K n)_δ`, together with one index `m` where `y m ∈ (K m)_δ`. -/
theorem amalgRel_le_sup {δ : Ordinal.{u}} {m : ℕ} (hm : y m ∈ ulmSubgroup p (K m) δ) :
    amalgRel y ≤ ulmSubgroup p (⨁ n, K n) δ ⊔
      AddSubgroup.closure (amalgGen y '' insert m {n | y n ∉ ulmSubgroup p (K n) δ}) := by
  refine AddSubgroup.closure_le _ |>.2 ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : y n ∈ ulmSubgroup p (K n) δ
  · have he : amalgGen y n =
        (DirectSum.of K n (y n) - DirectSum.of K m (y m)) + amalgGen y m := by
      simp only [amalgGen]; abel
    rw [SetLike.mem_coe, he]
    exact AddSubgroup.add_mem_sup
      (sub_mem (of_mem_ulmSubgroup hn) (of_mem_ulmSubgroup hm))
      (AddSubgroup.subset_closure ⟨m, Set.mem_insert _ _, rfl⟩)
  · exact AddSubgroup.mem_sup_right
      (AddSubgroup.subset_closure ⟨n, Set.mem_insert_of_mem _ hn, rfl⟩)

variable [hp : Fact p.Prime] [∀ n, IsPPrimary p (K n)]

/-- **Heights in the amalgam below the top.** If only finitely many `y n` lie outside `(K n)_γ`
and some `y m` lies inside, then `(Amalg y)_γ = π((⨁ n, K n)_γ)`. -/
theorem ulmSubgroup_amalg_eq_map {γ : Ordinal.{u}}
    (hfin : {n | y n ∉ ulmSubgroup p (K n) γ}.Finite) {m : ℕ}
    (hm : y m ∈ ulmSubgroup p (K m) γ) :
    ulmSubgroup p (Amalg y) γ = (ulmSubgroup p (⨁ n, K n) γ).map (amalgMk y) := by
  refine ulmSubgroup_eq_map_of_surjective (amalgMk_surjective y) γ fun δ hδ hlim a ha => ?_
  rw [ker_amalgMk] at ha ⊢
  have hmδ : y m ∈ ulmSubgroup p (K m) δ := ulmSubgroup_le_of_le hδ hm
  have hs : {n | y n ∉ ulmSubgroup p (K n) δ}.Finite :=
    hfin.subset fun n hn h => hn (ulmSubgroup_le_of_le hδ h)
  have : Finite ↥(insert m {n | y n ∉ ulmSubgroup p (K n) δ}) := (hs.insert m).to_subtype
  have : Finite (AddSubgroup.closure (amalgGen y '' insert m {n | y n ∉ ulmSubgroup p (K n) δ})) :=
    AddCommGroup.finite_of_fg_isAddTorsion _ (IsPPrimary.isAddTorsion (p := p) hp.out.ne_zero)
  exact mem_ulmSubgroup_sup_of_finite hlim
    (AddSubgroup.closure_mono (Set.image_subset_range _ _)) (amalgRel_le_sup y hmδ) ha

/-- Coordinates of `of n (y n)`: `(of n (y n)) k = (single n 1 k) • y k`. -/
theorem of_apply_eq_single_smul (n k : ℕ) :
    (DirectSum.of K n (y n)) k = (Finsupp.single n (1 : ℤ) k) • y k := by
  classical
  by_cases h : n = k
  · subst h
    rw [DirectSum.of_eq_same, Finsupp.single_eq_same, one_zsmul]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), zero_zsmul]

omit hp [∀ n, IsPPrimary p (K n)] in
/-- **The relations, explicitly**: an element of `N` has coordinates `c k • y k` with
`Σ_k c k = 0`. -/
theorem exists_of_mem_amalgRel {x : ⨁ n, K n} (hx : x ∈ amalgRel y) :
    ∃ c : ℕ →₀ ℤ, c.sum (fun _ z => z) = 0 ∧ ∀ k, x k = c k • y k := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨Finsupp.single n 1 - Finsupp.single 0 1, ?_, fun k => ?_⟩
    · rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      norm_num
    · rw [amalgGen, DirectSum.sub_apply, of_apply_eq_single_smul, of_apply_eq_single_smul,
        Finsupp.sub_apply, sub_smul]
  | zero => exact ⟨0, Finsupp.sum_zero_index, fun k => by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdz⟩ := hz
    refine ⟨c + d, ?_, fun k => ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hc, hd, add_zero]
    · rw [DirectSum.add_apply, hcx, hdz, Finsupp.add_apply, add_smul]
  | neg x _ hx =>
    obtain ⟨c, hc, hcx⟩ := hx
    refine ⟨-c, ?_, fun k => ?_⟩
    · rw [Finsupp.sum_neg_index (fun _ => rfl)]
      simp only [Finsupp.sum] at hc ⊢
      rw [Finset.sum_neg_distrib, hc, neg_zero]
    · rw [DFinsupp.neg_apply, hcx, Finsupp.neg_apply, neg_smul]

omit hp [∀ n, IsPPrimary p (K n)] in
/-- Sanity: `p ^ (m + 1) t = 0` when every `y n` is killed by `p ^ (m + 1)`. -/
theorem pow_nsmul_amalgTop_eq_zero {m : ℕ} (hy : p ^ (m + 1) • y 0 = 0) :
    p ^ (m + 1) • amalgTop y = 0 := by
  rw [amalgTop, ← map_nsmul, ← map_nsmul, hy, map_zero, map_zero]

omit [∀ n, IsPPrimary p (K n)] in
/-- **`t` has order exactly `p^(m+1)`** when every `y n` has. -/
theorem pow_nsmul_amalgTop_ne_zero {m : ℕ}
    (hy : ∀ n (z : ℤ), z • y n = 0 ↔ ((p : ℤ) ^ (m + 1) ∣ z)) :
    p ^ m • amalgTop y ≠ 0 := by
  classical
  intro h0
  rw [amalgTop, ← map_nsmul, ← AddMonoidHom.mem_ker, ker_amalgMk] at h0
  obtain ⟨c, hc, hcx⟩ := exists_of_mem_amalgRel y h0
  set g : ℕ →₀ ℤ := c - ((p : ℤ) ^ m) • Finsupp.single 0 1
  have hg : ∀ k, (p : ℤ) ^ (m + 1) ∣ g k := by
    intro k
    refine (hy k _).1 ?_
    have h1 := hcx k
    rw [DFinsupp.smul_apply, of_apply_eq_single_smul, ← natCast_zsmul, smul_smul] at h1
    have hgk : g k = c k - (p : ℤ) ^ m * Finsupp.single 0 (1 : ℤ) k := by
      simp only [g]
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hgk, sub_smul, ← h1]
    push_cast
    exact sub_self _
  have hsum : g.sum (fun _ z => z) = -((p : ℤ) ^ m) := by
    simp only [g]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), hc, Finsupp.sum_smul_index (fun _ => rfl),
      Finsupp.sum_single_index (by simp), mul_one, _root_.zero_sub]
  have hdvd : (p : ℤ) ^ (m + 1) ∣ g.sum (fun _ z => z) := Finset.dvd_sum fun k _ => hg k
  rw [hsum, dvd_neg] at hdvd
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1
    (by exact_mod_cast hdvd : p ^ (m + 1) ∣ p ^ m)
  omega

omit hp [∀ n, IsPPrimary p (K n)] in
/-- The elements of `N` have every coordinate in `⟨y k⟩`. -/
theorem apply_mem_zmultiples_of_mem_amalgRel {x : ⨁ n, K n} (hx : x ∈ amalgRel y) (k : ℕ) :
    x k ∈ AddSubgroup.zmultiples (y k) := by
  obtain ⟨c, -, hcx⟩ := exists_of_mem_amalgRel y hx
  rw [hcx]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

/-- **The top of the amalgam.** Let `l` be a limit and `β n < l` with `y n ∈ (K n)_{β n}`,
`(K n)_{β n} ≤ ⟨y n⟩`, and only finitely many `β n` below each `ε < l`. Then
`(Amalg y)_l = ⟨t⟩`. -/
theorem ulmSubgroup_amalg_top {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (β : ℕ → Ordinal.{u})
    (hβl : ∀ n, β n < l) (hyβ : ∀ n, y n ∈ ulmSubgroup p (K n) (β n))
    (hcyc : ∀ n, ulmSubgroup p (K n) (β n) ≤ AddSubgroup.zmultiples (y n))
    (hfin : ∀ ε < l, {n | β n < ε}.Finite) :
    ulmSubgroup p (Amalg y) l = AddSubgroup.zmultiples (amalgTop y) := by
  classical
  -- below the top, heights are read in the direct sum
  have hbelow : ∀ ε < l, ulmSubgroup p (Amalg y) ε =
      (ulmSubgroup p (⨁ n, K n) ε).map (amalgMk y) := by
    intro ε hε
    obtain ⟨m, hm⟩ := (hfin ε hε).infinite_compl.nonempty
    refine ulmSubgroup_amalg_eq_map y ((hfin ε hε).subset fun n hn => ?_)
      (ulmSubgroup_le_of_le (not_lt.1 hm) (hyβ m))
    by_contra h
    exact hn (ulmSubgroup_le_of_le (not_lt.1 h) (hyβ n))
  refine le_antisymm (fun x hx => ?_) (AddSubgroup.zmultiples_le.2 ?_)
  · obtain ⟨a, rfl⟩ := amalgMk_surjective y x
    set ε := a.support.sup β
    have hε : ε < l := (Finset.sup_lt_iff hl.bot_lt).2 fun n _ => hβl n
    have h0 := (mem_ulmSubgroup_of_isSuccLimit hl).1 hx ε hε
    rw [hbelow ε hε] at h0
    have h1 : a ∈ ((ulmSubgroup p (⨁ n, K n) ε).map (amalgMk y)).comap (amalgMk y) := h0
    rw [AddSubgroup.comap_map_eq, ker_amalgMk] at h1
    obtain ⟨b, hb, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 h1
    rw [← DirectSum.sum_support_of (b + c), map_sum]
    refine AddSubgroup.sum_mem _ fun n hn => ?_
    -- each coordinate of `b + c` is a multiple of `y n`
    have hcoord : (b + c) n ∈ AddSubgroup.zmultiples (y n) := by
      rw [DirectSum.add_apply]
      refine add_mem (hcyc n ?_) (apply_mem_zmultiples_of_mem_amalgRel y hc n)
      exact ulmSubgroup_le_of_le (Finset.le_sup hn)
        (map_ulmSubgroup_le (p := p) (DFinsupp.evalAddMonoidHom n) _ ⟨b, hb, rfl⟩)
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hcoord
    rw [← hz, map_zsmul, map_zsmul, amalgMk_of]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  · refine (mem_ulmSubgroup_of_isSuccLimit hl).2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hfin ε hε).infinite_compl.nonempty
    rw [← amalgMk_of y n]
    exact map_ulmSubgroup_le (p := p) (amalgMk y) ε
      ⟨_, of_mem_ulmSubgroup (ulmSubgroup_le_of_le (not_lt.1 hn) (hyβ n)), rfl⟩

omit hp in
/-- `G_{l+1} = 0` when `G_l = ⟨t⟩` with `p t = 0`. -/
theorem ulmSubgroup_add_one_eq_bot_of_zmultiples {G : Type u} [AddCommGroup G] {l : Ordinal.{u}}
    {t : G} (hl : ulmSubgroup p G l = AddSubgroup.zmultiples t) (ht : p • t = 0) :
    ulmSubgroup p G (l + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_ulmSubgroup_add_one.1 hx
  rw [hl] at hz
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  rw [AddSubgroup.mem_bot, smul_comm, ht, smul_zero]

/-- **A one-dimensional top** (`G_l = ⟨t⟩`, `p t = 0`, `t ≠ 0`): `G` is reduced, of length
`l + 1`, with `u_G(l) = 1`. -/
theorem top_of_zmultiples {G : Type u} [AddCommGroup G] {l : Ordinal.{u}} {t : G}
    (hl : ulmSubgroup p G l = AddSubgroup.zmultiples t) (ht : p • t = 0) (ht0 : t ≠ 0) :
    IsReduced p G ∧ reducedLength p G = l + 1 ∧ ulmDim p G l = 1 := by
  have hb := ulmSubgroup_add_one_eq_bot_of_zmultiples hl ht
  have hR : IsReduced p G := isReduced_iff_exists_ulmSubgroup_eq_bot.2 ⟨l + 1, hb⟩
  have htl : t ∈ ulmSubgroup p G l := hl ▸ AddSubgroup.mem_zmultiples t
  refine ⟨hR, le_antisymm ?_ ?_, ?_⟩
  · exact ulmSubgroup_eq_divisiblePart_iff.1 (hb.trans hR.symm)
  · by_contra hlt
    have hle : reducedLength p G ≤ l := Order.lt_add_one_iff.1 (not_le.1 hlt)
    have h0 := ulmSubgroup_eq_divisiblePart_iff.2 hle
    rw [h0, hR] at htl
    exact ht0 htl
  · have hsb : socle p G (l + 1) = ⊥ := le_bot_iff.1 ((socle_le_ulmSubgroup _).trans hb.le)
    refine fpDim_eq_one_of_generator (mulP_socle_le _ _) (mem_socle.2 ⟨htl, ht⟩)
      (by rw [hsb]; exact ht0) fun w hw => ?_
    have hw' := (mem_socle.1 hw).1
    rw [hl] at hw'
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw'
    exact ⟨n, by rw [_root_.sub_self]; exact zero_mem _⟩

/-- **The amalgam of order-`p` tops.** Under the hypotheses of
`ulmSubgroup_amalg_top`, if every `y n` has order `p` and every `K n` is countable, then the
amalgam is countable, `p`-primary, reduced, of length `l + 1`, and `u(l) = 1`. -/
theorem amalg_of_order_p [∀ n, Countable (K n)] {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (β : ℕ → Ordinal.{u}) (hβl : ∀ n, β n < l) (hyβ : ∀ n, y n ∈ ulmSubgroup p (K n) (β n))
    (hcyc : ∀ n, ulmSubgroup p (K n) (β n) ≤ AddSubgroup.zmultiples (y n))
    (hfin : ∀ ε < l, {n | β n < ε}.Finite) (hp0 : ∀ n, p • y n = 0) (hne : ∀ n, y n ≠ 0) :
    Countable (Amalg y) ∧ IsPPrimary p (Amalg y) ∧ IsReduced p (Amalg y) ∧
      reducedLength p (Amalg y) = l + 1 ∧ ulmDim p (Amalg y) l = 1 := by
  have htop := ulmSubgroup_amalg_top y hl β hβl hyβ hcyc hfin
  have hpt : p • amalgTop y = 0 := by
    simpa using pow_nsmul_amalgTop_eq_zero y (m := 0) (by simpa using hp0 0)
  have ht0 : amalgTop y ≠ 0 := by
    have := pow_nsmul_amalgTop_ne_zero y (m := 0) fun n z => by
      rw [pow_one, ← addOrderOf_dvd_iff_zsmul_eq_zero,
        addOrderOf_eq_prime (p := p) (hp0 n) (hne n)]
    simpa using this
  have : Countable (⨁ n, K n) := inferInstanceAs (Countable (Π₀ n, K n))
  exact ⟨(amalgMk_surjective y).countable, inferInstance, top_of_zmultiples htop hpt ht0⟩

end Amalgam

end AbelianPGroups.ZippinA
