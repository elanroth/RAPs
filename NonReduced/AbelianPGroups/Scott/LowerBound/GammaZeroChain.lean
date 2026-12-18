/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.GammaZeroRows
import AbelianPGroups.Invariants.DirectSum
import InfinitaryLogic.Alvir
import InfinitaryLogic.LowerBound

/-!
# Row 4 of the classification at `γ = 0`: the chain of [Div, Theorem 4.1], case 5

Let `G` have reduced length `n < ω`, `u_G(j) = ℵ₀` for some
`j < n`, and `dim P_{j+1} = ℵ₀`. Then `G` has no d-`Σ₂` Scott sentence.

Proof ([Div, Theorem 4.1], case 5, with `k₁ = j + 1`). By the splitting and Prüfer's theorem
(`Classical.pruferBounded_ulmDim`), `G ≅ M = D × ⨁ᵢ ZMod (p^{kᵢ+1})`, with infinitely many `i` of
type `kᵢ = j`; enumerate them as `en 0, en 1, …`. Let `Sₘ ≤ M` be the elements whose coordinates
`en r`, `r ≥ m`, vanish. Then
* `S₀ ≤ S₁ ≤ ⋯` with union `M` (finite supports);
* `S_{m+1} ≅ Sₘ × ⟨e_m⟩` with `e_m = (0, of (en m) 1)` of order `p^{j+1}` (`splitEquiv`), and
  `P^{Sₘ}_j` is infinite (it contains `P^M_{j+1}`), so `Sₘ ⪯_{Σ₁} S_{m+1}` by [Div, Lemma 2.3]
  (`bfRel_one_prod_absorb`);
* `u_{S₀}(j) = 0` and `u_{S_{m+1}}(j) = u_{Sₘ}(j) + u_{⟨e⟩}(j)`, so `u_{Sₘ}(j)` is finite and
  `Sₘ ≇ M`.
Alvir's chain theorem (`AlvirChain.statement`, at `η = 1`) gives no d-`Σ₂` Scott sentence.

## Main results
* `not_hasScottSentenceIn_dSigma_two_of_model`: the chain argument on the model `M`.
* `not_hasScottSentenceIn_dSigma_two_of_ulmDim`: the same for `G`.
* `classification_case4_zero`: **row 4 of `Classification` at `γ = 0`** (`Π₃`), from Miller.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

/-! ### The model `M = A × ⨁ᵢ ZMod (p^{kᵢ+1})` and the chain -/

/-- The direct sum `⨁ᵢ ZMod (p^{kᵢ+1})`. -/
abbrev CycSum (p : ℕ) {ι : Type u} (k : ι → ℕ) : Type u :=
  DirectSum ι fun i => ZMod (p ^ (k i + 1))

section Model

variable (p : ℕ) {ι : Type u} (k : ι → ℕ) (en : ℕ → ι)

/-- The coordinates `en r`, `r ≥ m`, vanish. -/
def chainT (m : ℕ) : AddSubgroup (CycSum p k) :=
  ⨅ r : ℕ, ⨅ (_ : m ≤ r), (DFinsupp.evalAddMonoidHom (en r) :
    CycSum p k →+ ZMod (p ^ (k (en r) + 1))).ker

theorem mem_chainT {m : ℕ} {x : CycSum p k} :
    x ∈ chainT p k en m ↔ ∀ r, m ≤ r → x (en r) = 0 := by
  simp only [chainT, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  rfl

variable (A : Type u) [AddCommGroup A]

/-- The chain `Sₘ = A × chainT m` in `M = A × ⨁`. -/
def chainS (m : ℕ) : AddSubgroup (A × CycSum p k) := (⊤ : AddSubgroup A).prod (chainT p k en m)

variable {p k en A}

theorem mem_chainS {m : ℕ} {x : A × CycSum p k} :
    x ∈ chainS p k en A m ↔ ∀ r, m ≤ r → x.2 (en r) = 0 := by
  rw [chainS, AddSubgroup.mem_prod, mem_chainT]
  simp

theorem chainS_mono : Monotone (chainS p k en A) := by
  intro m m' h x hx
  rw [mem_chainS] at hx ⊢
  exact fun r hr => hx r (h.trans hr)

theorem iSup_chainS (hen : Function.Injective en) : (⨆ m, chainS p k en A m) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  let F : Finset ℕ := x.2.support.preimage en hen.injOn
  refine AddSubgroup.mem_iSup_of_mem (F.sup id + 1) (mem_chainS.2 fun r hr => ?_)
  by_contra hne
  have := Finset.le_sup (f := id)
    (show r ∈ F from Finset.mem_preimage.2 (DFinsupp.mem_support_iff.2 hne))
  simp only [id] at this
  omega

end Model

/-! ### Killing the coordinates of type `j` -/

section Filter

variable {p : ℕ} {ι : Type u} {k : ι → ℕ} (j : ℕ)

/-- Drop the coordinates `i` with `k i = j`. -/
noncomputable def dropJ (x : CycSum p k) : CycSum p k := DFinsupp.filter (fun i => k i ≠ j) x

theorem dropJ_apply (x : CycSum p k) (i : ι) :
    dropJ j x i = if k i ≠ j then x i else 0 :=
  DFinsupp.filter_apply _ _ _

theorem dropJ_apply_of_eq {x : CycSum p k} {i : ι} (h : k i = j) : dropJ j x i = 0 := by
  rw [dropJ_apply]
  simp [h]

/-- If `x` vanishes at the coordinates of type `j` and `p^{j+1} w = x`, then
`p^{j+1} (dropJ w) = x`. -/
theorem pow_nsmul_dropJ {x w : CycSum p k} (hx : ∀ i, k i = j → x i = 0)
    (hw : p ^ (j + 1) • w = x) : p ^ (j + 1) • dropJ j w = x := by
  ext i
  rw [DFinsupp.nsmul_apply, dropJ_apply]
  by_cases hi : k i = j
  · simp [hi, hx i hi]
  · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
    rw [← hw, DFinsupp.nsmul_apply]

theorem dropJ_mem_chainS {A : Type u} [AddCommGroup A] {en : ℕ → ι} (hen_k : ∀ r, k (en r) = j)
    (a : A) (w : CycSum p k) (m : ℕ) : (a, dropJ j w) ∈ chainS p k en A m := by
  rw [mem_chainS]
  exact fun r _ => dropJ_apply_of_eq j (hen_k r)

end Filter

/-! ### The chain: socles, Ulm invariants, splitting -/

section Chain

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type u} {k : ι → ℕ} {j : ℕ} {en : ℕ → ι}
  {A : Type u} [AddCommGroup A]

theorem natCast_add_one (j : ℕ) : ((j : Ordinal.{u}) + 1) = ((j + 1 : ℕ) : Ordinal.{u}) := by
  push_cast; rfl

omit hp in
/-- `P^M_{j+1}` embeds in `P^{Sₘ}_j`: an element `p^{j+1} y` lies in `Sₘ` and is
`p^j (p · (y₁, dropJ y₂))` there. -/
theorem infinite_socle_chainS (hen_k : ∀ r, k (en r) = j)
    (hs : Infinite (socle p (A × CycSum p k) (j + 1 : ℕ))) (m : ℕ) :
    Infinite (socle p (chainS p k en A m) j) := by
  have key : ∀ x ∈ socle p (A × CycSum p k) (j + 1 : ℕ), ∃ hx : x ∈ chainS p k en A m,
      (⟨x, hx⟩ : chainS p k en A m) ∈ socle p (chainS p k en A m) j := by
    intro x hxs
    obtain ⟨hxu, hpx⟩ := mem_socle.1 hxs
    obtain ⟨y, rfl⟩ := mem_ulmSubgroup_natCast.1 hxu
    have hx2 : ∀ i, k i = j → (p ^ (j + 1) • y).2 i = 0 := by
      intro i hi
      rw [Prod.smul_snd, DFinsupp.nsmul_apply]
      exact CyclicSum.pow_nsmul_eq_zero_of_le (by omega) _
    refine ⟨mem_chainS.2 fun r _ => hx2 _ (hen_k r), mem_socle.2 ⟨?_, Subtype.ext hpx⟩⟩
    refine mem_ulmSubgroup_natCast.2 ⟨p • ⟨(y.1, dropJ j y.2), dropJ_mem_chainS j hen_k _ _ _⟩,
      Subtype.ext ?_⟩
    simp only [AddSubgroup.coe_nsmul, smul_smul, ← pow_succ]
    exact Prod.ext (by simp) (pow_nsmul_dropJ j hx2 rfl)
  choose f hf using key
  exact Infinite.of_injective (fun x : socle p (A × CycSum p k) (j + 1 : ℕ) =>
    (⟨⟨x, f x x.2⟩, hf x x.2⟩ : socle p (chainS p k en A m) j))
    (fun x y h => Subtype.ext (congrArg (fun z => z.1.1) h))

/-- `u_{S₀}(j) = 0`: an element of `P^{S₀}_j` is divisible by `p^{j+1}` in `S₀`
(`A` is `p^{j+1}`-divisible; a nonzero coordinate of type `kᵢ < j` is impossible, and one of type
`kᵢ > j` lies in the socle of `ZMod (p^{kᵢ+1})`, inside `p^{j+1}`). -/
theorem ulmDim_chainS_zero (hen_k : ∀ r, k (en r) = j)
    (hen_surj : ∀ i, k i = j → ∃ r, en r = i) (hA : ∀ a : A, ∃ b, p ^ (j + 1) • b = a) :
    ulmDim p (chainS p k en A 0) j = 0 := by
  rw [ulmDim_eq_zero_iff]
  intro x hx
  obtain ⟨hxu, hpx⟩ := mem_socle.1 hx
  obtain ⟨y, hy⟩ := mem_ulmSubgroup_natCast.1 hxu
  have hx0 : ∀ i, k i = j → (x : A × CycSum p k).2 i = 0 := by
    intro i hi
    obtain ⟨r, rfl⟩ := hen_surj i hi
    exact (mem_chainS.1 x.2) r (Nat.zero_le r)
  have hpx' : ∀ i, p • (x : A × CycSum p k).2 i = 0 := by
    intro i
    have h := congrArg (fun z : chainS p k en A 0 => (z : A × CycSum p k).2 i) hpx
    simp only [AddSubgroup.coe_nsmul, Prod.smul_snd, AddSubgroup.coe_zero, Prod.snd_zero] at h
    rwa [DFinsupp.nsmul_apply] at h
  have hroots : ∀ i, ∃ z, p ^ (j + 1) • z = (x : A × CycSum p k).2 i := by
    intro i
    rcases lt_trichotomy (k i) j with hlt | heq | hgt
    · refine ⟨0, ?_⟩
      have := congrArg (fun z : chainS p k en A 0 => (z : A × CycSum p k).2 i) hy
      simp only [AddSubgroup.coe_nsmul, Prod.smul_snd] at this
      rw [nsmul_zero, ← this, DFinsupp.nsmul_apply, CyclicSum.pow_nsmul_eq_zero_of_le (by omega)]
    · exact ⟨0, by rw [nsmul_zero, hx0 i heq]⟩
    · exact CyclicSum.exists_pow_nsmul_eq (by omega) (hpx' i)
  have hw := (CyclicSum.mem_ulmSubgroup_natCast_iff k (j + 1) _).2 hroots
  obtain ⟨w, hw'⟩ := mem_ulmSubgroup_natCast.1 hw
  obtain ⟨b, hb⟩ := hA (x : A × CycSum p k).1
  refine mem_socle.2 ⟨?_, hpx⟩
  rw [natCast_add_one]
  refine mem_ulmSubgroup_natCast.2 ⟨⟨(b, dropJ j w), dropJ_mem_chainS j hen_k _ _ _⟩,
    Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_nsmul]
  exact Prod.ext (by simpa using hb) (pow_nsmul_dropJ j hx0 hw')

/-- The cast `ZMod (p^{K+1}) → ZMod (p^{j+1})` for `K = j`. -/
noncomputable def castJ {K : ℕ} (hK : K = j) : ZMod (p ^ (K + 1)) →+* ZMod (p ^ (j + 1)) :=
  ZMod.castHom (by rw [hK]) _

omit hp in
theorem castJ_injective {K : ℕ} (hK : K = j) : Function.Injective (castJ (p := p) hK) := by
  subst hK
  intro a b h
  simpa [castJ, ZMod.castHom_apply, ZMod.cast_id] using h

variable [DecidableEq ι]

/-- The generator `e_m = (0, of (en m) 1)` of the new summand, in `S_{m+1}`. -/
def chainGen (hen : Function.Injective en) (m : ℕ) : chainS p k en A (m + 1) :=
  ⟨(0, DirectSum.of _ (en m) 1), by
    rw [mem_chainS]
    intro r hr
    exact DirectSum.of_eq_of_ne _ _ _ (fun h => by have := hen h; omega)⟩

/-- The coordinate `en m`, read in `ZMod (p^{j+1})`. -/
noncomputable def chainProj (hen_k : ∀ r, k (en r) = j) (m : ℕ) :
    chainS p k en A (m + 1) →+ ZMod (p ^ (j + 1)) :=
  (castJ (p := p) (hen_k m)).toAddMonoidHom.comp
    ((DFinsupp.evalAddMonoidHom (en m) : CycSum p k →+ _).comp
      ((AddMonoidHom.snd A (CycSum p k)).comp (chainS p k en A (m + 1)).subtype))

omit hp [DecidableEq ι] in
theorem chainProj_apply (hen_k : ∀ r, k (en r) = j) (m : ℕ)
    (x : chainS p k en A (m + 1)) :
    chainProj (p := p) hen_k m x = castJ (p := p) (hen_k m) ((x : A × CycSum p k).2 (en m)) := rfl

omit hp in
theorem chainProj_gen (hen : Function.Injective en) (hen_k : ∀ r, k (en r) = j) (m : ℕ) :
    chainProj (p := p) hen_k m (chainGen (p := p) (k := k) (A := A) hen m) = 1 := by
  rw [chainProj_apply]
  simp [chainGen, DirectSum.of_eq_same]

omit hp in
theorem pow_nsmul_chainGen (hen : Function.Injective en) (hen_k : ∀ r, k (en r) = j) (m : ℕ) :
    p ^ (j + 1) • chainGen (p := p) (k := k) hen (A := A) m = 0 := by
  refine Subtype.ext (Prod.ext (by simp [chainGen]) ?_)
  simp only [chainGen, AddSubgroup.coe_nsmul, Prod.smul_snd, AddSubgroup.coe_zero, Prod.snd_zero]
  rw [← map_nsmul, CyclicSum.pow_nsmul_eq_zero_of_le (by rw [hen_k m]), map_zero]

omit hp [DecidableEq ι] in
theorem mem_ker_chainProj_iff (hen_k : ∀ r, k (en r) = j) (m : ℕ)
    (x : chainS p k en A (m + 1)) :
    x ∈ (chainProj (p := p) hen_k m).ker ↔ (x : A × CycSum p k) ∈ chainS p k en A m := by
  rw [AddMonoidHom.mem_ker, chainProj_apply, mem_chainS]
  refine ⟨fun h r hr => ?_, fun h => by rw [h m le_rfl, map_zero]⟩
  rcases hr.eq_or_lt with rfl | hlt
  · exact castJ_injective (hen_k m) (by rw [h, map_zero])
  · exact mem_chainS.1 x.2 r hlt

omit hp [DecidableEq ι] in
theorem ker_chainProj_eq (hen_k : ∀ r, k (en r) = j) (m : ℕ) :
    (chainProj (p := p) hen_k (A := A) m).ker =
      (chainS p k en A m).addSubgroupOf (chainS p k en A (m + 1)) := by
  ext x
  rw [mem_ker_chainProj_iff, AddSubgroup.mem_addSubgroupOf]

/-- `ker (chainProj m) ≃+ Sₘ`. -/
noncomputable def chainKerEquiv (hen_k : ∀ r, k (en r) = j) (m : ℕ) :
    (chainProj (p := p) hen_k (A := A) m).ker ≃+ chainS p k en A m :=
  (AddEquiv.addSubgroupCongr (ker_chainProj_eq hen_k m)).trans
    (AddSubgroup.addSubgroupOfEquivOfLe (chainS_mono (Nat.le_succ m)))

omit hp [DecidableEq ι] in
@[simp]
theorem coe_chainKerEquiv (hen_k : ∀ r, k (en r) = j) (m : ℕ)
    (x : (chainProj (p := p) hen_k (A := A) m).ker) :
    (chainKerEquiv hen_k m x : A × CycSum p k) = ((x : chainS p k en A (m + 1)) : _) := by
  simp [chainKerEquiv]

omit hp [DecidableEq ι] in
@[simp]
theorem coe_coe_chainKerEquiv_symm (hen_k : ∀ r, k (en r) = j) (m : ℕ)
    (y : chainS p k en A m) :
    (((chainKerEquiv (p := p) hen_k m).symm y : chainS p k en A (m + 1)) : A × CycSum p k) =
      (y : A × CycSum p k) := by
  simp [chainKerEquiv]

variable [IsPPrimary p A]

/-- **The chain step** ([Div, Lemma 2.3]): `(Sₘ, a) ≤₁ (S_{m+1}, a)`. -/
theorem bfRel_one_chainS (hen : Function.Injective en) (hen_k : ∀ r, k (en r) = j)
    (hs : Infinite (socle p (A × CycSum p k) (j + 1 : ℕ)))
    (m n : ℕ) (a : Fin n → chainS p k en A m) :
    BFRel (1 : Ordinal.{u}) a (AddSubgroup.inclusion (chainS_mono (Nat.le_succ m)) ∘ a) := by
  let π := chainProj (p := p) hen_k (A := A) m
  let e := chainGen (p := p) (k := k) hen (A := A) m
  have he := pow_nsmul_chainGen (p := p) (k := k) (A := A) hen hen_k m
  have hπ := chainProj_gen (p := p) (A := A) hen hen_k m
  let Φ := splitEquiv π e he hπ
  let ψ := chainKerEquiv (p := p) hen_k (A := A) m
  have hinf : Infinite (socle p π.ker j) := by
    have hS := infinite_socle_chainS (en := en) hen_k hs m
    refine Infinite.of_injective (fun x : socle p (chainS p k en A m) j =>
      (⟨ψ.symm x, ?_⟩ : socle p π.ker j)) ?_
    · rw [← socle_map_equiv ψ.symm]
      exact ⟨x, x.2, rfl⟩
    · exact fun x y h => Subtype.ext (ψ.symm.injective (congrArg Subtype.val h))
  have hb := bfRel_one_prod_absorb (C := AddSubgroup.zmultiples e)
    (isAddTorsion_of_isPPrimary (p := p))
    (fun K₀ hK => exists_absorb_hom hinf _ (injective_comp_subtype π e
      he hπ) K₀ hK) (fun i => ψ.symm (a i))
  have h2 := hb.map_addEquiv ψ Φ.symm
  convert h2 using 1
  · funext i; simp
  · funext i
    apply Subtype.ext
    simp [Φ, splitEquiv, ψ, chainKerEquiv]

omit [IsPPrimary p A] in
/-- `u_{Sₘ}(j)` is finite. -/
theorem ulmDim_chainS_lt (hen : Function.Injective en) (hen_k : ∀ r, k (en r) = j)
    (hen_surj : ∀ i, k i = j → ∃ r, en r = i)
    (hA : ∀ a : A, ∃ b, p ^ (j + 1) • b = a) (m : ℕ) :
    ulmDim p (chainS p k en A m) j < ℵ₀ := by
  induction m with
  | zero => rw [ulmDim_chainS_zero hen_k hen_surj hA]; exact Cardinal.aleph0_pos
  | succ m ih =>
    let π := chainProj (p := p) hen_k (A := A) m
    let e := chainGen (p := p) (k := k) hen (A := A) m
    have he := pow_nsmul_chainGen (p := p) (k := k) hen hen_k (A := A) m
    have hπ := chainProj_gen (p := p) hen hen_k (A := A) m
    let Φ := splitEquiv π e he hπ
    have hC : Finite (AddSubgroup.zmultiples e) := finite_zmultiples π e he hπ hp.out.ne_zero
    rw [ulmDim_map_equiv Φ, ulmDim_prod_eq, ulmDim_map_equiv (chainKerEquiv hen_k m)]
    exact Cardinal.add_lt_aleph0 ih (fpDim_lt_aleph0_of_finite _ _)

/-- **The chain argument on the model.** -/
theorem not_hasScottSentenceIn_dSigma_two_of_model (hen : Function.Injective en)
    (hen_k : ∀ r, k (en r) = j) (hen_surj : ∀ i, k i = j → ∃ r, en r = i)
    (hA : ∀ a : A, ∃ b, p ^ (j + 1) • b = a)
    [Countable (A × CycSum p k)] (hu : ℵ₀ ≤ ulmDim p (A × CycSum p k) j)
    (hs : Infinite (socle p (A × CycSum p k) (j + 1 : ℕ))) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma ((1 : Ordinal.{u}) + 1)) (A × CycSum p k) := by
  let S : ℕ → Language.addGroup.Substructure (A × CycSum p k) := fun m =>
    (chainS p k en A m).toAddGroupSubstructure
  have hS : Monotone S := fun m m' h =>
    AddSubgroup.toAddGroupSubstructure_mono (chainS_mono h)
  refine AlvirChain.statement (A × CycSum p k) 1 S hS ?_ (fun m => ?_) (fun m => ⟨fun g => ?_⟩)
  · rw [AddSubgroup.toAddGroupSubstructure_iSup_eq_top_iff]
    exact iSup_chainS hen
  · exact sigmaElementary_of_bfRel (chainS_mono (Nat.le_succ m))
      (fun n a => bfRel_one_chainS hen hen_k hs m n a) _
  · have g' : (A × CycSum p k) ≃+ chainS p k en A m :=
      (Language.Equiv.comp (AddSubgroup.toAddGroupSubstructureEquiv (chainS p k en A m))
        g).toAddEquiv
    have := ulmDim_map_equiv (p := p) g' j
    exact absurd (this ▸ hu) (not_le.2 (ulmDim_chainS_lt hen hen_k hen_surj hA m))

end Chain

/-! ### The group `G` -/

section Group

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

/-- **No d-`Σ₂` Scott sentence** ([Div, Theorem 4.1], case 5): if the reduced part has finite length
`n`, `u_G(j) = ℵ₀` and `dim P_{j+1} = ℵ₀`, then `G` has no d-`Σ₂` Scott sentence. No hypothesis
(Prüfer's theorem for bounded groups is proved). -/
theorem not_hasScottSentenceIn_dSigma_two_of_ulmDim {n j : ℕ} (hl : reducedLength p G = n)
    (hj : ℵ₀ ≤ ulmDim p G j) (hs : ℵ₀ ≤ socleDim p G (j + 1 : ℕ)) :
    ¬Language.addGroup.HasScottSentenceIn (dSigma (2 : Ordinal.{u})) G := by
  classical
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRn : ∀ x : R, p ^ n • x = 0 := fun x => Subtype.ext <| by
    refine AddSubgroup.disjoint_def.1 hR.disjoint ?_ (R.nsmul_mem x.2 _)
    rw [← ulmSubgroup_reducedLength, hl, ulmSubgroup_natCast]
    exact ⟨x, rfl⟩
  obtain ⟨ι, _, k, ψR, -, hcount, -⟩ := Classical.pruferBounded_ulmDim (p := p) (G := R) n hRn
  have : Infinite {i // k i = j} :=
    Cardinal.infinite_iff.2 (by rwa [← hcount, ← ulmDim_eq_of_isCompl hR])
  obtain ⟨_⟩ := nonempty_denumerable {i // k i = j}
  let eJ := Denumerable.eqv {i // k i = j}
  let en : ℕ → ι := fun r => (eJ.symm r).1
  have hen : Function.Injective en := Subtype.val_injective.comp eJ.symm.injective
  have hen_k : ∀ r, k (en r) = j := fun r => (eJ.symm r).2
  have hen_surj : ∀ i, k i = j → ∃ r, en r = i := fun i hi => ⟨eJ ⟨i, hi⟩, by simp [en]⟩
  let A := divisiblePart p G
  have hA : ∀ a : A, ∃ b, p ^ (j + 1) • b = a := fun a => mem_ulmSubgroup_natCast.1
    (by rw [ulmSubgroup_divisiblePart_eq_top]; exact AddSubgroup.mem_top a)
  let ΦG : G ≃+ A × CycSum p k :=
    (nonempty_prod_addEquiv_of_isCompl hR).some.symm.trans
      (AddEquiv.prodCongr (AddEquiv.refl A) ψR)
  have : Countable (A × CycSum p k) := ΦG.symm.injective.countable
  have hu : ℵ₀ ≤ ulmDim p (A × CycSum p k) j := by rwa [← ulmDim_map_equiv ΦG]
  have hsM : Infinite (socle p (A × CycSum p k) (j + 1 : ℕ)) :=
    infinite_socle_of_aleph0_le (by rwa [← socleDim_map_equiv ΦG])
  have hM := not_hasScottSentenceIn_dSigma_two_of_model (p := p) (k := k) (A := A) hen hen_k
    hen_surj hA hu hsM
  rintro ⟨φ, hc, hsc⟩
  apply hM
  rw [one_add_one_eq_two]
  let gL : G ≃[Language.addGroup] (A × CycSum p k) := ΦG.toAddGroupLEquiv
  refine ⟨φ, hc, fun N _ _ => (hsc N).trans ⟨fun ⟨g⟩ => ⟨g.comp gL.symm⟩, fun ⟨g⟩ => ⟨g.comp gL⟩⟩⟩

/-- **Row 4 of `Classification` at `γ = 0`, ordered form** ([Div, Theorem 4.1], case 5): two
window entries `aᵢ`, `aⱼ` infinite with `i < j` give Scott complexity `Π₃`. Hypothesis: Miller's
theorem (no `Σ₃`). -/
theorem classification_case4_zero_of_lt (hM : Miller.Statement.{0, 0, u, u} Language.addGroup)
    (n : ℕ) (hl : reducedLength p G = ω * 0 + n) (hd : divisibleRank p G ≠ 0)
    (i j : Fin (n + 1)) (hij : i < j) (hi : ℵ₀ ≤ windowSeq p G 0 n i)
    (hj : ℵ₀ ≤ windowSeq p G 0 n j) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 3 : Ordinal.{u})) := by
  have hub := (upperBound ulm_all p G 0 n hl hd).2.2.2 i j hij.ne hi hj
  have e3 : (2 * 0 + 3 : Ordinal.{u}) = 2 + 1 := by norm_num
  rw [e3] at hub ⊢
  refine isScottComplexity_pi_succ_of_miller hM inferInstance hub ?_
  have hin : (i : ℕ) < n := lt_of_lt_of_le hij (Fin.le_last j)
  rw [windowSeq_of_lt _ _ _ _ hin, mul_zero, zero_add] at hi
  have hs : ℵ₀ ≤ socleDim p G ((i : ℕ) + 1 : ℕ) := by
    refine (hj.trans (windowSeq_le_socleDim 0 j)).trans ?_
    rw [mul_zero, zero_add]
    exact socleDim_antitone (Nat.cast_le.2 (Nat.succ_le_of_lt hij))
  simp only [mul_zero, zero_add] at hl
  exact not_hasScottSentenceIn_dSigma_two_of_ulmDim hl hi hs

/-- **Row 4 of `Classification` at `γ = 0`** ([Div, Theorem 4.1], case 5): two window entries
infinite give Scott complexity `Π₃`. Hypothesis: Miller's theorem. -/
theorem classification_case4_zero (hM : Miller.Statement.{0, 0, u, u} Language.addGroup)
    (n : ℕ) (hl : reducedLength p G = ω * 0 + n) (hd : divisibleRank p G ≠ 0)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hi : ℵ₀ ≤ windowSeq p G 0 n i)
    (hj : ℵ₀ ≤ windowSeq p G 0 n j) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 3 : Ordinal.{u})) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact classification_case4_zero_of_lt hM n hl hd i j h hi hj
  · exact classification_case4_zero_of_lt hM n hl hd j i h hj hi

end Group

end AbelianPGroups
