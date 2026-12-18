/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.GammaZero
import AbelianPGroups.Targets.Existence
import Mathlib.Data.ZMod.Basic

/-!
# Absorbing a cyclic summand, and splitting one off

[Div, Lemma 2.3] ("absorbing a cyclic summand"), and the cyclic
direct summand used in [Div, Theorem 4.1], case 4.

## Main results
* (`qfEquiv_comp_of_injOn`, a homomorphism injective on a subgroup containing a tuple preserves
  its quantifier-free type, is in `Tuples/Basic.lean`.)
* `bfRel_one_prod_absorb`, `bfRel_two_prod_absorb` (**[Div, Lemma 2.3 (2), (3)]**, in a general
  form): if every finite subgroup `K₀` of a torsion group `H` misses the image of some injective
  `τ : C →+ H`, then `(H, ā) ≤₁ (H × C, (ā, 0))` and `(H × C) ≤₂ H`. The second is stated for
  empty tuples only; [Div] states (3) for every `ā ∈ H` (only the empty case is used here).
* `exists_hom_of_ulmDim_ne_zero` (from `Targets.PruferBounded`, an argument; it is proved,
  `Classical.pruferBounded`, and discharged at the call sites): if `u_G(j) ≠ 0` there are
  `e ∈ G` with `p^{j+1} e = 0` and `π : G →+ ZMod (p^{j+1})` with `π e = 1`.
* `splitEquiv`: then `G ≃+ ker π × ⟨e⟩`.
* `ulmDim_zmultiples_ne_zero`, `finite_zmultiples`: `⟨e⟩` is finite with `u_{⟨e⟩}(j) ≠ 0`.
* `exists_absorb_hom`: if `P^H_j` is infinite, every finite `K₀ ≤ H` misses the image of an
  injective `τ : ⟨e⟩ →+ H` (the element `f` with `p^j f ∈ P^H_j \ K₀` of [Div, Lemma 2.3 (1)]).
-/

universe u

open scoped Ordinal Cardinal

namespace AbelianPGroups

/-! ### [Div, Lemma 2.3]: absorbing a summand -/

section Absorb

variable {H C : Type u} [AddCommGroup H] [AddCommGroup C]

/-- **[Div, Lemma 2.3 (2)], general form.** Let `H` be torsion and suppose that every finite
subgroup `K₀ ≤ H` misses the image of some injective `τ : C →+ H`. Then for every tuple `a` of
`H`, `(H, a) ≤₁ (H × C, (a, 0))`: a challenge `d` in `H × C` is answered by `σ ∘ d`, where
`σ (h, c) = h + τ c` is injective on `K₀ × C` for `K₀ = ⟨a, fst ∘ d⟩`. -/
theorem bfRel_one_prod_absorb (hH : IsAddTorsion H)
    (hτ : ∀ K₀ : AddSubgroup H, Finite K₀ →
      ∃ τ : C →+ H, Function.Injective τ ∧ ∀ c, τ c ∈ K₀ → τ c = 0)
    {n : ℕ} (a : Fin n → H) :
    BFRel (1 : Ordinal.{u}) a (fun i => ((a i, 0) : H × C)) := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 by simp, bfRel_add_one_iff]
  intro m d
  let K₀ : AddSubgroup H := AddSubgroup.closure (Set.range a ∪ Set.range fun i => (d i).1)
  have hfin : Finite K₀ := by
    have : AddGroup.FG K₀ := AddGroup.closure_finite_fg _
    exact AddCommGroup.finite_of_fg_isAddTorsion K₀ (hH.addSubgroup K₀)
  obtain ⟨τ, hinj, hdisj⟩ := hτ K₀ hfin
  let σ : H × C →+ H := AddMonoidHom.fst H C + τ.comp (AddMonoidHom.snd H C)
  have hσ : ∀ x : H × C, σ x = x.1 + τ x.2 := fun x => rfl
  refine ⟨fun i => σ (d i), ?_⟩
  rw [bfRel_zero_iff]
  have e : Fin.append a (fun i => σ (d i)) =
      σ ∘ Fin.append (fun i => ((a i, 0) : H × C)) d := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hσ]
  rw [e]
  refine qfEquiv_comp_of_injOn σ (K₀.prod ⊤) _ (fun i => ?_) ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact ⟨AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩), AddSubgroup.mem_top _⟩
    · rw [Fin.append_right]
      exact ⟨AddSubgroup.subset_closure (Or.inr ⟨i, rfl⟩), AddSubgroup.mem_top _⟩
  · rintro ⟨h, c⟩ ⟨hh, -⟩ h0
    rw [hσ] at h0
    have hc0 : τ c = 0 := hdisj c (by rw [eq_neg_of_add_eq_zero_right h0]; exact K₀.neg_mem hh)
    have hh0 : h = 0 := by simpa [hc0] using h0
    simp [hinj (hc0.trans τ.map_zero.symm), hh0]

/-- **[Div, Lemma 2.3 (3)], general form, for empty tuples only.** Under the hypotheses of
`bfRel_one_prod_absorb`, `(H × C) ≤₂ H` with empty tuples: a challenge `d` in `H` is answered by
`(d, 0)`. [Div] states (3) for every tuple `ā ∈ H`; the same proof would answer `d` by `(d, 0)`
after `(ā, 0)`, but only the empty case is used in this library. -/
theorem bfRel_two_prod_absorb (hH : IsAddTorsion H)
    (hτ : ∀ K₀ : AddSubgroup H, Finite K₀ →
      ∃ τ : C →+ H, Function.Injective τ ∧ ∀ c, τ c ∈ K₀ → τ c = 0) :
    BFRel (2 : Ordinal.{u}) (Fin.elim0 : Fin 0 → H × C) (Fin.elim0 : Fin 0 → H) := by
  rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, bfRel_elim0_add_one_iff]
  intro m d
  exact ⟨fun i => (d i, 0), bfRel_one_prod_absorb hH hτ d⟩

end Absorb

/-! ### Units of `ZMod (p ^ (j + 1))` and the lift from `ZMod` -/

section ZModLemmas

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- `p ^ m` kills `ZMod (p ^ m)`. -/
theorem pow_nsmul_zmod_eq_zero (m : ℕ) (c : ZMod (p ^ m)) : p ^ m • c = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- In `ZMod (p^{j+1})`, an element `c` with `p^j c ≠ 0` is a unit. -/
theorem isUnit_of_pow_nsmul_ne_zero {j : ℕ} {c : ZMod (p ^ (j + 1))} (h : p ^ j • c ≠ 0) :
    IsUnit c := by
  by_contra hc
  apply h
  rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff
    (Nat.succ_pos j), Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out, not_not] at hc
  obtain ⟨q, hq⟩ := hc
  rw [← ZMod.natCast_zmod_val c, hq, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc,
    ← pow_succ, Nat.cast_mul, ZMod.natCast_self, zero_mul]

variable {G : Type u} [AddCommGroup G]

/-- The homomorphism `ZMod (p^m) →+ G`, `1 ↦ e`, for `p^m e = 0`. -/
noncomputable def zmodLift (m : ℕ) (e : G) (he : p ^ m • e = 0) : ZMod (p ^ m) →+ G :=
  ZMod.lift (p ^ m) ⟨zmultiplesHom G e, by
    rw [zmultiplesHom_apply, natCast_zsmul, he]⟩

omit hp in
theorem zmodLift_intCast (m : ℕ) (e : G) (he : p ^ m • e = 0) (z : ℤ) :
    zmodLift m e he (z : ZMod (p ^ m)) = z • e := by
  rw [zmodLift, ZMod.lift_coe]
  rfl

omit hp in
theorem zmodLift_mem (m : ℕ) (e : G) (he : p ^ m • e = 0) (t : ZMod (p ^ m)) :
    zmodLift m e he t ∈ AddSubgroup.zmultiples e := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  rw [zmodLift_intCast]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨z, rfl⟩

end ZModLemmas

/-! ### A cyclic direct summand from `PruferBounded` -/

section Summand

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- An element of `P_j \ P_{j+1}` is `p^j e` for some `e`, and its class in `G / p^{j+1} G` is
nonzero. -/
theorem exists_pow_nsmul_of_ulmDim_ne_zero {j : ℕ} (hu : ulmDim p G j ≠ 0) :
    ∃ e : G, p ^ (j + 1) • e = 0 ∧
      p ^ j • e ∉ (nsmulAddMonoidHom (p ^ (j + 1)) : G →+ G).range := by
  rw [Ne, ulmDim_eq_zero_iff, IsConcreteLE.not_le_iff_exists] at hu
  obtain ⟨x, hx, hx'⟩ := hu
  rw [mem_socle] at hx hx'
  obtain ⟨hxj, hpx⟩ := hx
  obtain ⟨e, rfl⟩ := mem_ulmSubgroup_natCast.1 hxj
  refine ⟨e, by rw [pow_succ', ← smul_smul, hpx], fun hr => hx' ⟨?_, hpx⟩⟩
  rwa [← Nat.cast_succ, ulmSubgroup_natCast]

/-- **A cyclic summand of order `p^{j+1}`** ([Div, Theorem 4.1], case 4), from
Prüfer's theorem for the bounded group `G / p^{j+1} G`: if `u_G(j) ≠ 0` there are `e ∈ G` with
`p^{j+1} e = 0` and `π : G →+ ZMod (p^{j+1})` with `π e = 1`. Take `x = p^j e ∈ P_j \ P_{j+1}`;
in a decomposition `G / p^{j+1} G ≅ ⨁ ZMod (p^{kᵢ+1})` some coordinate `i` of `e` has
`p^j • eᵢ ≠ 0`, so `kᵢ = j` and `eᵢ` is a unit; `π` is that coordinate divided by `eᵢ`. -/
theorem exists_hom_of_ulmDim_ne_zero (hPB : Targets.PruferBounded.{u} p) [Countable G] {j : ℕ}
    (hu : ulmDim p G j ≠ 0) :
    ∃ (e : G) (π : G →+ ZMod (p ^ (j + 1))), p ^ (j + 1) • e = 0 ∧ π e = 1 := by
  obtain ⟨e, he, hne⟩ := exists_pow_nsmul_of_ulmDim_ne_zero hu
  let N : AddSubgroup G := (nsmulAddMonoidHom (p ^ (j + 1)) : G →+ G).range
  have hQc : Countable (G ⧸ N) := (QuotientAddGroup.mk'_surjective N).countable
  have hQ : ∀ q : G ⧸ N, p ^ (j + 1) • q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H g => rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨g, rfl⟩
  obtain ⟨ι, _, k, hk, ⟨ψ⟩⟩ := hPB (G := G ⧸ N) (j + 1) hQ
  let π₀ : ∀ i : ι, G →+ ZMod (p ^ (k i + 1)) := fun i =>
    (DFinsupp.evalAddMonoidHom i).comp (ψ.toAddMonoidHom.comp (QuotientAddGroup.mk' N))
  have hπ₀ : ∀ i (g : G), π₀ i g = ψ (QuotientAddGroup.mk g) i := fun _ _ => rfl
  -- some coordinate of `e` survives `p^j`
  obtain ⟨i, hi⟩ : ∃ i, p ^ j • π₀ i e ≠ 0 := by
    by_contra! hall
    refine hne ((QuotientAddGroup.eq_zero_iff _).1 (ψ.injective ?_))
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, map_zero]
    exact DFinsupp.ext fun i => (map_nsmul (DFinsupp.evalAddMonoidHom i :
      (DirectSum ι fun i => ZMod (p ^ (k i + 1))) →+ _) (p ^ j) _).trans (hall i)
  -- so `k i = j`
  have hki : k i = j := by
    have h1 := hk i
    by_contra hne'
    apply hi
    rw [show j = j - (k i + 1) + (k i + 1) by omega, pow_add p (j - (k i + 1)) (k i + 1),
      ← smul_smul, pow_nsmul_zmod_eq_zero, nsmul_zero]
  have key : ∀ (K : ℕ), K = j → ∀ π₁ : G →+ ZMod (p ^ (K + 1)), p ^ j • π₁ e ≠ 0 →
      ∃ π : G →+ ZMod (p ^ (j + 1)), π e = 1 := by
    rintro K rfl π₁ h
    have hu := isUnit_of_pow_nsmul_ne_zero h
    refine ⟨(AddMonoidHom.mulLeft (↑hu.unit⁻¹ : ZMod (p ^ (K + 1)))).comp π₁, ?_⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
    exact hu.val_inv_mul
  obtain ⟨π, hπ⟩ := key (k i) hki (π₀ i) hi
  exact ⟨e, π, he, hπ⟩

variable {m : ℕ} (π : G →+ ZMod (p ^ m)) (e : G) (he : p ^ m • e = 0) (hπ : π e = 1)
include he hπ

omit hp in
theorem map_zmodLift (t : ZMod (p ^ m)) : π (zmodLift m e he t) = t := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  rw [zmodLift_intCast, map_zsmul, hπ, zsmul_one]

omit hp in
theorem zmodLift_map_of_mem {b : G} (hb : b ∈ AddSubgroup.zmultiples e) :
    zmodLift m e he (π b) = b := by
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
  rw [map_zsmul, hπ, zsmul_one, zmodLift_intCast]

/-- **The splitting** `G ≃+ ker π × ⟨e⟩` for `π e = 1`, `p^m e = 0`. -/
noncomputable def splitEquiv : G ≃+ π.ker × AddSubgroup.zmultiples e where
  toFun g := (⟨g - zmodLift m e he (π g), by
      rw [AddMonoidHom.mem_ker, map_sub, map_zmodLift π e he hπ, sub_self]⟩,
    ⟨zmodLift m e he (π g), zmodLift_mem m e he _⟩)
  invFun x := (x.1 : G) + x.2
  left_inv g := by simp
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [AddMonoidHom.mem_ker] at ha
    have hab : π (a + b) = π b := by rw [map_add, ha, zero_add]
    ext <;> simp [hab, zmodLift_map_of_mem π e he hπ hb]
  map_add' g g' := by
    ext
    · simp only [map_add, Prod.fst_add, AddSubgroup.coe_add]
      abel
    · simp only [map_add, Prod.snd_add, AddSubgroup.coe_add]

omit hp in
/-- `⟨e⟩` is finite. -/
theorem finite_zmultiples (hm : p ≠ 0) : Finite (AddSubgroup.zmultiples e) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hm⟩
  refine Finite.of_surjective (fun t : ZMod (p ^ m) => (⟨zmodLift m e he t,
    zmodLift_mem m e he t⟩ : AddSubgroup.zmultiples e)) ?_
  rintro ⟨b, hb⟩
  exact ⟨π b, Subtype.ext (zmodLift_map_of_mem π e he hπ hb)⟩

omit hp in
/-- `π` is injective on `⟨e⟩`. -/
theorem injective_comp_subtype :
    Function.Injective (π.comp (AddSubgroup.zmultiples e).subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨b, hb⟩ (h0 : π b = 0)
  simpa [h0] using (zmodLift_map_of_mem π e he hπ hb).symm

end Summand

section SummandUlm

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- `u_{⟨e⟩}(j) ≠ 0` for `π e = 1` in `ZMod (p^{j+1})`: `p^j e ∈ P_j` is not divisible by
`p^{j+1}` in `⟨e⟩`, since `π (p^j e) = p^j ≠ 0`. -/
theorem ulmDim_zmultiples_ne_zero {j : ℕ} (π : G →+ ZMod (p ^ (j + 1))) (e : G)
    (he : p ^ (j + 1) • e = 0) (hπ : π e = 1) :
    ulmDim p (AddSubgroup.zmultiples e) j ≠ 0 := by
  rw [Ne, ulmDim_eq_zero_iff]
  intro hle
  let e' : AddSubgroup.zmultiples e := ⟨e, AddSubgroup.mem_zmultiples e⟩
  have hy : p ^ j • e' ∈ socle p (AddSubgroup.zmultiples e) j := by
    rw [mem_socle]
    refine ⟨mem_ulmSubgroup_natCast.2 ⟨e', rfl⟩, Subtype.ext ?_⟩
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, e']
    rw [smul_smul, ← pow_succ', he]
  have hy' := (mem_socle.1 (hle hy)).1
  rw [← Nat.cast_succ, mem_ulmSubgroup_natCast] at hy'
  obtain ⟨z, hz⟩ := hy'
  have h1 := congrArg (fun x : AddSubgroup.zmultiples e => π x) hz
  simp only [AddSubgroup.coe_nsmul, map_nsmul, e', hπ, pow_nsmul_zmod_eq_zero] at h1
  rw [nsmul_eq_mul, mul_one, eq_comm, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h1
  omega

end SummandUlm

/-! ### The absorbing homomorphism of [Div, Lemma 2.3 (1)] -/

section AbsorbHom

variable {p : ℕ} [hp : Fact p.Prime] {H : Type u} [AddCommGroup H]

/-- If `p w = 0`, `w ∉ K₀`, and `q • w ∈ K₀`, then `p ∣ q`. -/
theorem dvd_of_zsmul_mem {K₀ : AddSubgroup H} {w : H} (hw : p • w = 0) (hwK : w ∉ K₀) {q : ℤ}
    (hq : q • w ∈ K₀) : (p : ℤ) ∣ q := by
  by_contra hndvd
  obtain ⟨a, b, hab⟩ :=
    (Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd.2 hndvd
  have hw' : (p : ℤ) • w = 0 := by rw [natCast_zsmul, hw]
  have : w = b • (q • w) := by
    calc w = (a * p + b * q) • w := by rw [hab, one_zsmul]
      _ = b • (q • w) := by rw [add_zsmul, mul_zsmul, hw', zsmul_zero, zero_add, mul_zsmul]
  exact hwK (this ▸ K₀.zsmul_mem hq b)

/-- **[Div, Lemma 2.3 (1)], the key step.** If `p^j f = w` with `p w = 0` and `w ∉ K₀`, then the
cyclic group `⟨f⟩` meets `K₀` only in `0`: by induction, `z • f ∈ K₀` forces `p^s ∣ z` for every
`s ≤ j + 1`. -/
theorem zsmul_eq_zero_of_mem {K₀ : AddSubgroup H} {f : H} {j : ℕ} (hw : p • (p ^ j • f) = 0)
    (hwK : p ^ j • f ∉ K₀) {z : ℤ} (hz : z • f ∈ K₀) : z • f = 0 := by
  have key : ∀ s ≤ j + 1, ((p : ℤ) ^ s ∣ z) := by
    intro s
    induction s with
    | zero => intro _; exact one_dvd z
    | succ s ih =>
      intro hs
      obtain ⟨q, rfl⟩ := ih (by omega)
      have hmem : q • (p ^ j • f) ∈ K₀ := by
        have : q • (p ^ j • f) = ((p : ℤ) ^ (j - s)) • (((p : ℤ) ^ s * q) • f) := by
          rw [smul_smul, ← mul_assoc, ← pow_add, show j - s + s = j by omega, mul_comm,
            mul_zsmul, ← natCast_zsmul, Nat.cast_pow]
        rw [this]
        exact K₀.zsmul_mem hz _
      obtain ⟨r, rfl⟩ := dvd_of_zsmul_mem hw hwK hmem
      exact ⟨r, by ring⟩
  obtain ⟨q, rfl⟩ := key (j + 1) le_rfl
  have h0 : ((p : ℤ) ^ (j + 1)) • f = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul, pow_succ', ← smul_smul, hw]
  rw [mul_comm, mul_zsmul, h0, zsmul_zero]

/-- **[Div, Lemma 2.3 (1)].** If `P^H_j` is infinite and `ρ : C →+ ZMod (p^{j+1})` is injective,
then every finite `K₀ ≤ H` misses the image of an injective `τ : C →+ H`: pick
`w ∈ P^H_j \ K₀`, `f` with `p^j f = w`, and `τ = (1 ↦ f) ∘ ρ`. -/
theorem exists_absorb_hom {C : Type u} [AddCommGroup C] {j : ℕ}
    (hinf : Infinite (socle p H j)) (ρ : C →+ ZMod (p ^ (j + 1))) (hρ : Function.Injective ρ)
    (K₀ : AddSubgroup H) (hK : Finite K₀) :
    ∃ τ : C →+ H, Function.Injective τ ∧ ∀ c, τ c ∈ K₀ → τ c = 0 := by
  obtain ⟨w, hw, hwK⟩ := IsConcreteLE.not_le_iff_exists.1 fun hle : socle p H j ≤ K₀ =>
    have := Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
    not_finite (socle p H j)
  obtain ⟨hwj, hpw⟩ := mem_socle.1 hw
  obtain ⟨f, rfl⟩ := mem_ulmSubgroup_natCast.1 hwj
  have hf : p ^ (j + 1) • f = 0 := by rw [pow_succ', ← smul_smul, hpw]
  let ψ := zmodLift (j + 1) f hf
  have hord : addOrderOf f = p ^ (j + 1) :=
    addOrderOf_eq_prime_pow (fun h0 => hwK (h0 ▸ K₀.zero_mem)) hf
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun t ht => ?_
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 (by rwa [zmodLift_intCast] at ht)
  refine ⟨ψ.comp ρ, hψ.comp hρ, fun c hc => ?_⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (ρ c)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, ← hz, ψ, zmodLift_intCast] at hc ⊢
  exact zsmul_eq_zero_of_mem hpw hwK hc

end AbsorbHom

end AbelianPGroups
