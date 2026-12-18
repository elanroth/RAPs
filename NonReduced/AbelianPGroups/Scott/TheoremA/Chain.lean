/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.DirectSum
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.ForMathlib.Divisible

/-!
# Theorem A, step 2: the chain `H_k` ([Sc, Lemmas 5.3, 5.4, Prop. 5.6])

[Sc, Section 5] (Lemma 5.3 = D2-kernel, Lemma 5.4 = D2-pullback, Prop. 5.6 =
D2-chain). Fix a divisible group `D`, groups `X o` (`o : ULift ℕ`) and
maps `θ o : X o →+ D` with `θ 0 = 0` and, for `o ≠ 0`, `θ o (P^{X o}_β) ⊇ D[p]` for every
`β < σ`. Put `R* = ⨁ o, X o` and, for `k : ℕ`,

* `Q_k = {r ∈ R* | θ_o(r_o) = 0 for o > k}` (the `C' ⊕ ⨁_{l ≤ k} R_l ⊕ ⨁_{l > k} B_l` of [Sc],
  `B_l = ker θ_l`; here every summand `X o` is one of the `R_l` of [Sc], and `X 0` plays `C'`);
* `ψ_k = Σ_{o ≤ k} p^{k-o} θ_o ∘ pr_o : R* →+ D`;
* `H_k = {(u, r) ∈ D × R* | r ∈ Q_k, p^k u = ψ_k(r)}`.

In Lean these are `chainQ θ k`, `chainPsi p θ k`, `chainH p θ k`, and the projection
`chainProj θ k : H_k →+ R*` (the lemma names `mem_Q`, `ψ_succ`, `mem_H`, `ulmDim_H`, … use the
short letters).

## Deviation from [Sc]
[Sc] proves Lemma 5.3 (kernels are isotype with the same Ulm invariants) and Lemma 5.4
(heights in `H_k` are read in `Q_k`) separately and combines them coordinatewise.
Here one induction proves the combined statement directly (`mem_ulmSubgroup_H_iff`): for
`β ≤ σ`, `x ∈ (H_k)_β ↔ x.2 ∈ R*_β`. It gives at once Prop. 5.6(4) of [Sc] (heights
agree along the chain below `σ`) and, with one correction step, (5) (`u_{H_k}(β) = u_{R*}(β)` for
`β < σ`, `ulmDim_H`). Clause (6) (lengths) is not needed, since the elementarity is proved
with Lemma M ((M2)/(M3)), which asks only for data below `σ` (see `Scott/TheoremA.lean`).

## Main results
* `mem_H`, `H_mono_succ`, `H_monotone`, `exists_mem_H`, `iSup_H` (Prop. 5.6(1), (2));
* `mem_ulmSubgroup_H_iff` (heights below `σ`);
* `ulmDim_H` (Ulm invariants below `σ`);
* `socleDim_le_socleDim_H` (room below `σ`, from `X 0`);
* `isReduced_H` (Prop. 5.6(3)).

The helpers `TheoremAChain.map_socle_le` (homomorphisms map socles into socles) and
`TheoremAChain.exists_nsmul_eq` (`n • ·` is onto in a divisible group) are in
`Invariants/Socle.lean` and `ForMathlib/Divisible.lean`.
-/

universe u

open Cardinal Order

namespace AbelianPGroups.TheoremAChain

open ZippinA

variable {p : ℕ}

/-! ### The data -/

section Defs

variable {D : Type u} [AddCommGroup D] {X : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (X o)]
  (θ : ∀ o, X o →+ D)

/-- `Q_k`: the coordinates `o > k` lie in `ker θ_o`. -/
def chainQ (k : ℕ) : AddSubgroup (DirectSum (ULift.{u} ℕ) X) :=
  ⨅ o : ULift.{u} ℕ, ⨅ (_ : k < o.down),
    ((θ o).comp (DFinsupp.evalAddMonoidHom o : DirectSum (ULift.{u} ℕ) X →+ X o)).ker

theorem mem_Q {k : ℕ} {r : DirectSum (ULift.{u} ℕ) X} :
    r ∈ chainQ θ k ↔ ∀ o : ULift.{u} ℕ, k < o.down → θ o (r o) = 0 := by
  simp only [chainQ, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
  rfl

theorem Q_mono {k : ℕ} : chainQ θ k ≤ chainQ θ (k + 1) := fun r hr =>
  (mem_Q θ).2 fun o ho => (mem_Q θ).1 hr o (by omega)

/-- A single coordinate `i ≤ k` lies in `Q_k`. -/
private theorem of_mem_Q {k : ℕ} {i : ULift.{u} ℕ} (hi : i.down ≤ k) (x : X i) :
    DirectSum.of X i x ∈ chainQ θ k := by
  classical
  exact (mem_Q θ).2 fun o ho => by rw [DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; omega), map_zero]

private theorem Q_monotone : Monotone (chainQ θ) := monotone_nat_of_le_succ fun _ => Q_mono θ

variable (p) in
/-- `ψ_k = Σ_{o ≤ k} p^{k-o} θ_o ∘ pr_o`. -/
noncomputable def chainPsi (k : ℕ) : DirectSum (ULift.{u} ℕ) X →+ D :=
  DirectSum.toAddMonoid fun o => if o.down ≤ k then p ^ (k - o.down) • θ o else 0

theorem ψ_of (k : ℕ) (o : ULift.{u} ℕ) (x : X o) :
    chainPsi p θ k (DirectSum.of X o x) = if o.down ≤ k then p ^ (k - o.down) • θ o x else 0 := by
  rw [chainPsi, DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

/-- `ψ_{k+1} = p ψ_k + θ_{k+1} ∘ pr_{k+1}`. -/
theorem ψ_succ (k : ℕ) (r : DirectSum (ULift.{u} ℕ) X) :
    chainPsi p θ (k + 1) r = p • chainPsi p θ k r + θ ⟨k + 1⟩ (r (⟨k + 1⟩ : ULift.{u} ℕ)) := by
  classical
  induction r using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ha, hb, map_add, DirectSum.add_apply, map_add, smul_add]
    abel
  | of o x =>
    rw [ψ_of, ψ_of]
    by_cases ho : o = ⟨k + 1⟩
    · subst ho
      rw [DirectSum.of_eq_same, ite_eq_left le_rfl, ite_eq_right (by simp), smul_zero, zero_add,
        Nat.sub_self, pow_zero, one_smul]
    have ho' : o.down ≠ k + 1 := fun h => ho (ULift.ext h)
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm ho), map_zero, add_zero]
    by_cases hk : o.down ≤ k
    · rw [ite_eq_left (by omega), ite_eq_left hk, smul_smul, ← pow_succ',
        show k - o.down + 1 = k + 1 - o.down by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hk, smul_zero]

theorem ψ_zero (h0 : θ ⟨0⟩ = 0) : chainPsi p θ 0 = 0 := by
  refine DirectSum.addHom_ext fun o x => ?_
  rw [ψ_of, AddMonoidHom.zero_apply]
  split_ifs with h
  · obtain rfl : o = ⟨0⟩ := ULift.ext (Nat.le_zero.1 h)
    rw [h0, AddMonoidHom.zero_apply, smul_zero]
  · rfl

theorem ψ_succ_of_mem {k : ℕ} {r : DirectSum (ULift.{u} ℕ) X} (hr : r ∈ chainQ θ k) :
    chainPsi p θ (k + 1) r = p • chainPsi p θ k r := by
  rw [ψ_succ, (mem_Q θ).1 hr ⟨k + 1⟩ (Nat.lt_succ_self k), add_zero]

theorem ψ_add_of_mem {k : ℕ} {r : DirectSum (ULift.{u} ℕ) X} (hr : r ∈ chainQ θ k) (N : ℕ) :
    chainPsi p θ (k + N) r = p ^ N • chainPsi p θ k r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← add_assoc, ψ_succ_of_mem θ (Q_monotone θ (Nat.le_add_right k N) hr), ih, smul_smul,
      ← pow_succ']

variable (p) in
/-- `H_k = {(u, r) | r ∈ Q_k, p^k u = ψ_k(r)}`. -/
noncomputable def chainH (k : ℕ) : AddSubgroup (D × DirectSum (ULift.{u} ℕ) X) :=
  (chainQ θ k).comap (AddMonoidHom.snd D _) ⊓
    ((p ^ k) • AddMonoidHom.fst D (DirectSum (ULift.{u} ℕ) X) -
      (chainPsi p θ k).comp (AddMonoidHom.snd D _)).ker

theorem mem_H {k : ℕ} {x : D × DirectSum (ULift.{u} ℕ) X} :
    x ∈ chainH p θ k ↔ x.2 ∈ chainQ θ k ∧ p ^ k • x.1 = chainPsi p θ k x.2 := by
  simp only [chainH, AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddMonoidHom.mem_ker,
    AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, sub_eq_zero]

theorem H_mono_succ (k : ℕ) : chainH p θ k ≤ chainH p θ (k + 1) := by
  intro x hx
  obtain ⟨hQ, he⟩ := (mem_H θ).1 hx
  refine (mem_H θ).2 ⟨Q_mono θ hQ, ?_⟩
  rw [ψ_succ_of_mem θ hQ, ← he, smul_smul, ← pow_succ']

theorem H_monotone : Monotone (chainH p θ) := monotone_nat_of_le_succ (H_mono_succ θ)

end Defs

/-! ### Every element lies in some `H_k` -/

section Union

variable {D : Type u} [AddCommGroup D] {X : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (X o)]
  (θ : ∀ o, X o →+ D) [IsPPrimary p D]

theorem exists_mem_Q (r : DirectSum (ULift.{u} ℕ) X) : ∃ m, r ∈ chainQ θ m := by
  classical
  refine ⟨r.support.sup fun o => o.down, (mem_Q θ).2 fun o ho => ?_⟩
  have : o ∉ r.support := fun hs => by
    have := Finset.le_sup (f := fun o : ULift.{u} ℕ => o.down) hs
    omega
  rw [DFinsupp.notMem_support_iff.1 this, map_zero]

theorem exists_mem_H (x : D × DirectSum (ULift.{u} ℕ) X) : ∃ k, x ∈ chainH p θ k := by
  classical
  obtain ⟨m, hm⟩ := exists_mem_Q θ x.2
  obtain ⟨N, hN⟩ := IsPPrimary.exists_pow (p := p) (p ^ m • x.1 - chainPsi p θ m x.2)
  refine ⟨m + N, (mem_H θ).2 ⟨Q_monotone θ (Nat.le_add_right m N) hm, ?_⟩⟩
  rw [smul_sub, sub_eq_zero] at hN
  rw [ψ_add_of_mem θ hm, ← hN, smul_smul, ← pow_add, add_comm]

theorem iSup_H : (⨆ k, chainH p θ k) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨k, hk⟩ := exists_mem_H (p := p) θ x
  exact AddSubgroup.mem_iSup_of_mem k hk

end Union

/-! ### Heights in `H_k` below `σ` -/

section Heights

variable [hp : Fact p.Prime] {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ]
  {X : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (X o)] (θ : ∀ o, X o →+ D)
  {σ : Ordinal.{u}}

/-- The hypothesis on the `θ o`: onto `D[p]` from every level below `σ`, except `θ 0 = 0`. -/
structure ThetaHyp (p : ℕ) (θ : ∀ o, X o →+ D) (σ : Ordinal.{u}) : Prop where
  zero : θ ⟨0⟩ = 0
  surj : ∀ o : ULift.{u} ℕ, o.down ≠ 0 → ∀ β < σ, ∀ e : D, p • e = 0 →
    ∃ z ∈ socle p (X o) β, θ o z = e

variable {θ}

omit hp [DivisibleBy D ℤ] in
theorem ThetaHyp.surj' (hθ : ThetaHyp p θ σ) (o : ULift.{u} ℕ) {β : Ordinal.{u}} (hβ : β < σ)
    (v : X o) (hv : p • θ o v = 0) : ∃ z ∈ socle p (X o) β, θ o z = θ o v := by
  by_cases ho : o.down = 0
  · obtain rfl : o = ⟨0⟩ := ULift.ext ho
    exact ⟨0, zero_mem _, by rw [hθ.zero]; rfl⟩
  · exact hθ.surj o ho β hβ _ hv

omit hp [DivisibleBy D ℤ] in
/-- **The correction step.** On a set `S` of coordinates, an element whose `θ`-values lie in
`D[p]` agrees in `θ` with an element of `P^{R*}_β` supported on `S`. -/
theorem exists_corr (hθ : ThetaHyp p θ σ) (S : Set (ULift.{u} ℕ)) {β : Ordinal.{u}}
    (hβ : β < σ) (y : DirectSum (ULift.{u} ℕ) X) (hy : ∀ o ∈ S, p • θ o (y o) = 0) :
    ∃ z ∈ socle p (DirectSum (ULift.{u} ℕ) X) β, (∀ o ∉ S, z o = 0) ∧
      ∀ o ∈ S, θ o (z o) = θ o (y o) := by
  classical
  choose c hc hcθ using fun o (v : X o) (hv : p • θ o v = 0) => hθ.surj' o hβ v hv
  let corr : ∀ o, X o → X o := fun o v =>
    if h : o ∈ S ∧ θ o v ≠ 0 ∧ p • θ o v = 0 then c o v h.2.2 else 0
  have hcorr0 : ∀ o, corr o 0 = 0 := fun o => by simp [corr]
  let z : DirectSum (ULift.{u} ℕ) X := DFinsupp.mapRange corr hcorr0 y
  have hz : ∀ o, z o = corr o (y o) := fun o => DFinsupp.mapRange_apply _ _ _ _
  refine ⟨z, mem_socle_directSum.2 fun o => ?_, fun o ho => ?_, fun o ho => ?_⟩ <;>
    rw [hz] <;> simp only [corr]
  · split_ifs with h
    · exact hc o _ h.2.2
    · exact zero_mem _
  · exact dite_eq_right fun h => absurd h.1 ho
  · by_cases h0 : θ o (y o) = 0
    · rw [dite_eq_right (fun h => h.2.1 h0), map_zero, h0]
    · rw [dite_eq_left ⟨ho, h0, hy o ho⟩]
      exact hcθ o _ _

variable (θ) in
/-- The map `H_k → R*`, `(u, r) ↦ r`. -/
noncomputable def chainProj (k : ℕ) : chainH p θ k →+ DirectSum (ULift.{u} ℕ) X :=
  (AddMonoidHom.snd D _).comp (chainH p θ k).subtype

omit hp [DivisibleBy D ℤ] in
@[simp] theorem proj_apply (k : ℕ) (x : chainH p θ k) : chainProj θ k x = (x : D × _).2 := rfl

/-- **Heights in `H_k` below `σ`** ([Sc, Lemma 5.4(2)] composed with Lemma 5.3(i)): for
`β ≤ σ`, `x ∈ (H_k)_β ↔ x.2 ∈ R*_β`. -/
theorem mem_ulmSubgroup_H_iff (hθ : ThetaHyp p θ σ) (k : ℕ) {β : Ordinal.{u}} (hβ : β ≤ σ)
    (x : chainH p θ k) :
    x ∈ ulmSubgroup p (chainH p θ k) β ↔
      (x : D × DirectSum (ULift.{u} ℕ) X).2 ∈ ulmSubgroup p (DirectSum (ULift.{u} ℕ) X) β := by
  classical
  refine ⟨fun hx => map_ulmSubgroup_le (chainProj θ k) β ⟨x, hx, rfl⟩, ?_⟩
  induction β using WellFoundedLT.induction generalizing x with
  | ind β ih =>
  refine fun hx2 => mem_ulmSubgroup_iff.2 fun γ hγ => ?_
  have hγσ : γ < σ := hγ.trans_le hβ
  obtain ⟨⟨u, r⟩, hx⟩ := x
  obtain ⟨hrQ, hur⟩ := (mem_H θ).1 hx
  change r ∈ _ at hx2
  obtain ⟨s, hs, hps⟩ := mem_mulP.1 (mem_mulP_ulmSubgroup_of_lt hγ hx2)
  -- correct `s` on the coordinates `o > k`
  obtain ⟨z, hz, -, hzθ⟩ := exists_corr hθ {o | k < o.down} hγσ s (fun o ho => by
    rw [← map_nsmul, ← directSum_nsmul_apply, hps]
    exact (mem_Q θ).1 hrQ o ho)
  have hpz : p • z = 0 := (mem_socle.1 hz).2
  set s' := s - z with hs'
  have hs'Q : s' ∈ chainQ θ k := (mem_Q θ).2 fun o ho => by
    rw [hs', DirectSum.sub_apply, map_sub, hzθ o ho, sub_self]
  have hs'γ : s' ∈ ulmSubgroup p _ γ := sub_mem hs (socle_le_ulmSubgroup _ hz)
  have hps' : p • s' = r := by rw [hs', smul_sub, hpz, sub_zero, hps]
  obtain ⟨u', hu'⟩ := exists_nsmul_eq (pow_ne_zero k hp.out.ne_zero) (chainPsi p θ k s')
  let y1 : chainH p θ k := ⟨(u', s'), (mem_H θ).2 ⟨hs'Q, hu'⟩⟩
  have hy1 : y1 ∈ ulmSubgroup p (chainH p θ k) γ := ih γ hγ hγσ.le y1 hs'γ
  -- the rest `(c, 0)`, with `p^k c = 0`
  set c := u - p • u' with hc
  have hkc : p ^ k • c = 0 := by
    rw [hc, smul_sub, hur, smul_comm, hu', ← map_nsmul, hps', sub_self]
  obtain ⟨y2, hy2, hpy2⟩ : ∃ y2 ∈ ulmSubgroup p (chainH p θ k) γ,
      ((p • y2 : chainH p θ k) : D × DirectSum (ULift.{u} ℕ) X) = (c, 0) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, zero_mem _, ?_⟩
      rw [pow_zero, one_smul] at hkc
      rw [smul_zero, hkc]; rfl
    · obtain ⟨w, hw⟩ := exists_nsmul_eq hp.out.ne_zero c
      have he : p • (p ^ k • w) = 0 := by rw [smul_comm, hw, hkc]
      obtain ⟨z', hz', hz'θ⟩ := hθ.surj ⟨k⟩ (by simp; omega) γ hγσ _ he
      have hofψ : p ^ k • w = chainPsi p θ k (DirectSum.of X ⟨k⟩ z') := by
        rw [ψ_of, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_smul, hz'θ]
      let y2 : chainH p θ k :=
        ⟨(w, DirectSum.of X ⟨k⟩ z'), (mem_H θ).2 ⟨of_mem_Q θ le_rfl z', hofψ⟩⟩
      refine ⟨y2, ih γ hγ hγσ.le y2
        (map_ulmSubgroup_le (DirectSum.of X ⟨k⟩) γ ⟨z', socle_le_ulmSubgroup _ hz', rfl⟩), ?_⟩
      · change (p • w, p • DirectSum.of X ⟨k⟩ z') = (c, 0)
        rw [hw, ← map_nsmul, (mem_socle.1 hz').2, map_zero]
  refine ⟨y1 + y2, add_mem hy1 hy2, Subtype.ext ?_⟩
  rw [smul_add, AddSubgroup.coe_add, hpy2]
  change (p • u' + c, p • s' + 0) = (u, r)
  rw [hc, hps', add_zero, add_sub_cancel]

/-- Membership below `σ` does not depend on `k`. -/
theorem mem_ulmSubgroup_H_succ_iff (hθ : ThetaHyp p θ σ) (k : ℕ) {β : Ordinal.{u}}
    (hβ : β ≤ σ) (x : chainH p θ k) :
    AddSubgroup.inclusion (H_mono_succ θ k) x ∈ ulmSubgroup p (chainH p θ (k + 1)) β ↔
      x ∈ ulmSubgroup p (chainH p θ k) β := by
  rw [mem_ulmSubgroup_H_iff hθ k hβ, mem_ulmSubgroup_H_iff hθ (k + 1) hβ,
    AddSubgroup.coe_inclusion]

/-- **Ulm invariants of `H_k` below `σ`** (Prop. 5.6(5)): `u_{H_k}(β) = u_{R*}(β)`. -/
theorem ulmDim_H (hθ : ThetaHyp p θ σ) (hσ : IsSuccLimit σ) (k : ℕ) {β : Ordinal.{u}}
    (hβ : β < σ) : ulmDim p (chainH p θ k) β = ulmDim p (DirectSum (ULift.{u} ℕ) X) β := by
  classical
  have hβ1 : β + 1 < σ := hσ.add_one_lt hβ
  refine fpDim_eq_of_bijective (chainProj θ k) (map_socle_le _ β)
    ((AddSubgroup.map_mono inf_le_right).trans (map_socle_le _ (β + 1)))
    (mulP_inf_torsionBy_le _ _) (mulP_inf_torsionBy_le _ _) ?_ ?_
  · exact fun x hx hfx => mem_socle.2 ⟨(mem_ulmSubgroup_H_iff hθ k hβ1.le x).2
      (mem_socle.1 hfx).1, (mem_socle.1 hx).2⟩
  · intro y hy
    obtain ⟨hyβ, hpy⟩ := mem_socle.1 hy
    obtain ⟨z, hz, -, hzθ⟩ := exists_corr hθ {o | k ≤ o.down} hβ1 y (fun o _ => by
      rw [← map_nsmul, ← directSum_nsmul_apply, hpy, DirectSum.zero_apply, map_zero])
    have hpz : p • z = 0 := (mem_socle.1 hz).2
    set y' := y - z with hy'
    have hpy' : p • y' = 0 := by rw [hy', smul_sub, hpy, hpz, sub_zero]
    have hy'Q : y' ∈ chainQ θ k := (mem_Q θ).2 fun o ho => by
      rw [hy', DirectSum.sub_apply, map_sub, hzθ o (le_of_lt ho), sub_self]
    have hψ : chainPsi p θ k y' = 0 := by
      rcases k with _ | k
      · rw [ψ_zero θ hθ.zero, AddMonoidHom.zero_apply]
      · rw [ψ_succ, ← map_nsmul, hpy', map_zero, zero_add, hy', DirectSum.sub_apply, map_sub,
          hzθ ⟨k + 1⟩ (le_refl (k + 1)), sub_self]
    let x : chainH p θ k := ⟨(0, y'), (mem_H θ).2 ⟨hy'Q, by rw [smul_zero, hψ]⟩⟩
    refine ⟨x, mem_socle.2 ⟨(mem_ulmSubgroup_H_iff hθ k hβ.le x).2
      (sub_mem hyβ (ulmSubgroup_add_one_le β (mem_socle.1 hz).1)), Subtype.ext ?_⟩, ?_⟩
    · change (p • (0 : D), p • y') = (0, 0)
      rw [smul_zero, hpy']
    · change y - y' ∈ _
      rwa [hy', sub_sub_cancel]

/-- **Room below `σ`.** `X 0` embeds in `H_k` with heights preserved below `σ`, so
`dim P^{H_k}_β ≥ dim P^{X 0}_β`. -/
theorem socleDim_le_socleDim_H (hθ : ThetaHyp p θ σ) (k : ℕ) {β : Ordinal.{u}} (hβ : β ≤ σ) :
    socleDim p (X ⟨0⟩) β ≤ socleDim p (chainH p θ k) β := by
  classical
  have hmem : ∀ x : X ⟨0⟩, ((0 : D), DirectSum.of X ⟨0⟩ x) ∈ chainH p θ k := fun x =>
    (mem_H θ).2 ⟨of_mem_Q θ (Nat.zero_le k) x, by rw [smul_zero, ψ_of, hθ.zero]; simp⟩
  let ι0 : X ⟨0⟩ →+ chainH p θ k :=
    ((AddMonoidHom.inr D _).comp (DirectSum.of X ⟨0⟩)).codRestrict (chainH p θ k) hmem
  have hι0 : ∀ x, ((ι0 x : chainH p θ k) : D × _).2 = DirectSum.of X ⟨0⟩ x := fun _ => rfl
  refine fpDim_le_of_injective ι0 ?_ (by rw [inf_bot_eq, AddSubgroup.map_bot])
    (mulP_inf_torsionBy_le _ _) (mulP_inf_torsionBy_le _ _) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_socle.2 ⟨(mem_ulmSubgroup_H_iff hθ k hβ _).2
      (map_ulmSubgroup_le (DirectSum.of X ⟨0⟩) β ⟨x, (mem_socle.1 hx).1, rfl⟩), by
      rw [← map_nsmul, (mem_socle.1 hx).2, map_zero]⟩
  · intro x _ hx
    rw [AddSubgroup.mem_bot] at hx ⊢
    have := congrArg (fun y : chainH p θ k => (y : D × DirectSum (ULift.{u} ℕ) X).2) hx
    simp only [hι0, AddSubgroup.coe_zero, Prod.snd_zero] at this
    exact DirectSum.of_injective (β := X) ⟨0⟩ (this.trans (map_zero _).symm)

end Heights

/-! ### `H_k` is reduced -/

section Reduced

variable {D : Type u} [AddCommGroup D] {X : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (X o)]
  (θ : ∀ o, X o →+ D)

/-- **`H_k` is reduced** (Prop. 5.6(3)): a divisible subgroup projects to `0` in the reduced
`R*`, so it lies in `D[p^k] × 0`, which is bounded. -/
theorem isReduced_H (hR : IsReduced p (DirectSum (ULift.{u} ℕ) X)) (k : ℕ) :
    IsReduced p (chainH p θ k) := by
  have hk : ∀ y ∈ divisiblePart p (chainH p θ k), p ^ k • y = 0 := fun y hy => by
    -- the `R*`-coordinate of `y` is divisible in the reduced `R*`, so it is `0`
    have hy2 : (y : D × DirectSum (ULift.{u} ℕ) X).2 = 0 := AddSubgroup.mem_bot.1 <| hR ▸
      mem_divisiblePart_iff.2 fun β =>
        map_ulmSubgroup_le (chainProj θ k) β ⟨y, mem_divisiblePart_iff.1 hy β, rfl⟩
    have he := ((mem_H θ).1 y.2).2
    rw [hy2, map_zero] at he
    refine Subtype.ext (Prod.ext he ?_)
    change p ^ k • (y : D × DirectSum (ULift.{u} ℕ) X).2 = 0
    rw [hy2, smul_zero]
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := exists_pow_nsmul_eq_of_mem_divisiblePart hx k
  rw [hk y hy]
  exact zero_mem _

end Reduced

end AbelianPGroups.TheoremAChain
