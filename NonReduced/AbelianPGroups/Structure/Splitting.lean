/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Targets.Structure
import AbelianPGroups.ForMathlib.Divisible
import AbelianPGroups.Dimension.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The divisible part splits off; complements; divisible `p`-groups

References: [Sc, Section 2.2] (Lemma 2.1, "F1"); [F, Ch. 4, Thms 2.5 and 3.1].

* **Splitting.** A divisible subgroup of an abelian group is a direct summand: Mathlib's Baer
  criterion (`Module.Baer.of_divisible`) gives a retraction `G →+ K` extending `id_K`, and its
  kernel is a complement (`exists_retraction_of_divisibleBy`, `isCompl_ker_of_retraction`). For a
  `p`-primary `G` (`p` prime) the divisible part `D_G` is divisible
  (`divisibleByInt_divisiblePart`), so `G = D_G ⊕ R`, and every complement `R` of `D_G` is
  reduced (`isReduced_of_disjoint`).
* **Complement length.** For a complement `R` of `D_G`, `R_β = 0 ↔ G_β = D_G`
  (`ulmSubgroup_eq_bot_iff_of_isCompl`, from Fact (F) in `Filtration/Lemmas.lean`), so
  `reducedLength p R = reducedLength p G`.
* **Divisible classification.** Two divisible `p`-groups with the same divisible rank are
  isomorphic. Proof (no countability is used, no Prüfer group is needed): the socles
  `G[p]`, `H[p]` are `𝔽_p`-spaces of the same dimension, so they are isomorphic; extend
  `G[p] ≃ H[p] ↪ H` to `f : G →+ H` by Baer (`H` is divisible); `ker f` meets `G[p]` trivially,
  hence is `0` (`eq_zero_of_mem_of_forall_nsmul_eq_zero`), and `f` is onto by induction on the
  order, using `G = pG` and `H[p] ≤ f(G)`.

## Main results
* (in `ForMathlib/Divisible.lean`) `exists_retraction_of_divisibleBy`,
  `isCompl_ker_of_retraction`, `exists_isCompl_of_divisibleBy` (general abelian groups).
* `isReduced_of_disjoint`, `ulmSubgroup_eq_bot_iff_of_isCompl`,
  `reducedLength_eq_of_isCompl`.
* `eq_zero_of_mem_of_forall_nsmul_eq_zero` : in a `p`-group a subgroup meeting `G[p]` in `0` is `0`.
* `forall_exists_pow_nsmul_eq_of_socle` : in a `p`-group, if every element of order `p` of a
  subgroup `H` is divisible in `H` by every power of `p`, so is every element of `H`.
* `FpQuot.mk_bijective_of_mulP_le_bot`, `exists_addEquiv_torsionBy_of_fpDim_eq`
  (socles of equal dimension are isomorphic), `divisibleByInt_of_divisiblePart_eq_top` (a `def`),
  `nonempty_addEquiv_of_divisibleRank_eq`.
* Splitting helpers: `exists_isCompl_divisiblePart`,
  `nonempty_quotient_addEquiv_of_isCompl` (`G / D ≃+ R`), `nonempty_prod_addEquiv_of_isCompl`
  (`D × R ≃+ G`), `divisibleRank_divisiblePart`.
* Targets: `splitting : Targets.Splitting p`, `complementLength : Targets.ComplementLength p`,
  `divisibleClassification : Targets.DivisibleClassification p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### Complements of the divisible part -/

section Complement

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-- A subgroup meeting the divisible part in `0` is reduced. -/
theorem isReduced_of_disjoint {R : AddSubgroup G} (h : Disjoint (divisiblePart p G) R) :
    IsReduced p R := by
  refine eq_bot_iff.2 fun x hx => (AddSubgroup.mem_bot).2 (Subtype.ext ?_)
  exact AddSubgroup.disjoint_def.1 h (map_mem_divisiblePart R.subtype hx) x.2

/-- For a complement `R` of `D_G`: `R_β = 0` iff `G_β = D_G`. -/
theorem ulmSubgroup_eq_bot_iff_of_isCompl {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) (β : Ordinal.{u}) :
    ulmSubgroup p R β = ⊥ ↔ ulmSubgroup p G β = divisiblePart p G := by
  rw [ulmSubgroup_eq_sup_of_isCompl h β, sup_eq_left]
  refine ⟨fun h0 => by rw [h0, AddSubgroup.map_bot]; exact bot_le, fun hle => ?_⟩
  refine eq_bot_iff.2 fun x hx => (AddSubgroup.mem_bot).2 (Subtype.ext ?_)
  exact AddSubgroup.disjoint_def.1 h.disjoint (hle ⟨x, hx, rfl⟩) x.2

/-- A complement of `D_G` has the length of `G`: `λ_R = λ_G`. -/
theorem reducedLength_eq_of_isCompl {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R) :
    reducedLength p R = reducedLength p G := by
  have hred : divisiblePart p R = ⊥ := isReduced_of_disjoint h.disjoint
  have key : ∀ β : Ordinal.{u}, reducedLength p R ≤ β ↔ reducedLength p G ≤ β := fun β => by
    rw [← ulmSubgroup_eq_divisiblePart_iff, ← ulmSubgroup_eq_divisiblePart_iff, hred,
      ulmSubgroup_eq_bot_iff_of_isCompl h β]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

end Complement

/-- **Splitting** ([Sc, Lemma 2.1]; [F, Ch. 4, Thm 2.5]): in a `p`-group the
divisible part has a reduced complement. -/
theorem splitting (p : ℕ) [Fact p.Prime] : Targets.Splitting.{u} p := by
  intro G _ _
  let _ := divisibleByInt_divisiblePart (p := p) (G := G)
  obtain ⟨C, hC⟩ := exists_isCompl_of_divisibleBy (divisiblePart p G)
  exact ⟨C, hC, isReduced_of_disjoint hC.disjoint⟩

/-- **Complement length**: every complement of `D_G` is reduced and has length `λ_G`. -/
theorem complementLength (p : ℕ) [Fact p.Prime] : Targets.ComplementLength.{u} p :=
  fun _ _ _ _ h => ⟨isReduced_of_disjoint h.disjoint, reducedLength_eq_of_isCompl h⟩

/-! ### Divisible `p`-groups are classified by their divisible rank -/

section Divisible

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-- In a `p`-primary group, a subgroup `K` whose only element killed by `p` is `0` is `0`. -/
theorem eq_zero_of_mem_of_forall_nsmul_eq_zero [IsPPrimary p G] {K : AddSubgroup G}
    (hK : ∀ x ∈ K, p • x = 0 → x = 0) {x : G} (hx : x ∈ K) : x = 0 := by
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  induction k generalizing x with
  | zero => simpa using hk
  | succ k ih =>
    refine hK x hx (ih (K.nsmul_mem hx p) ?_)
    rw [← mul_nsmul', ← pow_succ]
    exact hk

/-- In a `p`-group, if every element of order dividing `p` of a subgroup `H` is divisible **in
`H`** by every power of `p`, then so is every element of `H`. (The classical fact "a `p`-group
whose socle has infinite height is divisible", relative to a subgroup.) -/
theorem forall_exists_pow_nsmul_eq_of_socle [IsPPrimary p G] {H : AddSubgroup G}
    (hH : ∀ y ∈ H, p • y = 0 → ∀ n : ℕ, ∃ z ∈ H, p ^ n • z = y) :
    ∀ x ∈ H, ∀ n : ℕ, ∃ z ∈ H, p ^ n • z = x := by
  intro x hx
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_nsmul] at hk
    exact fun n => ⟨0, H.zero_mem, by rw [nsmul_zero, hk]⟩
  | succ k ih =>
    intro n
    have hpx : p ^ k • (p • x) = 0 := by rw [← mul_nsmul', ← pow_succ]; exact hk
    obtain ⟨w, hw, hpw⟩ := ih (p • x) (H.nsmul_mem hx p) hpx (n + 1)
    have hy : x - p ^ n • w ∈ H := H.sub_mem hx (H.nsmul_mem hw _)
    have hpy : p • (x - p ^ n • w) = 0 := by
      rw [nsmul_sub, ← mul_nsmul', ← pow_succ', hpw, _root_.sub_self]
    obtain ⟨v, hv, hpv⟩ := hH _ hy hpy n
    exact ⟨w + v, H.add_mem hw hv, by rw [nsmul_add, hpv, _root_.add_sub_cancel]⟩

/-- When `pA = 0`, the quotient map `A → FpQuot p A ⊥` is bijective. -/
theorem FpQuot.mk_bijective_of_mulP_le_bot {A : AddSubgroup G} (h : mulP p G A ≤ ⊥) :
    Function.Bijective (FpQuot.mk p A ⊥) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, FpQuot.mk_surjective A ⊥⟩
  rw [FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le h] at hx
  exact Subtype.ext ((AddSubgroup.mem_bot).1 hx)

/-- Two `p`-socles with the same `𝔽_p`-dimension are isomorphic. -/
theorem exists_addEquiv_torsionBy_of_fpDim_eq [Fact p.Prime] {H : Type u} [AddCommGroup H]
    (h : fpDim p (AddSubgroup.torsionBy G (p : ℤ)) ⊥ =
      fpDim p (AddSubgroup.torsionBy H (p : ℤ)) ⊥) :
    Nonempty (AddSubgroup.torsionBy G (p : ℤ) ≃+ AddSubgroup.torsionBy H (p : ℤ)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq h
  let eG := AddEquiv.ofBijective _ (FpQuot.mk_bijective_of_mulP_le_bot (p := p)
    (by simpa only [top_inf_eq] using mulP_inf_torsionBy_le (p := p) (G := G) ⊤ ⊥))
  let eH := AddEquiv.ofBijective _ (FpQuot.mk_bijective_of_mulP_le_bot (p := p)
    (by simpa only [top_inf_eq] using mulP_inf_torsionBy_le (p := p) (G := H) ⊤ ⊥))
  exact ⟨eG.trans (e.toAddEquiv.trans eH.symm)⟩

/-- A divisible `p`-primary group (`D_G = G`) is divisible in Mathlib's sense. -/
@[instance_reducible]
noncomputable def divisibleByInt_of_divisiblePart_eq_top [IsPPrimary p G] [Fact p.Prime]
    (hG : divisiblePart p G = ⊤) : DivisibleBy G ℤ :=
  letI : DivisibleBy G ℕ := divisibleByOfSMulRightSurj _ _ fun {_} hn y => by
    obtain ⟨z, -, hz⟩ := exists_nsmul_eq_of_mem_divisiblePart (p := p)
      (hG ▸ AddSubgroup.mem_top y) hn
    exact ⟨z, hz⟩
  AddGroup.divisibleByIntOfDivisibleByNat G

/-- **Divisible classification** ([F, Ch. 4, Thm 3.1]; [Sc, Lemma 2.1], the
divisible half): two divisible `p`-groups with the same divisible rank are isomorphic. No
countability is needed. -/
theorem nonempty_addEquiv_of_divisibleRank_eq [Fact p.Prime] {H : Type u} [AddCommGroup H]
    [IsPPrimary p G] [IsPPrimary p H] (hG : divisiblePart p G = ⊤)
    (hH : divisiblePart p H = ⊤) (hd : divisibleRank p G = divisibleRank p H) :
    Nonempty (G ≃+ H) := by
  rw [divisibleRank, divisibleRank, hG, hH, top_inf_eq, top_inf_eq] at hd
  obtain ⟨ψ⟩ := exists_addEquiv_torsionBy_of_fpDim_eq hd
  set SG := AddSubgroup.torsionBy G (p : ℤ)
  set SH := AddSubgroup.torsionBy H (p : ℤ)
  let _ := divisibleByInt_of_divisiblePart_eq_top (p := p) hH
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible H).extension_property_addMonoidHom SG.subtype
    Subtype.val_injective (SH.subtype.comp ψ.toAddMonoidHom)
  have hfS : ∀ x : SG, f x = ψ x := fun x => DFunLike.congr_fun hf x
  have hpG := divisiblePart_eq_top_iff.1 hG
  -- `f` is injective: its kernel meets `G[p]` in `0`.
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    refine eq_zero_of_mem_of_forall_nsmul_eq_zero (p := p) (K := f.ker) (fun y hy hpy => ?_)
      (AddMonoidHom.mem_ker.2 hx)
    have hyS : y ∈ SG := (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 hpy
    have h1 : ψ ⟨y, hyS⟩ = 0 := Subtype.ext ((hfS ⟨y, hyS⟩).symm.trans hy)
    simpa using congrArg Subtype.val (ψ.map_eq_zero_iff.1 h1)
  -- `f` is onto, by induction on the order.
  refine ⟨AddEquiv.ofBijective f ⟨hinj, fun y => ?_⟩⟩
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) y
  induction k generalizing y with
  | zero => exact ⟨0, by rw [map_zero, ← hk, pow_zero, one_nsmul]⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (p • y) (by rw [← mul_nsmul', ← pow_succ]; exact hk)
    obtain ⟨x', hx'⟩ := hpG x
    have hs : y - f x' ∈ SH := by
      rw [AddSubgroup.torsionBy.nsmul_iff (n := p), nsmul_sub, ← map_nsmul, hx', hx]
      exact sub_self _
    obtain ⟨z, hz⟩ := ψ.surjective ⟨_, hs⟩
    have hfz : f z = y - f x' := by rw [hfS, hz]
    exact ⟨z + x', by rw [map_add, hfz, sub_add_cancel]⟩

end Divisible

/-- **Target `DivisibleClassification`**: divisible `p`-groups of equal divisible rank are
isomorphic (no countability needed). -/
theorem divisibleClassification (p : ℕ) [Fact p.Prime] :
    Targets.DivisibleClassification.{u} p :=
  fun _ _ _ _ _ _ hG hH hd => nonempty_addEquiv_of_divisibleRank_eq hG hH hd

/-! ### Splitting helpers -/

section Split

variable {p : ℕ}

variable {G : Type u} [AddCommGroup G]

/-- The divisible part has a complement (the existence half of `Targets.Splitting`). -/
theorem exists_isCompl_divisiblePart [Fact p.Prime] [IsPPrimary p G] :
    ∃ R : AddSubgroup G, IsCompl (divisiblePart p G) R := by
  let _ := divisibleByInt_divisiblePart (p := p) (G := G)
  exact exists_isCompl_of_divisibleBy (divisiblePart p G)

/-- For a complement `R` of `D`, `G / D ≃+ R` (the `R_G` of [Sc], read as `G / D_G`). -/
theorem nonempty_quotient_addEquiv_of_isCompl {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) : Nonempty ((G ⧸ divisiblePart p G) ≃+ R) := by
  let f : R →+ G ⧸ divisiblePart p G := (QuotientAddGroup.mk' _).comp R.subtype
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun r hr => ?_
    have hD : (r : G) ∈ divisiblePart p G := (QuotientAddGroup.eq_zero_iff _).1 hr
    exact Subtype.ext (AddSubgroup.disjoint_def.1 h.disjoint hD r.2)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hx : x ∈ divisiblePart p G ⊔ R := h.sup_eq_top ▸ AddSubgroup.mem_top x
    obtain ⟨u, hu, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨⟨r, hr⟩, ?_⟩
    change (QuotientAddGroup.mk r : G ⧸ divisiblePart p G) = QuotientAddGroup.mk (u + r)
    rw [QuotientAddGroup.eq]
    simpa using hu
  exact ⟨(AddEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

/-- For a complement `R` of `D`, `D × R ≃+ G`. -/
theorem nonempty_prod_addEquiv_of_isCompl {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) : Nonempty ((divisiblePart p G × R) ≃+ G) := by
  let f : (divisiblePart p G × R) →+ G :=
    (divisiblePart p G).subtype.coprod R.subtype
  have hf : ∀ x : divisiblePart p G × R, f x = (x.1 : G) + x.2 := fun _ => rfl
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    rw [hf] at hx
    have hr : (x.2 : G) ∈ divisiblePart p G :=
      eq_neg_of_add_eq_zero_right hx ▸ (divisiblePart p G).neg_mem x.1.2
    have h2 : (x.2 : G) = 0 := AddSubgroup.disjoint_def.1 h.disjoint hr x.2.2
    have h1 : (x.1 : G) = 0 := by rwa [h2, add_zero] at hx
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨u, hu, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 (h.sup_eq_top ▸ AddSubgroup.mem_top x)
    exact ⟨(⟨u, hu⟩, ⟨r, hr⟩), rfl⟩
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

/-- The divisible part, as a group of its own, has the divisible rank of `G`. -/
theorem divisibleRank_divisiblePart :
    divisibleRank p (divisiblePart p G) = divisibleRank p G := by
  have hmap : (AddSubgroup.torsionBy (divisiblePart p G) (p : ℤ)).map (divisiblePart p G).subtype
      = divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ) := by
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddSubgroup.torsionBy.nsmul_iff (n := p),
      AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by rw [← AddSubgroup.coe_nsmul, hy, AddSubgroup.coe_zero]⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hpx), rfl⟩
  rw [divisibleRank, divisibleRank, divisiblePart_divisiblePart, top_inf_eq,
    ← fpDim_map_of_injective (f := (divisiblePart p G).subtype) Subtype.val_injective,
    AddSubgroup.map_bot, hmap]

end Split

end AbelianPGroups
