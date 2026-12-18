/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpMap

/-!
# The overhang is determined by the marked subgroup

Let `E` be a subgroup of an abelian group `G`, write `G_β = p^β G` and `P_β = G[p] ∩ G_β`. The
overhang of `E` at `β` is the kernel of the natural surjection from the marked-graded space
`P_β / (P_{β+1} + (E ∩ P_β))` onto the Hill space `P_β / (P_β ∩ (E + G_{β+1}))`, that is,
`(P_β ∩ (E + G_{β+1})) / (P_{β+1} + (E ∩ P_β))`. Its dimension is the difference between the
marked-graded invariant and the Hill invariant (`hillInvariant_add_overhangInvariant`).

This file shows that the overhang is isomorphic to
`(p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})`,
which only involves the intersections of `E` with `G_β`, `G_{β+1}` and `G_{β+2}`. An element
`s = e + t` of `P_β ∩ (E + G_{β+1})`, with `e ∈ E` and `t ∈ G_{β+1}`, is sent to the class of
`p e = -p t`. This is a variant, for marked-graded invariants, of the correction-term
computation in the paper's proof of the Ulm–Hill transfer lemma. Consequently an isomorphism
between subgroups that preserves heights up to `β + 2` identifies the overhangs, and for finite
subgroups equal marked-graded invariants give equal Hill invariants. The even case uses this to
pass from the strong even condition to the even condition.

## Main definitions

* `overhangMarkOnlyNum p E β`, `overhangMarkOnlyDen p E β`: the subgroups
  `p(E ∩ G_β) ∩ G_{β+2}` and `p(E ∩ G_{β+1})` of `G`.
* `overhangMarkOnlyQuotient p E β`: their quotient, a vector space over `ℤ/p`.
* `overhangMarkOnlyEquivOverhang p E β`: its isomorphism with the overhang.
* `overhangTransport`: the isomorphism of overhangs induced by an isomorphism of subgroups that
  preserves heights up to `β + 2`.

## Main statements

* `overhangInvariant_eq_of_heightPresBelow`: such an isomorphism preserves the overhang
  dimension.
* `overhangInvariant_lt_aleph0`: a finite subgroup has finite overhang.
* `hillInvariant_eq_of_markedGraded_eq_of_heightPresBelow`: for finite subgroups related by such
  an isomorphism, equal marked-graded invariants give equal Hill invariants.

## References

* K. Benabdallah, B. Charles and A. Mader, *Vertical subgroups of primary abelian groups*, Canad. J.
  Math. 43 (1991), 3–18. For the overhang at finite levels.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G : Type u} [AddCommGroup G]

/-- The subgroup `p(E ∩ G_β) ∩ G_{β+2}` of `G`. -/
noncomputable def overhangMarkOnlyNum (E : AddSubgroup G) (β : Ordinal.{0}) :
    AddSubgroup G :=
  pImage p (E ⊓ ulmSubgroup p β) ⊓
    ulmSubgroup p (Order.succ (Order.succ β))

/-- The subgroup `p(E ∩ G_{β+1})` of `G`. -/
noncomputable def overhangMarkOnlyDen (E : AddSubgroup G) (β : Ordinal.{0}) :
    AddSubgroup G :=
  pImage p (E ⊓ ulmSubgroup p (Order.succ β))

omit [Fact p.Prime] in
/-- `p(E ∩ G_{β+1}) ≤ p(E ∩ G_β) ∩ G_{β+2}`. -/
lemma overhangMarkOnlyDen_le_num (E : AddSubgroup G) (β : Ordinal.{0}) :
    overhangMarkOnlyDen p E β ≤ overhangMarkOnlyNum p E β := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨⟨y, ⟨hy.1, ulmSubgroup_antitone p (Order.le_succ β) hy.2⟩, rfl⟩,
    (mem_ulmSubgroup_succ_iff p _ _).2 ⟨y, hy.2, rfl⟩⟩

/-- `p(E ∩ G_{β+1})` as a subgroup of `p(E ∩ G_β) ∩ G_{β+2}`. -/
noncomputable def overhangMarkOnlyDenIn (E : AddSubgroup G) (β : Ordinal.{0}) :
    AddSubgroup (overhangMarkOnlyNum p E β) :=
  (overhangMarkOnlyDen p E β).comap (overhangMarkOnlyNum p E β).subtype

/-- The quotient `(p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})`, isomorphic to the overhang of `E`
at `β` (`overhangMarkOnlyEquivOverhang`). -/
abbrev overhangMarkOnlyQuotient (E : AddSubgroup G) (β : Ordinal.{0}) : Type u :=
  (overhangMarkOnlyNum p E β) ⧸ overhangMarkOnlyDenIn p E β

omit [Fact p.Prime] in
/-- `p` times an element of `p(E ∩ G_β) ∩ G_{β+2}` lies in `p(E ∩ G_{β+1})`. -/
lemma smul_mem_overhangMarkOnlyDen (E : AddSubgroup G) (β : Ordinal.{0})
    {x : G} (hx : x ∈ overhangMarkOnlyNum p E β) :
    p • x ∈ overhangMarkOnlyDen p E β := by
  obtain ⟨⟨y, hy, rfl⟩, h⟩ := hx
  exact ⟨p • y, ⟨E.nsmul_mem hy.1 p, ulmSubgroup_antitone p (Order.le_succ _) h⟩, rfl⟩

/-- The quotient `(p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})` is killed by `p`, so it is a vector
space over `ℤ/p`. -/
noncomputable instance overhangMarkOnlyQuotient_module (E : AddSubgroup G)
    (β : Ordinal.{0}) : Module (ZMod p) (overhangMarkOnlyQuotient p E β) := by
  classical
  refine QuotientAddGroup.zmodModule (n := p)
    (G := overhangMarkOnlyNum p E β) (H := overhangMarkOnlyDenIn p E β) ?_
  intro x
  change ((p • (x : G) : G)) ∈ overhangMarkOnlyDen p E β
  exact smul_mem_overhangMarkOnlyDen p E β x.property

/-- The restriction to `P_β ∩ (E + G_{β+1})` of the quotient map onto the marked-graded space
`P_β / (P_{β+1} + (E ∩ P_β))`; its range is the overhang. -/
noncomputable def hillDenToMarkedQuotient (E : AddSubgroup G) (β : Ordinal.{0}) :
    hillSubmodule p E β →ₗ[ZMod p] markedGradedQuotient p E β :=
  (markedGradedSubmodule p E β).mkQ.domRestrict (hillSubmodule p E β)

/-- The quotient of `P_β ∩ (E + G_{β+1})` by the kernel of `hillDenToMarkedQuotient`, which is
`P_{β+1} + (E ∩ P_β)`. -/
abbrev overhangDenominatorQuotient (E : AddSubgroup G) (β : Ordinal.{0}) : Type u :=
  (hillSubmodule p E β) ⧸ LinearMap.ker (hillDenToMarkedQuotient p E β)

/-- `overhangDenominatorQuotient` is isomorphic to the overhang, by the first isomorphism
theorem. -/
noncomputable def overhangDenominatorQuotientEquiv (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    overhangDenominatorQuotient p E β ≃ₗ[ZMod p] overhangSubmodule p E β := by
  let f := hillDenToMarkedQuotient p E β
  exact (LinearMap.quotKerEquivRange f).trans
    (LinearEquiv.ofEq f.range (overhangSubmodule p E β) (by
      simp only [f, hillDenToMarkedQuotient, LinearMap.range_domRestrict,
        overhangSubmodule]))

/-! ### The map `s = e + t ↦ [p e]` -/

/-- A chosen decomposition `s = e + t` of an element of the Hill denominator,
with `e ∈ E` and `t ∈ G_(β+1)`.  Only its class modulo the marked denominator
will be used. -/
private noncomputable def overhangDecomposition (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) :
    { et : G × G // et.1 ∈ E ∧
      et.2 ∈ ulmSubgroup p (Order.succ β) ∧ et.1 + et.2 = (s : G) } := by
  have h := AddSubgroup.mem_sup.mp s.property.2
  exact ⟨(h.choose, h.choose_spec.2.choose), h.choose_spec.1, h.choose_spec.2.choose_spec⟩

private lemma overhangDecomposition_mark_mem (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) :
    (overhangDecomposition p E β s).1.1 ∈ E :=
  (overhangDecomposition p E β s).2.1

private lemma overhangDecomposition_high_mem (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) :
    (overhangDecomposition p E β s).1.2 ∈ ulmSubgroup p (Order.succ β) :=
  (overhangDecomposition p E β s).2.2.1

private lemma overhangDecomposition_add (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) :
    (overhangDecomposition p E β s).1.1 +
        (overhangDecomposition p E β s).1.2 = (s : G) :=
  (overhangDecomposition p E β s).2.2.2

private lemma overhangDecomposition_mark_mem_ulm (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) :
    (overhangDecomposition p E β s).1.1 ∈ ulmSubgroup p β := by
  rw [eq_sub_of_add_eq (overhangDecomposition_add p E β s)]
  exact (ulmSubgroup p β).sub_mem s.1.2.2
    (ulmSubgroup_antitone p (Order.le_succ β) (overhangDecomposition_high_mem p E β s))

/-- The numerator representative `p e` attached to a Hill-denominator element
`s = e + t`. -/
private noncomputable def overhangBoundaryNum (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) : overhangMarkOnlyNum p E β := by
  let e := (overhangDecomposition p E β s).1.1
  let t := (overhangDecomposition p E β s).1.2
  have ht : t ∈ ulmSubgroup p (Order.succ β) := overhangDecomposition_high_mem p E β s
  have hpe : p • e + p • t = 0 := by
    rw [← smul_add, overhangDecomposition_add]
    exact s.1.2.1
  refine ⟨p • e, ⟨e, ⟨overhangDecomposition_mark_mem p E β s,
    overhangDecomposition_mark_mem_ulm p E β s⟩, rfl⟩, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hpe]
  exact (ulmSubgroup p _).neg_mem ((mem_ulmSubgroup_succ_iff p _ _).2 ⟨t, ht, rfl⟩)

/-- Any decomposition `s = e + t` computes the boundary class of `s`. -/
private lemma overhangBoundaryNum_spec (E : AddSubgroup G) (β : Ordinal.{0})
    (s : hillSubmodule p E β) {e t : G} (he : e ∈ E)
    (ht : t ∈ ulmSubgroup p (Order.succ β)) (hs : e + t = s) :
    -(overhangBoundaryNum p E β s : G) + p • e ∈ overhangMarkOnlyDen p E β := by
  have h := overhangDecomposition_add p E β s
  refine ⟨e - (overhangDecomposition p E β s).1.1,
    ⟨E.sub_mem he (overhangDecomposition_mark_mem p E β s), ?_⟩,
    (smul_sub _ _ _).trans (neg_add_eq_sub _ _).symm⟩
  rw [sub_eq_sub_iff_add_eq_add.2 ((hs.trans h.symm).trans (add_comm _ _))]
  exact (ulmSubgroup p _).sub_mem (overhangDecomposition_high_mem p E β s) ht

/-- The boundary homomorphism from the Hill denominator to the mark-only
overhang quotient.  Different choices of `s = e + t` differ by an element of
`E ∩ G_(β+1)`, so the class of `p e` is additive. -/
private noncomputable def overhangBoundaryHom (E : AddSubgroup G) (β : Ordinal.{0}) :
    hillSubmodule p E β →+ overhangMarkOnlyQuotient p E β where
  toFun s := QuotientAddGroup.mk (overhangBoundaryNum p E β s)
  map_zero' := QuotientAddGroup.eq.mpr <| by
    have h := overhangBoundaryNum_spec p E β 0 (zero_mem E) (zero_mem _) (by simp)
    simp only [nsmul_zero, add_zero, neg_mem_iff] at h ⊢
    exact h
  map_add' s r := by
    have h := overhangBoundaryNum_spec p E β (s + r)
      (add_mem (overhangDecomposition_mark_mem p E β s) (overhangDecomposition_mark_mem p E β r))
      (add_mem (overhangDecomposition_high_mem p E β s) (overhangDecomposition_high_mem p E β r))
      ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·)
        (overhangDecomposition_add p E β s) (overhangDecomposition_add p E β r)))
    rw [smul_add] at h
    exact QuotientAddGroup.eq.mpr h

/-- The boundary map as a `ZMod p`-linear map. -/
private noncomputable def overhangBoundary (E : AddSubgroup G) (β : Ordinal.{0}) :
    hillSubmodule p E β →ₗ[ZMod p] overhangMarkOnlyQuotient p E β :=
  (overhangBoundaryHom p E β).toZModLinearMap p

private theorem overhangBoundary_ker (E : AddSubgroup G) (β : Ordinal.{0}) :
    LinearMap.ker (overhangBoundary p E β) =
      LinearMap.ker (hillDenToMarkedQuotient p E β) := by
  ext s
  let e := (overhangDecomposition p E β s).1.1
  let t := (overhangDecomposition p E β s).1.2
  have hsum : e + t = (s : G) := overhangDecomposition_add p E β s
  change QuotientAddGroup.mk (overhangBoundaryNum p E β s) = 0 ↔
    (markedGradedSubmodule p E β).mkQ s.1 = 0
  rw [QuotientAddGroup.eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (_ : G) ∈ overhangMarkOnlyDen p E β ↔
    (s : G) ∈ pSocleAt p (Order.succ β) ⊔ (E ⊓ pSocleAt p β)
  constructor
  · rintro ⟨e', he', hpe'⟩
    have hpe : p • e' = p • e := hpe'
    refine AddSubgroup.mem_sup.mpr ⟨e' + t, (mem_pSocleAt p _ _).2 ⟨?_, add_mem he'.2
      (overhangDecomposition_high_mem p E β s)⟩, e - e', ⟨E.sub_mem
      (overhangDecomposition_mark_mem p E β s) he'.1, (mem_pSocleAt p _ _).2 ⟨?_, sub_mem
      (overhangDecomposition_mark_mem_ulm p E β s)
      (ulmSubgroup_antitone p (Order.le_succ β) he'.2)⟩⟩, ?_⟩
    · rw [smul_add, hpe, ← smul_add, hsum]
      exact s.1.2.1
    · simp [smul_sub, hpe]
    · rw [← hsum]
      abel
  · intro hs
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.mp hs
    have h := overhangBoundaryNum_spec p E β s hz.1 hy.2 ((add_comm z y).trans hyz)
    simpa [((mem_pSocleAt p β z).1 hz.2).1] using h

private theorem overhangBoundary_surjective (E : AddSubgroup G) (β : Ordinal.{0}) :
    Function.Surjective (overhangBoundary p E β) := by
  rintro ⟨c⟩
  obtain ⟨⟨e, he, hpe⟩, hc⟩ := c.property
  obtain ⟨u, hu, hpu⟩ := (mem_ulmSubgroup_succ_iff p _ _).1 hc
  have ht := neg_mem hu
  have hx : e + -u ∈ pSocleAt p β := (mem_pSocleAt p β _).2
    ⟨by rw [smul_add, smul_neg, hpe, hpu, add_neg_cancel],
      add_mem he.2 (ulmSubgroup_antitone p (Order.le_succ β) ht)⟩
  let s : hillSubmodule p E β :=
    ⟨⟨_, hx⟩, show _ ∈ pSocleAt p β ⊓ (E ⊔ _) from
      ⟨hx, AddSubgroup.mem_sup.mpr ⟨e, he.1, _, ht, rfl⟩⟩⟩
  have h := overhangBoundaryNum_spec p E β s he.1 ht rfl
  rw [hpe] at h
  exact ⟨s, QuotientAddGroup.eq.mpr h⟩

/-- The quotient `(p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})` is isomorphic to
`(P_β ∩ (E + G_{β+1})) / (P_{β+1} + (E ∩ P_β))`, via `s = e + t ↦ [p e]` for `e ∈ E` and
`t ∈ G_{β+1}`. -/
noncomputable def overhangMarkOnlyQuotientEquiv (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    overhangMarkOnlyQuotient p E β ≃ₗ[ZMod p]
      overhangDenominatorQuotient p E β :=
  ((overhangBoundary p E β).quotKerEquivOfSurjective
      (overhangBoundary_surjective p E β)).symm.trans
    (Submodule.quotEquivOfEq
      (LinearMap.ker (overhangBoundary p E β))
      (LinearMap.ker (hillDenToMarkedQuotient p E β))
      (overhangBoundary_ker p E β))

/-- The overhang of `E` at `β` is isomorphic to `(p(E ∩ G_β) ∩ G_{β+2}) / p(E ∩ G_{β+1})`. -/
noncomputable def overhangMarkOnlyEquivOverhang (E : AddSubgroup G)
    (β : Ordinal.{0}) :
    overhangMarkOnlyQuotient p E β ≃ₗ[ZMod p] overhangSubmodule p E β :=
  (overhangMarkOnlyQuotientEquiv p E β).trans
    (overhangDenominatorQuotientEquiv p E β)

/-! ### Transport along an isomorphism that preserves heights -/

/-- An additive equivalence of subgroups commutes with `n • ·` on underlying elements. -/
private lemma val_nsmul_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {F' : AddSubgroup A} {E' : AddSubgroup B} (ψ : F' ≃+ E') {n : ℕ} {x c : A}
    (hx : x ∈ F') (hc : c ∈ F') (h : n • x = c) :
    n • (ψ ⟨x, hx⟩ : B) = ψ ⟨c, hc⟩ :=
  congrArg Subtype.val ((map_nsmul ψ n _).symm.trans (congrArg ψ (Subtype.ext h)))

/-- A height-preserving equivalence of marks carries the mark-only numerator
through `β+2`. -/
private noncomputable def overhangMarkOnlyNumMap
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    overhangMarkOnlyNum p F β →+ overhangMarkOnlyNum p E β where
  toFun c := ⟨φ ⟨c, ((pImage_le p (F ⊓ ulmSubgroup p β)) c.2.1).1⟩, by
    obtain ⟨⟨x, hx, hpx⟩, hc⟩ := c.2
    exact ⟨⟨φ ⟨x, hx.1⟩, ⟨(φ _).2, (hφ β hβ _).mp hx.2⟩, val_nsmul_map φ hx.1 _ hpx⟩,
      (hφ _ hβ₂ _).mp hc⟩⟩
  map_zero' := Subtype.ext (congrArg (Subtype.val : E → H) (map_zero φ))
  map_add' c d := Subtype.ext <| congrArg (Subtype.val : E → H) <|
    map_add φ ⟨c, ((pImage_le p (F ⊓ ulmSubgroup p β)) c.2.1).1⟩
      ⟨d, ((pImage_le p (F ⊓ ulmSubgroup p β)) d.2.1).1⟩

omit [Fact p.Prime] in
private theorem overhangMarkOnlyNumMap_coe
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ)
    (c : overhangMarkOnlyNum p F β) :
    ((overhangMarkOnlyNumMap p F E φ θ hφ β hβ hβ₂ c :
        overhangMarkOnlyNum p E β) : H) =
      (φ ⟨(c : G), ((pImage_le p (F ⊓ ulmSubgroup p β)) c.property.1).1⟩ : H) :=
  rfl

omit [Fact p.Prime] in
private theorem overhangMarkOnlyNumMap_bijective
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    Function.Bijective (overhangMarkOnlyNumMap p F E φ θ hφ β hβ hβ₂) := by
  refine ⟨fun c d hcd ↦ ?_, fun y ↦ ?_⟩
  · simpa [overhangMarkOnlyNumMap_coe] using congrArg Subtype.val hcd
  have hy := ((pImage_le p (E ⊓ ulmSubgroup p β)) y.2.1).1
  obtain ⟨⟨v, hv, hpv⟩, hy₂⟩ := y.2
  refine ⟨⟨φ.symm ⟨y, hy⟩, ⟨φ.symm ⟨v, hv.1⟩, ⟨(φ.symm _).2,
    (hφ β hβ _).mpr (by simpa using hv.2)⟩, val_nsmul_map φ.symm hv.1 hy hpv⟩,
    (hφ _ hβ₂ _).mpr (by simpa using hy₂)⟩, Subtype.ext ?_⟩
  rw [overhangMarkOnlyNumMap_coe]
  simp

private noncomputable def overhangMarkOnlyNumEquiv
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    overhangMarkOnlyNum p F β ≃+ overhangMarkOnlyNum p E β :=
  AddEquiv.ofBijective (overhangMarkOnlyNumMap p F E φ θ hφ β hβ hβ₂)
    (overhangMarkOnlyNumMap_bijective p F E φ θ hφ β hβ hβ₂)

omit [Fact p.Prime] in
private theorem overhangMarkOnlyNumEquiv_map_den
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    (overhangMarkOnlyDenIn p F β).map
        (overhangMarkOnlyNumEquiv p F E φ θ hφ β hβ hβ₂).toAddMonoidHom =
      overhangMarkOnlyDenIn p E β := by
  have hβ₁ : Order.succ β < θ := (Order.lt_succ (Order.succ β)).trans hβ₂
  apply le_antisymm
  · rintro _ ⟨x, ⟨u, hu, hpu⟩, rfl⟩
    exact ⟨φ ⟨u, hu.1⟩, ⟨(φ _).2, (hφ _ hβ₁ _).mp hu.2⟩, val_nsmul_map φ hu.1
      ((pImage_le p (F ⊓ ulmSubgroup p β)) x.2.1).1 hpu⟩
  · rintro y ⟨v, hv, hpv⟩
    obtain ⟨x, rfl⟩ := (overhangMarkOnlyNumMap_bijective p F E φ θ hφ β hβ hβ₂).2 y
    have hx := ((pImage_le p (F ⊓ ulmSubgroup p β)) x.2.1).1
    refine ⟨x, ⟨φ.symm ⟨v, hv.1⟩, ⟨(φ.symm _).2,
      (hφ _ hβ₁ _).mpr (by simpa using hv.2)⟩, ?_⟩, rfl⟩
    exact (val_nsmul_map φ.symm hv.1 (φ ⟨x, hx⟩).2 hpv).trans
      (congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩))

/-- An isomorphism `φ : F → E` of subgroups that preserves heights below some `θ > β + 2`
induces an isomorphism of the quotients `(p(F ∩ G_β) ∩ G_{β+2}) / p(F ∩ G_{β+1})` and
`(p(E ∩ H_β) ∩ H_{β+2}) / p(E ∩ H_{β+1})`. -/
noncomputable def overhangMarkOnlyTransport
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    overhangMarkOnlyQuotient p F β ≃ₗ[ZMod p]
      overhangMarkOnlyQuotient p E β := by
  let eNum := overhangMarkOnlyNumEquiv p F E φ θ hφ β hβ hβ₂
  let eQuot := QuotientAddGroup.congr
    (overhangMarkOnlyDenIn p F β) (overhangMarkOnlyDenIn p E β) eNum
    (overhangMarkOnlyNumEquiv_map_den p F E φ θ hφ β hβ hβ₂)
  exact LinearEquiv.ofBijective (eQuot.toAddMonoidHom.toZModLinearMap p)
    eQuot.bijective

/-- An isomorphism `φ : F → E` of subgroups that preserves heights below some `θ > β + 2`
induces an isomorphism of the overhangs of `F` and `E` at `β`. -/
noncomputable def overhangTransport
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    overhangSubmodule p F β ≃ₗ[ZMod p] overhangSubmodule p E β :=
  (overhangMarkOnlyEquivOverhang p F β).symm.trans
    ((overhangMarkOnlyTransport p F E φ θ hφ β hβ hβ₂).trans
      (overhangMarkOnlyEquivOverhang p E β))

/-- An isomorphism of subgroups that preserves heights below some `θ > β + 2` preserves the
dimension of the overhang at `β`. -/
theorem overhangInvariant_eq_of_heightPresBelow
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (φ : F ≃+ E)
    (θ : Ordinal.{0}) (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ) :
    overhangInvariant p F β = overhangInvariant p E β :=
  (overhangTransport p F E φ θ hφ β hβ hβ₂).rank_eq

/-- A finite subgroup has finite-dimensional overhang. -/
theorem overhangInvariant_lt_aleph0
    (E : AddSubgroup G) (hE : Set.Finite (E : Set G)) (β : Ordinal.{0}) :
    overhangInvariant p E β < ℵ₀ := by
  rw [overhangInvariant, ← (overhangMarkOnlyEquivOverhang p E β).rank_eq]
  have : Finite (overhangMarkOnlyNum p E β) :=
    (hE.subset fun _ hx ↦ ((pImage_le p (E ⊓ ulmSubgroup p β)) hx.1).1).to_subtype
  have : Finite (overhangMarkOnlyQuotient p E β) :=
    Finite.of_surjective (QuotientAddGroup.mk (s := overhangMarkOnlyDenIn p E β))
      QuotientAddGroup.mk_surjective
  exact Module.rank_lt_aleph0 (ZMod p) (overhangMarkOnlyQuotient p E β)

/-- Let `φ : F → E` be an isomorphism of subgroups that preserves heights below some
`θ > β + 2`, with `F` finite. If `F` and `E` have the same marked-graded invariant at `β`, they
have the same Hill invariant at `β`: the marked-graded invariant is the Hill invariant plus the
overhang, and the overhangs are equal and finite. -/
theorem hillInvariant_eq_of_markedGraded_eq_of_heightPresBelow
    {H : Type u} [AddCommGroup H]
    (F : AddSubgroup G) (E : AddSubgroup H) (hF : Set.Finite (F : Set G))
    (φ : F ≃+ E) (θ : Ordinal.{0})
    (hφ : IsHeightPresBelowOn p φ.toAddMonoidHom θ)
    (β : Ordinal.{0}) (hβ : β < θ)
    (hβ₂ : Order.succ (Order.succ β) < θ)
    (hmarked : markedGradedInvariant p F β = markedGradedInvariant p E β) :
    hillInvariant p F β = hillInvariant p E β := by
  refine (Cardinal.add_right_inj_of_lt_aleph0 (overhangInvariant_lt_aleph0 p F hF β)).1 ?_
  rw [hillInvariant_add_overhangInvariant, hmarked,
    overhangInvariant_eq_of_heightPresBelow p F E φ θ hφ β hβ hβ₂,
    hillInvariant_add_overhangInvariant]
