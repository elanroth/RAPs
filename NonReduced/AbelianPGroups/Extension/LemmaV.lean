/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Structure.Splitting
import AbelianPGroups.Structure.FactF
import AbelianPGroups.Targets.NoteResults
import AbelianPGroups.Targets.Classical
import AbelianPGroups.BackForth.Lemmas
import AbelianPGroups.ForMathlib.Extension

/-!
# Lemma V: extending height-preserving isomorphisms in a group with a divisible part

Reference: [BF, Lemma 4.1] and [BF, Proposition 4.3].

**Lemma V** (`Targets.LemmaV`). In a countable `p`-group `G = D ⊕ R` a height-preserving isomorphism
`g : F ≃+ F'` between finite subgroups (heights in `WithTop Ordinal`, `⊤` included) extends to an
automorphism of `G`. The proof follows [BF], with the divisible step done without
essential hulls:

1. `F ∩ D` is the set of elements of `F` of height `⊤`, so `g (F ∩ D) = F' ∩ D`, and
   `g₁ (π f) = π (g f)` is a well-defined isomorphism `π F ≃+ π F'` on the reduced complement
   `R` (`π` the projection along `D`); it preserves heights in `R` by Fact (F). Kaplansky's
   Exercise 38 (`Targets.KaplanskyEx38`, a hypothesis) extends it to `θ : R ≃+ R`.
2. **The divisible step** (`exists_hom_divisiblePart_extension`). An element of height `⊤` lies in
   `D`, and its `p`-th roots are taken in `D`. Concretely: `g` on `K = F ∩ D` and an
   `𝔽_p`-linear bijection `L : D[p] → D[p]` extending `g` on `K[p]` (complements of `K[p]` and
   `g(K[p])` have the same dimension, `d - dim K[p]`, cancelled as cardinals since `K` is finite)
   agree on `K ∩ D[p]`, so they glue (`LinearPMap.sup`) and extend to `δ : G → D` by injectivity
   of `D` (Baer). `δ` is injective on `D` (its kernel meets `D[p]` in `0`) and onto `D`
   (induction on the order, taking `p`-th roots in `D`).
3. The correction term: `ψ : G → D` is glued from `δ` on `D` and `f ↦ g f - θ (π f)` on `F`
   (these agree on `F ∩ D`), and `Φ x = ψ x + θ (π x)` (`glueHom`). `Φ` is bijective
   (`glueHom_injective`, `glueHom_surjective`) and `Φ f = g f`.

**Proposition 4.3** (`Targets.IsoCase`). With `λ_B < θ`, Lemma 4.2 (`Targets.LemmaShort`, a
hypothesis) gives `λ_A = λ_B` and `A / D_A ≅ B / D_B`; (b*) at `λ` gives `d_A = d_B`; so `A ≅ B`
(`glueHom` again, with `F = 0`). Every element has height `< λ` or `⊤`, so the height clause makes
`g` preserve all heights, and Lemma V in `B` finishes.

## Main results
* The general extension lemmas `exists_addMonoidHom_extend_of_agree`,
  `exists_linearMap_extend_of_rank_le`, `exists_addMonoidHom_extend_of_rank_le` are in
  `ForMathlib/Extension.lean`.
* `projOfIsCompl_ker`, `ulmHeight_eq_ulmHeight_proj` : the projection along `D` has kernel `D`
  and computes heights.
* `exists_hom_divisiblePart_extension` : the divisible step (used again by Lemma X and Lemma 5.5).
* `glueHom` with `glueHom_injective`, `glueHom_surjective`, `proj_glueHom`, `ulmHeight_glueHom`.
* `exists_addEquiv_proj_range` (step (2) of [BF]: `g₁` on the reduced parts) and
  `exists_glue_extension` (steps (3), (4): `ψ` with `glueHom ψ θ π` extending `g`), shared with
  Lemma X.
* `bijective_mk_comp_subtype` (`R ≅ G / D`), `nonempty_addEquiv_of_quotient_of_divisibleRank_eq`
  (`G / D_G ≅ H / D_H` and `d_G = d_H` give `G ≅ H`).
* Targets: `lemmaV : Targets.KaplanskyEx38 p → Targets.LemmaV p`;
  `isoCase : Targets.KaplanskyEx38 p → Targets.LemmaShort p → Targets.IsoCase p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### The projection along `D` -/

section Projection

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-- The projection `projOfIsCompl h : G →+ R` along `D` has kernel exactly `D`: Mathlib's
`Submodule.ker_projectionOnto`, read through `AddSubgroup.toIntSubmodule`. -/
theorem projOfIsCompl_ker {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R) :
    (projOfIsCompl h).ker = divisiblePart p G := by
  ext x
  rw [AddMonoidHom.mem_ker]
  change _ ↔ x ∈ AddSubgroup.toIntSubmodule (divisiblePart p G)
  rw [← Submodule.ker_projectionOnto (isCompl_toIntSubmodule_of_isCompl h), LinearMap.mem_ker]
  exact ⟨fun h0 => Subtype.ext (congrArg Subtype.val h0),
    fun h0 => Subtype.ext (congrArg Subtype.val h0)⟩

variable {R : AddSubgroup G} {π : G →+ R}

/-- For a retraction `π : G →+ R` (fixing `R`), `x - π x ∈ ker π`. -/
theorem sub_proj_mem_ker (hπ : ∀ r : R, π r = r) (x : G) : x - (π x : G) ∈ π.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, hπ, _root_.sub_self]

/-- **Fact (F) through a projection.** For a complement `R` of `D` and a retraction `π : G →+ R`
with kernel `D`: `h_G(x) = h_R(π x)`. -/
theorem ulmHeight_eq_ulmHeight_proj (hR : IsCompl (divisiblePart p G) R)
    (hπ : ∀ r : R, π r = r) (hker : π.ker = divisiblePart p G) (x : G) :
    ulmHeight p G x = ulmHeight p R (π x) := by
  have hu : x - (π x : G) ∈ divisiblePart p G := hker ▸ sub_proj_mem_ker hπ x
  have := ulmHeight_add_of_isCompl hR hu (π x)
  rwa [sub_add_cancel] at this

/-- An element killed by the projection lies in `D`. -/
theorem mem_of_proj_eq_zero (hker : π.ker = divisiblePart p G) {x : G} (hx : π x = 0) :
    x ∈ divisiblePart p G :=
  hker ▸ AddMonoidHom.mem_ker.2 hx

/-- The projection kills `D`. -/
theorem proj_eq_zero_of_mem (hker : π.ker = divisiblePart p G) {x : G}
    (hx : x ∈ divisiblePart p G) : π x = 0 :=
  AddMonoidHom.mem_ker.1 (hker ▸ hx)

end Projection

/-! ### The divisible step -/

section DivisibleStep

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- The socle `D[p]` of the divisible part, with its `ZMod p`-structure put on locally
(`AddCommGroup.zmodModule`), has dimension `d_G`. -/
theorem rank_socle_divisiblePart_eq (h : ∀ x : (divisiblePart p G ⊓
      AddSubgroup.torsionBy G (p : ℤ) : AddSubgroup G), p • x = 0) :
    @Module.rank (ZMod p) _ _ _ (AddCommGroup.zmodModule h) = divisibleRank p G := by
  let _ : Module (ZMod p) (divisiblePart p G ⊓ AddSubgroup.torsionBy G (p : ℤ) :
    AddSubgroup G) := AddCommGroup.zmodModule h
  have hb := FpQuot.mk_bijective_of_mulP_le_bot (p := p)
    (mulP_inf_torsionBy_le (p := p) (G := G) (divisiblePart p G) ⊥)
  exact (fpDim_eq_rank_of_addEquiv (AddEquiv.ofBijective _ hb).symm).symm

variable [hp : Fact p.Prime] [IsPPrimary p G] [IsPPrimary p H]

/-- **The divisible step of Lemma V.** Let `K ≤ G` be finite (in the applications `K ≤ D_G`) and
`σ : K →+ H` injective with values in `D_H`. If `d_G ≤ d_H`, there is `δ : G →+ D_H` extending
`σ` that is injective on `D_G`; if `d_G = d_H`, it maps `D_G` onto `D_H`. Only the restriction of
`δ` to `D_G` is claimed injective (and onto `D_H`); on the rest of `G` it is the glued and
Baer-extended map. -/
theorem exists_hom_divisiblePart_extension (K : AddSubgroup G) [Finite K] (σ : K →+ H)
    (hσ : Function.Injective σ)
    (hσD : ∀ x, σ x ∈ divisiblePart p H) (hd : divisibleRank p G ≤ divisibleRank p H) :
    ∃ δ : G →+ divisiblePart p H, (∀ x : K, (δ x : H) = σ x) ∧
      (∀ x ∈ divisiblePart p G, δ x = 0 → x = 0) ∧
      (divisibleRank p G = divisibleRank p H →
        ∀ y ∈ divisiblePart p H, ∃ x ∈ divisiblePart p G, (δ x : H) = y) := by
  classical
  set DG := divisiblePart p G
  set DH := divisiblePart p H
  set SG : AddSubgroup G := DG ⊓ AddSubgroup.torsionBy G (p : ℤ)
  set SH : AddSubgroup H := DH ⊓ AddSubgroup.torsionBy H (p : ℤ)
  have hpSG : ∀ x : SG, p • x = 0 := fun x => Subtype.ext <| by
    simpa using (AddSubgroup.torsionBy.nsmul_iff (n := p)).1 x.2.2
  have hpSH : ∀ x : SH, p • x = 0 := fun x => Subtype.ext <| by
    simpa using (AddSubgroup.torsionBy.nsmul_iff (n := p)).1 x.2.2
  -- `σ` on `K[p]`, as a homomorphism `W → D_H[p]`
  let W : AddSubgroup SG := K.addSubgroupOf SG
  have : Finite W :=
    Finite.of_injective (fun x : W => (⟨((x : SG) : G), x.2⟩ : K)) fun _ _ hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : G)) hxy))
  have hσS : ∀ x : W, σ ⟨((x : SG) : G), x.2⟩ ∈ SH := fun x => by
    refine ⟨hσD _, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 ?_⟩
    have h0 := congrArg Subtype.val (hpSG x)
    rw [← map_nsmul, show p • (⟨((x : SG) : G), x.2⟩ : K) = 0 from Subtype.ext h0, map_zero]
  let f0 : W →+ SH :=
    { toFun := fun x => ⟨σ ⟨((x : SG) : G), x.2⟩, hσS x⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ ⟨_, x.2⟩ ⟨_, y.2⟩) }
  have hf0 : Function.Injective f0 := fun _ _ hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : G)) (hσ (congrArg Subtype.val hxy))))
  have hrG := rank_socle_divisiblePart_eq hpSG
  have hrH := rank_socle_divisiblePart_eq hpSH
  obtain ⟨L, hLi, hLf, hLs⟩ := @exists_addMonoidHom_extend_of_rank_le p _ SG SH _ _
    (AddCommGroup.zmodModule hpSG) (AddCommGroup.zmodModule hpSH) W _ f0 hf0
    ((hrG.trans_le hd).trans_eq hrH.symm)
  -- glue `σ` on `K` and `L` on `D_G[p]`, and extend into `D_H`
  let _ := divisibleByInt_divisiblePart (p := p) (G := H)
  let f₁ : K →+ DH := σ.codRestrict DH hσD
  let f₂ : SG →+ DH := (AddSubgroup.inclusion (inf_le_left : SH ≤ DH)).comp L
  have hagree : ∀ (x : K) (y : SG), (x : G) = y → f₁ x = f₂ y := fun x y hxy => by
    have hyW : y ∈ W := show (y : G) ∈ K from hxy ▸ x.2
    refine Subtype.ext ((congrArg σ (Subtype.ext hxy : x = ⟨y, hyW⟩)).trans ?_)
    exact (congrArg Subtype.val (hLf ⟨y, hyW⟩)).symm
  obtain ⟨δ, hδ₁, hδ₂⟩ := exists_addMonoidHom_extend_of_agree K SG f₁ f₂ hagree
  have hδS : ∀ y : SG, (δ y : H) = ((L y : SH) : H) := fun y => by rw [hδ₂ y]; rfl
  refine ⟨δ, fun x => by rw [hδ₁ x]; rfl, fun x hx hδx => ?_, fun hdeq y hy => ?_⟩
  · -- injective on `D_G`: the kernel meets `D_G[p]` in `0`
    refine eq_zero_of_mem_of_forall_nsmul_eq_zero (p := p) (K := DG ⊓ δ.ker)
      (fun z hz hpz => ?_) ⟨hx, hδx⟩
    have hzS : z ∈ SG := ⟨hz.1, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 hpz⟩
    have h0 : L ⟨z, hzS⟩ = 0 :=
      Subtype.ext ((hδS ⟨z, hzS⟩).symm.trans (congrArg Subtype.val (AddMonoidHom.mem_ker.1 hz.2)))
    exact congrArg Subtype.val (hLi (h0.trans (map_zero L).symm))
  · -- onto `D_H` when `d_G = d_H`: induction on the order
    have hLsurj := hLs (hrG.trans (hdeq.trans hrH.symm))
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) y
    induction k generalizing y with
    | zero =>
      rw [pow_zero, one_nsmul] at hk
      exact ⟨0, DG.zero_mem, by rw [map_zero, hk]; rfl⟩
    | succ k ih =>
      obtain ⟨x, hx, hxy⟩ := ih (p • y) (DH.nsmul_mem hy p)
        (by rw [← mul_nsmul', ← pow_succ]; exact hk)
      obtain ⟨x', hx', rfl⟩ := exists_nsmul_eq_of_mem_divisiblePart hx hp.out.ne_zero
      have hs : y - (δ x' : H) ∈ SH := by
        refine ⟨DH.sub_mem hy (δ x').2, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 ?_⟩
        rw [nsmul_sub, ← AddSubgroup.coe_nsmul, ← map_nsmul, hxy, _root_.sub_self]
      obtain ⟨z, hz⟩ := hLsurj ⟨_, hs⟩
      refine ⟨z + x', DG.add_mem (z : SG).2.1 hx', ?_⟩
      rw [map_add, AddSubgroup.coe_add, hδS, hz, sub_add_cancel]

end DivisibleStep

/-! ### Gluing a divisible component and a reduced component -/

section Glue

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  {RG : AddSubgroup G} {RH : AddSubgroup H}

/-- `x ↦ ψ x + θ (π x)`: a homomorphism `G →+ H` with divisible component `ψ : G →+ D_H` and
reduced component `θ ∘ π`, `π : G →+ R_G` the projection along `D_G`. -/
noncomputable def glueHom (ψ : G →+ divisiblePart p H) (θ : RG →+ RH) (π : G →+ RG) : G →+ H :=
  (divisiblePart p H).subtype.comp ψ + RH.subtype.comp (θ.comp π)

theorem glueHom_apply (ψ : G →+ divisiblePart p H) (θ : RG →+ RH) (π : G →+ RG) (x : G) :
    glueHom ψ θ π x = (ψ x : H) + (θ (π x) : H) := rfl

variable {πG : G →+ RG} {πH : H →+ RH}

/-- The reduced component of `glueHom ψ θ πG` is `θ ∘ πG`. -/
theorem proj_glueHom (hπH : ∀ r : RH, πH r = r) (hkerH : πH.ker = divisiblePart p H)
    (ψ : G →+ divisiblePart p H) (θ : RG →+ RH) (x : G) :
    πH (glueHom ψ θ πG x) = θ (πG x) := by
  rw [glueHom_apply, map_add, proj_eq_zero_of_mem hkerH (ψ x).2, zero_add, hπH]

/-- `glueHom ψ θ πG` is injective when `θ` is, and `ψ` is injective on `D_G`. -/
theorem glueHom_injective (hkerG : πG.ker = divisiblePart p G)
    (hπH : ∀ r : RH, πH r = r) (hkerH : πH.ker = divisiblePart p H)
    {ψ : G →+ divisiblePart p H} (hψ : ∀ x ∈ divisiblePart p G, ψ x = 0 → x = 0)
    {θ : RG →+ RH} (hθ : Function.Injective θ) : Function.Injective (glueHom ψ θ πG) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h2 : πG x = 0 := hθ <| by rw [← proj_glueHom hπH hkerH ψ θ x, hx, map_zero, map_zero]
  rw [glueHom_apply, h2, map_zero, ZeroMemClass.coe_zero, add_zero] at hx
  exact hψ x (mem_of_proj_eq_zero hkerG h2) (Subtype.ext hx)

/-- `glueHom ψ θ πG` is surjective when `θ` is, and `ψ` maps `D_G` onto `D_H`. -/
theorem glueHom_surjective (hπG : ∀ r : RG, πG r = r) (hkerG : πG.ker = divisiblePart p G)
    (hπH : ∀ r : RH, πH r = r) (hkerH : πH.ker = divisiblePart p H)
    {ψ : G →+ divisiblePart p H}
    (hψ : ∀ y ∈ divisiblePart p H, ∃ x ∈ divisiblePart p G, (ψ x : H) = y)
    {θ : RG →+ RH} (hθ : Function.Surjective θ) : Function.Surjective (glueHom ψ θ πG) := by
  intro y
  obtain ⟨r, hr⟩ := hθ (πH y)
  have hz : y - glueHom ψ θ πG r ∈ divisiblePart p H := by
    refine mem_of_proj_eq_zero hkerH ?_
    rw [map_sub, proj_glueHom hπH hkerH, hπG, hr, _root_.sub_self]
  obtain ⟨d, hd, hψd⟩ := hψ _ hz
  refine ⟨r + d, ?_⟩
  rw [map_add, glueHom_apply ψ θ πG d, proj_eq_zero_of_mem hkerG hd, map_zero,
    ZeroMemClass.coe_zero, add_zero, hψd, _root_.add_sub_cancel]

/-- `glueHom ψ θ πG` preserves heights when `θ` does (heights in `R_G`, `R_H`). -/
theorem ulmHeight_glueHom (hRG : IsCompl (divisiblePart p G) RG)
    (hRH : IsCompl (divisiblePart p H) RH) (hπG : ∀ r : RG, πG r = r)
    (hkerG : πG.ker = divisiblePart p G) (ψ : G →+ divisiblePart p H) {θ : RG →+ RH}
    (hθ : ∀ r : RG, ulmHeight p RH (θ r) = ulmHeight p RG r) (x : G) :
    ulmHeight p H (glueHom ψ θ πG x) = ulmHeight p G x := by
  rw [glueHom_apply, ulmHeight_add_of_isCompl hRH (ψ x).2, hθ,
    ulmHeight_eq_ulmHeight_proj hRG hπG hkerG x]

end Glue

/-! ### The isomorphism induced on the reduced parts -/

section ReducedPart

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  {RG : AddSubgroup G} {RH : AddSubgroup H} {πG : G →+ RG} {πH : H →+ RH}

/-- **Step 1 of Lemma V** (step (2) in [BF]). If `g : F ≃+ E` matches the elements of `D`
(`g x ∈ D_H ↔ x ∈ D_G`), then `g₁ (π_G f) = π_H (g f)` is a well-defined isomorphism
`π_G F ≃+ π_H E` (images written as ranges of `π ∘ subtype`): `ker (π_G|F) = F ∩ D_G` is
carried onto `ker (π_H|E) = E ∩ D_H`. -/
theorem exists_addEquiv_proj_range (hkerG : πG.ker = divisiblePart p G)
    (hkerH : πH.ker = divisiblePart p H) {F : AddSubgroup G} {E : AddSubgroup H} (g : F ≃+ E)
    (hgD : ∀ x : F, (g x : H) ∈ divisiblePart p H ↔ (x : G) ∈ divisiblePart p G) :
    ∃ g₁ : (πG.comp F.subtype).range ≃+ (πH.comp E.subtype).range,
      ∀ x : F, (g₁ ⟨πG x, x, rfl⟩ : RH) = πH (g x) := by
  let πF : F →+ RG := πG.comp F.subtype
  let πE : E →+ RH := πH.comp E.subtype
  have hkmap : πF.ker.map (g : F →+ E) = πE.ker := by
    ext y
    rw [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact proj_eq_zero_of_mem hkerH ((hgD x).2 (mem_of_proj_eq_zero hkerG hx))
    · intro hy
      refine ⟨g.symm y, proj_eq_zero_of_mem hkerG ((hgD _).1 ?_), by simp⟩
      rw [g.apply_symm_apply]
      exact mem_of_proj_eq_zero hkerH hy
  refine ⟨(QuotientAddGroup.quotientKerEquivRange πF).symm.trans
    ((QuotientAddGroup.congr πF.ker πE.ker g hkmap).trans
      (QuotientAddGroup.quotientKerEquivRange πE)), fun x => ?_⟩
  have key : (QuotientAddGroup.quotientKerEquivRange πF).symm ⟨πG x, x, rfl⟩ =
      (x : F ⧸ πF.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [AddEquiv.trans_apply, key]
  rfl

end ReducedPart

/-! ### Steps 2 and 3 of Lemma V: the divisible part and the correction term -/

section GlueExtension

variable {p : ℕ} [hp : Fact p.Prime] {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [IsPPrimary p G] [IsPPrimary p H] {RG : AddSubgroup G} {RH : AddSubgroup H}
  {πG : G →+ RG} {πH : H →+ RH}

/-- **Steps 2 and 3 of Lemma V** (steps (3) and (4) in [BF]), for two groups. Let `g : F ≃+ E`
(`F ≤ G` finite) match the elements of `D` (`g x ∈ D_H ↔ x ∈ D_G`), and let
`θ : R_G →+ R_H` satisfy `θ (π_G f) = π_H (g f)` on `F`. If `d_G ≤ d_H`, there is
`ψ : G →+ D_H`, injective on `D_G` (onto `D_H` when `d_G = d_H`), such that `glueHom ψ θ π_G`
(`x ↦ ψ x + θ (π_G x)`) extends `g`. `ψ` is glued from the divisible step `δ` on `D_G`
(`exists_hom_divisiblePart_extension` on `K = F ∩ D_G`) and `f ↦ g f - θ (π_G f)` on `F` (in
`D_H`, since `π_H` kills it); they agree on `F ∩ D_G` because `π_G` vanishes there. -/
theorem exists_glue_extension (hkerG : πG.ker = divisiblePart p G)
    (hkerH : πH.ker = divisiblePart p H) (hπH : ∀ r : RH, πH r = r) {F : AddSubgroup G}
    [Finite F] {E : AddSubgroup H} (g : F ≃+ E)
    (hgD : ∀ x : F, (g x : H) ∈ divisiblePart p H ↔ (x : G) ∈ divisiblePart p G)
    (θ : RG →+ RH) (hθ : ∀ x : F, θ (πG x) = πH (g x))
    (hd : divisibleRank p G ≤ divisibleRank p H) :
    ∃ ψ : G →+ divisiblePart p H, (∀ x ∈ divisiblePart p G, ψ x = 0 → x = 0) ∧
      (divisibleRank p G = divisibleRank p H →
        ∀ y ∈ divisiblePart p H, ∃ x ∈ divisiblePart p G, (ψ x : H) = y) ∧
      ∀ x : F, glueHom ψ θ πG x = g x := by
  set DG := divisiblePart p G
  set DH := divisiblePart p H
  -- the divisible step on `K = F ∩ D_G`
  have : Finite (F ⊓ DG : AddSubgroup G) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_left : F ⊓ DG ≤ F))
  let σ : (F ⊓ DG : AddSubgroup G) →+ H :=
    E.subtype.comp ((g : F →+ E).comp (AddSubgroup.inclusion inf_le_left))
  have hσ : Function.Injective σ :=
    Subtype.val_injective.comp (g.injective.comp (AddSubgroup.inclusion_injective _))
  have hσD : ∀ x, σ x ∈ DH := fun x => (hgD _).2 x.2.2
  obtain ⟨δ, hδK, hδinj, hδsurj⟩ := exists_hom_divisiblePart_extension (F ⊓ DG) σ hσ hσD hd
  -- the correction on `F`
  have he0 : ∀ x : F, (g x : H) - (θ (πG x) : H) ∈ DH := fun x => by
    refine mem_of_proj_eq_zero hkerH ?_
    rw [map_sub, hπH, hθ, _root_.sub_self]
  let e0 : F →+ DH :=
    { toFun := fun x => ⟨g x - θ (πG x), he0 x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        simp only [map_add, AddSubgroup.coe_add]
        abel) }
  let _ := divisibleByInt_divisiblePart (p := p) (G := H)
  have hagree : ∀ (x : DG) (y : F), (x : G) = y → (δ.comp DG.subtype) x = e0 y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : x = y)
    refine Subtype.ext ((hδK ⟨x, hy, hx⟩).trans ?_)
    change ((g ⟨x, hy⟩ : E) : H) = (g ⟨x, hy⟩ : H) - (θ (πG x) : H)
    rw [proj_eq_zero_of_mem hkerG hx, map_zero, ZeroMemClass.coe_zero, _root_.sub_zero]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_addMonoidHom_extend_of_agree DG F (δ.comp DG.subtype) e0 hagree
  refine ⟨ψ, fun x hx h0 => hδinj x hx ((hψ₁ ⟨x, hx⟩).symm.trans h0), fun hdeq y hy => ?_,
    fun x => ?_⟩
  · obtain ⟨x, hx, hδx⟩ := hδsurj hdeq y hy
    exact ⟨x, hx, by rw [hψ₁ ⟨x, hx⟩]; exact hδx⟩
  · rw [glueHom_apply, hψ₂ x]
    exact sub_add_cancel _ _

end GlueExtension

/-! ### Lemma V -/

section LemmaV

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma V** ([BF, Lemma 4.1], `Targets.LemmaV`), from Kaplansky's Exercise 38
for reduced groups (`Targets.KaplanskyEx38`, taken as a hypothesis) and the splitting
`G = D ⊕ R` (`splitting`). Proof in the module docstring. -/
theorem lemmaV (hK : Targets.KaplanskyEx38.{u} p) : Targets.LemmaV.{u} p := by
  intro G _ _ _ F F' hF g hg
  have := hF
  obtain ⟨R, hR, hRred⟩ := splitting p (G := G)
  set D := divisiblePart p G
  set π := projOfIsCompl hR
  have hπ : ∀ r : R, π r = r := projOfIsCompl_apply_coe hR
  have hker : π.ker = D := projOfIsCompl_ker hR
  have hht : ∀ x : G, ulmHeight p G x = ulmHeight p R (π x) :=
    ulmHeight_eq_ulmHeight_proj hR hπ hker
  have hgD : ∀ x : F, (g x : G) ∈ D ↔ (x : G) ∈ D := fun x => by
    rw [← ulmHeight_eq_top_iff, ← ulmHeight_eq_top_iff, hg]
  -- Step 1: `g` induces a height-preserving `g₁ : π F ≃+ π F'` in `R`; Kaplansky extends it.
  let πF : F →+ R := π.comp F.subtype
  obtain ⟨g₁, hg₁⟩ := exists_addEquiv_proj_range hker hker g hgD
  have : Finite πF.range := Finite.of_surjective πF.rangeRestrict πF.rangeRestrict_surjective
  have hg₁h : ∀ z : πF.range, ulmHeight p R (g₁ z) = ulmHeight p R z := by
    rintro ⟨_, x, rfl⟩
    change ulmHeight p R (g₁ ⟨π x, x, rfl⟩ : R) = ulmHeight p R (π x)
    rw [hg₁, ← hht, ← hht, hg]
  obtain ⟨θ, hθ⟩ := hK hRred πF.range _ inferInstance g₁ hg₁h
  have hθπ : ∀ x : F, θ (π x) = π (g x) := fun x => (hθ ⟨π x, x, rfl⟩).trans (hg₁ x)
  -- Steps 2 and 3: the divisible step and the correction term.
  obtain ⟨ψ, hψD, hψs, hψg⟩ := exists_glue_extension hker hker hπ g hgD θ.toAddMonoidHom hθπ le_rfl
  let φ : G →+ G := glueHom ψ θ.toAddMonoidHom π
  have hinj : Function.Injective φ := glueHom_injective hker hπ hker hψD θ.injective
  have hsurj : Function.Surjective φ :=
    glueHom_surjective hπ hker hπ hker (hψs rfl) θ.surjective
  exact ⟨AddEquiv.ofBijective φ ⟨hinj, hsurj⟩, hψg⟩

end LemmaV

/-! ### Proposition 4.3: the isomorphic case -/

section IsoCase

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- A complement `R` of `D` maps isomorphically onto `G / D`. This is the inverse of Mathlib's
`Submodule.quotientEquivOfIsCompl` (`(E ⧸ p) ≃ₗ q`), read for subgroups; it is proved directly
here to avoid the passage through `ℤ`-submodules. -/
theorem bijective_mk_comp_subtype {G : Type u} [AddCommGroup G] {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) :
    Function.Bijective ((QuotientAddGroup.mk' (divisiblePart p G)).comp R.subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun y => ?_⟩
  · have hrD : (r : G) ∈ divisiblePart p G := (QuotientAddGroup.eq_zero_iff _).1 hr
    exact Subtype.ext (AddSubgroup.disjoint_def.1 h.disjoint hrD r.2)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (divisiblePart p G) y
    have hx : x ∈ divisiblePart p G ⊔ R := h.sup_eq_top ▸ AddSubgroup.mem_top x
    obtain ⟨u, hu, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨⟨r, hr⟩, ?_⟩
    have hu0 : QuotientAddGroup.mk' (divisiblePart p G) u = 0 :=
      (QuotientAddGroup.eq_zero_iff u).2 hu
    change (QuotientAddGroup.mk' _ r : G ⧸ divisiblePart p G) = QuotientAddGroup.mk' _ (u + r)
    rw [map_add, hu0, zero_add]

/-- Two `p`-groups whose reduced quotients are isomorphic and whose divisible ranks agree are
isomorphic (`G ≅ D_G ⊕ R_G`; the divisible parts are matched by
`exists_hom_divisiblePart_extension` with `K = 0`, the reduced parts through `G / D_G`). -/
theorem nonempty_addEquiv_of_quotient_of_divisibleRank_eq {G H : Type u} [AddCommGroup G]
    [AddCommGroup H] [IsPPrimary p G] [IsPPrimary p H]
    (ρ : (G ⧸ divisiblePart p G) ≃+ (H ⧸ divisiblePart p H))
    (hd : divisibleRank p G = divisibleRank p H) : Nonempty (G ≃+ H) := by
  obtain ⟨RG, hRG, -⟩ := splitting p (G := G)
  obtain ⟨RH, hRH, -⟩ := splitting p (G := H)
  let eG := AddEquiv.ofBijective _ (bijective_mk_comp_subtype hRG)
  let eH := AddEquiv.ofBijective _ (bijective_mk_comp_subtype hRH)
  let θ : RG ≃+ RH := eG.trans (ρ.trans eH.symm)
  obtain ⟨δ, -, hδinj, hδsurj⟩ := exists_hom_divisiblePart_extension (⊥ : AddSubgroup G)
    (0 : (⊥ : AddSubgroup G) →+ H) (Function.injective_of_subsingleton _)
    (fun _ => zero_mem _) hd.le
  have hπG := projOfIsCompl_apply_coe hRG
  have hπH := projOfIsCompl_apply_coe hRH
  have hkG := projOfIsCompl_ker hRG
  have hkH := projOfIsCompl_ker hRH
  exact ⟨AddEquiv.ofBijective (glueHom δ θ.toAddMonoidHom (projOfIsCompl hRG))
    ⟨glueHom_injective hkG hπH hkH hδinj θ.injective,
      glueHom_surjective hπG hkG hπH hkH (hδsurj hd) θ.surjective⟩⟩

omit hp in
/-- In a group with `λ_G ≤ β`, an element of height `≥ β` has height `⊤`. -/
theorem ulmHeight_eq_top_of_coe_le {G : Type u} [AddCommGroup G] {β : Ordinal.{u}}
    (hβ : reducedLength p G ≤ β) {x : G} (hx : (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x) :
    ulmHeight p G x = ⊤ :=
  (coe_le_ulmHeight_iff_eq_top_of_le hβ x).1 hx

/-- **Proposition 4.3** ([BF, Proposition 4.3]; `Targets.IsoCase`), from Kaplansky's
Exercise 38 (`Targets.KaplanskyEx38`, through `lemmaV`) and Lemma 4.2 (`Targets.LemmaShort`,
which needs Zippin and Ulm), both taken as hypotheses. The hypotheses `α < ω₁`
and `1 ≤ α` are not used beyond what `LemmaShort` asks. -/
theorem isoCase (hK : Targets.KaplanskyEx38.{u} p) (hS : Targets.LemmaShort.{u} p) :
    Targets.IsoCase.{u} p := by
  intro A B _ _ _ _ _ _ α hα _ hlB n a b hq hbstar hc hclause
  set θ : Ordinal.{u} := ω * α
  obtain ⟨-, hS2⟩ := hS α hα hc
  obtain ⟨hl, ⟨ρ⟩⟩ := hS2 hlB
  -- `d_A = d_B`: (b*) at `λ = λ_A = λ_B < θ`, where `P_λ = D[p]`
  have hd : divisibleRank p A = divisibleRank p B := by
    have := hbstar _ hlB
    rwa [socleDim_of_reducedLength_le hl.le, socleDim_of_reducedLength_le le_rfl] at this
  obtain ⟨ι⟩ := nonempty_addEquiv_of_quotient_of_divisibleRank_eq ρ hd
  -- `g` preserves all heights: every element has height `< λ` or `⊤`
  have hlA : reducedLength p A < θ := hl ▸ hlB
  have hθω : θ ≤ θ + ω := le_self_add
  have hpres : ∀ c : Fin n → ℤ,
      ulmHeight p A (tupleComb a c) = ulmHeight p B (tupleComb b c) := by
    intro c
    have topB := fun {β : Ordinal.{u}} (hβ : θ ≤ β) =>
      ulmHeight_eq_top_of_coe_le (p := p) (G := B) (x := tupleComb b c) (hlB.le.trans hβ)
    have topA := fun {β : Ordinal.{u}} (hβ : θ ≤ β) =>
      ulmHeight_eq_top_of_coe_le (p := p) (G := A) (x := tupleComb a c) (hlA.le.trans hβ)
    rcases hclause with h | h | h
    · rcases h c with ⟨heq, -⟩ | ⟨hge, hmin⟩
      · exact heq.symm
      · have hB := topB le_rfl hge
        rw [hB, min_eq_right le_top] at hmin
        rw [hB, topA le_rfl ((WithTop.coe_le_coe.2 hθω).trans hmin)]
    · rcases h c with ⟨heq, -⟩ | ⟨hgeB, hgeA⟩
      · exact heq.symm
      · rw [topB hθω hgeB, topA hθω hgeA]
    · rcases h c with ⟨heq, -⟩ | ⟨hgeB, hgeA⟩
      · exact heq.symm
      · rw [topB le_rfl hgeB, topA le_rfl hgeA]
  have hgh : ∀ x : tupleSpan b, ulmHeight p A (hq.addEquiv x : A) = ulmHeight p B x := by
    intro x
    obtain ⟨c, hc⟩ := mem_tupleSpan.1 x.2
    rw [hq.addEquiv_coe_of_eq hc, ← hc]
    exact hpres c
  -- Lemma V in `B`, applied to `ι ∘ g`
  let g' : tupleSpan b ≃+ (tupleSpan a).map ι.toAddMonoidHom :=
    hq.addEquiv.trans (AddSubgroup.equivMapOfInjective _ ι.toAddMonoidHom ι.injective)
  have hg' : ∀ x : tupleSpan b, (g' x : B) = ι (hq.addEquiv x) := fun x =>
    AddSubgroup.coe_equivMapOfInjective_apply _ _ ι.injective _
  obtain ⟨Φ, hΦ⟩ := lemmaV hK (tupleSpan b) ((tupleSpan a).map ι.toAddMonoidHom)
    (tupleSpan_finite p hp.out.ne_zero b) g' fun x => by
      rw [hg', ulmHeight_map_equiv, hgh]
  let Ψ : B ≃+ A := Φ.trans ι.symm
  have hΨ : ∀ i, Ψ (b i) = a i := fun i => by
    change ι.symm (Φ ((⟨b i, mem_tupleSpan_self b i⟩ : tupleSpan b) : B)) = a i
    rw [hΦ, hg', hq.addEquiv_apply, ι.symm_apply_apply]
  refine ⟨⟨Ψ, hΨ⟩, fun γ => ⟨bfRel_of_addEquiv γ Ψ.symm fun i => ?_, bfRel_of_addEquiv γ Ψ hΨ⟩⟩
  rw [AddEquiv.symm_apply_eq, hΨ]

end IsoCase

end AbelianPGroups
