/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Extension.LemmaV

/-!
# Lemma X: the non-reduced Fuchs lemma

Reference: [BF, Lemma 6.3], and the proof of [BF, Theorem 5.6] (Theorem E) for the Hill
invariants of a projection.

**Statement** (`Targets.LemmaX`). Let `d_B ≤ d_A`, `g : F ≃+ E` a height-preserving isomorphism of
finite subgroups `F ≤ B`, `E ≤ A` (heights in `WithTop Ordinal`, `⊤` included), and
`dim f_β(B, F) ≤ dim f_β(A, E)` for every `β`. Then `g` extends to an injective height-preserving
`Ψ : B →+ A`.

**Proof** ([BF]'s outline, with the details of Lemma V). Project to the reduced parts: `g`
induces `g₁ : π_B F ≃+ π_A E` (`exists_addEquiv_proj_range`), height-preserving by Fact (F);
the Hill invariants pass to the projections (`hillDim_eq_hillDim_map_proj`: `π` maps `P^G_β`
onto `P^R_β` with kernel `D[p] ≤ G_{β+1}`, and `(E + G_{β+1})` onto `π E + R_{β+1}`); Fuchs'
lemma for reduced groups (`Targets.FuchsLemma39`, a hypothesis) gives a height-preserving
embedding `θ : R_B → R_A` extending `g₁`. The divisible part is handled by
`exists_glue_extension` with `d_B ≤ d_A` (an injective `δ : D_B → D_A` extending `g` on
`F ∩ D_B`, and the correction term), and `Ψ = glueHom ψ θ π_B` is injective
(`glueHom_injective`) and preserves heights (`ulmHeight_glueHom`).

## Main results
* `hillDim_eq_hillDim_map_proj` : `dim f_β(G, E) = dim f_β(R, π E)` for a complement `R` of `D`.
* `lemmaX : Targets.FuchsLemma39 p → Targets.LemmaX p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

/-! ### Hill invariants of a projection -/

section Hill

variable {p : ℕ} {G : Type u} [AddCommGroup G] {R : AddSubgroup G} {π : G →+ R}

/-- **Hill invariants pass to the reduced part** ([BF], proof of Theorem 5.6): for a
complement `R` of `D` with projection `π` (kernel `D`) and any subgroup `E ≤ G`,
`dim f_β(G, E) = dim f_β(R, π E)`. The map `π : P^G_β → P^R_β` is onto, and
`x ∈ E + G_{β+1} ↔ π x ∈ π E + R_{β+1}` (its kernel `D` lies in `G_{β+1}`). -/
theorem hillDim_eq_hillDim_map_proj (hR : IsCompl (divisiblePart p G) R)
    (hπ : ∀ r : R, π r = r) (hker : π.ker = divisiblePart p G) (E : AddSubgroup G)
    (β : Ordinal.{u}) : hillDim p E β = hillDim p (E.map π) β := by
  have hht := ulmHeight_eq_ulmHeight_proj hR hπ hker
  have hmap : ∀ {γ : Ordinal.{u}} {x : G}, x ∈ ulmSubgroup p G γ →
      π x ∈ ulmSubgroup p R γ := fun {γ x} hx => by
    rw [← coe_le_ulmHeight_iff, ← hht]
    exact coe_le_ulmHeight_iff.2 hx
  have hcoe : ∀ {γ : Ordinal.{u}} {r : R}, r ∈ ulmSubgroup p R γ →
      (r : G) ∈ ulmSubgroup p G γ := fun {γ r} hr => by
    rw [← coe_le_ulmHeight_iff, hht, hπ]
    exact coe_le_ulmHeight_iff.2 hr
  have hsoc : ∀ x : socle p G β, π x ∈ socle p R β := fun x => by
    obtain ⟨hxβ, hxp⟩ := mem_socle.1 x.2
    exact mem_socle.2 ⟨hmap hxβ, by rw [← map_nsmul, hxp, map_zero]⟩
  let φ : socle p G β →+ socle p R β := (π.comp (socle p G β).subtype).codRestrict _ hsoc
  have hφ : ∀ x : socle p G β, (φ x : R) = π x := fun _ => rfl
  refine fpDim_eq_of_bijective_hom φ (mulP_socle_le β _) (mulP_socle_le β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨e, he, y, hy, hxy⟩ := AddSubgroup.mem_sup.1 hx
    refine AddSubgroup.mem_sup.2 ⟨π e, ⟨e, he, rfl⟩, π y, hmap hy, ?_⟩
    rw [hφ, ← hxy, map_add]
  · intro x hx
    obtain ⟨_, ⟨e, he, rfl⟩, r, hr, hsum⟩ := AddSubgroup.mem_sup.1 hx
    have hsum' : π e + r = π x := hsum
    have hd : (x : G) - e - r ∈ divisiblePart p G := by
      refine mem_of_proj_eq_zero hker ?_
      rw [map_sub, map_sub, hπ, ← hsum']
      abel
    refine AddSubgroup.mem_sup.2 ⟨e, he, ((x : G) - e - r) + r,
      add_mem (divisiblePart_le_ulmSubgroup _ hd) (hcoe hr), by abel⟩
  · intro y
    obtain ⟨hyβ, hyp⟩ := mem_socle.1 y.2
    have hy : ((y : R) : G) ∈ socle p G β := by
      refine mem_socle.2 ⟨hcoe hyβ, ?_⟩
      rw [← AddSubgroup.coe_nsmul, hyp, ZeroMemClass.coe_zero]
    refine ⟨⟨_, hy⟩, ?_⟩
    rw [hφ]
    change ((y : R) : R) - π ((y : R) : G) ∈ _
    rw [hπ, _root_.sub_self]
    exact zero_mem _

end Hill

/-! ### Lemma X -/

section LemmaX

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma X** ([BF, Lemma 6.3], `Targets.LemmaX`), from Fuchs' lemma for reduced
groups (`Targets.FuchsLemma39`, taken as a hypothesis) and the splittings `A = D_A ⊕ R_A`,
`B = D_B ⊕ R_B`. Proof in the module docstring. -/
theorem lemmaX (hFu : Targets.FuchsLemma39.{u} p) : Targets.LemmaX.{u} p := by
  intro A B _ _ _ _ _ _ F E hF g hd hg hhill
  have := hF
  obtain ⟨RA, hRA, hRAred⟩ := splitting p (G := A)
  obtain ⟨RB, hRB, hRBred⟩ := splitting p (G := B)
  set πA := projOfIsCompl hRA
  set πB := projOfIsCompl hRB
  have hπA : ∀ r : RA, πA r = r := projOfIsCompl_apply_coe hRA
  have hπB : ∀ r : RB, πB r = r := projOfIsCompl_apply_coe hRB
  have hkA : πA.ker = divisiblePart p A := projOfIsCompl_ker hRA
  have hkB : πB.ker = divisiblePart p B := projOfIsCompl_ker hRB
  have hhtA := ulmHeight_eq_ulmHeight_proj hRA hπA hkA
  have hhtB := ulmHeight_eq_ulmHeight_proj hRB hπB hkB
  have hgD : ∀ x : F, (g x : A) ∈ divisiblePart p A ↔ (x : B) ∈ divisiblePart p B := fun x => by
    rw [← ulmHeight_eq_top_iff, ← ulmHeight_eq_top_iff, hg]
  -- the reduced parts: `g₁ : π_B F ≃+ π_A E`, Hill domination, Fuchs
  obtain ⟨g₁, hg₁⟩ := exists_addEquiv_proj_range hkB hkA g hgD
  let πF : F →+ RB := πB.comp F.subtype
  let πE : E →+ RA := πA.comp E.subtype
  have : Finite πF.range := Finite.of_surjective πF.rangeRestrict πF.rangeRestrict_surjective
  have hg₁h : ∀ z : πF.range, ulmHeight p RA (g₁ z) = ulmHeight p RB z := by
    rintro ⟨_, x, rfl⟩
    change ulmHeight p RA (g₁ ⟨πB x, x, rfl⟩ : RA) = ulmHeight p RB (πB x)
    rw [hg₁, ← hhtA, ← hhtB, hg]
  have hrF : πF.range = F.map πB := by rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hrE : πE.range = E.map πA := by rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hhill' : ∀ β, hillDim p πF.range β ≤ hillDim p πE.range β := fun β => by
    rw [hrF, hrE, ← hillDim_eq_hillDim_map_proj hRB hπB hkB,
      ← hillDim_eq_hillDim_map_proj hRA hπA hkA]
    exact hhill β
  obtain ⟨θ, hθinj, hθext, hθh⟩ :=
    hFu hRAred hRBred πF.range πE.range inferInstance g₁ hg₁h hhill'
  have hθπ : ∀ x : F, θ (πB x) = πA (g x) := fun x => (hθext ⟨πB x, x, rfl⟩).trans (hg₁ x)
  -- the divisible parts and the correction term
  obtain ⟨ψ, hψD, -, hψg⟩ := exists_glue_extension hkB hkA hπA g hgD θ hθπ hd
  exact ⟨glueHom ψ θ πB, glueHom_injective hkB hπA hkA hψD hθinj, hψg,
    ulmHeight_glueHom hRB hRA hπB hkB ψ hθh⟩

end LemmaX

end AbelianPGroups
