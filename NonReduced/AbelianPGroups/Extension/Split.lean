/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Extension.LemmaV

/-!
# Lemma 5.5: splitting a back-and-forth relation along the divisible part

Reference: [BF, Lemma 5.5].

**Statement** (`Targets.SplittingBF`). Let `g : ⟨b̄⟩ ≃ ⟨ā⟩` (`QFEquiv a b`), `R_A`, `R_B`
complements of the divisible parts with retractions `π_A`, `π_B` (kernel `D`), and assume
(i) `d_A = d_B`, (ii) `g(F ∩ D_B) = E ∩ D_A` (through coefficients),
(iii) `(R_A, π_A ā) ≤_γ (R_B, π_B b̄)`. Then `(A, ā) ≤_γ (B, b̄)`.

**Proof** (following [BF]). The divisible step (`exists_hom_divisiblePart_extension`, equal ranks)
extends `g` on `F ∩ D_B` to `δ : D_B ≃ D_A`. The map `φ : A → D_A` glued from `0` on `D_A` and
`x ↦ π_D x - δ (π_D (g⁻¹ x))` on `E = ⟨ā⟩` (they agree on `E ∩ D_A` by (ii)) gives an isomorphism
`Ψ : D_B × R_A ≃+ A`, `(w, y) ↦ δ w + y + φ y`, with `Ψ (π_D b_i, π_A a_i) = a_i`; on the other
side `(w, y) ↦ w + y` is an isomorphism `D_B × R_B ≃+ B`. The direct-sum lemma
(`BFRel.directSum`, [Sc, Lemma 2.7]) with `C = D_B` and the tuple `π_D b̄`, the
transport along the two isomorphisms (`BFRel.map_addEquiv`), and the terms `x_i + y_i`
(`BFRel.terms`, [Sc, Lemma 2.6]) finish. Here `π_D x = x - π x`.

## Main results
* `splittingBF : Targets.SplittingBF p` (no classical input is needed).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- For a retraction `π : G →+ R` with kernel `D`, `(w, y) ↦ w + y` is a bijection
`D × R → G`. -/
private theorem bijective_coprod_subtype {G : Type u} [AddCommGroup G] {R : AddSubgroup G}
    {π : G →+ R} (hπ : ∀ r : R, π r = r) (hker : π.ker = divisiblePart p G) :
    Function.Bijective ((divisiblePart p G).subtype.coprod R.subtype) := by
  have happ : ∀ w y, (divisiblePart p G).subtype.coprod R.subtype (w, y) = (w : G) + (y : G) :=
    fun _ _ => rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨w, y⟩ h0 => ?_, fun x => ?_⟩
  · have hy : y = 0 := by
      have := congrArg π h0
      rwa [happ, map_add, proj_eq_zero_of_mem hker w.2, hπ, zero_add, map_zero] at this
    subst hy
    rw [happ, ZeroMemClass.coe_zero, add_zero] at h0
    exact Prod.ext (Subtype.ext h0) rfl
  · exact ⟨(⟨x - π x, hker ▸ sub_proj_mem_ker hπ x⟩, π x), by rw [happ]; exact sub_add_cancel _ _⟩

/-- **Lemma 5.5** ([BF, Lemma 5.5]; `Targets.SplittingBF`). Proof in the
module docstring. -/
theorem splittingBF : Targets.SplittingBF.{u} p := by
  intro A B _ _ _ _ _ _ RA RB _ _ πA πB hπA hkA hπB hkB γ n a b hq hd hD h3
  set DA := divisiblePart p A
  set DB := divisiblePart p B
  let g := hq.addEquiv
  have hgD : ∀ x : tupleSpan b, (g x : A) ∈ DA ↔ (x : B) ∈ DB := fun x =>
    (hq.mem_iff_addEquiv hD x).symm
  have hgs : ∀ i, g.symm ⟨a i, mem_tupleSpan_self a i⟩ = ⟨b i, mem_tupleSpan_self b i⟩ :=
    fun i => by rw [AddEquiv.symm_apply_eq]; exact (hq.addEquiv_apply i).symm
  -- the divisible step: `δ : B → D_A`, extending `g` on `F ∩ D_B`, bijective `D_B → D_A`
  have : Finite (tupleSpan b) := tupleSpan_finite p hp.out.ne_zero b
  have : Finite (tupleSpan b ⊓ DB : AddSubgroup B) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_left : tupleSpan b ⊓ DB ≤ _))
  let σ : (tupleSpan b ⊓ DB : AddSubgroup B) →+ A :=
    (tupleSpan a).subtype.comp ((g : tupleSpan b →+ tupleSpan a).comp
      (AddSubgroup.inclusion inf_le_left))
  have hσ : Function.Injective σ :=
    Subtype.val_injective.comp (g.injective.comp (AddSubgroup.inclusion_injective _))
  have hσD : ∀ x, σ x ∈ DA := fun x => (hgD _).2 x.2.2
  obtain ⟨δ, hδK, hδinj, hδsurj⟩ :=
    exists_hom_divisiblePart_extension (tupleSpan b ⊓ DB) σ hσ hσD hd.symm.le
  have hδs := hδsurj hd.symm
  have hδg : ∀ x : tupleSpan b, (x : B) ∈ DB → (δ x : A) = g x := fun x hx =>
    hδK ⟨x, x.2, hx⟩
  have hsubA : ∀ x : A, x - (πA x : A) ∈ DA := fun x => hkA ▸ sub_proj_mem_ker hπA x
  have hsubB : ∀ x : B, x - (πB x : B) ∈ DB := fun x => hkB ▸ sub_proj_mem_ker hπB x
  -- the correction `φ : A → D_A`
  have he1 : ∀ x : tupleSpan a, ((x : A) - πA x) -
      (δ (((g.symm x : tupleSpan b) : B) - πB (g.symm x)) : A) ∈ DA :=
    fun x => DA.sub_mem (hsubA x) (δ _).2
  let e1 : tupleSpan a →+ DA :=
    { toFun := fun x => ⟨_, he1 x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        simp only [map_add, map_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub]
        abel) }
  let _ := divisibleByInt_divisiblePart (p := p) (G := A)
  have hagree : ∀ (x : DA) (y : tupleSpan a), (x : A) = y → (0 : DA →+ DA) x = e1 y := by
    rintro ⟨x, hyD⟩ y (rfl : x = y)
    refine Subtype.ext ?_
    have hgy : ((g.symm y : tupleSpan b) : B) ∈ DB :=
      (hgD _).1 (by rw [g.apply_symm_apply]; exact hyD)
    change (0 : A) = ((y : A) - πA y) - (δ (((g.symm y : tupleSpan b) : B) - πB (g.symm y)) : A)
    rw [proj_eq_zero_of_mem hkA hyD, proj_eq_zero_of_mem hkB hgy, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, _root_.sub_zero, _root_.sub_zero, hδg _ hgy, g.apply_symm_apply,
      _root_.sub_self]
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_addMonoidHom_extend_of_agree DA (tupleSpan a) 0 e1 hagree
  have hφD : ∀ x ∈ DA, φ x = 0 := fun x hx => hφ₁ ⟨x, hx⟩
  -- `Ξ : D_B × R_B ≃+ B` and `Ψ : D_B × R_A ≃+ A`, `Ψ (w, y) = Ξ_A (δ w + φ y, y)`
  let Ξ : DB × RB →+ B := DB.subtype.coprod RB.subtype
  have hΞ : ∀ w y, Ξ (w, y) = (w : B) + (y : B) := fun _ _ => rfl
  have hΞb := bijective_coprod_subtype hπB hkB
  let ΞA : DA × RA →+ A := DA.subtype.coprod RA.subtype
  have hΞA := bijective_coprod_subtype hπA hkA
  let Ψ : DB × RA →+ A :=
    AddMonoidHom.coprod (DA.subtype.comp (δ.comp DB.subtype))
      (RA.subtype + DA.subtype.comp (φ.comp RA.subtype))
  have hΨ : ∀ w y, Ψ (w, y) = (δ w : A) + ((y : A) + (φ y : A)) := fun _ _ => rfl
  have hΨΞ : ∀ w y, Ψ (w, y) = ΞA (δ w + φ y, y) := fun w y => by
    rw [hΨ]
    change _ = ((δ w : A) + (φ y : A)) + (y : A)
    abel
  have hΨinj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun ⟨w, y⟩ h0 => by
    rw [hΨΞ, ← map_zero ΞA] at h0
    obtain ⟨h1, rfl⟩ := Prod.mk_eq_zero.1 (hΞA.1 h0)
    rw [ZeroMemClass.coe_zero, map_zero, add_zero] at h1
    exact Prod.ext (Subtype.ext (hδinj w w.2 h1)) rfl
  have hΨsurj : Function.Surjective Ψ := fun x => by
    obtain ⟨⟨u, y⟩, rfl⟩ := hΞA.2 x
    obtain ⟨w, hw, hδw⟩ := hδs _ (u - φ y).2
    refine ⟨(⟨w, hw⟩, y), ?_⟩
    rw [hΨΞ]
    refine congrArg ΞA (Prod.ext (Subtype.ext ?_) rfl)
    change (δ w : A) + (φ y : A) = u
    rw [hδw, AddSubgroup.coe_sub, sub_add_cancel]
  -- transport
  let w : Fin n → DB := fun i => ⟨b i - πB (b i), hsubB (b i)⟩
  have hΨe : ∀ z, AddEquiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩ z = Ψ z := fun _ => rfl
  have hΞe : ∀ z, AddEquiv.ofBijective Ξ hΞb z = Ξ z := fun _ => rfl
  have h4 := (h3.directSum w).map_addEquiv (AddEquiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩)
    (AddEquiv.ofBijective Ξ hΞb)
  let s : Fin n → Fin (n + n) → ℤ := fun j =>
    Pi.single (Fin.castAdd n j) 1 + Pi.single (Fin.natAdd n j) 1
  have hcomb : ∀ {X : Type u} [AddCommGroup X] (x : Fin (n + n) → X) (j : Fin n),
      tupleComb x (s j) = x (Fin.castAdd n j) + x (Fin.natAdd n j) := by
    intro X _ x j
    simp only [s, map_add, tupleComb_single]
  have hφa : ∀ j, (φ (πA (a j) : A) : A) = (a j - πA (a j)) - (δ (w j) : A) := fun j => by
    have h1 : φ (a j) = e1 ⟨a j, mem_tupleSpan_self a j⟩ := hφ₂ ⟨a j, mem_tupleSpan_self a j⟩
    have h2 : φ (πA (a j) : A) = φ (a j) - φ (a j - πA (a j)) := by
      rw [← map_sub, sub_sub_cancel]
    rw [h2, hφD _ (hsubA (a j)), _root_.sub_zero, h1]
    change ((a j : A) - πA (a j)) - (δ (((g.symm ⟨a j, _⟩ : tupleSpan b) : B) -
      πB (g.symm ⟨a j, _⟩)) : A) = _
    rw [hgs j]
  convert h4.terms s using 2
  · rename_i j
    rw [hcomb]
    simp only [Fin.append_left, Fin.append_right, hΨe, hΨ, ZeroMemClass.coe_zero, map_zero,
      add_zero, zero_add, hφa]
    abel
  · rename_i j
    rw [hcomb]
    simp only [Fin.append_left, Fin.append_right, hΞe, hΞ, ZeroMemClass.coe_zero, add_zero,
      zero_add, w]
    abel

end AbelianPGroups
