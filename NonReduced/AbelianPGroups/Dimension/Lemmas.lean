/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Dimension.FpDim
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Basic
import AbelianPGroups.ForMathlib.Cardinal
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Lemmas on `fpDim`

`fpDim p A B = dim_{𝔽_p} A/((A ⊓ B) + pA)` (`Dimension/FpDim.lean`). In every use `pA ≤ B`, and
then it is `dim A/(A ⊓ B)`. This file gives the linear algebra the invariants need, stated for
`fpDim` directly, so no later file has to handle the `Module (ZMod p)` instance of `FpQuot`.
Dimensions are cardinals: they are added, never subtracted; finite cancellation is the only
substitute for subtraction (`fpDim_eq_fpDim_of_chain_left`).

The induced map `FpQuot.map f hA hB : FpQuot p A B →+ FpQuot p A' B'` (for `f : G →+ H` with
`f(A) ≤ A'`, `f(A ⊓ B) ≤ B'`) and the membership lemmas for the denominator live in the core
file `Dimension/FpDim.lean`.

## Main results
* Maps of the whole groups: `fpDim_le_of_surjective`, `fpDim_le_of_injective`,
  `fpDim_eq_of_bijective`, `fpDim_map_of_injective` (no hypothesis beyond injectivity).
* Maps defined only on the numerator (`φ : A →+ A'`, [BF]'s `g` between finite subgroups):
  `fpDim_le_of_injective_hom`, `fpDim_le_of_surjective_hom`, `fpDim_eq_of_bijective_hom`.
* Additivity: `fpDim_add_fpDim` (`C ≤ B ≤ A`, `pA ≤ C`: `dim A/B + dim B/C = dim A/C`),
  `fpDim_add_fpDim_inf` (no `B ≤ A`).
* Monotonicity and zero: `fpDim_anti_right`, `fpDim_mono_left`, `fpDim_le_fpDim_of_chain`,
  `fpDim_eq_zero_iff_le_sup`, `fpDim_ne_zero_iff`.
* Sums: `fpDim_sup_left` (second isomorphism theorem), `fpDim_sup_sup_of_disjoint` (internal
  direct sum), `fpDim_prod` (external product, no hypotheses).
* Finiteness: `fpDim_le_mk`, `fpDim_lt_aleph0_of_finite`, `fpDim_lt_aleph0_of_finite_quotient`,
  `fpDim_lt_aleph0_of_fg`, `fpDim_le_aleph0` (countable `A`).
* Finite cancellation and absorption: `add_right_cancel_of_lt_aleph0`,
  `fpDim_eq_fpDim_of_chain_left/right`, `fpDim_le_fpDim_of_chain_left`,
  `fpDim_lt_aleph0_iff_of_chain`, `fpDim_eq_of_lt_aleph0_right/left`; for denominators not
  inside `A` (rooms): `fpDim_eq_fpDim_of_inf`, `fpDim_le_fpDim_of_inf`.
* Countable dimensions with the same finite lower bounds are equal: see
  `ForMathlib/Cardinal.lean` (`Cardinal.le_of_forall_natCast_le`,
  `Cardinal.eq_of_forall_natCast_le_iff`).
* `fpDim_eq_one_of_generator` (`dim A/B = 1` from one generator modulo `B`).
* Basis extraction: `natCast_le_fpDim_iff`, `aleph0_le_fpDim_iff` and their `_of_mulP_le` forms
  (`n ≤ dim A/B` iff there are `x₁, …, xₙ ∈ A` with `∑ cᵢ xᵢ ∈ B → p ∣ cᵢ`).
* `zsmul_eq_emod_zsmul`, `forall_dvd_iff_forall_fin` (independence with integer coefficients
  against coefficients in `Fin p`).
* `mulP_top_le_bot_of_module` (`p H = 0` in a `ZMod p`-module) and `fpDim_top_bot_eq_rank`
  (`fpDim p ⊤ ⊥` is the rank).

All results except the maps' construction assume `[Fact p.Prime]` (so that `ZMod p` is a field).
Both groups of a two-group lemma live in the same universe `Type u`, since `fpDim` takes values
in `Cardinal.{u}`.
-/

universe u

open Cardinal

namespace AbelianPGroups

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-! ### Maps -/

/-- **Surjective maps.** If `f(A) ≤ A'`, `f(A ⊓ B) ≤ B'` and every `y ∈ A'` is `f x` modulo `B'`
for some `x ∈ A`, then `dim A'/B' ≤ dim A/B`. -/
theorem fpDim_le_of_surjective [Fact p.Prime] (f : G →+ H) {A B : AddSubgroup G}
    {A' B' : AddSubgroup H} (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B')
    (hs : ∀ y ∈ A', ∃ x ∈ A, y - f x ∈ B') : fpDim p A' B' ≤ fpDim p A B :=
  ((FpQuot.map (p := p) f hA hB).toZModLinearMap p).rank_le_of_surjective
    (FpQuot.map_surjective f hA hB hs)

/-- **Injective maps.** If `f(A) ≤ A'`, `f(A ⊓ B) ≤ B'`, `pA ≤ B`, `pA' ≤ B'`, and `f x ∈ B'`
forces `x ∈ B` for `x ∈ A`, then `dim A/B ≤ dim A'/B'`. -/
theorem fpDim_le_of_injective [Fact p.Prime] (f : G →+ H) {A B : AddSubgroup G}
    {A' B' : AddSubgroup H} (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') (hpA : mulP p G A ≤ B)
    (hpA' : mulP p H A' ≤ B') (hi : ∀ x ∈ A, f x ∈ B' → x ∈ B) :
    fpDim p A B ≤ fpDim p A' B' :=
  ((FpQuot.map (p := p) f hA hB).toZModLinearMap p).rank_le_of_injective
    (FpQuot.map_injective f hA hB hpA hpA' hi)

/-- **Isomorphisms of subquotients.** A homomorphism inducing a bijection
`A/B → A'/B'` (the conditions of the two lemmas above) gives `dim A/B = dim A'/B'`. -/
theorem fpDim_eq_of_bijective [Fact p.Prime] (f : G →+ H) {A B : AddSubgroup G}
    {A' B' : AddSubgroup H} (hA : A.map f ≤ A') (hB : (A ⊓ B).map f ≤ B') (hpA : mulP p G A ≤ B)
    (hpA' : mulP p H A' ≤ B') (hi : ∀ x ∈ A, f x ∈ B' → x ∈ B)
    (hs : ∀ y ∈ A', ∃ x ∈ A, y - f x ∈ B') : fpDim p A B = fpDim p A' B' :=
  le_antisymm (fpDim_le_of_injective f hA hB hpA hpA' hi) (fpDim_le_of_surjective f hA hB hs)

/-- `fpDim` is invariant under injective homomorphisms: the image pair `(f A, f B)` has the
same dimension (no hypothesis on `pA`). Extends the core's `fpDim_map_equiv`. -/
theorem fpDim_map_of_injective {f : G →+ H} (hf : Function.Injective f) (A B : AddSubgroup G) :
    fpDim p (A.map f) (B.map f) = fpDim p A B := by
  have hbig : ((A ⊓ B) ⊔ mulP p G A).map f = (A.map f ⊓ B.map f) ⊔ mulP p H (A.map f) := by
    rw [AddSubgroup.map_sup, AddSubgroup.map_inf_eq _ _ _ hf, map_mulP]
  let eA : A ≃+ (A.map f) := A.equivMapOfInjective f hf
  have hden : (fpDen p A B).map eA.toAddMonoidHom = fpDen p (A.map f) (B.map f) := by
    ext ⟨y, hy⟩
    simp only [fpDen, AddSubgroup.mem_addSubgroupOf, ← hbig, AddSubgroup.mem_map]
    refine ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val hxy⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, (AddSubgroup.mem_map_iff_mem hf).1 hy⟩, hx, rfl⟩
  exact fpDim_eq_rank_of_addEquiv (FpQuot.congr eA hden).symm

/-! ### Maps defined only on the numerator

The maps `g : ⟨b̄⟩ → ⟨ā⟩` of [BF] are homomorphisms between finite subgroups, not of the groups.
These lemmas take `φ : A →+ A'` directly. -/

/-- **Injective maps of numerators.** For `φ : A →+ A'` with `pA ≤ B`, `pA' ≤ B'`, `φ(A ∩ B) ⊆ B'`
and `φ x ∈ B' → x ∈ B`: `dim A/B ≤ dim A'/B'`. -/
theorem fpDim_le_of_injective_hom {A B : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A')
    (hpA : mulP p G A ≤ B) (hpA' : mulP p H A' ≤ B')
    (hB : ∀ x : A, (x : G) ∈ B → (φ x : H) ∈ B') (hi : ∀ x : A, (φ x : H) ∈ B' → (x : G) ∈ B) :
    fpDim p A B ≤ fpDim p A' B' := by
  let ψ : FpQuot p A B →+ FpQuot p A' B' :=
    QuotientAddGroup.map (fpDen p A B) (fpDen p A' B') φ (by
      intro x hx
      rw [AddSubgroup.mem_comap, mem_fpDen_of_mulP_le hpA']
      exact hB x ((mem_fpDen_of_mulP_le hpA).1 hx))
  refine (ψ.toZModLinearMap p).rank_le_of_injective <|
    (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨x, rfl⟩ := FpQuot.mk_surjective A B q
  change FpQuot.mk p A' B' (φ x) = 0 at hq
  rw [FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA'] at hq
  rw [FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA]
  exact hi x hq

/-- **Surjective maps of numerators.** For `φ : A →+ A'` with `pA' ≤ B'`, `φ` carrying the
denominator `(A ⊓ B) + pA` into `B'`, and every `y ∈ A'` equal to some `φ x` modulo `B'`:
`dim A'/B' ≤ dim A/B`. -/
theorem fpDim_le_of_surjective_hom {A B : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A')
    (hpA' : mulP p H A' ≤ B')
    (hB : ∀ x : A, (x : G) ∈ (A ⊓ B) ⊔ mulP p G A → (φ x : H) ∈ B')
    (hs : ∀ y : A', ∃ x : A, (y : H) - φ x ∈ B') : fpDim p A' B' ≤ fpDim p A B := by
  let ψ : FpQuot p A B →+ FpQuot p A' B' :=
    QuotientAddGroup.map (fpDen p A B) (fpDen p A' B') φ (by
      intro x hx
      rw [AddSubgroup.mem_comap, mem_fpDen_of_mulP_le hpA']
      exact hB x (mem_fpDen.1 hx))
  refine (ψ.toZModLinearMap p).rank_le_of_surjective fun q => ?_
  obtain ⟨y, rfl⟩ := FpQuot.mk_surjective A' B' q
  obtain ⟨x, hx⟩ := hs y
  refine ⟨FpQuot.mk p A B x, ?_⟩
  change FpQuot.mk p A' B' (φ x) = FpQuot.mk p A' B' y
  rw [FpQuot.mk_eq_mk_iff, mem_den_iff_of_mulP_le hpA' (A'.sub_mem (φ x).2 y.2)]
  exact B'.sub_mem_comm_iff.1 hx

/-- **Bijective maps of numerators.** Under the hypotheses of `fpDim_le_of_injective_hom` and
the onto condition of `fpDim_le_of_surjective_hom`: `dim A/B = dim A'/B'`. -/
theorem fpDim_eq_of_bijective_hom {A B : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A')
    (hpA : mulP p G A ≤ B) (hpA' : mulP p H A' ≤ B')
    (hB : ∀ x : A, (x : G) ∈ B → (φ x : H) ∈ B') (hi : ∀ x : A, (φ x : H) ∈ B' → (x : G) ∈ B)
    (hs : ∀ y : A', ∃ x : A, (y : H) - φ x ∈ B') : fpDim p A B = fpDim p A' B' :=
  le_antisymm (fpDim_le_of_injective_hom φ hpA hpA' hB hi)
    (fpDim_le_of_surjective_hom φ hpA' (fun x hx => hB x ((mem_den_iff_of_mulP_le hpA x.2).1 hx))
      hs)

/-! ### Additivity -/

/-- **Additivity along a chain** (rank-nullity, in additive form). For `C ≤ B ≤ A` with
`pA ≤ C`: `dim A/B + dim B/C = dim A/C` (cardinal addition, no subtraction). -/
theorem fpDim_add_fpDim [Fact p.Prime] {A B C : AddSubgroup G} (hCB : C ≤ B) (hBA : B ≤ A)
    (hpA : mulP p G A ≤ C) : fpDim p A B + fpDim p B C = fpDim p A C := by
  have hpB : mulP p G B ≤ C := ((mulP p G).monotone hBA).trans hpA
  have h1 : A.map (AddMonoidHom.id G) ≤ A := (AddSubgroup.map_id A).le
  have h2 : (A ⊓ C).map (AddMonoidHom.id G) ≤ B := (AddSubgroup.map_id _).le.trans
    (inf_le_right.trans hCB)
  have h3 : B.map (AddMonoidHom.id G) ≤ A := (AddSubgroup.map_id B).le.trans hBA
  have h4 : (B ⊓ C).map (AddMonoidHom.id G) ≤ C := (AddSubgroup.map_id _).le.trans inf_le_right
  let f := (FpQuot.map (p := p) (AddMonoidHom.id G) h1 h2).toZModLinearMap p
  let g := (FpQuot.map (p := p) (AddMonoidHom.id G) h3 h4).toZModLinearMap p
  have hf : Function.Surjective f :=
    FpQuot.map_surjective _ h1 h2 fun y hy => ⟨y, hy, by simp⟩
  have hg : Function.Injective g :=
    FpQuot.map_injective _ h3 h4 hpB hpA fun x _ hx => hx
  have hker : LinearMap.ker f = LinearMap.range g := by
    ext q
    obtain ⟨⟨x, hx⟩, rfl⟩ := FpQuot.mk_surjective A C q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      change FpQuot.map _ h1 h2 (FpQuot.mk p A C ⟨x, hx⟩) = 0 at h
      rw [FpQuot.map_mk, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le (hpA.trans hCB)] at h
      exact ⟨FpQuot.mk p B C ⟨x, h⟩, rfl⟩
    · rintro ⟨r, hr⟩
      obtain ⟨⟨y, hy⟩, rfl⟩ := FpQuot.mk_surjective B C r
      rw [← hr]
      exact FpQuot.mk_eq_zero_iff.2
        ((mem_fpDen_of_mulP_le (hpA.trans hCB) (x := ⟨y, hBA hy⟩)).2 hy)
  rw [fpDim, fpDim, fpDim, ← LinearMap.rank_range_add_rank_ker f,
    rank_range_of_surjective f hf, hker, rank_range_of_injective g hg]

/-- Additivity without `B ≤ A`: for `C ≤ B` and `pA ≤ C`,
`dim A/(A ⊓ B) + dim (A ⊓ B)/C = dim A/C`. For denominators not inside `A`
(Hill invariants, rooms). -/
theorem fpDim_add_fpDim_inf [Fact p.Prime] {A B C : AddSubgroup G} (hCB : C ≤ B)
    (hpA : mulP p G A ≤ C) : fpDim p A B + fpDim p (A ⊓ B) C = fpDim p A C := by
  have hAC : A ⊓ C ≤ A ⊓ B := inf_le_inf_left _ hCB
  have hp : mulP p G A ≤ A ⊓ C := le_inf (mulP_le_self A) hpA
  have e3 : fpDim p (A ⊓ B) C = fpDim p (A ⊓ B) (A ⊓ C) :=
    fpDim_congr_inf (by ext x; simp only [AddSubgroup.mem_inf]; tauto)
  rw [fpDim_congr_inf (inf_left_idem A B).symm, fpDim_congr_inf (inf_left_idem A C).symm, e3,
    fpDim_add_fpDim hAC inf_le_left hp]

/-! ### Monotonicity and the zero criterion -/

/-- `fpDim p A B` is antitone in the denominator: `C ≤ B → dim A/B ≤ dim A/C` (no
hypothesis on `pA`). -/
theorem fpDim_anti_right [Fact p.Prime] (A : AddSubgroup G) {B C : AddSubgroup G} (h : C ≤ B) :
    fpDim p A B ≤ fpDim p A C :=
  fpDim_le_of_surjective (AddMonoidHom.id G) (AddSubgroup.map_id A).le
    ((AddSubgroup.map_id _).le.trans (inf_le_right.trans h)) fun y hy => ⟨y, hy, by simp⟩

/-- `fpDim p A B` is monotone in the numerator when `pA ≤ B`: `A' ≤ A → dim A'/B ≤ dim A/B`.
(The hypothesis is needed: for the Prüfer group `A` and `B = 0`, `A/pA = 0` but
`A[p]/p(A[p]) ≅ 𝔽_p`.) -/
theorem fpDim_mono_left [Fact p.Prime] {A A' : AddSubgroup G} (B : AddSubgroup G) (h : A' ≤ A)
    (hpA : mulP p G A ≤ B) : fpDim p A' B ≤ fpDim p A B :=
  fpDim_le_of_injective (AddMonoidHom.id G) ((AddSubgroup.map_id A').le.trans h)
    ((AddSubgroup.map_id _).le.trans inf_le_right) (((mulP p G).monotone h).trans hpA) hpA
    fun _ _ hx => hx

/-- For `C ≤ B ≤ A` with `pA ≤ C`: `dim B/C ≤ dim A/C`. -/
theorem fpDim_le_fpDim_of_chain [Fact p.Prime] {A B C : AddSubgroup G} (hCB : C ≤ B)
    (hBA : B ≤ A) (hpA : mulP p G A ≤ C) : fpDim p B C ≤ fpDim p A C := by
  rw [← fpDim_add_fpDim hCB hBA hpA]
  exact le_add_self

/-- `dim A/((A ⊓ B) + pA) = 0` iff `A ≤ B + pA`. -/
theorem fpDim_eq_zero_iff_le_sup [Fact p.Prime] {A B : AddSubgroup G} :
    fpDim p A B = 0 ↔ A ≤ B ⊔ mulP p G A := by
  rw [fpDim_eq_zero_iff']
  constructor
  · exact fun h => h.trans (sup_le_sup_right inf_le_right _)
  · intro h x hx
    obtain ⟨b, hb, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 (h hx)
    have hbA : b ∈ A := by simpa using A.sub_mem hx (mulP_le_self A hy)
    exact AddSubgroup.add_mem_sup ⟨hbA, hb⟩ hy

/-- When `pA ≤ B`: `dim A/B ≠ 0` iff some `x ∈ A` is not in `B`. -/
theorem fpDim_ne_zero_iff [Fact p.Prime] {A B : AddSubgroup G} (h : mulP p G A ≤ B) :
    fpDim p A B ≠ 0 ↔ ∃ x ∈ A, x ∉ B := by
  rw [Ne, fpDim_eq_zero_iff h, IsConcreteLE.not_le_iff_exists]

/-! ### The second isomorphism theorem, direct sums, products -/

/-- **Second isomorphism theorem.** If `C ≤ D` and `pA ≤ D`, then
`dim (A + C)/D = dim A/D`, i.e. `(A + C)/((A + C) ∩ D) ≅ A/(A ∩ D)`. -/
theorem fpDim_sup_left [Fact p.Prime] {A C D : AddSubgroup G} (hCD : C ≤ D)
    (hpA : mulP p G A ≤ D) : fpDim p (A ⊔ C) D = fpDim p A D := by
  refine (fpDim_eq_of_bijective (AddMonoidHom.id G) ((AddSubgroup.map_id A).le.trans le_sup_left)
    ((AddSubgroup.map_id _).le.trans inf_le_right) hpA ?_ (fun _ _ hx => hx) ?_).symm
  · rw [mulP_sup]
    exact sup_le hpA ((mulP_le_self C).trans hCD)
  · intro y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hy
    exact ⟨a, ha, by simpa using hCD hc⟩

/-- Modular law in the case used: if `X ⊓ Z = 0`, `V ≤ X` and `W ≤ Z`, then
`X ⊓ (V + W) = V`. -/
theorem inf_sup_eq_of_disjoint {X Z V W : AddSubgroup G} (hd : Disjoint X Z) (hV : V ≤ X)
    (hW : W ≤ Z) : X ⊓ (V ⊔ W) = V := by
  refine le_antisymm (fun x hx => ?_) (le_inf hV le_sup_left)
  obtain ⟨v, hv, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hx.2
  have hwX : w ∈ X := by simpa using X.sub_mem hx.1 (hV hv)
  rwa [AddSubgroup.disjoint_def.1 hd hwX (hW hw), add_zero]

/-- **Internal direct sums.** If `A₁ ⊓ A₂ = 0`, `Bᵢ ≤ Aᵢ` and `pAᵢ ≤ Bᵢ`, then
`dim (A₁ ⊕ A₂)/(B₁ ⊕ B₂) = dim A₁/B₁ + dim A₂/B₂`. -/
theorem fpDim_sup_sup_of_disjoint [Fact p.Prime] {A₁ A₂ B₁ B₂ : AddSubgroup G}
    (hd : Disjoint A₁ A₂) (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂) (hp₁ : mulP p G A₁ ≤ B₁)
    (hp₂ : mulP p G A₂ ≤ B₂) :
    fpDim p (A₁ ⊔ A₂) (B₁ ⊔ B₂) = fpDim p A₁ B₁ + fpDim p A₂ B₂ := by
  have hC : B₁ ⊔ B₂ ≤ A₁ ⊔ B₂ := sup_le_sup_right h₁ _
  have hB : A₁ ⊔ B₂ ≤ A₁ ⊔ A₂ := sup_le_sup_left h₂ _
  have hp : mulP p G (A₁ ⊔ A₂) ≤ B₁ ⊔ B₂ := by
    rw [mulP_sup]
    exact sup_le_sup hp₁ hp₂
  rw [← fpDim_add_fpDim hC hB hp, add_comm]
  congr 1
  · rw [fpDim_sup_left le_sup_right (hp₁.trans le_sup_left),
      fpDim_congr_inf (B' := B₁) (by rw [inf_sup_eq_of_disjoint hd h₁ h₂, inf_eq_right.2 h₁])]
  · rw [sup_comm, fpDim_sup_left le_sup_left (hp₂.trans le_sup_right), sup_comm,
      fpDim_congr_inf (B' := B₂)
        (by rw [inf_sup_eq_of_disjoint hd.symm h₂ le_rfl, inf_eq_right.2 h₂])]

/-- `A × A' = (A × 0) + (0 × A')` inside `G × H`. -/
theorem prod_eq_map_inl_sup_map_inr (A : AddSubgroup G) (A' : AddSubgroup H) :
    A.prod A' = A.map (AddMonoidHom.inl G H) ⊔ A'.map (AddMonoidHom.inr G H) := by
  ext ⟨g, h⟩
  rw [AddSubgroup.mem_prod]
  constructor
  · rintro ⟨hg, hh⟩
    simpa using AddSubgroup.add_mem_sup (AddSubgroup.mem_map_of_mem (AddMonoidHom.inl G H) hg)
      (AddSubgroup.mem_map_of_mem (AddMonoidHom.inr G H) hh)
  · intro hx
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨rfl, rfl⟩ : a = g ∧ b = h := by simpa using hab
    exact ⟨ha, hb⟩

/-- `(A × 0) ⊓ (0 × A') = 0` inside `G × H`. -/
theorem disjoint_map_inl_map_inr (A : AddSubgroup G) (A' : AddSubgroup H) :
    Disjoint (A.map (AddMonoidHom.inl G H)) (A'.map (AddMonoidHom.inr G H)) := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
  simpa using (Prod.mk.inj hb).1.symm

/-- `fpDim p A B` only sees the denominator: it equals `fpDim p A N` for
`N = (A ⊓ B) ⊔ pA`, which satisfies `N ≤ A` and `pA ≤ N`. -/
theorem fpDim_eq_fpDim_sup_mulP (A B : AddSubgroup G) :
    fpDim p A B = fpDim p A ((A ⊓ B) ⊔ mulP p G A) := by
  have hN : (A ⊓ B) ⊔ mulP p G A ≤ A := sup_le inf_le_left (mulP_le_self A)
  refine fpDim_congr_right ?_
  rw [fpDen, fpDen, inf_eq_right.2 hN, sup_eq_left.2 le_sup_right]

/-- The denominator of a product pair is the product of the denominators. -/
theorem prod_inf_sup_mulP (A B : AddSubgroup G) (A' B' : AddSubgroup H) :
    (A.prod A' ⊓ B.prod B') ⊔ mulP p (G × H) (A.prod A') =
      ((A ⊓ B) ⊔ mulP p G A).prod ((A' ⊓ B') ⊔ mulP p H A') := by
  ext ⟨x, y⟩
  rw [AddSubgroup.mem_prod]
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hu', hv'⟩, _, ⟨⟨a, a'⟩, ⟨ha, ha'⟩, rfl⟩, he⟩ :=
      AddSubgroup.mem_sup.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨AddSubgroup.add_mem_sup ⟨hu, hu'⟩ (mem_mulP.2 ⟨a, ha, rfl⟩),
      AddSubgroup.add_mem_sup ⟨hv, hv'⟩ (mem_mulP.2 ⟨a', ha', rfl⟩)⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨u, hu, _, ⟨a, ha, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨v, hv, _, ⟨a', ha', rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hy
    exact AddSubgroup.add_mem_sup (x := (u, v)) (y := p • (a, a'))
      ⟨AddSubgroup.mem_prod.2 ⟨hu.1, hv.1⟩, AddSubgroup.mem_prod.2 ⟨hu.2, hv.2⟩⟩
      (mem_mulP.2 ⟨(a, a'), AddSubgroup.mem_prod.2 ⟨ha, ha'⟩, rfl⟩)

/-- **Products.** `dim (A × A')/(B × B') = dim A/B + dim A'/B'`, with no hypothesis (the
denominator of a product pair is the product of the denominators, `prod_inf_sup_mulP`). -/
theorem fpDim_prod [Fact p.Prime] (A B : AddSubgroup G) (A' B' : AddSubgroup H) :
    fpDim p (A.prod A') (B.prod B') = fpDim p A B + fpDim p A' B' := by
  rw [fpDim_eq_fpDim_sup_mulP (A.prod A') (B.prod B'), prod_inf_sup_mulP,
    fpDim_eq_fpDim_sup_mulP A B, fpDim_eq_fpDim_sup_mulP A' B']
  set N := (A ⊓ B) ⊔ mulP p G A
  set N' := (A' ⊓ B') ⊔ mulP p H A'
  have hB : N ≤ A := sup_le inf_le_left (mulP_le_self A)
  have hB' : N' ≤ A' := sup_le inf_le_left (mulP_le_self A')
  have hpA : mulP p G A ≤ N := le_sup_right
  have hpA' : mulP p H A' ≤ N' := le_sup_right
  rw [prod_eq_map_inl_sup_map_inr, prod_eq_map_inl_sup_map_inr,
    fpDim_sup_sup_of_disjoint (disjoint_map_inl_map_inr A A') (AddSubgroup.map_mono hB)
      (AddSubgroup.map_mono hB') (by rw [← map_mulP]; exact AddSubgroup.map_mono hpA)
      (by rw [← map_mulP]; exact AddSubgroup.map_mono hpA'),
    fpDim_map_of_injective (f := AddMonoidHom.inl G H) (fun _ _ h => (Prod.mk.inj h).1),
    fpDim_map_of_injective (f := AddMonoidHom.inr G H) (fun _ _ h => (Prod.mk.inj h).2)]

/-! ### Finiteness and the countable bound -/

/-- `dim A/B ≤ |A|`. -/
theorem fpDim_le_mk (A B : AddSubgroup G) : fpDim p A B ≤ #A :=
  (rank_le_card (ZMod p) (FpQuot p A B)).trans (mk_le_of_surjective (FpQuot.mk_surjective A B))

/-- `dim A/B ≤ |A/(A ⊓ B)|` (the index of `A ⊓ B` in `A`). -/
theorem fpDim_le_mk_quotient (A B : AddSubgroup G) :
    fpDim p A B ≤ #(A ⧸ B.addSubgroupOf A) := by
  have hle : B.addSubgroupOf A ≤ fpDen p A B := fun x hx =>
    mem_fpDen.2 (AddSubgroup.mem_sup_left ⟨x.2, AddSubgroup.mem_addSubgroupOf.1 hx⟩)
  refine (rank_le_card (ZMod p) (FpQuot p A B)).trans (mk_le_of_surjective
    (f := QuotientAddGroup.map (B.addSubgroupOf A) (fpDen p A B) (AddMonoidHom.id A) hle) ?_)
  intro q
  obtain ⟨x, rfl⟩ := FpQuot.mk_surjective A B q
  exact ⟨QuotientAddGroup.mk x, rfl⟩

/-- `fpDim p A B` is finite when `A` is finite. -/
theorem fpDim_lt_aleph0_of_finite (A B : AddSubgroup G) [Finite A] : fpDim p A B < ℵ₀ :=
  (fpDim_le_mk A B).trans_lt (lt_aleph0_of_finite A)

/-- `fpDim p A B` is finite when `A ⊓ B` has finite index in `A`. -/
theorem fpDim_lt_aleph0_of_finite_quotient (A B : AddSubgroup G)
    [Finite (A ⧸ B.addSubgroupOf A)] : fpDim p A B < ℵ₀ :=
  (fpDim_le_mk_quotient A B).trans_lt (lt_aleph0_of_finite _)

/-- `fpDim p A B` is finite when `A` is finitely generated. -/
theorem fpDim_lt_aleph0_of_fg [Fact p.Prime] {A : AddSubgroup G} (hA : A.FG)
    (B : AddSubgroup G) : fpDim p A B < ℵ₀ := by
  have : AddGroup.FG A := (AddGroup.fg_iff_addSubgroup_fg A).2 hA
  have : AddGroup.FG (FpQuot p A B) := AddGroup.fg_of_surjective (FpQuot.mk_surjective A B)
  have : Module.Finite ℤ (FpQuot p A B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.Finite (ZMod p) (FpQuot p A B) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod p) _
  exact Module.rank_lt_aleph0 _ _

/-- **Countable bound.** `fpDim p A B ≤ ℵ₀` when `A` is countable (e.g. `G` countable). -/
theorem fpDim_le_aleph0 (A B : AddSubgroup G) [Countable A] : fpDim p A B ≤ ℵ₀ :=
  (fpDim_le_mk A B).trans mk_le_aleph0

/-! ### Finite cancellation and absorption -/

/-- **Finite cancellation** of cardinals: `a + m = b + m` with `m` finite gives `a = b`
(a wrapper of Mathlib's `Cardinal.add_right_inj_of_lt_aleph0`). -/
theorem add_right_cancel_of_lt_aleph0 {a b m : Cardinal.{u}} (hm : m < ℵ₀) (h : a + m = b + m) :
    a = b :=
  (add_right_inj_of_lt_aleph0 hm).1 h

/-- Finite cancellation on the left: `m + a = m + b` with `m` finite gives `a = b`. -/
theorem add_left_cancel_of_lt_aleph0 {a b m : Cardinal.{u}} (hm : m < ℵ₀) (h : m + a = m + b) :
    a = b :=
  add_right_cancel_of_lt_aleph0 hm (by rw [add_comm a, add_comm b, h])

section Chains

variable [Fact p.Prime] {A B C : AddSubgroup G} {A' B' C' : AddSubgroup H}

/-- For a chain `C ≤ B ≤ A`, `pA ≤ C`: `dim A/C` is finite iff `dim A/B` and `dim B/C` are. -/
theorem fpDim_lt_aleph0_iff_of_chain (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C) :
    fpDim p A C < ℵ₀ ↔ fpDim p A B < ℵ₀ ∧ fpDim p B C < ℵ₀ := by
  rw [← fpDim_add_fpDim hCB hBA hpA, add_lt_aleph0_iff]

/-- **A finite piece changes an infinite dimension by nothing.** For a chain
`C ≤ B ≤ A`, `pA ≤ C`, with `dim B/C` finite and `dim A/B` infinite: `dim A/C = dim A/B`. -/
theorem fpDim_eq_of_lt_aleph0_right (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C)
    (hfin : fpDim p B C < ℵ₀) (hinf : ℵ₀ ≤ fpDim p A B) : fpDim p A C = fpDim p A B := by
  rw [← fpDim_add_fpDim hCB hBA hpA]
  exact add_eq_left hinf (hfin.le.trans hinf)

/-- A finite top piece changes an infinite dimension by nothing: with `dim A/B` finite and
`dim B/C` infinite, `dim A/C = dim B/C`. -/
theorem fpDim_eq_of_lt_aleph0_left (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C)
    (hfin : fpDim p A B < ℵ₀) (hinf : ℵ₀ ≤ fpDim p B C) : fpDim p A C = fpDim p B C := by
  rw [← fpDim_add_fpDim hCB hBA hpA]
  exact add_eq_right hinf (hfin.le.trans hinf)

/-- **Finite cancellation for `fpDim`.** Two chains `C ≤ B ≤ A` (in `G`) and
`C' ≤ B' ≤ A'` (in `H`); if `dim A/C = dim A'/C'` and `dim B/C = dim B'/C'` is finite,
then `dim A/B = dim A'/B'`. -/
theorem fpDim_eq_fpDim_of_chain_left (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C)
    (hCB' : C' ≤ B') (hBA' : B' ≤ A') (hpA' : mulP p H A' ≤ C')
    (hAC : fpDim p A C = fpDim p A' C') (hBC : fpDim p B C = fpDim p B' C')
    (hfin : fpDim p B C < ℵ₀) : fpDim p A B = fpDim p A' B' := by
  rw [← fpDim_add_fpDim hCB hBA hpA, ← fpDim_add_fpDim hCB' hBA' hpA', ← hBC] at hAC
  exact add_right_cancel_of_lt_aleph0 hfin hAC

/-- Finite cancellation, other piece: if `dim A/C = dim A'/C'` and `dim A/B = dim A'/B'`
is finite, then `dim B/C = dim B'/C'`. -/
theorem fpDim_eq_fpDim_of_chain_right (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C)
    (hCB' : C' ≤ B') (hBA' : B' ≤ A') (hpA' : mulP p H A' ≤ C')
    (hAC : fpDim p A C = fpDim p A' C') (hAB : fpDim p A B = fpDim p A' B')
    (hfin : fpDim p A B < ℵ₀) : fpDim p B C = fpDim p B' C' := by
  rw [← fpDim_add_fpDim hCB hBA hpA, ← fpDim_add_fpDim hCB' hBA' hpA', ← hAB] at hAC
  exact add_left_cancel_of_lt_aleph0 hfin hAC

/-- Finite cancellation in inequalities: if `dim A/C ≤ dim A'/C'` and
`dim B/C = dim B'/C'` is finite, then `dim A/B ≤ dim A'/B'`. -/
theorem fpDim_le_fpDim_of_chain_left (hCB : C ≤ B) (hBA : B ≤ A) (hpA : mulP p G A ≤ C)
    (hCB' : C' ≤ B') (hBA' : B' ≤ A') (hpA' : mulP p H A' ≤ C')
    (hAC : fpDim p A C ≤ fpDim p A' C') (hBC : fpDim p B C = fpDim p B' C')
    (hfin : fpDim p B C < ℵ₀) : fpDim p A B ≤ fpDim p A' B' := by
  rw [← fpDim_add_fpDim hCB hBA hpA, ← fpDim_add_fpDim hCB' hBA' hpA', ← hBC] at hAC
  exact (add_le_add_iff_of_lt_aleph0 hfin).1 hAC

/-- **Finite cancellation for denominators not inside `A`** (rooms). For `C ≤ B`, `pA ≤ C` in
`G` and `C' ≤ B'`, `pA' ≤ C'` in `H`: if `dim A/C = dim A'/C'` and the pieces
`dim (A ⊓ B)/C = dim (A' ⊓ B')/C'` agree and are finite, then `dim A/B = dim A'/B'`. -/
theorem fpDim_eq_fpDim_of_inf (hCB : C ≤ B) (hpA : mulP p G A ≤ C) (hCB' : C' ≤ B')
    (hpA' : mulP p H A' ≤ C') (hAC : fpDim p A C = fpDim p A' C')
    (hBC : fpDim p (A ⊓ B) C = fpDim p (A' ⊓ B') C') (hfin : fpDim p (A ⊓ B) C < ℵ₀) :
    fpDim p A B = fpDim p A' B' := by
  rw [← fpDim_add_fpDim_inf hCB hpA, ← fpDim_add_fpDim_inf hCB' hpA', ← hBC] at hAC
  exact add_right_cancel_of_lt_aleph0 hfin hAC

/-- The `≤` form of `fpDim_eq_fpDim_of_inf` (Lemma S(i)): if `dim A/C ≤ dim A'/C'` and the
finite pieces `dim (A ⊓ B)/C = dim (A' ⊓ B')/C'` agree, then `dim A/B ≤ dim A'/B'`. -/
theorem fpDim_le_fpDim_of_inf (hCB : C ≤ B) (hpA : mulP p G A ≤ C) (hCB' : C' ≤ B')
    (hpA' : mulP p H A' ≤ C') (hAC : fpDim p A C ≤ fpDim p A' C')
    (hBC : fpDim p (A ⊓ B) C = fpDim p (A' ⊓ B') C') (hfin : fpDim p (A ⊓ B) C < ℵ₀) :
    fpDim p A B ≤ fpDim p A' B' := by
  rw [← fpDim_add_fpDim_inf hCB hpA, ← fpDim_add_fpDim_inf hCB' hpA', ← hBC] at hAC
  exact (add_le_add_iff_of_lt_aleph0 hfin).1 hAC

end Chains

/-! ### Independent families -/

/-- **Basis extraction.** `n ≤ dim A/((A ⊓ B) + pA)` iff there are `x₁, …, xₙ ∈ A`
independent modulo the denominator: an integer combination `∑ cᵢ xᵢ` lies in
`(A ⊓ B) + pA` only if `p ∣ cᵢ` for every `i` (equivalently, no combination with a
coefficient prime to `p` lies in it). The combination is `tupleComb x c` by `rfl`. -/
theorem natCast_le_fpDim_iff [Fact p.Prime] {A B : AddSubgroup G} {n : ℕ} :
    (n : Cardinal) ≤ fpDim p A B ↔ ∃ x : Fin n → G, (∀ i, x i ∈ A) ∧
      ∀ c : Fin n → ℤ, ∑ i, c i • x i ∈ (A ⊓ B) ⊔ mulP p G A → ∀ i, (p : ℤ) ∣ c i := by
  rw [fpDim, Module.le_rank_iff]
  constructor
  · rintro ⟨v, hv⟩
    choose y hy using fun i => FpQuot.mk_surjective A B (v i)
    refine ⟨fun i => y i, fun i => (y i).2, fun c hc i => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine Fintype.linearIndependent_iff.1 hv (fun i => (c i : ZMod p)) ?_ i
    have : FpQuot.mk p A B (∑ i, c i • y i) = 0 := by
      rw [FpQuot.mk_eq_zero_iff, mem_fpDen]
      simpa using hc
    simpa [Int.cast_smul_eq_zsmul, map_sum, map_zsmul, hy] using this
  · rintro ⟨x, hx, hind⟩
    refine ⟨fun i => FpQuot.mk p A B ⟨x i, hx i⟩,
      Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
    have key := hind (fun i => ((g i).val : ℤ)) ?_ i
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at key
      simpa using key
    · have hsum : FpQuot.mk p A B (∑ i, ((g i).val : ℤ) • (⟨x i, hx i⟩ : A)) = 0 := by
        rw [map_sum, ← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
        simp
      rw [FpQuot.mk_eq_zero_iff, mem_fpDen] at hsum
      simpa using hsum

/-- Basis extraction when `pA ≤ B`: `n ≤ dim A/B` iff there are `x₁, …, xₙ ∈ A` such that
`∑ cᵢ xᵢ ∈ B` forces `p ∣ cᵢ` for all `i`. -/
theorem natCast_le_fpDim_iff_of_mulP_le [Fact p.Prime] {A B : AddSubgroup G}
    (h : mulP p G A ≤ B) {n : ℕ} :
    (n : Cardinal) ≤ fpDim p A B ↔ ∃ x : Fin n → G, (∀ i, x i ∈ A) ∧
      ∀ c : Fin n → ℤ, ∑ i, c i • x i ∈ B → ∀ i, (p : ℤ) ∣ c i := by
  rw [natCast_le_fpDim_iff]
  refine exists_congr fun x => and_congr_right fun hx => forall_congr' fun c => ?_
  rw [mem_den_iff_of_mulP_le h (A.sum_mem fun i _ => A.zsmul_mem (hx i) (c i))]

/-- `fpDim p A B` is infinite iff for every `n` there are `n` elements of `A` independent
modulo `(A ⊓ B) + pA` (in the sense of `natCast_le_fpDim_iff`). -/
theorem aleph0_le_fpDim_iff [Fact p.Prime] {A B : AddSubgroup G} :
    ℵ₀ ≤ fpDim p A B ↔ ∀ n : ℕ, ∃ x : Fin n → G, (∀ i, x i ∈ A) ∧
      ∀ c : Fin n → ℤ, ∑ i, c i • x i ∈ (A ⊓ B) ⊔ mulP p G A → ∀ i, (p : ℤ) ∣ c i := by
  rw [aleph0_le]
  exact forall_congr' fun n => natCast_le_fpDim_iff

/-- When `pA ≤ B`: `dim A/B` is infinite iff for every `n` there are `x₁, …, xₙ ∈ A` with
`∑ cᵢ xᵢ ∈ B → p ∣ cᵢ` for all `i`. -/
theorem aleph0_le_fpDim_iff_of_mulP_le [Fact p.Prime] {A B : AddSubgroup G}
    (h : mulP p G A ≤ B) :
    ℵ₀ ≤ fpDim p A B ↔ ∀ n : ℕ, ∃ x : Fin n → G, (∀ i, x i ∈ A) ∧
      ∀ c : Fin n → ℤ, ∑ i, c i • x i ∈ B → ∀ i, (p : ℤ) ∣ c i := by
  rw [aleph0_le]
  exact forall_congr' fun n => natCast_le_fpDim_iff_of_mulP_le h

/-! ### One-dimensional quotients -/

/-- `dim A/B = 1` (with `pA ≤ B`) when some `v ∈ A`, `v ∉ B`, generates `A` modulo `B`. -/
theorem fpDim_eq_one_of_generator [Fact p.Prime] {A B : AddSubgroup G} (h : mulP p G A ≤ B)
    {v : G} (hvA : v ∈ A) (hvB : v ∉ B) (hgen : ∀ w ∈ A, ∃ n : ℤ, w - n • v ∈ B) :
    fpDim p A B = 1 := by
  rw [fpDim, rank_eq_one_iff]
  refine ⟨FpQuot.mk p A B ⟨v, hvA⟩, ?_, fun q => ?_⟩
  · rwa [Ne, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le h]
  · obtain ⟨⟨w, hw⟩, rfl⟩ := FpQuot.mk_surjective A B q
    obtain ⟨n, hn⟩ := hgen w hw
    refine ⟨(n : ZMod p), ?_⟩
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, FpQuot.mk_eq_mk_iff]
    exact AddSubgroup.mem_sup_left
      ⟨A.sub_mem (A.zsmul_mem hvA n) hw, B.sub_mem_comm_iff.1 (by simpa using hn)⟩

/-! ### `ZMod p`-modules -/

section Module

/-- In a `ZMod p`-module, `p H = 0`. -/
theorem mulP_top_le_bot_of_module [Module (ZMod p) H] :
    mulP p H ⊤ ≤ ⊥ := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_mulP.1 hx
  rw [AddSubgroup.mem_bot, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- For a `ZMod p`-module `H`, `fpDim p ⊤ ⊥` is the rank of `H`. -/
theorem fpDim_top_bot_eq_rank [Module (ZMod p) H] :
    fpDim p (⊤ : AddSubgroup H) ⊥ = Module.rank (ZMod p) H := by
  let f : H →+ FpQuot p (⊤ : AddSubgroup H) ⊥ :=
    (FpQuot.mk p ⊤ ⊥).comp AddSubgroup.topEquiv.symm.toAddMonoidHom
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun q => ?_⟩
    · simpa using (mem_fpDen_of_mulP_le mulP_top_le_bot_of_module).1 (FpQuot.mk_eq_zero_iff.1 hx)
    · obtain ⟨y, rfl⟩ := FpQuot.mk_surjective _ _ q
      exact ⟨y, rfl⟩
  exact fpDim_eq_rank_of_addEquiv (AddEquiv.ofBijective f hf).symm

end Module

/-! ### Independence over `ZMod p` -/

section ZModP

variable (p)

/-- On an element killed by `p`, an integer acts through its residue mod `p`. -/
theorem zsmul_eq_emod_zsmul {x : H} (hx : p • x = 0) (c : ℤ) : c • x = (c % p) • x := by
  have h0 : (p * (c / p) : ℤ) • x = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hx, zsmul_zero]
  conv_lhs => rw [← Int.emod_add_mul_ediv c p]
  rw [add_zsmul, h0, add_zero]

/-- **Independence modulo a subgroup, two ways.** For `x₁, …, x_m` killed by `p` and a subgroup
`S`: "every integer combination in `S` has all coefficients divisible by `p`" (the form of
`natCast_le_fpDim_iff_of_mulP_le`) iff "no combination with coefficients in `{0, …, p-1}`, not
all `0`, lies in `S`" (the form of the sentences `Γ̂`, `Θ̂`). -/
theorem forall_dvd_iff_forall_fin [Fact p.Prime] {m : ℕ} (S : AddSubgroup H) (x : Fin m → H)
    (hx : ∀ i, p • x i = 0) :
    (∀ c : Fin m → ℤ, ∑ i, c i • x i ∈ S → ∀ i, (p : ℤ) ∣ c i) ↔
      ∀ c : Fin m → Fin p, (∃ i, (c i : ℕ) ≠ 0) → ∑ i, (c i : ℕ) • x i ∉ S := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · rintro h c ⟨i, hi⟩ hS
    have hd := h (fun i => ((c i : ℕ) : ℤ)) (by simpa [natCast_zsmul] using hS) i
    rw [Int.natCast_dvd_natCast] at hd
    exact hi (Nat.eq_zero_of_dvd_of_lt hd (c i).2)
  · intro h c hS i
    have hnn : ∀ i, 0 ≤ c i % p := fun i => Int.emod_nonneg _ hp'.ne'
    let r : Fin m → Fin p := fun i =>
      ⟨(c i % p).toNat, by have := Int.emod_lt_of_pos (c i) hp'; have := hnn i; omega⟩
    have hr : ∀ i, ((r i : ℕ) : ℤ) = c i % p := fun i => Int.toNat_of_nonneg (hnn i)
    have hsum : ∑ i, (r i : ℕ) • x i = ∑ i, c i • x i :=
      Finset.sum_congr rfl fun i _ => by
        rw [← natCast_zsmul, hr, ← zsmul_eq_emod_zsmul p (hx i)]
    by_contra hne
    refine h r ⟨i, fun h0 => hne (Int.dvd_of_emod_eq_zero ?_)⟩ (hsum ▸ hS)
    rw [← hr i, h0, Nat.cast_zero]

end ZModP

end AbelianPGroups
