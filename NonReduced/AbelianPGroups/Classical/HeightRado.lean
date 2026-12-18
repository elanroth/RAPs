/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.Rado

/-!
# Height-filtered affine Rado matching

The linear-algebra core of Step 1 of the odd middle case of [M] (Section 5). A finite-dimensional
source space `Q` carries a basis `b` and a *reach* `r i ∈ Λ` for each basis vector, compatible with
a filtration `X : Λ → Submodule K Q` (`X β` is spanned by the basis vectors of reach `≥ β`). A
linear map `Φ : Q → V` is a feasible first guess; the legal values for `b i` form the affine set

`affineAccess Φ Z b r i = Φ (b i) + Z (r i)`,

where `Z : Λ → Submodule K V` are the target directions. For every level `β`, `residueMap Φ X Z β`
is `Φ` restricted to `X β` followed by the quotient by `Z β`. The theorem: **if
`dim ker (residueMap β) ≤ dim Z β` for every `β`, the affine sets have an injective realization**,
by Rado's theorem (`Classical/Rado.lean`); conversely, when `Z` is antitone, an injective
realization forces these inequalities.

`Λ` is any linear order. In the application it is `WithTop Ordinal`, so reaches and levels may be
`⊤` (divisible elements), and no reducedness or finite-height hypothesis appears anywhere. The
target `V` and the directions `Z β` may be infinite-dimensional in the cardinal (`Module.rank`)
forms, which is how the room invariants enter (the remark after Rado's theorem in [M]).

## Main definitions
* `HeightRado.affineAccess Φ Z b r i` : the legal values `Φ (b i) + Z (r i)`.
* `HeightRado.residueMap Φ X Z β : X β →ₗ V ⧸ Z β`.
* `HeightRado.CompatibleWithReach b r X` : `X β = span {b i | β ≤ r i}` for all `β`.

## Main results
* `finrank_le_finrank_sup_map_of_kernel_le` : the dimension estimate ([M] eq. (6.11)).
* `hasIndependentTransversal_affineAccess_of_reach_budget`, `hasInjectiveRealization_affineAccess`:
  sufficiency, finite-dimensional target.
* `hasInjectiveRealization_affineAccess_of_rank_reach_budget` : sufficiency with cardinal budgets
  and an arbitrary (possibly infinite-dimensional) target.
* `kernel_budget_of_hasInjectiveRealization`, `rank_kernel_budget_of_hasInjectiveRealization`:
  necessity.
* `hasInjectiveRealization_affineAccess_iff` (finite dimensions) and
  `hasInjectiveRealization_affineAccess_iff_rank` (cardinal ranks, any target).
* `sub_mem_direction_of_compatible`, `map_mem_of_compatible` : basiswise conditions extend to whole
  filtration levels.
-/

noncomputable section

open Function Module Set Submodule

universe u v w x y

namespace AbelianPGroups.Classical.HeightRado

open Rado

variable {K : Type u} {Q : Type v} {V : Type w}
variable {ι : Type x} {Λ : Type y}
variable [DivisionRing K]
variable [AddCommGroup Q] [Module K Q]
variable [AddCommGroup V] [Module K V]

/-- The **legal values** for the basis vector `b i`: the affine set `Φ (b i) + Z (r i)`, a
translate of the target direction at the reach of `b i`. -/
def affineAccess (Φ : Q →ₗ[K] V) (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (i : ι) : Set V :=
  {z | z - Φ (b i) ∈ Z (r i)}

/-- `z` is legal for `b i` iff `z - Φ (b i) ∈ Z (r i)`. -/
theorem mem_affineAccess {Φ : Q →ₗ[K] V} {Z : Λ → Submodule K V} {b : Basis ι K Q}
    {r : ι → Λ} {i : ι} {z : V} :
    z ∈ affineAccess Φ Z b r i ↔ z - Φ (b i) ∈ Z (r i) :=
  Iff.rfl

/-- Sanity: the base value `Φ (b i)` is legal. -/
theorem self_mem_affineAccess (Φ : Q →ₗ[K] V) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (i : ι) : Φ (b i) ∈ affineAccess Φ Z b r i := by
  simp [mem_affineAccess]

/-- The **forced residue map** at level `β`: restrict `Φ` to the source level `X β`, then pass to
the quotient by the target direction `Z β`. -/
def residueMap (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (β : Λ) :
    X β →ₗ[K] V ⧸ Z β :=
  (Z β).mkQ.comp (Φ.domRestrict (X β))

/-- Sanity: `x ∈ X β` is in the kernel of the residue map iff `Φ x ∈ Z β`. -/
theorem residueMap_eq_zero_iff {Φ : Q →ₗ[K] V} {X : Λ → Submodule K Q}
    {Z : Λ → Submodule K V} {β : Λ} (x : X β) :
    residueMap Φ X Z β x = 0 ↔ Φ x ∈ Z β :=
  Submodule.Quotient.mk_eq_zero (Z β)

/-- Inclusion of the residue kernel on `Y` into the residue kernel on a larger `X ≥ Y`. -/
def residueKernelInclusion (Φ : Q →ₗ[K] V) (Z : Submodule K V) {Y X : Submodule K Q}
    (hYX : Y ≤ X) :
    LinearMap.ker (Z.mkQ.comp (Φ.domRestrict Y)) →ₗ[K]
      LinearMap.ker (Z.mkQ.comp (Φ.domRestrict X)) where
  toFun x :=
    ⟨⟨(x : Y), hYX x.1.2⟩, by
      change Z.mkQ (Φ ((x : Y) : Q)) = 0
      exact x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel inclusion is injective. -/
theorem residueKernelInclusion_injective (Φ : Q →ₗ[K] V) (Z : Submodule K V)
    {Y X : Submodule K Q} (hYX : Y ≤ X) :
    Function.Injective (residueKernelInclusion Φ Z hYX) := fun _ _ hab ↦
  Subtype.ext (Subtype.ext (congrArg
    (fun z : LinearMap.ker (Z.mkQ.comp (Φ.domRestrict X)) ↦ ((z : X) : Q)) hab))

/-- **Kernel-versus-direction estimate** ([M] eq. (6.11), linear core). If `Y ≤ X` and the
residue kernel on `X` has dimension `≤ dim Z`, then `dim Y ≤ dim (Z + Φ Y)`. -/
theorem finrank_le_finrank_sup_map_of_kernel_le [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (Z : Submodule K V) {Y X : Submodule K Q} (hYX : Y ≤ X)
    (hbudget : Module.finrank K (LinearMap.ker (Z.mkQ.comp (Φ.domRestrict X))) ≤
      Module.finrank K Z) :
    Module.finrank K Y ≤ Module.finrank K (Z ⊔ Submodule.map Φ Y : Submodule K V) := by
  let fY : Y →ₗ[K] V ⧸ Z := Z.mkQ.comp (Φ.domRestrict Y)
  have hker : Module.finrank K (LinearMap.ker fY) ≤ Module.finrank K Z :=
    ((residueKernelInclusion Φ Z hYX).finrank_le_finrank_of_injective
      (residueKernelInclusion_injective Φ Z hYX)).trans hbudget
  let S : Submodule K V := Z ⊔ Submodule.map Φ Y
  have hmap : S.map Z.mkQ = LinearMap.range fY := by
    dsimp only [S, fY]
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, LinearMap.range_comp,
      LinearMap.range_domRestrict]
  have hdimS := finrank_map_mkQ_add_finrank_inf Z S
  rw [hmap, inf_eq_right.mpr (le_sup_left : Z ≤ S)] at hdimS
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker fY
  change Module.finrank K Y ≤ Module.finrank K S
  omega

/-- A basis `b` is **compatible with the reach** `r` for the filtration `X` when, for every level
`β`, the basis vectors of reach `≥ β` span exactly `X β`. -/
def CompatibleWithReach [LinearOrder Λ] (b : Basis ι K Q) (r : ι → Λ)
    (X : Λ → Submodule K Q) : Prop :=
  ∀ β, X β = span K (b '' {i | β ≤ r i})

/-- Sanity: a filtration with a compatible reach basis is antitone. -/
theorem CompatibleWithReach.antitone [LinearOrder Λ] {b : Basis ι K Q} {r : ι → Λ}
    {X : Λ → Submodule K Q} (h : CompatibleWithReach b r X) : Antitone X := by
  intro β γ hβγ
  rw [h β, h γ]
  exact span_mono (Set.image_mono fun i (hi : γ ≤ r i) ↦ hβγ.trans hi)

/-- Sanity: each basis vector lies in the level of its own reach. -/
theorem CompatibleWithReach.mem [LinearOrder Λ] {b : Basis ι K Q} {r : ι → Λ}
    {X : Λ → Submodule K Q} (h : CompatibleWithReach b r X) (i : ι) : b i ∈ X (r i) := by
  rw [h (r i)]
  exact subset_span ⟨i, le_refl (r i), rfl⟩

/-- **Affine Height–Rado, finite-dimensional, reach-only budget.** The kernel budget is needed only
at the levels `r i` that occur as reaches; then the affine sets have an independent transversal. -/
theorem hasIndependentTransversal_affineAccess_of_reach_budget [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.finrank K (LinearMap.ker (residueMap Φ X Z (r i))) ≤
      Module.finrank K (Z (r i))) :
    HasIndependentTransversal (K := K) (affineAccess Φ Z b r) := by
  classical
  apply (finite_linear_rado (affineAccess Φ Z b r)).2
  intro t _
  rcases t.eq_empty_or_nonempty with rfl | htne
  · simp
  obtain ⟨i₀, hi₀, hmin⟩ := t.exists_min_image r htne
  let β : Λ := r i₀
  let Y : Submodule K Q := span K (b '' (t : Set ι))
  set F := familySpan (K := K) (affineAccess Φ Z b r) t
  have hYX : Y ≤ X β := by
    rw [hcompat β]
    exact span_mono (Set.image_mono fun i hi ↦ hmin i hi)
  have hdimY : Module.finrank K Y = t.card := by
    have hli : LinearIndependent K fun i : {i // i ∈ t} ↦ b i :=
      b.linearIndependent.comp _ Subtype.val_injective
    rw [show Y = span K _ from rfl, Set.image_eq_range]
    exact (finrank_span_eq_card hli).trans (by simp)
  have hdir : Z β ≤ F := fun z hz ↦ by
    have ha : Φ (b i₀) ∈ F :=
      subset_span (mem_familyUnion_of_mem hi₀ (self_mem_affineAccess Φ Z b r i₀))
    have haz : Φ (b i₀) + z ∈ F :=
      subset_span (mem_familyUnion_of_mem hi₀ (by simpa [mem_affineAccess, β] using hz))
    simpa using F.sub_mem haz ha
  have himage : Submodule.map Φ Y ≤ F := map_le_iff_le_comap.2 <| span_le.mpr <|
    Set.image_subset_iff.2 fun i hi ↦
      subset_span (mem_familyUnion_of_mem hi (self_mem_affineAccess Φ Z b r i))
  exact hdimY ▸ (finrank_le_finrank_sup_map_of_kernel_le Φ (Z β) hYX (hbudget i₀)).trans
    (Submodule.finrank_mono (sup_le hdir himage))

/-- **Affine Height–Rado, finite-dimensional, all levels.** -/
theorem hasIndependentTransversal_affineAccess [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.finrank K (LinearMap.ker (residueMap Φ X Z β)) ≤
      Module.finrank K (Z β)) :
    HasIndependentTransversal (K := K) (affineAccess Φ Z b r) :=
  hasIndependentTransversal_affineAccess_of_reach_budget Φ X Z b r hcompat fun i ↦ hbudget (r i)

section Realization

variable [SMulCommClass K K V]

/-- The reach-only budget gives an injective linear realization `L` with `L (b i)` legal. -/
theorem hasInjectiveRealization_affineAccess_of_reach_budget [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.finrank K (LinearMap.ker (residueMap Φ X Z (r i))) ≤
      Module.finrank K (Z (r i))) :
    HasInjectiveRealization b (affineAccess Φ Z b r) :=
  (hasInjectiveRealization_iff_hasIndependentTransversal b _).2
    (hasIndependentTransversal_affineAccess_of_reach_budget Φ X Z b r hcompat hbudget)

/-- The all-level budget gives an injective linear realization (finite-dimensional target). -/
theorem hasInjectiveRealization_affineAccess [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.finrank K (LinearMap.ker (residueMap Φ X Z β)) ≤
      Module.finrank K (Z β)) :
    HasInjectiveRealization b (affineAccess Φ Z b r) :=
  hasInjectiveRealization_affineAccess_of_reach_budget Φ X Z b r hcompat fun i ↦ hbudget (r i)

end Realization

/-- **Target-local affine Height–Rado** (cardinal budgets, any target). A finite source basis uses
only finitely many target directions. At each reach choose a finite-dimensional piece of `Z (r i)`
as large as that reach's residue kernel; together with `range Φ` they span a finite-dimensional
`V' ≤ V`, where the finite theorem applies. No finiteness is assumed on `V` or on the `Z β`. -/
theorem hasInjectiveRealization_affineAccess_of_rank_reach_budget
    {Q₀ V₀ : Type v} [AddCommGroup Q₀] [Module K Q₀] [AddCommGroup V₀] [Module K V₀]
    [LinearOrder Λ] [Fintype ι] [FiniteDimensional K Q₀] [SMulCommClass K K V₀]
    (Φ : Q₀ →ₗ[K] V₀) (X : Λ → Submodule K Q₀) (Z : Λ → Submodule K V₀) (b : Basis ι K Q₀)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.rank K (LinearMap.ker (residueMap Φ X Z (r i))) ≤
      Module.rank K (Z (r i))) :
    HasInjectiveRealization b (affineAccess Φ Z b r) := by
  classical
  let n : ι → ℕ := fun i ↦ Module.finrank K (LinearMap.ker (residueMap Φ X Z (r i)))
  have hn : ∀ i, (n i : Cardinal) ≤ Module.rank K (Z (r i)) := fun i ↦ by
    simpa only [n, Module.finrank_eq_rank] using hbudget i
  choose f hf using fun i ↦ Module.le_rank_iff_exists_linearMap.mp (hn i)
  let fV : ∀ i, (Fin (n i) → K) →ₗ[K] V₀ := fun i ↦ (Z (r i)).subtype.comp (f i)
  have hfV : ∀ i, Function.Injective (fV i) := fun i ↦ Subtype.val_injective.comp (hf i)
  let W : ι → Submodule K V₀ := fun i ↦ LinearMap.range (fV i)
  have hWZ : ∀ i, W i ≤ Z (r i) := by
    rintro i _ ⟨x, rfl⟩
    exact (f i x).property
  have hWrank : ∀ i, Module.finrank K (W i) = n i := fun i ↦ by
    simp [W, LinearMap.finrank_range_of_inj (hfV i)]
  let Z₀ : Λ → Submodule K V₀ := fun β ↦ ⨆ i : ι, if r i = β then W i else ⊥
  have hZ₀Z : ∀ β, Z₀ β ≤ Z β := fun β ↦ iSup_le fun i ↦ by
    split_ifs with hi
    exacts [hi ▸ hWZ i, bot_le]
  have hWZ₀ : ∀ i, W i ≤ Z₀ (r i) := fun i ↦ by
    simpa [Z₀] using le_iSup (fun j : ι ↦ if r j = r i then W j else ⊥) i
  let V' : Submodule K V₀ := LinearMap.range Φ ⊔ ⨆ i : ι, W i
  let Φ₀ : Q₀ →ₗ[K] V' :=
    Φ.codRestrict V' (fun q ↦ (le_sup_left : LinearMap.range Φ ≤ V') ⟨q, rfl⟩)
  let Z₁ : Λ → Submodule K V' := fun β ↦ (Z₀ β).comap V'.subtype
  let W₁ : ι → Submodule K V' := fun i ↦ (W i).comap V'.subtype
  have hWV' : ∀ i, W i ≤ V' := fun i ↦ (le_iSup W i).trans le_sup_right
  have hW₁Z₁ : ∀ i, W₁ i ≤ Z₁ (r i) := fun i x hx ↦ hWZ₀ i hx
  have hW₁rank : ∀ i, Module.finrank K (W₁ i) = n i := fun i ↦
    (Submodule.comapSubtypeEquivOfLe (hWV' i)).finrank_eq.trans (hWrank i)
  -- the residue kernel for `Φ₀, Z₁` is contained in the one for `Φ, Z`
  have hker : ∀ i, LinearMap.ker (residueMap Φ₀ X Z₁ (r i)) ≤
      LinearMap.ker (residueMap Φ X Z (r i)) := fun i q hq ↦
    LinearMap.mem_ker.2 ((residueMap_eq_zero_iff (Φ := Φ) (Z := Z) q).2
      (hZ₀Z (r i) ((residueMap_eq_zero_iff (Φ := Φ₀) (Z := Z₁) q).1 (LinearMap.mem_ker.1 hq))))
  have hlocalBudget : ∀ i, Module.finrank K (LinearMap.ker (residueMap Φ₀ X Z₁ (r i))) ≤
      Module.finrank K (Z₁ (r i)) := fun i ↦
    (Submodule.finrank_mono (hker i)).trans
      ((hW₁rank i).ge.trans (Submodule.finrank_mono (hW₁Z₁ i)))
  have : FiniteDimensional K V' := by dsimp only [V']; infer_instance
  obtain ⟨L₀, hL₀, hL₀access⟩ :=
    hasInjectiveRealization_affineAccess_of_reach_budget Φ₀ X Z₁ b r hcompat hlocalBudget
  refine ⟨V'.subtype.comp L₀, Subtype.val_injective.comp hL₀, fun i ↦ ?_⟩
  change (L₀ (b i) : V₀) - Φ (b i) ∈ Z (r i)
  exact hZ₀Z (r i) (hL₀access i)

/-- Cardinal-rank form of affine Height–Rado with all-level budgets and a finite-dimensional
target. -/
theorem hasInjectiveRealization_affineAccess_of_rank_budget
    {Q₀ V₀ : Type v} [AddCommGroup Q₀] [Module K Q₀] [AddCommGroup V₀] [Module K V₀]
    [LinearOrder Λ] [Fintype ι] [FiniteDimensional K Q₀] [FiniteDimensional K V₀]
    [SMulCommClass K K V₀]
    (Φ : Q₀ →ₗ[K] V₀) (X : Λ → Submodule K Q₀) (Z : Λ → Submodule K V₀) (b : Basis ι K Q₀)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.rank K (LinearMap.ker (residueMap Φ X Z β)) ≤
      Module.rank K (Z β)) :
    HasInjectiveRealization b (affineAccess Φ Z b r) := by
  refine hasInjectiveRealization_affineAccess Φ X Z b r hcompat fun β ↦ ?_
  have h := hbudget β
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

/-- **All-vector form of the access condition.** If a linear `L` sends each `b i` into its legal
set and `Z` is antitone, then `L q - Φ q ∈ Z β` for every `q ∈ X β`. -/
theorem sub_mem_direction_of_compatible [LinearOrder Λ]
    (Φ L : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (haccess : ∀ i, L (b i) ∈ affineAccess Φ Z b r i)
    (β : Λ) (q : Q) (hq : q ∈ X β) :
    L q - Φ q ∈ Z β := by
  rw [hcompat β] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro q ⟨i, hi, rfl⟩
    exact hZ hi (haccess i)
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add, add_sub_add_comm] using (Z β).add_mem hx hy
  · intro a x _ hx
    simpa only [map_smul, smul_sub] using (Z β).smul_mem a hx

/-- **Basiswise membership in an antitone filtration extends to the whole level.** If
`L (b i) ∈ Y (r i)` for all `i`, then `L q ∈ Y β` for every `q ∈ X β`. -/
theorem map_mem_of_compatible [LinearOrder Λ]
    (L : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Y : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hY : Antitone Y)
    (hbasis : ∀ i, L (b i) ∈ Y (r i)) (β : Λ) (q : Q) (hq : q ∈ X β) :
    L q ∈ Y β := by
  simpa using sub_mem_direction_of_compatible 0 L X Y b r hcompat hY
    (fun i ↦ by simpa [mem_affineAccess] using hbasis i) β q hq

/-- An injective realization maps the residue kernel at `β` injectively into `Z β`
(the map `x ↦ L x`, which lands in `Z β` because `L x - Φ x ∈ Z β` and `Φ x ∈ Z β`). -/
def kernelToDirection [LinearOrder Λ]
    (Φ L : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (haccess : ∀ i, L (b i) ∈ affineAccess Φ Z b r i) (β : Λ) :
    LinearMap.ker (residueMap Φ X Z β) →ₗ[K] Z β where
  toFun x :=
    ⟨L (((x : X β) : Q)), by
      have hdiff : L (((x : X β) : Q)) - Φ (((x : X β) : Q)) ∈ Z β :=
        sub_mem_direction_of_compatible Φ L X Z b r hcompat hZ haccess β _ x.1.2
      have hphi : Φ (((x : X β) : Q)) ∈ Z β := (residueMap_eq_zero_iff _).1 x.property
      simpa only [sub_add_cancel] using (Z β).add_mem hdiff hphi⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp)

/-- `kernelToDirection` is injective when `L` is. -/
theorem kernelToDirection_injective [LinearOrder Λ]
    {Φ L : Q →ₗ[K] V} {X : Λ → Submodule K Q} {Z : Λ → Submodule K V} {b : Basis ι K Q}
    {r : ι → Λ} (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (haccess : ∀ i, L (b i) ∈ affineAccess Φ Z b r i) (hL : Function.Injective L) (β : Λ) :
    Function.Injective (kernelToDirection Φ L X Z b r hcompat hZ haccess β) := fun _ _ hxy ↦
  Subtype.ext (Subtype.ext (hL (congrArg Subtype.val hxy)))

/-- **Necessity** (cardinal form, any target): an injective realization gives
`rank ker (residueMap β) ≤ rank Z β` for every `β` (lifted to a common universe). -/
theorem rank_kernel_budget_of_hasInjectiveRealization [LinearOrder Λ] [Fintype ι]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (hreal : HasInjectiveRealization b (affineAccess Φ Z b r)) (β : Λ) :
    Cardinal.lift.{w} (Module.rank K (LinearMap.ker (residueMap Φ X Z β))) ≤
      Cardinal.lift.{v} (Module.rank K (Z β)) := by
  obtain ⟨L, hL, haccess⟩ := hreal
  exact LinearMap.lift_rank_le_of_injective _
    (kernelToDirection_injective hcompat hZ haccess hL β)

/-- **Necessity** (finite-dimensional form). -/
theorem kernel_budget_of_hasInjectiveRealization [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (hreal : HasInjectiveRealization b (affineAccess Φ Z b r)) (β : Λ) :
    Module.finrank K (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.finrank K (Z β) := by
  obtain ⟨L, hL, haccess⟩ := hreal
  exact (kernelToDirection Φ L X Z b r hcompat hZ haccess β).finrank_le_finrank_of_injective
    (kernelToDirection_injective hcompat hZ haccess hL β)

/-- **Affine Height–Rado criterion, finite dimensions.** For a compatible reach basis and an
antitone family of target directions, an injective realization of the legal sets exists iff
`dim ker (residueMap β) ≤ dim Z β` at every level `β`. -/
theorem hasInjectiveRealization_affineAccess_iff [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V] [SMulCommClass K K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q) (Z : Λ → Submodule K V) (b : Basis ι K Q)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z) :
    HasInjectiveRealization b (affineAccess Φ Z b r) ↔
      ∀ β, Module.finrank K (LinearMap.ker (residueMap Φ X Z β)) ≤
        Module.finrank K (Z β) :=
  ⟨kernel_budget_of_hasInjectiveRealization Φ X Z b r hcompat hZ,
    hasInjectiveRealization_affineAccess Φ X Z b r hcompat⟩

/-- **Affine Height–Rado criterion, cardinal ranks, any target** (the form used with room
invariants, which may be `ℵ₀`). For a finite-dimensional source with a compatible reach basis and
an antitone family of target directions in an arbitrary space, an injective realization exists iff
`rank ker (residueMap β) ≤ rank Z β` at every level `β`. -/
theorem hasInjectiveRealization_affineAccess_iff_rank
    {Q₀ V₀ : Type v} [AddCommGroup Q₀] [Module K Q₀] [AddCommGroup V₀] [Module K V₀]
    [LinearOrder Λ] [Fintype ι] [FiniteDimensional K Q₀] [SMulCommClass K K V₀]
    (Φ : Q₀ →ₗ[K] V₀) (X : Λ → Submodule K Q₀) (Z : Λ → Submodule K V₀) (b : Basis ι K Q₀)
    (r : ι → Λ) (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z) :
    HasInjectiveRealization b (affineAccess Φ Z b r) ↔
      ∀ β, Module.rank K (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.rank K (Z β) :=
  ⟨fun h β ↦ Cardinal.lift_le.1
      (rank_kernel_budget_of_hasInjectiveRealization Φ X Z b r hcompat hZ h β),
    fun h ↦ hasInjectiveRealization_affineAccess_of_rank_reach_budget Φ X Z b r hcompat
      fun i ↦ h (r i)⟩

end AbelianPGroups.Classical.HeightRado
