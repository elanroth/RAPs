/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.FiniteRado

/-!
# Rado's theorem for height-filtered affine choices

In the middle case of the odd step of the paper's characterization of the back-and-forth
relations, finitely many new elements of order `p` must be matched at once. Each basis vector
`b i` of the source space `Q` has a set of allowed images, an affine subspace
`L_i = Φ (b i) + Z (r i)` of the target space `V`: here `Φ : Q → V` is one admissible choice,
`r i` is the reach of `b i` (in the application, the largest height of a translate of `b i`
by the current domain), and `Z β` is the space of target directions of height at least `β`
(in the application, the room). Every choice from the `L_i` respects
heights, so it remains to choose the images linearly independent. This file proves, in pure
linear algebra, that this is possible as soon as a kernel bound holds at every level.

For a level `β` let `X β` be the span of the basis vectors of reach at least `β`, and let
`Φ̂_β : X β → V / Z β` be `Φ` followed by the quotient map. If
`dim ker Φ̂_β ≤ dim Z β` for every `β`, then every subfamily `J` of the affine sets spans at
least `|J|` dimensions, and Rado's theorem (`FiniteRado.finite_linear_rado`) gives linearly
independent choices `ℓ_i ∈ L_i`; equivalently, an injective linear map `L : Q → V` with
`L (b i) ∈ L_i` for every `i`. For nested `Z` the kernel bound is also necessary.

## Main definitions

* `affineAccess Φ Z b r i`: the affine set `Φ (b i) + Z (r i)` of allowed images of `b i`.
* `residueMap Φ X Z β`: the map `Φ̂_β : X β → V / Z β`.
* `CompatibleWithReach b r X`: each `X β` is spanned by the basis vectors of reach at least `β`.

## Main statements

* `hasIndependentTransversal_affineAccess_of_reach_budget`: the kernel bound at the reaches of
  the basis vectors gives linearly independent choices from the affine sets.
* `hasInjectiveRealization_affineAccess_of_rank_reach_budget`: the same with cardinal
  dimensions and an arbitrary, possibly infinite-dimensional, target space.
* `hasInjectiveRealization_affineAccess_of_rank_budget`: the cardinal form used with the
  room–kernel inequality.
* `hasInjectiveRealization_affineAccess_iff`: for finite-dimensional spaces and nested `Z`, the
  kernel bound is necessary and sufficient.

## References

* R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford 13 (1942), 83–89.
-/

noncomputable section

open Function Module Set Submodule

universe u v w x y

namespace HeightRado

variable {K : Type u} {Q : Type v} {V : Type w}
variable {ι : Type x} {Λ : Type y}
variable [DivisionRing K]
variable [AddCommGroup Q] [Module K Q]
variable [AddCommGroup V] [Module K V]

/-- The allowed images of the basis vector `b i`: the affine subspace
`Φ (b i) + Z (r i)`. -/
def affineAccess (Φ : Q →ₗ[K] V) (Z : Λ → Submodule K V)
    (b : Basis ι K Q) (r : ι → Λ) (i : ι) : Set V :=
  {z | z - Φ (b i) ∈ Z (r i)}

/-- The residue map `Φ̂_β : X β → V / Z β` at level `β`: the restriction of `Φ` to `X β`
followed by the quotient map. Its kernel is `{q ∈ X β | Φ q ∈ Z β}`. -/
def residueMap (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (β : Λ) :
    X β →ₗ[K] V ⧸ Z β :=
  (Z β).mkQ.comp (Φ.domRestrict (X β))

/-- For `Y ≤ X`, the inclusion of the kernel of `Y → V / Z` into the kernel of
`X → V / Z`, both maps being `Φ` followed by the quotient map. -/
noncomputable def residueKernelInclusion (Φ : Q →ₗ[K] V)
    (Z : Submodule K V) {Y X : Submodule K Q} (hYX : Y ≤ X) :
    LinearMap.ker (Z.mkQ.comp (Φ.domRestrict Y)) →ₗ[K]
      LinearMap.ker (Z.mkQ.comp (Φ.domRestrict X)) where
  toFun x :=
    ⟨⟨(x : Y), hYX x.1.2⟩, by
      change Z.mkQ (Φ ((x : Y) : Q)) = 0
      exact x.property⟩
  map_add' _ _ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The kernel inclusion above is injective. -/
theorem residueKernelInclusion_injective (Φ : Q →ₗ[K] V)
    (Z : Submodule K V) {Y X : Submodule K Q} (hYX : Y ≤ X) :
    Function.Injective (residueKernelInclusion Φ Z hYX) :=
  fun _ _ h => Subtype.ext <| Subtype.ext <| congrArg (fun z => z.1.1) h

/-- If `Y ≤ X` and the kernel of `X → V / Z` has dimension at most `dim Z`, then
`dim (Z + Φ(Y)) ≥ dim Y`. By rank–nullity, `dim (Z + Φ(Y)) = dim Z + dim Y - dim K` where `K` is
the kernel on `Y`, and `dim K ≤ dim Z`. This is the dimension count in Rado's condition. -/
theorem finrank_le_finrank_sup_map_of_kernel_le
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (Z : Submodule K V) {Y X : Submodule K Q}
    (hYX : Y ≤ X)
    (hbudget : Module.finrank K
        (LinearMap.ker (Z.mkQ.comp (Φ.domRestrict X))) ≤
      Module.finrank K Z) :
    Module.finrank K Y ≤
      Module.finrank K (Z ⊔ Submodule.map Φ Y : Submodule K V) := by
  let fY : Y →ₗ[K] V ⧸ Z := Z.mkQ.comp (Φ.domRestrict Y)
  have hker : Module.finrank K (LinearMap.ker fY) ≤ Module.finrank K Z :=
    ((residueKernelInclusion Φ Z hYX).finrank_le_finrank_of_injective
      (residueKernelInclusion_injective Φ Z hYX)).trans hbudget
  let S : Submodule K V := Z ⊔ Submodule.map Φ Y
  have hmap : S.map Z.mkQ = LinearMap.range fY := by
    simp [S, fY, Submodule.map_sup, LinearMap.range_comp, LinearMap.range_domRestrict]
  have hdimS := FiniteRado.finrank_map_mkQ_add_finrank_inf Z S
  rw [hmap, inf_eq_right.mpr le_sup_left] at hdimS
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker fY
  change Module.finrank K Y ≤ Module.finrank K S
  omega

/-- The basis `b` with reaches `r` is compatible with the filtration `X` when, for every `β`,
`X β` is spanned by the basis vectors of reach at least `β`. -/
def CompatibleWithReach [LinearOrder Λ] (b : Basis ι K Q) (r : ι → Λ)
    (X : Λ → Submodule K Q) : Prop :=
  ∀ β, X β = span K (b '' {i | β ≤ r i})

/-- **Rado's theorem for affine choices.** Let `b` be a finite basis of `Q` compatible with
the reach filtration `X`. If `dim ker Φ̂_{r i} ≤ dim Z (r i)` for every `i`, then one can choose
linearly independent `ℓ_i ∈ Φ (b i) + Z (r i)`. Only the levels that occur as reaches are
used. -/
theorem hasIndependentTransversal_affineAccess_of_reach_budget
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z (r i))) ≤
          Module.finrank K (Z (r i))) :
    FiniteRado.HasIndependentTransversal (K := K)
      (affineAccess Φ Z b r) := by
  apply (FiniteRado.finite_linear_rado (affineAccess Φ Z b r)).2
  intro t _
  rcases t.eq_empty_or_nonempty with rfl | htne
  · simp [FiniteRado.familySpan]
  obtain ⟨i₀, hi₀, hmin⟩ := t.exists_min_image r htne
  let Y : Submodule K Q := span K (b '' (t : Set ι))
  let F := FiniteRado.familySpan (K := K) (affineAccess Φ Z b r) t
  have hdimY : Module.finrank K Y = t.card := by
    rw [show Y = span K (b '' (t : Set ι)) from rfl, Set.image_eq_range]
    exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans (by simp)
  have hdir : Z (r i₀) ≤ F := fun z hz => by
    have ha : Φ (b i₀) ∈ F :=
      subset_span (FiniteRado.mem_familyUnion_of_mem hi₀ (by simp [affineAccess]))
    have haz : Φ (b i₀) + z ∈ F :=
      subset_span (FiniteRado.mem_familyUnion_of_mem hi₀ (by simpa [affineAccess] using hz))
    simpa using F.sub_mem haz ha
  have himage : Submodule.map Φ Y ≤ F := map_le_iff_le_comap.2 <| span_le.2 <| by
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span (FiniteRado.mem_familyUnion_of_mem hi (by simp [affineAccess]))
  calc
    t.card = Module.finrank K Y := hdimY.symm
    _ ≤ Module.finrank K (Z (r i₀) ⊔ Submodule.map Φ Y : Submodule K V) :=
      finrank_le_finrank_sup_map_of_kernel_le Φ _ (by
        rw [hcompat]; exact span_mono (Set.image_mono fun i hi => hmin i hi)) (hbudget i₀)
    _ ≤ Module.finrank K F := Submodule.finrank_mono (sup_le hdir himage)

/-- Rado's theorem for affine choices, with the kernel bound assumed at every level. -/
theorem hasIndependentTransversal_affineAccess
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.finrank K (Z β)) :
    FiniteRado.HasIndependentTransversal (K := K)
      (affineAccess Φ Z b r) :=
  hasIndependentTransversal_affineAccess_of_reach_budget
    Φ X Z b r hcompat (fun i ↦ hbudget (r i))

/-- Under the kernel bound at every level there is an injective linear map `L : Q → V` with
`L (b i) ∈ Φ (b i) + Z (r i)` for every `i`. -/
theorem hasInjectiveRealization_affineAccess
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    [SMulCommClass K K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.finrank K (Z β)) :
    FiniteRado.HasInjectiveRealization b (affineAccess Φ Z b r) :=
  (FiniteRado.hasInjectiveRealization_iff b _).2 <| (FiniteRado.finite_linear_rado _).1
    (hasIndependentTransversal_affineAccess Φ X Z b r hcompat hbudget)

/-- Under the kernel bound at the reaches of the basis vectors there is an injective linear
map `L : Q → V` with `L (b i) ∈ Φ (b i) + Z (r i)` for every `i`. -/
theorem hasInjectiveRealization_affineAccess_of_reach_budget
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    [SMulCommClass K K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z (r i))) ≤
          Module.finrank K (Z (r i))) :
    FiniteRado.HasInjectiveRealization b (affineAccess Φ Z b r) :=
  (FiniteRado.hasInjectiveRealization_iff b _).2 <| (FiniteRado.finite_linear_rado _).1
    (hasIndependentTransversal_affineAccess_of_reach_budget Φ X Z b r hcompat hbudget)

/-- **Rado's theorem for affine choices, infinite-dimensional target.** For a finite basis
of a finite-dimensional `Q` compatible with `X`, if `dim ker Φ̂_{r i} ≤ dim Z (r i)` (as
cardinals) for every `i`, then there is an injective linear map `L : Q → V` with
`L (b i) ∈ Φ (b i) + Z (r i)` for every `i`. No finiteness is assumed on `V` or on the `Z β`:
a finite basis needs only finitely many target directions, so the problem can be moved into a
finite-dimensional subspace of `V`. -/
theorem hasInjectiveRealization_affineAccess_of_rank_reach_budget
    {Q₀ V₀ : Type v}
    [AddCommGroup Q₀] [Module K Q₀]
    [AddCommGroup V₀] [Module K V₀]
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q₀]
    [SMulCommClass K K V₀]
    (Φ : Q₀ →ₗ[K] V₀) (X : Λ → Submodule K Q₀)
    (Z : Λ → Submodule K V₀) (b : Basis ι K Q₀) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ i, Module.rank K
        (LinearMap.ker (residueMap Φ X Z (r i))) ≤
          Module.rank K (Z (r i))) :
    FiniteRado.HasInjectiveRealization b (affineAccess Φ Z b r) := by
  classical
  -- Step 1: for each `i`, a subspace `W i ≤ Z (r i)` with `dim W i = dim ker Φ̂_{r i}`.
  let n : ι → ℕ := fun i ↦
    Module.finrank K (LinearMap.ker (residueMap Φ X Z (r i)))
  have hn : ∀ i, (n i : Cardinal) ≤ Module.rank K (Z (r i)) := fun i ↦ by
    simpa only [n, Module.finrank_eq_rank] using hbudget i
  let f : ∀ i, (Fin (n i) → K) →ₗ[K] Z (r i) := fun i ↦
    Classical.choose (Module.le_rank_iff_exists_linearMap.mp (hn i))
  have hf : ∀ i, Function.Injective (f i) := fun i ↦
    Classical.choose_spec (Module.le_rank_iff_exists_linearMap.mp (hn i))
  let fV : ∀ i, (Fin (n i) → K) →ₗ[K] V₀ := fun i ↦
    (Z (r i)).subtype.comp (f i)
  have hfV : ∀ i, Function.Injective (fV i) := fun i ↦
    Subtype.val_injective.comp (hf i)
  let W : ι → Submodule K V₀ := fun i ↦ LinearMap.range (fV i)
  have hWZ : ∀ i, W i ≤ Z (r i) := by
    rintro i _ ⟨x, rfl⟩
    exact (f i x).2
  have hWrank : ∀ i, Module.finrank K (W i) = n i := fun i ↦
    (LinearMap.finrank_range_of_inj (hfV i)).trans (by simp)
  -- Step 2: the finite-dimensional directions `Z₀ β ≤ Z β`, spanned by the `W i` with
  -- `r i = β`, and the finite-dimensional target `V' = range Φ + Σ W i`.
  let Z₀ : Λ → Submodule K V₀ := fun β ↦
    ⨆ i : ι, if r i = β then W i else ⊥
  have hZ₀Z : ∀ β, Z₀ β ≤ Z β := fun β ↦ iSup_le fun i ↦ by
    split_ifs with hi
    exacts [hi ▸ hWZ i, bot_le]
  have hWZ₀ : ∀ i, W i ≤ Z₀ (r i) := fun i ↦ le_iSup_of_le i (ite_eq_left rfl).ge
  let V' : Submodule K V₀ := LinearMap.range Φ ⊔ ⨆ i : ι, W i
  let Φ₀ : Q₀ →ₗ[K] V' :=
    Φ.codRestrict V' (fun q ↦
      (le_sup_left : LinearMap.range Φ ≤ V') ⟨q, rfl⟩)
  let Z₁ : Λ → Submodule K V' := fun β ↦ (Z₀ β).comap V'.subtype
  let W₁ : ι → Submodule K V' := fun i ↦ (W i).comap V'.subtype
  have hWV' : ∀ i, W i ≤ V' := fun i ↦ (le_iSup W i).trans le_sup_right
  have hW₁rank : ∀ i, Module.finrank K (W₁ i) = n i := fun i ↦ by
    rw [← Submodule.finrank_map_subtype_eq V' (W₁ i), ← hWrank i,
      show (W₁ i).map V'.subtype = W i from
        (Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 (hWV' i))]
  -- Step 3: the kernel bound still holds inside `V'`, where the finite-dimensional theorem
  -- applies.
  let kerInclusion : ∀ i,
      LinearMap.ker (residueMap Φ₀ X Z₁ (r i)) →ₗ[K]
        LinearMap.ker (residueMap Φ X Z (r i)) := fun i ↦
    { toFun := fun q ↦ ⟨q, (Submodule.Quotient.mk_eq_zero (Z (r i))).2
          (hZ₀Z (r i) ((Submodule.Quotient.mk_eq_zero (Z₁ (r i)) (x := Φ₀ q)).1 q.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlocalBudget : ∀ i, Module.finrank K
      (LinearMap.ker (residueMap Φ₀ X Z₁ (r i))) ≤
        Module.finrank K (Z₁ (r i)) := fun i ↦
    ((kerInclusion i).finrank_le_finrank_of_injective
      fun _ _ h ↦ Subtype.ext <| Subtype.ext <| congrArg (fun q ↦ q.1.1) h).trans
      ((hW₁rank i).ge.trans (Submodule.finrank_mono fun _ hx ↦ hWZ₀ i hx))
  let : FiniteDimensional K V' := by
    dsimp only [V']
    infer_instance
  -- Step 4: an injective realization into `V'` is one into `V₀`.
  obtain ⟨L₀, hL₀, hL₀access⟩ :=
    hasInjectiveRealization_affineAccess_of_reach_budget
      Φ₀ X Z₁ b r hcompat hlocalBudget
  exact ⟨V'.subtype.comp L₀, Subtype.val_injective.comp hL₀,
    fun i ↦ hZ₀Z (r i) (hL₀access i)⟩

/-- Rado's theorem for affine choices with the kernel bound stated with cardinal dimensions,
for finite-dimensional `Q` and `V`; this is the form used with the room–kernel inequality. -/
theorem hasInjectiveRealization_affineAccess_of_rank_budget
    {Q₀ V₀ : Type v}
    [AddCommGroup Q₀] [Module K Q₀]
    [AddCommGroup V₀] [Module K V₀]
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q₀] [FiniteDimensional K V₀]
    [SMulCommClass K K V₀]
    (Φ : Q₀ →ₗ[K] V₀) (X : Λ → Submodule K Q₀)
    (Z : Λ → Submodule K V₀) (b : Basis ι K Q₀) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X)
    (hbudget : ∀ β, Module.rank K
        (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.rank K (Z β)) :
    FiniteRado.HasInjectiveRealization b (affineAccess Φ Z b r) :=
  hasInjectiveRealization_affineAccess Φ X Z b r hcompat fun β ↦ by
    simpa only [← Module.finrank_eq_rank, Nat.cast_le] using hbudget β

/-- If `L (b i) ∈ Φ (b i) + Z (r i)` for every basis vector and `Z` is nested, then
`L q - Φ q ∈ Z β` for every `q ∈ X β`: the condition on basis vectors passes to all of `X β`. -/
theorem sub_mem_direction_of_compatible
    [LinearOrder Λ]
    (Φ L : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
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

/-- If `L (b i) ∈ Y (r i)` for every basis vector and `Y` is nested, then `L q ∈ Y β` for every
`q ∈ X β`. -/
theorem map_mem_of_compatible
    [LinearOrder Λ]
    (L : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Y : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X) (hY : Antitone Y)
    (hbasis : ∀ i, L (b i) ∈ Y (r i))
    (β : Λ) (q : Q) (hq : q ∈ X β) :
    L q ∈ Y β := by
  rw [hcompat β] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro q ⟨i, hi, rfl⟩
    exact hY hi (hbasis i)
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (Y β).add_mem hx hy
  · intro a x _ hx
    simpa only [map_smul] using (Y β).smul_mem a hx

/-- The kernel bound is necessary: if an injective `L` has `L (b i) ∈ Φ (b i) + Z (r i)` for
every `i` and `Z` is nested, then `L` embeds `ker Φ̂_β` into `Z β`, so
`dim ker Φ̂_β ≤ dim Z β` for every `β`. -/
theorem kernel_budget_of_hasInjectiveRealization
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z)
    (hreal : FiniteRado.HasInjectiveRealization b
      (affineAccess Φ Z b r)) :
    ∀ β, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.finrank K (Z β) := by
  obtain ⟨L, hL, haccess⟩ := hreal
  intro β
  let toZ : LinearMap.ker (residueMap Φ X Z β) →ₗ[K] Z β := {
    toFun x := ⟨L x.1, by
      simpa only [sub_add_cancel] using (Z β).add_mem
        (sub_mem_direction_of_compatible Φ L X Z b r hcompat hZ haccess β x.1 x.1.2)
        ((Submodule.Quotient.mk_eq_zero (Z β) (x := Φ x.1)).1 x.2)⟩
    map_add' x y := Subtype.ext <| by simp
    map_smul' a x := Subtype.ext <| by simp
  }
  exact toZ.finrank_le_finrank_of_injective fun x y h ↦
    Subtype.ext <| Subtype.ext <| hL <| congrArg Subtype.val h

/-- **Rado's theorem for affine choices, finite-dimensional criterion.** For a basis
compatible with `X` and nested `Z`, there is an injective linear `L : Q → V` with
`L (b i) ∈ Φ (b i) + Z (r i)` for every `i` if and only if `dim ker Φ̂_β ≤ dim Z β` for every
`β`. -/
theorem hasInjectiveRealization_affineAccess_iff
    [LinearOrder Λ] [Fintype ι]
    [FiniteDimensional K Q] [FiniteDimensional K V]
    [SMulCommClass K K V]
    (Φ : Q →ₗ[K] V) (X : Λ → Submodule K Q)
    (Z : Λ → Submodule K V) (b : Basis ι K Q) (r : ι → Λ)
    (hcompat : CompatibleWithReach b r X) (hZ : Antitone Z) :
    FiniteRado.HasInjectiveRealization b (affineAccess Φ Z b r) ↔
      ∀ β, Module.finrank K
        (LinearMap.ker (residueMap Φ X Z β)) ≤ Module.finrank K (Z β) :=
  ⟨kernel_budget_of_hasInjectiveRealization Φ X Z b r hcompat hZ,
    hasInjectiveRealization_affineAccess Φ X Z b r hcompat⟩

end HeightRado
