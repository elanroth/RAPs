/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.RowFour.Split
import AbelianPGroups.Scott.LowerBound.GammaZeroChain
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.Invariants.InducedMapLemmas

/-!
# Row 4 at `γ ≥ 1`, step 2: the chain and its `Σ_{2γ+1}`-elementarity

Setting (from `Scott/RowFour/Split.lean`): groups `Y_o` (`o : ULift ℕ`) with subgroups `W_o` of the
same heights, `u_{W_o} = u_{Y_o}` below `σ = ω·γ`, `u_{W_o}(σ+k) = 0`, `u_{Y_o}(σ+k) = 1`, and
`(Y_o)_{σ+k+1} = 0` for `o ≥ 1`; a divisible-like `D` with no Ulm invariants. The model is
`M = D × ⨁ Y`, and the chain is
`T_m = {x | x.2 o ∈ W'_m o for all o}`, `W'_m o = ⊤` for `o ≤ m` and `W_o` for `o > m`
(as the range of `D × ⨁ W'_m → M`).

* `T_m ≤ T_{m+1}`, union `M` (finite supports).
* Heights in `T_m` are the heights in `M` (`IsIsotype`), since each `W'_m o` has the heights of
  `Y_o` and heights in products and direct sums are coordinatewise.
* `u_{T_m} = Σ_o u_{W'_m o}`: equal to `u_{T_{m+1}}` below `σ`, and finite (`m + 1`) at `σ + k`.
* Every `x ∈ M` of height `≥ σ + k + 1` lies in `T_m` (its coordinates `o ≥ 1` vanish), so
  `P^{T_m}_β ≅ P^M_β` for `β ≥ σ + k + 1`.

**Elementarity** (`bfRel_T`): `(T_m, ā) ≤_{2γ+1} (T_{m+1}, ā)` by Theorem W part 1
(`TheoremW.oddSufficiency`; letters of [M] Theorem 5.2 plus (b*)), as in [M]'s proof of
Theorem 6.1, case 2(d) ("Chain construction"): (a) the inclusion; (b*) both socles are
`ℵ₀` below `σ`; (c) the Ulm invariants agree below `σ` (above); (e) heights are equal; (d) below
`σ + k + 1` the room of `ā` in `T_m` is `ℵ₀` (`dim P^M_{σ+k+1} = ℵ₀` is a hypothesis: in row 4 it
is the second infinite window entry), and from `σ + k + 1` on the two socles have the same
dimension, so the rooms agree (`roomDim_eq_of_socleDim_eq`); the jump kernel is `0` since heights
are preserved (`tupleJumpKerDim_eq_zero_of_reflect`).

Theorem W is used instead of Lemma M (M1) because `Room(T_m, σ + ω)` fails when `d` is finite
(`dim P_β` is finite above the last infinite window entry). With `d = ℵ₀` (M1) would also do.

## Main results
* `ulmHeight_mapRangeSubtype` (the isotype notion `RowFour.IsIsotype`, `isIsotype_range`,
  `isIsotype_top` is in `Filtration/Height.lean`).
* `RowFour.mem_T`, `T_mono`, `iSup_T`, `isIsotype_T`, `ulmDim_T`, `socleDim_T_of_le`.

The elementarity `RowFour.bfRel_T` and the conclusion `RowFour.not_hasScottSentenceIn_model` (no
d-`Σ_{2γ+2}` Scott sentence for `M`, by Alvir's theorem) are in `Scott/RowFour/Step.lean`.
-/

universe u

open Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups.RowFour

variable {p : ℕ}

/-! ### Direct sums of isotype subgroups -/

section DirectSum

variable {ι : Type u} {Y : ι → Type u} [∀ i, AddCommGroup (Y i)]

/-- The coordinatewise inclusion `⨁ W_i → ⨁ Y_i`. -/
noncomputable def mapRangeSubtype (W : ∀ i, AddSubgroup (Y i)) :
    (DirectSum ι fun i => W i) →+ DirectSum ι Y :=
  DFinsupp.mapRange.addMonoidHom fun i => (W i).subtype

theorem mapRangeSubtype_apply (W : ∀ i, AddSubgroup (Y i)) (x : DirectSum ι fun i => W i)
    (i : ι) : mapRangeSubtype W x i = (x i : Y i) := rfl

theorem mapRangeSubtype_injective (W : ∀ i, AddSubgroup (Y i)) :
    Function.Injective (mapRangeSubtype W) := fun _ _ h =>
  DFinsupp.ext fun i => Subtype.ext (DFunLike.congr_fun h i)

/-- Heights through the coordinatewise inclusion of isotype subgroups. -/
theorem ulmHeight_mapRangeSubtype (W : ∀ i, AddSubgroup (Y i)) (hW : ∀ i, IsIsotype p (W i))
    (x : DirectSum ι fun i => W i) :
    ulmHeight p (DirectSum ι Y) (mapRangeSubtype W x) =
      ulmHeight p (DirectSum ι fun i => W i) x := by
  refine ulmHeight_eq_of_forall_mem_iff fun β => ?_
  rw [ZippinA.mem_ulmSubgroup_directSum, ZippinA.mem_ulmSubgroup_directSum]
  refine forall_congr' fun i => ?_
  rw [mapRangeSubtype_apply, (hW i).mem_iff]

end DirectSum

/-! ### The chain -/

section Chain

variable {D : Type u} [AddCommGroup D] {Y : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (Y o)]
  (W : ∀ o, AddSubgroup (Y o))

/-- `W'_m o`: everything for `o ≤ m`, `W_o` after. -/
def W' (m : ℕ) (o : ULift.{u} ℕ) : AddSubgroup (Y o) := if o.down ≤ m then ⊤ else W o

/-- The map `D × ⨁ W'_m → D × ⨁ Y`. -/
noncomputable def J (m : ℕ) : (D × DirectSum (ULift.{u} ℕ) fun o => W' W m o) →+
    D × DirectSum (ULift.{u} ℕ) Y :=
  AddMonoidHom.prodMap (AddMonoidHom.id D) (mapRangeSubtype (W' W m))

theorem J_injective (m : ℕ) : Function.Injective (J (D := D) W m) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (mapRangeSubtype_injective _ (congrArg Prod.snd h :))

/-- The chain `T_m`. -/
noncomputable def T (m : ℕ) : AddSubgroup (D × DirectSum (ULift.{u} ℕ) Y) := (J (D := D) W m).range

theorem mem_T {m : ℕ} {x : D × DirectSum (ULift.{u} ℕ) Y} :
    x ∈ T (D := D) W m ↔ ∀ o, x.2 o ∈ W' W m o := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ o
    change mapRangeSubtype (W' W m) y.2 o ∈ _
    rw [mapRangeSubtype_apply]
    exact (y.2 o).2
  · intro h
    let y : DirectSum (ULift.{u} ℕ) fun o => W' W m o :=
      DFinsupp.mapRange (fun o z => if hz : z ∈ W' W m o then ⟨z, hz⟩ else 0)
        (fun o => by simp only [AddSubgroup.zero_mem, dite_true]; rfl) x.2
    refine ⟨(x.1, y), Prod.ext rfl (DFinsupp.ext fun o => ?_)⟩
    change mapRangeSubtype (W' W m) y o = x.2 o
    rw [mapRangeSubtype_apply]
    simp only [y, DFinsupp.mapRange_apply, dite_eq_left (h o)]

theorem W'_mono {m m' : ℕ} (h : m ≤ m') (o : ULift.{u} ℕ) : W' W m o ≤ W' W m' o := by
  unfold W'
  split_ifs <;> first | exact le_rfl | exact le_top | omega

theorem T_mono : Monotone (T (D := D) W) := fun _ _ h _ hx =>
  (mem_T W).2 fun o => W'_mono W h o ((mem_T W).1 hx o)

theorem iSup_T : (⨆ m, T (D := D) W m) = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  let m := x.2.support.sup fun o => o.down
  refine AddSubgroup.mem_iSup_of_mem m ((mem_T W).2 fun o => ?_)
  by_cases ho : o ∈ x.2.support
  · have : o.down ≤ m := Finset.le_sup (f := fun o : ULift.{u} ℕ => o.down) ho
    simp only [W', ite_eq_left this, AddSubgroup.mem_top]
  · rw [DFinsupp.notMem_support_iff.1 ho]
    exact AddSubgroup.zero_mem _

theorem isIsotype_W' (hW : ∀ o, IsIsotype p (W o)) (m : ℕ) (o : ULift.{u} ℕ) :
    IsIsotype p (W' W m o) := by
  unfold W'
  split_ifs
  exacts [isIsotype_top, hW o]

/-- Heights in `T_m` are heights in `M`. -/
theorem isIsotype_T (hW : ∀ o, IsIsotype p (W o)) (m : ℕ) : IsIsotype p (T (D := D) W m) :=
  isIsotype_range (J_injective W m) fun x => by
    obtain ⟨d, y⟩ := x
    change ulmHeight p (D × DirectSum (ULift.{u} ℕ) Y) (d, mapRangeSubtype (W' W m) y) = _
    rw [ulmHeight_prod, ulmHeight_prod, ulmHeight_mapRangeSubtype _ (isIsotype_W' W hW m)]

/-- `T_m ≃+ D × ⨁ W'_m`. -/
noncomputable def equivT (m : ℕ) :
    (D × DirectSum (ULift.{u} ℕ) fun o => W' W m o) ≃+ T (D := D) W m :=
  AddMonoidHom.ofInjective (J_injective W m)

variable [Fact p.Prime]

theorem ulmDim_T (hD : ∀ β, ulmDim p D β = 0) (m : ℕ) (β : Ordinal.{u}) :
    ulmDim p (T (D := D) W m) β = Cardinal.sum fun o => ulmDim p (W' W m o) β := by
  rw [← ulmDim_map_equiv (equivT W m), ulmDim_prod_eq, hD, zero_add,
    ZippinA.ulmDim_directSum]

end Chain

/-! ### Socles at and above `σ + k + 1` -/

section High

variable {D : Type u} [AddCommGroup D] {Y : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (Y o)]
  (W : ∀ o, AddSubgroup (Y o))

/-- An element of `M` of height `≥ τ` lies in every `T_m`, when `(Y_o)_τ = 0` for `o ≥ 1`. -/
theorem mem_T_of_mem_ulmSubgroup {τ β : Ordinal.{u}}
    (htop : ∀ o : ULift.{u} ℕ, o.down ≠ 0 → ulmSubgroup p (Y o) τ = ⊥) (hβ : τ ≤ β) (m : ℕ)
    {x : D × DirectSum (ULift.{u} ℕ) Y} (hx : x ∈ ulmSubgroup p _ β) : x ∈ T (D := D) W m := by
  rw [ulmSubgroup_prod, AddSubgroup.mem_prod, ZippinA.mem_ulmSubgroup_directSum] at hx
  refine (mem_T W).2 fun o => ?_
  by_cases ho : o.down = 0
  · simp only [W', ite_eq_left (ho ▸ Nat.zero_le m : o.down ≤ m), AddSubgroup.mem_top]
  · have h := ulmSubgroup_le_of_le (p := p) (G := Y o) hβ (hx.2 o)
    rw [htop o ho, AddSubgroup.mem_bot] at h
    rw [h]
    exact AddSubgroup.zero_mem _

theorem map_socle_T {τ β : Ordinal.{u}} (hW : ∀ o, IsIsotype p (W o))
    (htop : ∀ o : ULift.{u} ℕ, o.down ≠ 0 → ulmSubgroup p (Y o) τ = ⊥) (hβ : τ ≤ β) (m : ℕ) :
    (socle p (T (D := D) W m) β).map (T (D := D) W m).subtype =
      socle p (D × DirectSum (ULift.{u} ℕ) Y) β := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_socle] at hy
    rw [mem_socle]
    exact ⟨((isIsotype_T W hW m).mem_iff y β).1 hy.1, by simpa using congrArg Subtype.val hy.2⟩
  · intro hx
    rw [mem_socle] at hx
    have hxT := mem_T_of_mem_ulmSubgroup W htop hβ m hx.1
    refine ⟨⟨x, hxT⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_socle]
    exact ⟨((isIsotype_T W hW m).mem_iff ⟨x, hxT⟩ β).2 hx.1, Subtype.ext (by simpa using hx.2)⟩

theorem socleDim_T_of_le [Fact p.Prime] {τ β : Ordinal.{u}} (hW : ∀ o, IsIsotype p (W o))
    (htop : ∀ o : ULift.{u} ℕ, o.down ≠ 0 → ulmSubgroup p (Y o) τ = ⊥) (hβ : τ ≤ β) (m : ℕ) :
    socleDim p (T (D := D) W m) β = socleDim p (D × DirectSum (ULift.{u} ℕ) Y) β := by
  rw [socleDim, socleDim, ← map_socle_T W hW htop hβ m,
    ← fpDim_map_of_injective (T (D := D) W m).subtype_injective _ ⊥, AddSubgroup.map_bot]

end High

end AbelianPGroups.RowFour
