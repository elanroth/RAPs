/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.Kaplansky

/-!
# Fuchs' extension lemma: embedding a countable reduced group under Hill domination

[F] = Fuchs, *Abelian groups* (2015), Ch. 11, Lemma 4.5; [M, Lemma 3.9]; [K] = Kaplansky,
*Infinite abelian groups*, p. 30.

Let `A`, `B` be reduced `p`-primary groups, `B` countable, `F ≤ B` finite and `g : F ≃+ E`
(`E ≤ A`) height preserving (heights read in the whole groups) with Hill domination
`f_β(B, F) ≤ f_β(A, E)` at every `β`. Then `g` extends to a height-preserving embedding `B → A`.

**Why Hill domination survives each step.** The Ulm-Hill transfer of [M]
(`hillDim_le_hillDim_iff_ulmDim_le_ulmDim`) says that for a finite height-preserving `g`,
`f_β(B, F) ≤ f_β(A, E) ↔ u_B(β) ≤ u_A(β)`. The right-hand side does not mention `g`. So Hill
domination for `g` at every `β` is the same as Ulm domination `u_B ≤ u_A` of the two groups, and it
holds for every finite height-preserving extension of `g` once it holds for `g`
(`IsHeightGraph.hillDominated_iff`). The one-step extension with Hill domination preserved
(`IsHeightGraph.exists_extend_of_nsmul_mem_of_hillDominated`) is therefore Kaplansky's one-step
extension (`IsHeightGraph.exists_extend_of_nsmul_mem`, `Classical/Kaplansky.lean`), which uses
only `u_B(β) ≤ u_A(β)` at the height `β` of the adjoined proper element: the case split of
[M] Lemma 3.12 (`exists_isProper_root`, `LemmaM/Adjoin.lean`) is where the choice "the Hill
invariant drops by one on both sides" is made, and it is already proved there.

The union is one-sided (forth only): `exists_addMonoidHom_of_forth`, the forth half of
`exists_addEquiv_of_backForth`. Countability of `A` is not used.

Partial isomorphisms are graphs `Γ ≤ B × A` (`IsHeightGraph`, `Classical/Kaplansky.lean`).

## Main definitions
* `IsHeightGraph.HillDominated p Γ` : `f_β(B, π₁ Γ) ≤ f_β(A, π₂ Γ)` for every `β`.

## Main results
* (`mem_ulmSubgroup_iff_of_ulmHeight_eq`, `ulmDim_le_of_hillDim_le`, `hillDim_le_of_ulmDim_le`:
  Hill domination of a finite height-preserving `g` at every `β` is Ulm domination; in
  `Invariants/Lemmas.lean`.)
* `IsHeightGraph.fstEquivSnd` : the isomorphism `π₁ Γ ≃+ π₂ Γ` of a height graph in reduced groups.
* `IsHeightGraph.hillDominated_iff` : for a finite height graph, Hill domination iff `u_B ≤ u_A`.
* `IsHeightGraph.exists_extend_of_nsmul_mem_of_hillDominated` : the one-step extension, Hill
  domination preserved.
* `IsHeightGraph.exists_extend_of_hillDominated` : any `x ∈ B` enters the domain, Hill domination
  preserved.
* `exists_addMonoidHom_of_forth` : forth-only union of a chain of graphs (pure group theory).
* `Classical.fuchsLemma39 : Targets.FuchsLemma39 p`.
-/

universe u

open Cardinal

namespace AbelianPGroups

/-! ### Height graphs: the projection isomorphism and Hill domination -/

section Graph

variable {p : ℕ} {B A : Type u} [AddCommGroup B] [AddCommGroup A]

/-- First projection of a graph `Γ ≤ B × A` (the domain of the partial map). -/
abbrev graphFst (Γ : AddSubgroup (B × A)) : AddSubgroup B := Γ.map (AddMonoidHom.fst B A)

/-- Second projection of a graph `Γ ≤ B × A` (the range of the partial map). -/
abbrev graphSnd (Γ : AddSubgroup (B × A)) : AddSubgroup A := Γ.map (AddMonoidHom.snd B A)

theorem finite_graphFst (Γ : AddSubgroup (B × A)) [Finite Γ] : Finite (graphFst Γ) :=
  Finite.of_surjective _ (AddMonoidHom.addSubgroupMap_surjective (AddMonoidHom.fst B A) Γ)

theorem finite_graphSnd (Γ : AddSubgroup (B × A)) [Finite Γ] : Finite (graphSnd Γ) :=
  Finite.of_surjective _ (AddMonoidHom.addSubgroupMap_surjective (AddMonoidHom.snd B A) Γ)

/-- `Γ ≃+ π₁ Γ` for a graph whose coordinates vanish together. -/
noncomputable def equivGraphFst {Γ : AddSubgroup (B × A)} (h : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0) :
    Γ ≃+ graphFst Γ :=
  AddEquiv.ofBijective (AddMonoidHom.addSubgroupMap (AddMonoidHom.fst B A) Γ)
    ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
        have h1 : (z : B × A).1 = 0 := congrArg Subtype.val hz
        exact Subtype.ext (Prod.ext h1 ((h z z.2).1 h1)),
      AddMonoidHom.addSubgroupMap_surjective _ Γ⟩

/-- `Γ ≃+ π₂ Γ` for a graph whose coordinates vanish together. -/
noncomputable def equivGraphSnd {Γ : AddSubgroup (B × A)} (h : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0) :
    Γ ≃+ graphSnd Γ :=
  AddEquiv.ofBijective (AddMonoidHom.addSubgroupMap (AddMonoidHom.snd B A) Γ)
    ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
        have h2 : (z : B × A).2 = 0 := congrArg Subtype.val hz
        exact Subtype.ext (Prod.ext ((h z z.2).2 h2) h2),
      AddMonoidHom.addSubgroupMap_surjective _ Γ⟩

@[simp]
theorem coe_equivGraphFst {Γ : AddSubgroup (B × A)} (h : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0) (z : Γ) :
    (equivGraphFst h z : B) = (z : B × A).1 := rfl

@[simp]
theorem coe_equivGraphSnd {Γ : AddSubgroup (B × A)} (h : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0) (z : Γ) :
    (equivGraphSnd h z : A) = (z : B × A).2 := rfl

/-- **The partial isomorphism of a height graph** in reduced groups: `π₁ Γ ≃+ π₂ Γ`,
`x ↦ y` for `(x, y) ∈ Γ`. -/
noncomputable def IsHeightGraph.fstEquivSnd {Γ : AddSubgroup (B × A)} (hΓ : IsHeightGraph p Γ)
    (hB : IsReduced p B) (hA : IsReduced p A) : graphFst Γ ≃+ graphSnd Γ :=
  (equivGraphFst fun _ hz => hΓ.fst_eq_zero_iff hB hA hz).symm.trans
    (equivGraphSnd fun _ hz => hΓ.fst_eq_zero_iff hB hA hz)

/-- `fstEquivSnd` sends `x` to the `y` with `(x, y) ∈ Γ`. -/
theorem IsHeightGraph.mem_of_fstEquivSnd {Γ : AddSubgroup (B × A)} (hΓ : IsHeightGraph p Γ)
    (hB : IsReduced p B) (hA : IsReduced p A) (x : graphFst Γ) :
    ((x : B), (hΓ.fstEquivSnd hB hA x : A)) ∈ Γ := by
  set h : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0 := fun _ hz => hΓ.fst_eq_zero_iff hB hA hz
  set z := (equivGraphFst h).symm x
  have h1 : ((z : B × A).1 : B) = x := congrArg Subtype.val ((equivGraphFst h).apply_symm_apply x)
  change ((x : B), (z : B × A).2) ∈ Γ
  exact h1 ▸ z.2

/-- The partial isomorphism of a height graph is height preserving. -/
theorem IsHeightGraph.ulmHeight_fstEquivSnd {Γ : AddSubgroup (B × A)} (hΓ : IsHeightGraph p Γ)
    (hB : IsReduced p B) (hA : IsReduced p A) (x : graphFst Γ) :
    ulmHeight p A (hΓ.fstEquivSnd hB hA x) = ulmHeight p B x :=
  (hΓ _ (hΓ.mem_of_fstEquivSnd hB hA x)).symm

variable (p) in
/-- **Hill domination** of a graph `Γ ≤ B × A`: `f_β(B, π₁ Γ) ≤ f_β(A, π₂ Γ)` at every `β`
([M, Lemma 3.9], hypothesis). -/
def IsHeightGraph.HillDominated (Γ : AddSubgroup (B × A)) : Prop :=
  ∀ β : Ordinal.{u}, hillDim p (graphFst Γ) β ≤ hillDim p (graphSnd Γ) β

variable [Fact p.Prime]

/-- **Hill domination of a finite height graph is Ulm domination of the groups.** In particular
it does not depend on `Γ`, so it passes to every finite height graph extending `Γ`. -/
theorem IsHeightGraph.hillDominated_iff {Γ : AddSubgroup (B × A)} [Finite Γ]
    (hΓ : IsHeightGraph p Γ) (hB : IsReduced p B) (hA : IsReduced p A) :
    IsHeightGraph.HillDominated p Γ ↔ ∀ β : Ordinal.{u}, ulmDim p B β ≤ ulmDim p A β := by
  have := finite_graphFst Γ
  exact ⟨ulmDim_le_of_hillDim_le _ (hΓ.ulmHeight_fstEquivSnd hB hA),
    hillDim_le_of_ulmDim_le _ (hΓ.ulmHeight_fstEquivSnd hB hA)⟩

variable [IsPPrimary p B] [IsPPrimary p A]

/-- **The one-step extension with Hill domination preserved** ([M, Lemma 3.9], the
inductive step; [F] Ch. 11, Lemma 4.5). Let `B`, `A` be reduced `p`-primary groups and
`Γ ≤ B × A` a finite Hill-dominated height graph (a height-preserving partial isomorphism
`π₁ Γ ≃+ π₂ Γ` with `f_β(B, π₁ Γ) ≤ f_β(A, π₂ Γ)` for every `β`). If `x ∈ B` has
`p • x ∈ π₁ Γ`, then some finite Hill-dominated height graph `Γ' ≥ Γ` has `x ∈ π₁ Γ'`.

The new image of (a proper representative of) `x` is chosen by [M] Lemma 3.12
(`exists_isProper_root`); that Hill domination survives is `hillDominated_iff`. -/
theorem IsHeightGraph.exists_extend_of_nsmul_mem_of_hillDominated (hB : IsReduced p B)
    (hA : IsReduced p A) {Γ : AddSubgroup (B × A)} [Finite Γ] (hΓ : IsHeightGraph p Γ)
    (hH : IsHeightGraph.HillDominated p Γ) {x : B} (hpx : p • x ∈ graphFst Γ) :
    ∃ Γ' : AddSubgroup (B × A), Finite Γ' ∧ IsHeightGraph p Γ' ∧
      IsHeightGraph.HillDominated p Γ' ∧ Γ ≤ Γ' ∧ x ∈ graphFst Γ' := by
  have hU := (hΓ.hillDominated_iff hB hA).1 hH
  obtain ⟨Γ', hf, hΓ', hle, hx⟩ := hΓ.exists_extend_of_nsmul_mem hB hA hU hpx
  exact ⟨Γ', hf, hΓ', (hΓ'.hillDominated_iff hB hA).2 hU, hle, hx⟩

/-- **Forth, Hill domination preserved**: every `x ∈ B` enters the domain of a finite
Hill-dominated height graph extending `Γ` (iterating the one-step extension along
`x, p x, p² x, …`, `IsHeightGraph.exists_extend`). -/
theorem IsHeightGraph.exists_extend_of_hillDominated (hB : IsReduced p B) (hA : IsReduced p A)
    {Γ : AddSubgroup (B × A)} [Finite Γ] (hΓ : IsHeightGraph p Γ)
    (hH : IsHeightGraph.HillDominated p Γ) (x : B) :
    ∃ Γ' : AddSubgroup (B × A), Finite Γ' ∧ IsHeightGraph p Γ' ∧
      IsHeightGraph.HillDominated p Γ' ∧ Γ ≤ Γ' ∧ ∃ y : A, (x, y) ∈ Γ' := by
  have hU := (hΓ.hillDominated_iff hB hA).1 hH
  obtain ⟨Γ', hf, hΓ', hle, hx⟩ := hΓ.exists_extend hB hA hU x
  exact ⟨Γ', hf, hΓ', (hΓ'.hillDominated_iff hB hA).2 hU, hle, hx⟩

end Graph

/-! ### Forth only: the union of a chain -/

section Forth

variable {B A : Type*} [AddCommGroup B] [AddCommGroup A]

/-- **Forth-only union** (pure group theory; the forth half of `exists_addEquiv_of_backForth`).
In a countable group `B`, let `S` be a property of subgroups of `B × A` whose members are graphs
(`z.1 = 0 ↔ z.2 = 0`) and which can be extended to cover any given first coordinate. Then every
`Γ₀` with `S Γ₀` lies in the graph of an injective homomorphism `Ψ : B →+ A`, and every pair
`(x, Ψ x)` lies in some `Γ` with `S Γ`. -/
theorem exists_addMonoidHom_of_forth [Countable B]
    (S : AddSubgroup (B × A) → Prop) (hS : ∀ Γ, S Γ → ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0)
    (forth : ∀ Γ, S Γ → ∀ x : B, ∃ Γ', S Γ' ∧ Γ ≤ Γ' ∧ ∃ y : A, (x, y) ∈ Γ')
    {Γ₀ : AddSubgroup (B × A)} (h₀ : S Γ₀) :
    ∃ Ψ : B →+ A, Function.Injective Ψ ∧ (∀ z ∈ Γ₀, Ψ z.1 = z.2) ∧
      ∀ x : B, ∃ Γ, S Γ ∧ (x, Ψ x) ∈ Γ := by
  obtain ⟨eB, heB⟩ := exists_surjective_nat B
  have step : ∀ (n : ℕ) (Γ : {Γ // S Γ}), ∃ Γ' : {Γ // S Γ}, Γ.1 ≤ Γ'.1 ∧
      ∃ y, (eB n, y) ∈ Γ'.1 := fun n Γ => by
    obtain ⟨Γ₁, h₁, hle₁, hy⟩ := forth Γ.1 Γ.2 (eB n)
    exact ⟨⟨Γ₁, h₁⟩, hle₁, hy⟩
  choose next hle hfst using step
  let c : ℕ → {Γ // S Γ} := fun n => Nat.rec ⟨Γ₀, h₀⟩ (fun k Γ => next k Γ) n
  have hmono : Monotone fun n => (c n).1 := monotone_nat_of_le_succ fun n => hle n (c n)
  set U := ⨆ n, (c n).1 with hU
  have hmem : ∀ z, z ∈ U ↔ ∃ n, z ∈ (c n).1 := fun z =>
    AddSubgroup.mem_iSup_of_directed hmono.directed_le
  have hU0 : ∀ z ∈ U, z.1 = 0 ↔ z.2 = 0 := fun z hz => by
    obtain ⟨n, hn⟩ := (hmem z).1 hz
    exact hS _ (c n).2 z hn
  let f₁ : U →+ B := (AddMonoidHom.fst B A).comp U.subtype
  let f₂ : U →+ A := (AddMonoidHom.snd B A).comp U.subtype
  have hf₁ : Function.Bijective f₁ := by
    refine ⟨(injective_iff_map_eq_zero f₁).2 fun z hz => ?_, fun x => ?_⟩
    · exact Subtype.ext (Prod.ext hz ((hU0 z z.2).1 hz))
    · obtain ⟨n, rfl⟩ := heB x
      obtain ⟨y, hy⟩ := hfst n (c n)
      exact ⟨⟨_, (hmem _).2 ⟨n + 1, hy⟩⟩, rfl⟩
  have hf₂ : Function.Injective f₂ :=
    (injective_iff_map_eq_zero f₂).2 fun z hz =>
      Subtype.ext (Prod.ext ((hU0 z z.2).2 hz) hz)
  let e₁ := AddEquiv.ofBijective f₁ hf₁
  have he₁ : ∀ x : B, ((e₁.symm x : U) : B × A).1 = x := fun x => e₁.apply_symm_apply x
  refine ⟨f₂.comp e₁.symm.toAddMonoidHom, hf₂.comp e₁.symm.injective, fun z hz => ?_,
    fun x => ?_⟩
  · have hzU : z ∈ U := (hmem z).2 ⟨0, hz⟩
    have h1 : e₁.symm z.1 = ⟨z, hzU⟩ := e₁.symm_apply_eq.2 rfl
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, h1]
    rfl
  · obtain ⟨n, hn⟩ := (hmem _).1 (e₁.symm x).2
    refine ⟨(c n).1, (c n).2, ?_⟩
    convert hn using 1
    exact Prod.ext (he₁ x).symm rfl

end Forth

/-! ### The target -/

namespace Classical

/-- **`Targets.FuchsLemma39` holds** ([F] Ch. 11, Lemma 4.5; [M, Lemma 3.9]): for
countable reduced `p`-groups `A`, `B`, a finite `F ≤ B` and a height-preserving `g : F ≃+ E`
with Hill domination at every `β`, `g` extends to a height-preserving embedding `B → A`.
(Countability of `A` is not used.) -/
theorem fuchsLemma39 (p : ℕ) [Fact p.Prime] : Targets.FuchsLemma39.{u} p := by
  intro A B _ _ _ _ _ _ hA hB F E hF g hg hH
  have hU : ∀ β : Ordinal.{u}, ulmDim p B β ≤ ulmDim p A β := ulmDim_le_of_hillDim_le g hg hH
  -- the graph of `g`
  let φ : F →+ B × A := F.subtype.prod (E.subtype.comp g.toAddMonoidHom)
  have hΓ₀f : Finite φ.range := Set.finite_range φ |>.to_subtype
  have hΓ₀ : IsHeightGraph p φ.range := by
    rintro _ ⟨x, rfl⟩
    exact (hg x).symm
  obtain ⟨Ψ, hinj, hext, hht⟩ :=
    exists_addMonoidHom_of_forth (fun Γ => Finite Γ ∧ IsHeightGraph p Γ)
      (fun _ h z hz => h.2.fst_eq_zero_iff hB hA hz)
      (fun _ h x => by
        have := h.1
        obtain ⟨Γ', h1, h2, h3, h4⟩ := h.2.exists_extend hB hA hU x
        exact ⟨Γ', ⟨h1, h2⟩, h3, h4⟩)
      (⟨hΓ₀f, hΓ₀⟩ : Finite φ.range ∧ IsHeightGraph p φ.range)
  refine ⟨Ψ, hinj, fun x => hext (φ x) ⟨x, rfl⟩, fun x => ?_⟩
  obtain ⟨Γ, ⟨-, hΓ⟩, hxΓ⟩ := hht x
  exact (hΓ _ hxΓ).symm

end Classical

end AbelianPGroups
