/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.Rado

/-!
# Transversal domination for vector spaces

The common form of the odd clause, vector-space case.

Two vector spaces `VA`, `VB` over one division ring `K`, a type of labels `Λ`, and request sets
`DA : Λ → Set VA`, `DB : Λ → Set VB`. A *demand* is a finite list `d : Fin n → Λ` of labels; a
space *meets* it (`Meets K D d`) if there are linearly independent `f i ∈ D (d i)`. The *supply*
of a finite set of labels `S` is `rank span (⋃_{λ ∈ S} D λ)`, a cardinal (`supply K D S`).

## Main results
* `meets_imp_iff` (vector spaces): every demand met by `B` is met by `A` iff for every finite
  `S ⊆ Λ` and every natural number `k`, `k ≤ supply DB S → k ≤ supply DA S`. This is the exact
  form when ranks may be infinite: a finite demand only sees supplies truncated at `ℵ₀`, so
  `supply DB S = ℵ₁`, `supply DA S = ℵ₀` is allowed.
* `meets_imp_of_supply_le`: the plain cardinal inequality `supply DB S ≤ supply DA S` (lifted to a
  common universe) for every finite `S` is sufficient.
* `meets_imp_iff_of_antitone`: if `Λ` is linearly ordered and both families are antitone
  (`λ ≤ μ → D μ ⊆ D λ`), the condition reduces to singletons:
  `k ≤ rank span (DB λ) → k ≤ rank span (DA λ)` for every label `λ` and every `k : ℕ`.
* `biUnion_eq_of_antitone`, `supply_eq_of_antitone`: under that hypothesis
  `⋃_{λ∈S} D λ = D (min S)` and `supply D S = supply D {min S}` for nonempty `S`.

Both directions of `meets_imp_iff` come from `Rado.rado_iff`
(`AbelianPGroups/Classical/Rado.lean`): (⇐) applies Rado's condition for `B` to the subfamily
`t` and passes through the label set `t.image d`; (⇒) picks `k` independent vectors of
`⋃_{λ∈S} DB λ`, labels each by some `λ ∈ S`, and reads the answer of `A` inside the span of
`⋃_{λ∈S} DA λ`.
-/

noncomputable section

open Set Submodule Cardinal

universe u v v' w

namespace AbelianPGroups.Wider.TransversalDomination

open AbelianPGroups.Classical.Rado

variable {K : Type u} [DivisionRing K] {Λ : Type w}

section Defs

variable {V : Type v} [AddCommGroup V] [Module K V]

variable (K) in
/-- The space meets the demand `d`: linearly independent representatives `f i ∈ D (d i)`. -/
def Meets (D : Λ → Set V) {n : ℕ} (d : Fin n → Λ) : Prop :=
  ∃ f : Fin n → V, (∀ i, f i ∈ D (d i)) ∧ LinearIndependent K f

variable (K) in
/-- The supply of a finite set of labels: `rank span (⋃_{λ ∈ S} D λ)`, a cardinal. -/
def supply (D : Λ → Set V) (S : Finset Λ) : Cardinal.{v} :=
  Module.rank K (span K (⋃ l ∈ S, D l))

omit [AddCommGroup V] in
/-- The union over a singleton set of labels. -/
theorem biUnion_singleton (D : Λ → Set V) (l : Λ) : (⋃ m ∈ ({l} : Finset Λ), D m) = D l :=
  Finset.set_biUnion_singleton l D

omit [AddCommGroup V] in
/-- The union over the empty set of labels. -/
theorem biUnion_empty (D : Λ → Set V) : (⋃ m ∈ (∅ : Finset Λ), D m) = ∅ := by
  simp

/-- The supply of one label is `rank span (D λ)`. -/
theorem supply_singleton (D : Λ → Set V) (l : Λ) :
    supply K D {l} = Module.rank K (span K (D l)) := by
  rw [supply, biUnion_singleton]

/-- The supply of no labels is `0`. -/
theorem supply_empty (D : Λ → Set V) : supply K D ∅ = 0 := by
  rw [supply, biUnion_empty, span_empty, rank_bot]

omit [AddCommGroup V] in
/-- Reindexing a union along a demand: `⋃_{i ∈ t} D (d i) = ⋃_{λ ∈ d '' t} D λ`. -/
theorem biUnion_comp_eq [DecidableEq Λ] (D : Λ → Set V) {n : ℕ} (d : Fin n → Λ)
    (t : Finset (Fin n)) : (⋃ i ∈ t, D (d i)) = ⋃ l ∈ t.image d, D l :=
  Finset.set_biUnion_finset_image.symm

/-- Rado's theorem in the language of demands. -/
theorem meets_iff (D : Λ → Set V) {n : ℕ} (d : Fin n → Λ) :
    Meets K D d ↔ ∀ t : Finset (Fin n),
      (t.card : Cardinal.{v}) ≤ Module.rank K (span K (⋃ i ∈ t, D (d i))) :=
  rado_iff (K := K) (fun i ↦ D (d i))

/-- If `D` meets a demand all of whose labels lie in `S`, its length is at most the supply of
`S`. -/
theorem le_supply_of_meets (D : Λ → Set V) {n : ℕ} {d : Fin n → Λ} {S : Finset Λ}
    (hdS : ∀ i, d i ∈ S) (h : Meets K D d) : (n : Cardinal.{v}) ≤ supply K D S := by
  obtain ⟨f, hf, hfli⟩ := h
  let g : Fin n → span K (⋃ l ∈ S, D l) := fun i ↦
    ⟨f i, subset_span (Set.mem_biUnion (hdS i) (hf i))⟩
  have hg : LinearIndependent K g :=
    LinearIndependent.of_comp (span K (⋃ l ∈ S, D l)).subtype hfli
  simpa [supply] using hg.cardinal_lift_le_rank

end Defs

section Main

variable {VA : Type v} [AddCommGroup VA] [Module K VA]
variable {VB : Type v'} [AddCommGroup VB] [Module K VB]

/-- **Transversal domination (vector spaces).** Every finite demand met by `B` with
linearly independent representatives is met by `A` iff for every finite set of labels `S`, the
supply of `S` in `A` is at least the supply in `B` *as seen by finite demands*: every natural
number below the `B`-supply is below the `A`-supply. -/
theorem meets_imp_iff (DA : Λ → Set VA) (DB : Λ → Set VB) :
    (∀ (n : ℕ) (d : Fin n → Λ), Meets K DB d → Meets K DA d) ↔
      ∀ (S : Finset Λ) (k : ℕ), (k : Cardinal.{v'}) ≤ supply K DB S →
        (k : Cardinal.{v}) ≤ supply K DA S := by
  classical
  constructor
  · intro h S k hk
    obtain ⟨A, hAsub, -, hAli, hAcard⟩ := exists_finite_linearIndepOn_of_le_rank (K := K) hk
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 hAcard
    let y : Fin k → VB := fun i ↦ (e.symm i : VB)
    have hlab : ∀ i, ∃ l ∈ S, y i ∈ DB l := fun i => by simpa using hAsub (e.symm i).2
    choose d hdS hdD using hlab
    have hyli : LinearIndependent K y :=
      (LinearIndepOn.linearIndependent hAli).comp e.symm e.symm.injective
    exact le_supply_of_meets DA hdS (h k d ⟨y, hdD, hyli⟩)
  · intro h n d hB
    rw [meets_iff] at hB ⊢
    intro t
    have hBt := hB t
    rw [biUnion_comp_eq] at hBt ⊢
    exact h (t.image d) t.card hBt

/-- **Sufficiency of the plain cardinal inequality.** If `supply DB S ≤ supply DA S` for every
finite `S` (in a common universe), every demand met by `B` is met by `A`. The converse fails in
general only through infinite ranks (`meets_imp_iff` gives the exact condition). -/
theorem meets_imp_of_supply_le (DA : Λ → Set VA) (DB : Λ → Set VB)
    (h : ∀ S : Finset Λ,
      Cardinal.lift.{v} (supply K DB S) ≤ Cardinal.lift.{v'} (supply K DA S)) :
    ∀ (n : ℕ) (d : Fin n → Λ), Meets K DB d → Meets K DA d := by
  refine (meets_imp_iff DA DB).2 fun S k hk ↦ ?_
  exact Cardinal.nat_le_lift_iff.1 ((Cardinal.nat_le_lift_iff.2 hk).trans (h S))

/-- Finite supplies: when the `B`-supply of `S` is finite, the condition at `S` is the plain
inequality `supply DB S ≤ supply DA S` (after lifting). -/
theorem cond_iff_of_lt_aleph0 (DA : Λ → Set VA) (DB : Λ → Set VB) (S : Finset Λ)
    (hfin : supply K DB S < Cardinal.aleph0) :
    (∀ k : ℕ, (k : Cardinal.{v'}) ≤ supply K DB S → (k : Cardinal.{v}) ≤ supply K DA S) ↔
      Cardinal.lift.{v} (supply K DB S) ≤ Cardinal.lift.{v'} (supply K DA S) := by
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hm, Cardinal.lift_natCast, Cardinal.nat_le_lift_iff]
  exact ⟨fun h => h m le_rfl, fun h k hk => (Nat.cast_le.2 (Nat.cast_le.1 hk)).trans h⟩

end Main

section Antitone

variable [LinearOrder Λ]

/-- For an antitone family (`λ ≤ μ → D μ ⊆ D λ`) the union over a nonempty finite `S` is the set
at the least label of `S`. -/
theorem biUnion_eq_of_antitone {V : Type v} (D : Λ → Set V)
    (hD : ∀ l m : Λ, l ≤ m → D m ⊆ D l) {S : Finset Λ} (hS : S.Nonempty) :
    (⋃ l ∈ S, D l) = D (S.min' hS) :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun l hl => hD _ _ (S.min'_le l hl))
    (Finset.subset_set_biUnion_of_mem (S.min'_mem hS))

/-- For an antitone family, `supply D S = supply D {min S}`. -/
theorem supply_eq_of_antitone {V : Type v} [AddCommGroup V] [Module K V] (D : Λ → Set V)
    (hD : ∀ l m : Λ, l ≤ m → D m ⊆ D l) {S : Finset Λ} (hS : S.Nonempty) :
    supply K D S = supply K D {S.min' hS} := by
  rw [supply_singleton, supply, biUnion_eq_of_antitone D hD hS]

variable {VA : Type v} [AddCommGroup VA] [Module K VA]
variable {VB : Type v'} [AddCommGroup VB] [Module K VB]

/-- **Nested case.** If both request families are antitone along the linear order of
`Λ`, every demand met by `B` is met by `A` iff for every single label `λ`, every natural number
below `rank span (DB λ)` is below `rank span (DA λ)`: one inequality per label. -/
theorem meets_imp_iff_of_antitone (DA : Λ → Set VA) (DB : Λ → Set VB)
    (hA : ∀ l m : Λ, l ≤ m → DA m ⊆ DA l) (hB : ∀ l m : Λ, l ≤ m → DB m ⊆ DB l) :
    (∀ (n : ℕ) (d : Fin n → Λ), Meets K DB d → Meets K DA d) ↔
      ∀ (l : Λ) (k : ℕ), (k : Cardinal.{v'}) ≤ Module.rank K (span K (DB l)) →
        (k : Cardinal.{v}) ≤ Module.rank K (span K (DA l)) := by
  rw [meets_imp_iff]
  constructor
  · intro h l k hk
    simpa only [supply_singleton] using h {l} k (by rwa [supply_singleton])
  · intro h S k hk
    by_cases hS : S.Nonempty
    · rw [supply_eq_of_antitone DB hB hS, supply_singleton] at hk
      rw [supply_eq_of_antitone DA hA hS, supply_singleton]
      exact h _ k hk
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hS
      rw [supply_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hk
      simp [hk]

/-- Totally ordered heights, the case of Theorem W's odd clause: with
`D λ = {elements of height ≥ λ}`-type families the condition is one inequality per label; in
particular, the plain inequalities `rank span (DB λ) ≤ rank span (DA λ)` (lifted) suffice. -/
theorem meets_imp_of_antitone_rank_le (DA : Λ → Set VA) (DB : Λ → Set VB)
    (hA : ∀ l m : Λ, l ≤ m → DA m ⊆ DA l) (hB : ∀ l m : Λ, l ≤ m → DB m ⊆ DB l)
    (h : ∀ l : Λ, Cardinal.lift.{v} (Module.rank K (span K (DB l))) ≤
      Cardinal.lift.{v'} (Module.rank K (span K (DA l)))) :
    ∀ (n : ℕ) (d : Fin n → Λ), Meets K DB d → Meets K DA d := by
  refine (meets_imp_iff_of_antitone DA DB hA hB).2 fun l k hk ↦ ?_
  exact Cardinal.nat_le_lift_iff.1 ((Cardinal.nat_le_lift_iff.2 hk).trans (h l))

end Antitone

section Sanity

/-! ### Sanity: length-one demands see less than tuples

Labels `Fin 2`, every request set the whole space. The line `K` meets every length-one demand,
as does the plane `K × K`; the plane meets the demand `(0, 1)` and the line does not. So
"every length-one demand met by `B` is met by `A`" holds for `A = K`, `B = K × K`, while the full
condition of `meets_imp_iff` fails (at `S = {0, 1}`: supply `2` in `B`, `1` in `A`). -/

variable (K)

theorem line_meets_length_one (d : Fin 1 → Fin 2) :
    Meets K (fun _ : Fin 2 ↦ (Set.univ : Set K)) d :=
  ⟨fun _ ↦ 1, fun _ ↦ trivial, linearIndependent_unique_iff.2 one_ne_zero⟩

theorem plane_meets_pair :
    Meets K (fun _ : Fin 2 ↦ (Set.univ : Set (K × K))) (id : Fin 2 → Fin 2) := by
  refine ⟨![(1, 0), (0, 1)], fun _ ↦ trivial, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simpa using hst

theorem line_not_meets_pair :
    ¬ Meets K (fun _ : Fin 2 ↦ (Set.univ : Set K)) (id : Fin 2 → Fin 2) := by
  rintro ⟨f, -, hf⟩
  have := hf.fintype_card_le_finrank
  simp at this

end Sanity

end AbelianPGroups.Wider.TransversalDomination
