/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite structures collapse at level 2

For structures `M`, `N` in any language `L`, tuples `a : Fin n → M`, `b : Fin n → N`, and the
library's relation `L.BF γ a b` (`(M, a) ≤_γ (N, b)`: challenges played in `N`, on the right,
answered in `M`, on the left):

* **level 1, one side finite.** If `(M, a) ≤_1 (N, b)` and `N` is finite, there is an embedding
  `g : N ↪[L] M` with `g ∘ b = a` (`exists_embedding_of_bf_one`). If instead `M` is finite, then
  `N` is finite and `|N| ≤ |M|` (`finite_and_card_le_of_bf_one`), so again `N` embeds in `M`.
* **level 1 plus a cardinality condition.** If `(M, a) ≤_1 (N, b)`, `M` is finite and
  `|M| ≤ |N|`, then there is an isomorphism `g : N ≃[L] M` with `g ∘ b = a`
  (`exists_equiv_of_bf_one_of_card_le`); the same with `N` finite and `#M ≤ #N`
  (`exists_equiv_of_bf_one_of_mk_le`).
* **level 1 both ways.** If `(M, a) ≤_1 (N, b)` and `(N, b) ≤_1 (M, a)`, and `M` or `N` is finite,
  then `(N, b) ≅ (M, a)` (`exists_equiv_of_bf_one_of_bf_one`).
* **level 2.** If `(M, a) ≤_2 (N, b)` and `M` or `N` is finite, then `(N, b) ≅ (M, a)`
  (`exists_equiv_of_bf_two_of_finite_right`, `exists_equiv_of_bf_two_of_finite_left`), since
  `≤_2` gives `≤_1` in both orientations.
* **level 1 is not enough.** In the empty language, `(Bool, ∅) ≤_1 (Unit, ∅)` but `Bool ≇ Unit`
  (`example_bf_one_not_equiv`).

All statements are for tuples; the empty tuple is the case `n = 0`.
-/

universe u v w

namespace FirstOrder

namespace Language

namespace FiniteCollapse

variable {L : Language.{u, v}}

section General

variable {M N : Type w} [L.Structure M] [L.Structure N]

/-- An atomic-type match `u ↦ v` with `u` onto `N` gives an embedding `N ↪[L] M` sending `u` to
`v`. -/
theorem exists_embedding_of_sameAtomicType {k : ℕ} {u : Fin k → N} {v : Fin k → M}
    (h : L.SameAtomicType u v) (hu : Function.Surjective u) :
    ∃ g : N ↪[L] M, ⇑g ∘ u = v := by
  classical
  set s := Function.surjInv hu with hs
  have hus : ∀ y, u (s y) = y := Function.surjInv_eq hu
  -- `g y = v (s y)`; on the tuple, `g (u i) = v i`.
  have inj : Function.Injective (fun y => v (s y)) := by
    intro y y' hyy'
    have := (h.eq_iff (s y) (s y')).2 hyy'
    rwa [hus, hus] at this
  refine ⟨{ toFun := fun y => v (s y), inj' := inj, map_fun' := ?_, map_rel' := ?_ }, ?_⟩
  · intro l f x
    have := (h.1 (Term.func f (fun i => Term.var (s (x i)))) (Term.var (s (Structure.funMap f x)))).1
      (by simp only [Term.realize_func, Term.realize_var, hus])
    simp only [Term.realize_func, Term.realize_var] at this
    exact this.symm
  · intro l R x
    have := h.2 R (fun i => Term.var (s (x i)))
    simp only [Term.realize_var, hus] at this
    exact this.symm
  · exact funext fun i => (h.eq_iff (s (u i)) i).1 (hus (u i))

/-- Challenges of distinct elements are answered by distinct elements, at level `1`. -/
theorem exists_injective_answer {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.BF 1 a b)
    {m : ℕ} {d : Fin m → N} (hd : Function.Injective d) :
    ∃ c : Fin m → M, Function.Injective c := by
  obtain ⟨c, hc⟩ := h.exists_answer zero_lt_one d
  refine ⟨c, fun i j hij => ?_⟩
  have := (hc.sameAtomicType.eq_iff (Fin.natAdd n i) (Fin.natAdd n j)).2
    (by simpa only [Fin.append_right] using hij)
  exact hd (by simpa only [Fin.append_right] using this)

/-- **Level 1, challenge side finite.** If `(M, a) ≤_1 (N, b)` and `N` is finite, then `N` embeds
in `M` by a map sending `b` to `a`. -/
theorem exists_embedding_of_bf_one [Finite N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BF 1 a b) : ∃ g : N ↪[L] M, ⇑g ∘ b = a := by
  set e : Fin (Nat.card N) → N := ⇑(Finite.equivFin N).symm with he
  obtain ⟨c, hc⟩ := h.exists_answer zero_lt_one e
  have hs : Function.Surjective (Fin.append b e) := by
    intro y
    refine ⟨Fin.natAdd n ((Finite.equivFin N) y), ?_⟩
    simp [he]
  obtain ⟨g, hg⟩ := exists_embedding_of_sameAtomicType hc.sameAtomicType hs
  refine ⟨g, ?_⟩
  funext i
  have := congrFun hg (Fin.castAdd _ i)
  simpa only [Function.comp_apply, Fin.append_left] using this

/-- **Level 1, answer side finite.** If `(M, a) ≤_1 (N, b)` and `M` is finite, then `N` is finite
and `|N| ≤ |M|`. -/
theorem finite_and_card_le_of_bf_one [Finite M] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BF 1 a b) : Finite N ∧ Nat.card N ≤ Nat.card M := by
  have hN : Finite N := by
    by_contra hfin
    have : Infinite N := not_finite_iff_infinite.1 hfin
    let d : Fin (Nat.card M + 1) → N := fun i => Infinite.natEmbedding N i
    have hd : Function.Injective d := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding N).injective hij)
    obtain ⟨c, hc⟩ := exists_injective_answer h hd
    have := Nat.card_le_card_of_injective c hc
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  refine ⟨hN, ?_⟩
  obtain ⟨c, hc⟩ := exists_injective_answer h (Finite.equivFin N).symm.injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Nat.card_le_card_of_injective c hc

/-- **Level 1 plus a cardinality condition.** If `(M, a) ≤_1 (N, b)`, `M` is finite and
`|M| ≤ |N|`, then `(N, b) ≅ (M, a)`. -/
theorem exists_equiv_of_bf_one_of_card_le [Finite M] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BF 1 a b) (hcard : Nat.card M ≤ Nat.card N) : ∃ g : N ≃[L] M, ⇑g ∘ b = a := by
  have := (finite_and_card_le_of_bf_one h).1
  obtain ⟨g, hg⟩ := exists_embedding_of_bf_one h
  have hbij : Function.Bijective g := g.injective.bijective_of_nat_card_le hcard
  exact ⟨{ toEquiv := Equiv.ofBijective g hbij, map_fun' := g.map_fun, map_rel' := g.map_rel }, hg⟩

/-- The same with the finiteness on the challenge side and cardinals: `N` finite and `#M ≤ #N`. -/
theorem exists_equiv_of_bf_one_of_mk_le [Finite N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BF 1 a b) (hcard : Cardinal.mk M ≤ Cardinal.mk N) : ∃ g : N ≃[L] M, ⇑g ∘ b = a := by
  have hM : Finite M := Cardinal.lt_aleph0_iff_finite.1
    (hcard.trans_lt (Cardinal.lt_aleph0_iff_finite.2 inferInstance))
  refine exists_equiv_of_bf_one_of_card_le h ?_
  rw [Nat.card, Nat.card]
  exact Cardinal.toNat_le_toNat hcard (Cardinal.lt_aleph0_iff_finite.2 inferInstance)

/-- **Level 1 both ways.** If `(M, a) ≤_1 (N, b)` and `(N, b) ≤_1 (M, a)` and `N` is finite, then
`(N, b) ≅ (M, a)`. -/
theorem exists_equiv_of_bf_one_of_bf_one_of_finite_right [Finite N] {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : L.BF 1 a b) (h' : L.BF 1 b a) : ∃ g : N ≃[L] M, ⇑g ∘ b = a := by
  obtain ⟨hM, hcard⟩ := finite_and_card_le_of_bf_one h'
  exact exists_equiv_of_bf_one_of_card_le h hcard

/-- **Level 1 both ways**, with either side finite. -/
theorem exists_equiv_of_bf_one_of_bf_one (hfin : Finite M ∨ Finite N) {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : L.BF 1 a b) (h' : L.BF 1 b a) : ∃ g : N ≃[L] M, ⇑g ∘ b = a := by
  have : Finite N := hfin.elim (fun _ => (finite_and_card_le_of_bf_one h).1) id
  exact exists_equiv_of_bf_one_of_bf_one_of_finite_right h h'

/-- **Level 2, `N` (challenge side) finite.** If `(M, a) ≤_2 (N, b)` and `N` is finite, then
`(N, b) ≅ (M, a)`. -/
theorem exists_equiv_of_bf_two_of_finite_right [Finite N] {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : L.BF 2 a b) : ∃ g : N ≃[L] M, ⇑g ∘ b = a :=
  exists_equiv_of_bf_one_of_bf_one (Or.inr inferInstance) (h.mono one_le_two)
    (h.swap_of_lt one_lt_two)

/-- **Level 2, `M` (answer side) finite.** If `(M, a) ≤_2 (N, b)` and `M` is finite, then
`(N, b) ≅ (M, a)`. -/
theorem exists_equiv_of_bf_two_of_finite_left [Finite M] {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : L.BF 2 a b) : ∃ g : N ≃[L] M, ⇑g ∘ b = a :=
  exists_equiv_of_bf_one_of_bf_one (Or.inl inferInstance) (h.mono one_le_two)
    (h.swap_of_lt one_lt_two)

/-- **Every level `γ ≥ 2`**, either side finite. -/
theorem exists_equiv_of_two_le (hfin : Finite M ∨ Finite N) {γ : Ordinal.{w}} (hγ : 2 ≤ γ)
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.BF γ a b) : ∃ g : N ≃[L] M, ⇑g ∘ b = a :=
  exists_equiv_of_bf_one_of_bf_one hfin (h.mono (one_le_two.trans hγ))
    (h.swap_of_lt (one_lt_two.trans_le hγ))

end General

/-! ### Level 1 is not enough -/

section Example

attribute [local instance] Language.emptyStructure

/-- In the empty language, every term over `Fin k` is a variable, so the atomic type of a tuple is
its equality pattern. -/
theorem sameAtomicType_empty_iff {M N : Type*} {k : ℕ} (u : Fin k → M) (v : Fin k → N) :
    Language.empty.SameAtomicType u v ↔ ∀ i j, u i = u j ↔ v i = v j := by
  refine ⟨fun h => h.eq_iff, fun h => ⟨fun t₁ t₂ => ?_, fun R _ => R.elim⟩⟩
  cases t₁ with
  | func f _ => exact f.elim
  | var i =>
    cases t₂ with
    | func f _ => exact f.elim
    | var j => simpa only [Term.realize_var] using h i j

/-- **Level 1 does not give an isomorphism.** In the empty language, `(Bool, ∅) ≤_1 (Unit, ∅)`
(every challenge in `Unit` is answered in `Bool` by a constant tuple), yet `Bool` and `Unit` are
not isomorphic. Both structures are finite. -/
theorem example_bf_one_not_equiv :
    Language.empty.BF (1 : Ordinal.{0}) (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Unit) ∧
      IsEmpty (Unit ≃[Language.empty] Bool) := by
  refine ⟨?_, ⟨fun g => ?_⟩⟩
  · rw [show (1 : Ordinal.{0}) = 0 + 1 by simp, bf_add_one_iff]
    refine ⟨(sameAtomicType_empty_iff _ _).2 fun i => i.elim0, fun m d => ⟨fun _ => false, ?_⟩⟩
    rw [bf_zero_iff, sameAtomicType_empty_iff]
    intro i j
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) j
    simp only [Fin.append_right]
  · have := Fintype.card_congr g.toEquiv
    simp at this

/-- Consistent with the level-2 theorem: `(Bool, ∅) ≤_2 (Unit, ∅)` fails. -/
theorem example_not_bf_two :
    ¬ Language.empty.BF (2 : Ordinal.{0}) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → Unit) := fun h =>
  (example_bf_one_not_equiv.2).false (exists_equiv_of_bf_two_of_finite_right h).choose

end Example

end FiniteCollapse

end Language

end FirstOrder
