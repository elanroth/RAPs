/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Level 1 of the back-and-forth relations between equivalence structures

An equivalence structure is a structure in the language `equivLang` with one binary relation
symbol, interpreted as an equivalence relation. For such `M`, `N` and the library's relation
`equivLang.BF γ a b` (`(M, a) ≤_γ (N, b)`: challenges played in `N`, answered in `M`), we prove,
for empty tuples and level 1:

  `(M, ∅) ≤₁ (N, ∅)`  iff  for every `k : ℕ`, `classCount N k ≤ classCount M k`,

where `classCount X k` is the number (in `ℕ∞`, so every infinite number is `⊤ = ℵ₀`) of
equivalence classes of `X` with at least `k` elements. So `≤₁` is a one-sided comparison of the
function `k ↦ #(classes of size ≥ k)`, in the library's orientation: a `Σ₁` fact "there are
`j` distinct classes with at least `k` elements each" true in `N` passes to `M`.

The route: `≤₁` with empty tuples is "every finite tuple of `N` has a tuple of `M` with the same
atomic type" (`bf_one_elim0_iff_tupEmb`), equivalently "every finite subset of `N` embeds into `M`"
(`tupEmb_iff_setEmb`); and that is the class-count condition (`setEmb_iff_classCount_le`). The
sufficiency uses a greedy matching (`greedy_match`): give the largest part of the finite subset a
class of `M` at least as large, and recurse. This is the Hall (marriage) condition for nested
neighbourhoods, which is why counting alone suffices at level 1.

## Main results
* `sameAtomicType_iff` : atomic types in `equivLang` are equality pattern plus relation pattern
* `bf_one_elim0_iff_tupEmb`, `tupEmb_iff_setEmb`
* `greedy_match` : the matching lemma
* `setEmb_iff_classCount_le`
* **`bf_one_iff_classCount_le`** : the level-1 theorem for empty tuples

Not proved here: tuples, and levels `≥ 2`.
-/

universe w

namespace FirstOrder

namespace Language

namespace WiderEquivStructures

open Set

/-- The single binary relation symbol. -/
inductive EqvSymb : ℕ → Type
  | r : EqvSymb 2

/-- The language of equivalence structures: one binary relation, no function symbols. -/
def equivLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := EqvSymb

/-- The interpreted relation. -/
def rel {M : Type*} [equivLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := equivLang) EqvSymb.r ![x, y]

section Atomic

variable {M N : Type*} [equivLang.Structure M] [equivLang.Structure N]

theorem term_eq_var {α : Type*} (t : equivLang.Term α) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact (f : Empty).elim

/-- In `equivLang` the atomic type of a tuple is its equality pattern together with its
relation pattern. -/
theorem sameAtomicType_iff {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    equivLang.SameAtomicType a b ↔
      ∀ i j, (a i = a j ↔ b i = b j) ∧ (rel (a i) (a j) ↔ rel (b i) (b j)) := by
  simp only [rel]
  constructor
  · intro h i j
    refine ⟨h.eq_iff i j, ?_⟩
    convert h.2 (l := 2) EqvSymb.r ![Term.var i, Term.var j] using 2 <;>
      funext k <;> fin_cases k <;> rfl
  · intro h
    refine ⟨fun t₁ t₂ => ?_, fun {l} R ts => ?_⟩
    · obtain ⟨i, rfl⟩ := term_eq_var t₁
      obtain ⟨j, rfl⟩ := term_eq_var t₂
      simpa only [Term.realize_var] using (h i j).1
    · cases R
      obtain ⟨i, hi⟩ := term_eq_var (ts 0)
      obtain ⟨j, hj⟩ := term_eq_var (ts 1)
      convert (h i j).2 using 2 <;> funext k <;> fin_cases k <;> simp [hi, hj]

end Atomic

section Emb

variable (M N : Type*) [equivLang.Structure M] [equivLang.Structure N]

/-- Every finite tuple of `N` has a tuple of `M` with the same atomic type. -/
def TupEmb : Prop :=
  ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M,
    ∀ i j, (c i = c j ↔ d i = d j) ∧ (rel (c i) (c j) ↔ rel (d i) (d j))

/-- Every finite nonempty subset of `N` embeds into `M` (an injective map on the subset that
preserves and reflects the relation). -/
def SetEmb : Prop :=
  ∀ S : Set N, S.Finite → S.Nonempty → ∃ g : N → M, InjOn g S ∧
    ∀ x ∈ S, ∀ y ∈ S, (rel (g x) (g y) ↔ rel x y)

variable {M N}

theorem tupEmb_iff_setEmb : TupEmb M N ↔ SetEmb M N := by
  constructor
  · intro h S hS hne
    obtain ⟨p, e, he⟩ := hS.fin_embedding
    obtain ⟨c, hc⟩ := h p e
    have : Nonempty (Fin p) := range_nonempty_iff_nonempty.1 (he ▸ hne : (range e).Nonempty)
    have hinv : ∀ x ∈ S, e (Function.invFun e x) = x := fun x hx =>
      Function.invFun_eq (by rw [← he] at hx; exact hx)
    refine ⟨c ∘ Function.invFun e, fun x hx y hy hxy => ?_, fun x hx y hy => ?_⟩
    · rw [← hinv x hx, ← hinv y hy]
      exact (hc _ _).1.1 hxy
    · change rel (c _) (c _) ↔ _
      rw [(hc _ _).2, hinv x hx, hinv y hy]
  · intro h m d
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Fin.elim0, fun i => i.elim0⟩
    obtain ⟨g, hinj, hg⟩ := h (range d) (finite_range d) ⟨d ⟨0, hm⟩, mem_range_self _⟩
    refine ⟨g ∘ d, fun i j => ⟨?_, ?_⟩⟩
    · exact ⟨fun hij => hinj (mem_range_self i) (mem_range_self j) hij,
        fun hij => by simp only [Function.comp_apply, hij]⟩
    · exact hg _ (mem_range_self i) _ (mem_range_self j)

end Emb

section Level1

variable {M N : Type w} [equivLang.Structure M] [equivLang.Structure N]

/-- **Level 1, empty tuples, first form.** `(M, ∅) ≤₁ (N, ∅)` iff every finite tuple of `N` has a
tuple of `M` with the same atomic type. -/
theorem bf_one_elim0_iff_tupEmb :
    equivLang.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      TupEmb M N := by
  constructor
  · intro h m d
    obtain ⟨c, hc⟩ := h.exists_answer (zero_lt_one' Ordinal.{w}) d
    have hp := sameAtomicType_iff.1 (bf_zero_iff.1 hc)
    refine ⟨c, fun i j => ?_⟩
    have := hp (Fin.natAdd 0 i) (Fin.natAdd 0 j)
    simp only [Fin.append_right] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · intro h
    rw [bf_iff]
    refine ⟨sameAtomicType_iff.2 fun i => i.elim0, fun γ' hγ' m d => ?_⟩
    obtain rfl : γ' = 0 := Order.lt_one_iff.1 hγ'
    obtain ⟨c, hc⟩ := h m d
    refine ⟨c, bf_zero_iff.2 (sameAtomicType_iff.2 fun i j => ?_)⟩
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) j
    simp only [Fin.append_right]
    exact ⟨(hc i j).1.symm, (hc i j).2.symm⟩

end Level1

section Greedy

/-- **Greedy matching.** Parts `P` with sizes `s`, candidate classes `Q` with sizes `t`. If for
every `k` the parts of size `≥ k` are no more than the candidates of size `≥ k`, then the parts
can be sent injectively to candidates at least as large. -/
theorem greedy_match {ι K : Type*} [Nonempty K] (s : ι → ℕ) (t : K → ℕ∞) :
    ∀ (n : ℕ) (P : Finset ι) (Q : Set K), P.card = n →
      (∀ k : ℕ, (((P.filter fun i => k ≤ s i).card : ℕ) : ℕ∞) ≤
        {D | D ∈ Q ∧ (k : ℕ∞) ≤ t D}.encard) →
      ∃ f : ι → K, InjOn f P ∧ ∀ i ∈ P, f i ∈ Q ∧ (s i : ℕ∞) ≤ t (f i) := by
  classical
  intro n
  induction n with
  | zero =>
    intro P Q hP _
    rw [Finset.card_eq_zero] at hP
    subst hP
    exact ⟨fun _ => Classical.arbitrary K, by simp, by simp⟩
  | succ n ih =>
    intro P Q hP hcount
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P s (Finset.card_pos.1 (by omega))
    have hmem0 : i0 ∈ P.filter fun i => s i0 ≤ s i := Finset.mem_filter.2 ⟨hi0, le_rfl⟩
    have hpos : (1 : ℕ∞) ≤ {D | D ∈ Q ∧ ((s i0 : ℕ) : ℕ∞) ≤ t D}.encard :=
      le_trans (by exact_mod_cast Finset.card_pos.2 ⟨i0, hmem0⟩) (hcount (s i0))
    obtain ⟨D0, hD0Q, hD0t⟩ := one_le_encard_iff_nonempty.1 hpos
    have hcard' : (P.erase i0).card = n := by
      rw [Finset.card_erase_of_mem hi0, hP]; rfl
    obtain ⟨f', hinj', hf'⟩ := ih (P.erase i0) (Q \ {D0}) hcard' (by
      intro k
      by_cases hk : k ≤ s i0
      · have hmem : i0 ∈ P.filter fun i => k ≤ s i := Finset.mem_filter.2 ⟨hi0, hk⟩
        have hD0 : D0 ∈ {D | D ∈ Q ∧ (k : ℕ∞) ≤ t D} :=
          ⟨hD0Q, le_trans (by exact_mod_cast hk) hD0t⟩
        have hset : {D | D ∈ Q \ {D0} ∧ (k : ℕ∞) ≤ t D} =
            {D | D ∈ Q ∧ (k : ℕ∞) ≤ t D} \ {D0} := by
          ext D
          simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
          tauto
        rw [Finset.filter_erase, hset]
        have h := hcount k
        rw [← Finset.card_erase_add_one hmem, ← encard_sdiff_singleton_add_one hD0] at h
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast h)
      · rw [Finset.filter_eq_empty_iff.2 fun i hi hki =>
          hk (hki.trans (hmax i (Finset.mem_of_mem_erase hi)))]
        simp)
    have heq : ∀ i ∈ P.erase i0, Function.update f' i0 D0 i = f' i := fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    refine ⟨Function.update f' i0 D0, ?_, fun i hi => ?_⟩
    · rw [← Finset.insert_erase hi0, Finset.coe_insert, Set.injOn_insert (by simp)]
      refine ⟨hinj'.congr fun i hi => (heq i hi).symm, ?_⟩
      rintro ⟨i, hi, he⟩
      rw [heq i hi, Function.update_self] at he
      exact (hf' i hi).1.2 he
    · by_cases h1 : i = i0
      · subst h1
        rw [Function.update_self]
        exact ⟨hD0Q, hD0t⟩
      · have hi' := Finset.mem_erase.2 ⟨h1, hi⟩
        rw [heq i hi']
        exact (hf' i hi').imp_left And.left

end Greedy

section Classes

variable {M : Type*} [equivLang.Structure M]

/-- The class of `x`. -/
def cls (x : M) : Set M := {y | rel x y}

/-- The set of classes. -/
def classes (M : Type*) [equivLang.Structure M] : Set (Set M) := range (cls (M := M))

/-- The number of classes with at least `k` elements, in `ℕ∞`. -/
noncomputable def classCount (M : Type*) [equivLang.Structure M] (k : ℕ) : ℕ∞ :=
  {C | C ∈ classes M ∧ (k : ℕ∞) ≤ C.encard}.encard

variable (hM : Equivalence (rel (M := M)))
include hM

theorem mem_cls_self (x : M) : x ∈ cls x := hM.refl x

theorem cls_eq_iff {x y : M} : cls x = cls y ↔ rel x y :=
  ⟨fun h => (h ▸ mem_cls_self hM y : y ∈ cls x),
    fun h => ext fun _ => ⟨hM.trans (hM.symm h), hM.trans h⟩⟩

theorem eq_cls_of_mem {C : Set M} (hC : C ∈ classes M) {x : M} (hx : x ∈ C) : C = cls x := by
  obtain ⟨u, rfl⟩ := hC
  exact (cls_eq_iff hM).2 hx

theorem rel_of_mem {C : Set M} (hC : C ∈ classes M) {x y : M} (hx : x ∈ C) (hy : y ∈ C) :
    rel x y := by
  rw [eq_cls_of_mem hM hC hx] at hy
  exact hy

end Classes

section Counts

variable {M N : Type*} [equivLang.Structure M] [equivLang.Structure N]
  (hM : Equivalence (rel (M := M))) (hN : Equivalence (rel (M := N)))
include hM hN

/-- Necessity, for a finite family of large classes: if every finite subset of `N` embeds in `M`,
then any finite family of classes of `N` of size `≥ k` is no larger than `classCount M k`. -/
theorem encard_le_classCount_of_setEmb (h : SetEmb M N) (k : ℕ) {F : Set (Set N)}
    (hF : F.Finite) (hFsub : F ⊆ {C | C ∈ classes N ∧ (k : ℕ∞) ≤ C.encard}) :
    F.encard ≤ classCount M k := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  obtain ⟨u0, -⟩ := (hFsub hFne.some_mem).1
  have hT : ∀ C, ∃ T : Set N, ∃ x : N, C ∈ F → T ⊆ C ∧ T.encard = k ∧ x ∈ C := by
    intro C
    by_cases hC : C ∈ F
    · obtain ⟨T, hTC, hTk⟩ := exists_subset_encard_eq (hFsub hC).2
      obtain ⟨u, rfl⟩ := (hFsub hC).1
      exact ⟨T, u, fun _ => ⟨hTC, hTk, mem_cls_self hN u⟩⟩
    · exact ⟨∅, u0, fun h' => (hC h').elim⟩
  choose T x hTx using hT
  let S : Set N := ⋃ C ∈ F, insert (x C) (T C)
  have hSfin : S.Finite :=
    hF.biUnion fun C hC => (finite_of_encard_eq_coe (hTx C hC).2.1).insert (x C)
  have hxS : ∀ C ∈ F, x C ∈ S := fun C hC => mem_biUnion hC (mem_insert _ _)
  have hTS : ∀ C ∈ F, T C ⊆ S := fun C hC y hy => mem_biUnion hC (mem_insert_of_mem _ hy)
  obtain ⟨g, hginj, hg⟩ := h S hSfin ⟨x hFne.some, hxS _ hFne.some_mem⟩
  let φ : Set N → Set M := fun C => cls (g (x C))
  have hφinj : InjOn φ F := by
    intro C hC C' hC' hCC
    rw [eq_cls_of_mem hN (hFsub hC).1 (hTx C hC).2.2,
      eq_cls_of_mem hN (hFsub hC').1 (hTx C' hC').2.2]
    exact (cls_eq_iff hN).2 ((hg _ (hxS C hC) _ (hxS C' hC')).1 ((cls_eq_iff hM).1 hCC))
  have hφmaps : φ '' F ⊆ {D | D ∈ classes M ∧ (k : ℕ∞) ≤ D.encard} := by
    rintro _ ⟨C, hC, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hsub : g '' T C ⊆ φ C := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hg _ (hxS C hC) _ (hTS C hC ht)).2
        (rel_of_mem hN (hFsub hC).1 (hTx C hC).2.2 ((hTx C hC).1 ht))
    calc (k : ℕ∞) = (T C).encard := (hTx C hC).2.1.symm
      _ = (g '' T C).encard := ((hginj.mono (hTS C hC)).encard_image).symm
      _ ≤ (φ C).encard := encard_le_encard hsub
  calc F.encard = (φ '' F).encard := hφinj.encard_image.symm
    _ ≤ _ := encard_le_encard hφmaps

/-- Necessity: embeddings of finite subsets give the class-count inequalities. -/
theorem classCount_le_of_setEmb (h : SetEmb M N) (k : ℕ) : classCount N k ≤ classCount M k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  have hj1 : ((j : ℕ∞) + 1) ≤ classCount N k := Order.add_one_le_of_lt (hj ▸ hlt)
  obtain ⟨F, hFsub, hFenc⟩ := exists_subset_encard_eq hj1
  have hFfin : F.Finite := finite_of_encard_eq_coe (k := j + 1) (by rw [hFenc]; norm_cast)
  have := encard_le_classCount_of_setEmb hM hN h k hFfin hFsub
  rw [hFenc, ← hj] at this
  exact absurd this (by norm_cast; omega)

/-- Sufficiency: the class-count inequalities give embeddings of finite subsets. -/
theorem setEmb_of_classCount_le (hc : ∀ k : ℕ, classCount N k ≤ classCount M k) :
    SetEmb M N := by
  classical
  intro S hS hSne
  obtain ⟨x0, hx0⟩ := hSne
  let P : Finset (Set N) := (hS.image cls).toFinset
  let s : Set N → ℕ := fun C => (C ∩ S).ncard
  have hPmem : ∀ C, C ∈ P ↔ C ∈ cls '' S := fun C => Set.Finite.mem_toFinset _
  have hM1 : (1 : ℕ∞) ≤ classCount M 1 := by
    refine le_trans ?_ (hc 1)
    refine one_le_encard_iff_nonempty.2 ⟨cls x0, ⟨x0, rfl⟩, ?_⟩
    exact_mod_cast one_le_encard_iff_nonempty.2 ⟨x0, mem_cls_self hN x0⟩
  obtain ⟨_, ⟨u, -⟩, -⟩ := one_le_encard_iff_nonempty.1 hM1
  have : Nonempty M := ⟨u⟩
  obtain ⟨f, hfinj, hf⟩ := greedy_match s (fun D : Set M => D.encard) P.card P (classes M) rfl (by
    intro k
    refine le_trans ?_ (hc k)
    rw [← encard_coe_eq_coe_finsetCard]
    refine encard_le_encard fun C hC => ?_
    obtain ⟨hCP, hk⟩ := Finset.mem_filter.1 hC
    obtain ⟨y, -, rfl⟩ := (hPmem C).1 hCP
    refine ⟨⟨y, rfl⟩, ?_⟩
    calc (k : ℕ∞) ≤ ((cls y ∩ S).ncard : ℕ∞) := by exact_mod_cast hk
      _ = (cls y ∩ S).encard := (hS.subset inter_subset_right).cast_ncard_eq
      _ ≤ (cls y).encard := encard_le_encard inter_subset_left)
  have hinj : ∀ C, ∃ h : N → M, C ∈ P → MapsTo h (C ∩ S) (f C) ∧ InjOn h (C ∩ S) := by
    intro C
    by_cases hCP : C ∈ P
    · have hfin : (C ∩ S).Finite := hS.subset inter_subset_right
      obtain ⟨h, hmaps, hinj⟩ := hfin.exists_injOn_of_encard_le (t := f C) (by
        rw [← hfin.cast_ncard_eq]; exact (hf C hCP).2)
      exact ⟨h, fun _ => ⟨hmaps, hinj⟩⟩
    · exact ⟨fun _ => u, fun h' => (hCP h').elim⟩
  choose h hh using hinj
  have hclsP : ∀ x ∈ S, cls x ∈ P := fun x hx => (hPmem _).2 ⟨x, hx, rfl⟩
  have hgmem : ∀ x ∈ S, h (cls x) x ∈ f (cls x) := fun x hx =>
    (hh _ (hclsP x hx)).1 ⟨mem_cls_self hN x, hx⟩
  have hrel : ∀ x ∈ S, ∀ y ∈ S, (rel (h (cls x) x) (h (cls y) y) ↔ rel x y) := by
    intro x hx y hy
    have hfx := (hf _ (hclsP x hx)).1
    have hfy := (hf _ (hclsP y hy)).1
    rw [← cls_eq_iff hM, ← cls_eq_iff hN, ← eq_cls_of_mem hM hfx (hgmem x hx),
      ← eq_cls_of_mem hM hfy (hgmem y hy)]
    exact ⟨fun e => hfinj (Finset.mem_coe.2 (hclsP x hx)) (Finset.mem_coe.2 (hclsP y hy)) e,
      fun e => by rw [e]⟩
  refine ⟨fun x => h (cls x) x, fun x hx y hy (hxy : h (cls x) x = h (cls y) y) => ?_, hrel⟩
  have hxy' : rel x y := (hrel x hx y hy).1 (by rw [hxy]; exact hM.refl _)
  rw [← (cls_eq_iff hN).2 hxy'] at hxy
  exact (hh _ (hclsP x hx)).2 ⟨mem_cls_self hN x, hx⟩ ⟨hxy', hy⟩ hxy

/-- Every finite subset of `N` embeds in `M` iff, for every `k`, `N` has no more classes of size
`≥ k` than `M` (in `ℕ∞`). -/
theorem setEmb_iff_classCount_le : SetEmb M N ↔ ∀ k : ℕ, classCount N k ≤ classCount M k :=
  ⟨fun h k => classCount_le_of_setEmb hM hN h k, setEmb_of_classCount_le hM hN⟩

end Counts

section Main

variable {M N : Type w} [equivLang.Structure M] [equivLang.Structure N]

/-- **Level 1, empty tuples.** For equivalence structures `M` and `N`, `(M, ∅) ≤₁ (N, ∅)`
(challenges in `N`, answers in `M`) iff for every `k : ℕ` the number of classes of `N` with at
least `k` elements is at most the number of classes of `M` with at least `k` elements, both
counted in `ℕ∞`. -/
theorem bf_one_iff_classCount_le (hM : Equivalence (rel (M := M)))
    (hN : Equivalence (rel (M := N))) :
    equivLang.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ k : ℕ, classCount N k ≤ classCount M k :=
  bf_one_elim0_iff_tupEmb.trans (tupEmb_iff_setEmb.trans (setEmb_iff_classCount_le hM hN))

end Main

end WiderEquivStructures

end Language

end FirstOrder
