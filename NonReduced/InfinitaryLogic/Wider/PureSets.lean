/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Back-and-forth relations between pure sets

Pure sets are structures in the empty language `Language.empty`. For sets `M`, `N`, tuples
`a : Fin n → M`, `b : Fin n → N`, and the library's relation `Language.empty.BF γ a b`
(`(M, a) ≤_γ (N, b)`: challenges played in `N`, answered in `M`), write
`X = |M ∖ ran a|` and `Y = |N ∖ ran b|`, both read in `ℕ∞` (`Set.encard`, so every infinite
cardinal becomes `⊤ = ℵ₀`). Then:

* level 0: `EqPat a b` (same equality pattern: `a i = a j ↔ b i = b j`);
* level 1: `EqPat a b` and `Y ≤ X`, equivalently `EqPat a b` and `|N| ≤ |M|` in `ℕ∞`;
* every level `γ ≥ 2`: `EqPat a b` and `X = Y`, equivalently `EqPat a b` and `|M| = |N|` in `ℕ∞`.

So the relations stabilise at level 2. The orientation at level 1 is the library's: a `Σ₁`
fact "there are at least `k` elements" true in `N` passes to `M`.

## Main results
* `sameAtomicType_iff`, `bf_zero_iff_eqPat` (level 0)
* `bf_one_iff`, `bf_one_iff_card` (level 1)
* `bf_iff_of_two_le`, `bf_iff_of_two_le_card` (every level `≥ 2`), `bf_stable`
* tools: `exists_answer` (answering a challenge with a prescribed equality pattern),
  `encard_compl_range` and `EqPat.encard_sdiff` (how the complements shrink along the game)
-/

universe w

namespace FirstOrder

namespace Language

namespace WiderPureSets

open Set

/-- Same equality pattern. -/
def EqPat {X Y : Type*} {n : ℕ} (a : Fin n → X) (b : Fin n → Y) : Prop :=
  ∀ i j, a i = a j ↔ b i = b j

section General

variable {X Y : Type*} {n m : ℕ}

theorem EqPat.symm {a : Fin n → X} {b : Fin n → Y} (h : EqPat a b) : EqPat b a :=
  fun i j => (h i j).symm

theorem EqPat.restrict {a : Fin n → X} {b : Fin n → Y} {c : Fin m → X} {d : Fin m → Y}
    (h : EqPat (Fin.append a c) (Fin.append b d)) : EqPat a b := fun i j => by
  simpa only [Fin.append_left] using h (Fin.castAdd m i) (Fin.castAdd m j)

theorem mem_range_append (x : Fin n → X) (y : Fin m → X) (z : X) :
    z ∈ range (Fin.append x y) ↔ z ∈ range x ∨ z ∈ range y := by
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, Fin.append_left x y i⟩, ⟨_, Fin.append_right x y i⟩]

theorem range_subset_range_append (x : Fin n → X) (y : Fin m → X) :
    range x ⊆ range (Fin.append x y) := fun z hz => (mem_range_append x y z).2 (Or.inl hz)

/-- Tuples with the same equality pattern have ranges of the same size. -/
theorem EqPat.encard_range {k : ℕ} {x : Fin k → X} {y : Fin k → Y} (h : EqPat x y) :
    (range x).encard = (range y).encard := by
  refine encard_congr
    { toFun := fun z => ⟨y z.2.choose, mem_range_self _⟩
      invFun := fun z => ⟨x z.2.choose, mem_range_self _⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨z, hz⟩
    apply Subtype.ext
    have h1 := (mem_range_self (f := y) hz.choose).choose_spec
    exact ((h _ _).2 h1).trans hz.choose_spec
  · rintro ⟨z, hz⟩
    apply Subtype.ext
    have h1 := (mem_range_self (f := x) hz.choose).choose_spec
    exact ((h _ _).1 h1).trans hz.choose_spec

/-- How the complement shrinks when a tuple is extended: `|X ∖ ran a| = |X ∖ ran (a c)| + j`
with `j` the number of new elements of `c`. -/
theorem encard_compl_range (a : Fin n → X) (c : Fin m → X) :
    (range a)ᶜ.encard =
      (range (Fin.append a c))ᶜ.encard + (range (Fin.append a c) \ range a).encard := by
  have hsub := range_subset_range_append a c
  have hs : range (Fin.append a c) \ range a ⊆ (range a)ᶜ := fun z hz => hz.2
  have hset : (range a)ᶜ \ (range (Fin.append a c) \ range a) = (range (Fin.append a c))ᶜ := by
    ext z
    have := @hsub z
    simp only [mem_sdiff, mem_compl_iff]
    tauto
  rw [← encard_sdiff_add_encard_of_subset hs, hset]

/-- The new elements number the same on both sides of an equality pattern. -/
theorem EqPat.encard_sdiff {a : Fin n → X} {b : Fin n → Y} {c : Fin m → X} {d : Fin m → Y}
    (h : EqPat (Fin.append a c) (Fin.append b d)) :
    (range (Fin.append a c) \ range a).encard = (range (Fin.append b d) \ range b).encard := by
  have h0 := h.restrict
  have e1 := encard_sdiff_add_encard_of_subset (range_subset_range_append a c)
  have e2 := encard_sdiff_add_encard_of_subset (range_subset_range_append b d)
  rw [h.encard_range, ← e2, h0.encard_range] at e1
  exact ENat.add_left_injective_of_ne_top (finite_range b).encard_lt_top.ne e1

theorem encard_sdiff_ne_top (b : Fin n → Y) (d : Fin m → Y) :
    (range (Fin.append b d) \ range b).encard ≠ ⊤ :=
  ((finite_range _).subset sdiff_subset).encard_lt_top.ne

/-- Answering a challenge `d` with the same equality pattern, when there is room. -/
theorem exists_answer {a : Fin n → X} {b : Fin n → Y} (hab : EqPat a b) (d : Fin m → Y)
    (hle : (range (Fin.append b d) \ range b).encard ≤ (range a)ᶜ.encard) :
    ∃ c : Fin m → X, EqPat (Fin.append a c) (Fin.append b d) := by
  classical
  have hTfin : (range (Fin.append b d) \ range b).Finite := (finite_range _).subset sdiff_subset
  have hdT : ∀ i, d i ∉ range b → d i ∈ range (Fin.append b d) \ range b := fun i h =>
    ⟨(mem_range_append b d (d i)).2 (Or.inr ⟨i, rfl⟩), h⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have hn : IsEmpty (Fin n) := ⟨fun i => hX.elim (a i)⟩
    have hT0 : range (Fin.append b d) \ range b = ∅ := by
      rwa [eq_empty_of_isEmpty (range a)ᶜ, encard_empty, nonpos_iff_eq_zero, encard_eq_zero] at hle
    have hm : ∀ i : Fin m, False := fun i => by
      simpa [hT0] using hdT i (by rintro ⟨k, _⟩; exact hn.elim k)
    exact ⟨fun i => (hm i).elim, fun i =>
      (Fin.addCases (motive := fun _ => False) (fun k => hn.elim k) hm i).elim⟩
  · obtain ⟨f, hfT, hfinj⟩ := hTfin.exists_injOn_of_encard_le hle
    let g : Y → X := fun z => if h : z ∈ range b then a h.choose else f z
    have hgb : ∀ i, g (b i) = a i := fun i => by
      have h : b i ∈ range b := ⟨i, rfl⟩
      simp only [g, dite_eq_left h]
      exact (hab _ _).2 h.choose_spec
    have hgf : ∀ z, z ∉ range b → g z = f z := fun z h => dite_eq_right h
    have hinj : InjOn g (range (Fin.append b d)) := by
      intro z hz z' hz' hzz
      by_cases h1 : z ∈ range b <;> by_cases h2 : z' ∈ range b
      · obtain ⟨i, rfl⟩ := h1
        obtain ⟨j, rfl⟩ := h2
        rw [hgb, hgb] at hzz
        exact (hab i j).1 hzz
      · obtain ⟨i, rfl⟩ := h1
        rw [hgb] at hzz
        exact (hfT ⟨hz', h2⟩ ⟨i, hzz.trans (hgf z' h2)⟩).elim
      · obtain ⟨j, rfl⟩ := h2
        rw [hgb] at hzz
        exact (hfT ⟨hz, h1⟩ ⟨j, hzz.symm.trans (hgf z h1)⟩).elim
      · exact hfinj ⟨hz, h1⟩ ⟨hz', h2⟩ ((hgf z h1).symm.trans (hzz.trans (hgf z' h2)))
    refine ⟨g ∘ d, ?_⟩
    rw [show a = g ∘ b from (funext hgb).symm, ← Fin.comp_append]
    exact fun i j => ⟨fun h => hinj ⟨i, rfl⟩ ⟨j, rfl⟩ h, congrArg g⟩

/-- The comparison of complements is the comparison of the whole sets, in `ℕ∞`. -/
theorem EqPat.compl_le_iff_card_le {a : Fin n → X} {b : Fin n → Y} (hab : EqPat a b) :
    (range b)ᶜ.encard ≤ (range a)ᶜ.encard ↔ ENat.card Y ≤ ENat.card X := by
  have hr : (range b).encard ≠ ⊤ := (finite_range b).encard_lt_top.ne
  rw [← encard_add_encard_compl (range a), ← encard_add_encard_compl (range b), hab.encard_range,
    ENat.add_le_add_iff_left hr]

theorem EqPat.compl_eq_iff_card_eq {a : Fin n → X} {b : Fin n → Y} (hab : EqPat a b) :
    (range a)ᶜ.encard = (range b)ᶜ.encard ↔ ENat.card X = ENat.card Y := by
  rw [le_antisymm_iff, le_antisymm_iff, hab.compl_le_iff_card_le, hab.symm.compl_le_iff_card_le,
    and_comm]

end General

section BF

variable {M N : Type w} [Language.empty.Structure M] [Language.empty.Structure N] {n : ℕ}
  {a : Fin n → M} {b : Fin n → N}

/-- In the empty language the atomic type of a tuple is its equality pattern. -/
theorem sameAtomicType_iff : Language.empty.SameAtomicType a b ↔ EqPat a b := by
  refine ⟨fun h i j => h.eq_iff i j, fun h => ⟨fun t₁ t₂ => ?_, fun R _ => R.elim⟩⟩
  cases t₁ with
  | func f _ => exact f.elim
  | var i =>
    cases t₂ with
    | func f _ => exact f.elim
    | var j => simpa only [Term.realize_var] using h i j

/-- **Level 0.** `(M, a) ≤₀ (N, b)` iff `a` and `b` have the same equality pattern. -/
theorem bf_zero_iff_eqPat : Language.empty.BF (0 : Ordinal.{w}) a b ↔ EqPat a b :=
  bf_zero_iff.trans sameAtomicType_iff

/-- **Level 1.** `(M, a) ≤₁ (N, b)` iff the equality patterns agree and
`|N ∖ ran b| ≤ |M ∖ ran a|` in `ℕ∞` (infinite cardinals read as `ℵ₀`). -/
theorem bf_one_iff : Language.empty.BF (1 : Ordinal.{w}) a b ↔
    EqPat a b ∧ (range b)ᶜ.encard ≤ (range a)ᶜ.encard := by
  constructor
  · intro h
    have hab := sameAtomicType_iff.1 h.sameAtomicType
    refine ⟨hab, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    have hk1 : ((k : ℕ∞) + 1) ≤ (range b)ᶜ.encard := Order.add_one_le_of_lt (hk ▸ hlt)
    obtain ⟨S, hSsub, hSenc⟩ := exists_subset_encard_eq hk1
    have hSfin : S.Finite := finite_of_encard_eq_coe (k := k + 1) (by rw [hSenc]; norm_cast)
    obtain ⟨p, e, he⟩ := hSfin.fin_embedding
    obtain ⟨c, hc⟩ := h.exists_answer (zero_lt_one' Ordinal.{w}) (⇑e)
    have hpat := (bf_zero_iff_eqPat.1 hc).symm
    have hdiff : range (Fin.append b ⇑e) \ range b = S := by
      ext z
      rw [mem_sdiff, mem_range_append, he]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hz => ⟨Or.inr hz, hSsub hz⟩⟩
    have e1 := encard_compl_range a c
    rw [hpat.encard_sdiff, hdiff, hSenc, ← hk] at e1
    exact absurd (le_add_self.trans e1.ge) (by norm_cast; omega)
  · rintro ⟨hab, hle⟩
    rw [bf_iff]
    refine ⟨sameAtomicType_iff.2 hab, fun γ' hγ' m d => ?_⟩
    obtain rfl : γ' = 0 := Order.lt_one_iff.1 hγ'
    obtain ⟨c, hc⟩ := exists_answer hab d ((encard_le_encard fun z hz => hz.2).trans hle)
    exact ⟨c, bf_zero_iff_eqPat.2 hc.symm⟩

/-- **Level 1, cardinality form.** `(M, a) ≤₁ (N, b)` iff the equality patterns agree and
`|N| ≤ |M|` in `ℕ∞`. -/
theorem bf_one_iff_card : Language.empty.BF (1 : Ordinal.{w}) a b ↔
    EqPat a b ∧ ENat.card N ≤ ENat.card M := by
  rw [bf_one_iff]
  exact ⟨fun h => ⟨h.1, h.1.compl_le_iff_card_le.1 h.2⟩,
    fun h => ⟨h.1, h.1.compl_le_iff_card_le.2 h.2⟩⟩

/-- Sufficiency at every level: equal patterns and equal complements (in `ℕ∞`) give `≤_γ` for
every `γ`. -/
theorem bf_of_eqPat_of_encard_eq (γ : Ordinal.{w}) :
    ∀ {M N : Type w} [Language.empty.Structure M] [Language.empty.Structure N] {n : ℕ}
      {a : Fin n → M} {b : Fin n → N}, EqPat a b →
      (range a)ᶜ.encard = (range b)ᶜ.encard → Language.empty.BF γ a b := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro M N _ _ n a b hab heq
    rw [bf_iff]
    refine ⟨sameAtomicType_iff.2 hab, fun γ' hγ' m d => ?_⟩
    have hjle : (range (Fin.append b d) \ range b).encard ≤ (range a)ᶜ.encard :=
      heq ▸ encard_le_encard fun z hz => hz.2
    obtain ⟨c, hc⟩ := exists_answer hab d hjle
    refine ⟨c, ih γ' hγ' hc.symm ?_⟩
    have e1 := encard_compl_range a c
    rw [hc.encard_sdiff, heq, encard_compl_range b d] at e1
    exact ENat.add_left_injective_of_ne_top (encard_sdiff_ne_top b d) e1

/-- Necessity at level 2: `(M, a) ≤₂ (N, b)` forces `|M ∖ ran a| = |N ∖ ran b|` in `ℕ∞`. -/
theorem encard_eq_of_bf_two (h : Language.empty.BF (2 : Ordinal.{w}) a b) :
    (range a)ᶜ.encard = (range b)ᶜ.encard := by
  refine le_antisymm ?_ (bf_one_iff.1 (h.mono one_le_two)).2
  by_cases hY : (range b)ᶜ.encard = ⊤
  · rw [hY]
    exact le_top
  obtain ⟨p, e, he⟩ := (encard_ne_top_iff.1 hY).fin_embedding
  obtain ⟨c, hc⟩ := h.exists_answer one_lt_two (⇑e)
  obtain ⟨hpat, hle'⟩ := bf_one_iff.1 hc
  have hdiff : range (Fin.append b ⇑e) \ range b = (range b)ᶜ := Subset.antisymm (fun _ hz => hz.2)
    fun z hz => ⟨(mem_range_append b (⇑e) z).2 (Or.inr (he ▸ hz)), hz⟩
  have hfull : (range (Fin.append b ⇑e))ᶜ = ∅ := by
    refine compl_empty_iff.2 (eq_univ_of_forall fun z => (mem_range_append _ _ z).2 ?_)
    rw [he]
    exact em _
  rw [hfull, encard_empty, nonpos_iff_eq_zero] at hle'
  have e1 := encard_compl_range a c
  rw [hpat.symm.encard_sdiff, hdiff, hle', zero_add] at e1
  exact e1.le

/-- **Every level `γ ≥ 2`.** `(M, a) ≤_γ (N, b)` iff the equality patterns agree and
`|M ∖ ran a| = |N ∖ ran b|` in `ℕ∞`. -/
theorem bf_iff_of_two_le {γ : Ordinal.{w}} (hγ : 2 ≤ γ) : Language.empty.BF γ a b ↔
    EqPat a b ∧ (range a)ᶜ.encard = (range b)ᶜ.encard :=
  ⟨fun h => ⟨sameAtomicType_iff.1 h.sameAtomicType, encard_eq_of_bf_two (h.mono hγ)⟩,
    fun h => bf_of_eqPat_of_encard_eq γ h.1 h.2⟩

/-- **Every level `γ ≥ 2`, cardinality form.** `(M, a) ≤_γ (N, b)` iff the equality patterns
agree and `|M| = |N|` in `ℕ∞`. -/
theorem bf_iff_of_two_le_card {γ : Ordinal.{w}} (hγ : 2 ≤ γ) : Language.empty.BF γ a b ↔
    EqPat a b ∧ ENat.card M = ENat.card N := by
  rw [bf_iff_of_two_le hγ]
  exact ⟨fun h => ⟨h.1, h.1.compl_eq_iff_card_eq.1 h.2⟩,
    fun h => ⟨h.1, h.1.compl_eq_iff_card_eq.2 h.2⟩⟩

/-- The relations stabilise at level 2. -/
theorem bf_stable {γ δ : Ordinal.{w}} (hγ : 2 ≤ γ) (hδ : 2 ≤ δ) :
    Language.empty.BF γ a b ↔ Language.empty.BF δ a b := by
  rw [bf_iff_of_two_le hγ, bf_iff_of_two_le hδ]

/-- Level 1 is strictly weaker than level 2 in general: it is one-sided. Combined form of the
three cases. -/
theorem bf_iff_cases (γ : Ordinal.{w}) : Language.empty.BF γ a b ↔ EqPat a b ∧
    (γ = 0 ∨ (γ = 1 ∧ ENat.card N ≤ ENat.card M) ∨ (2 ≤ γ ∧ ENat.card M = ENat.card N)) := by
  rcases lt_or_ge γ 2 with hγ | hγ
  · rcases Order.le_one_iff.1 (Order.lt_two_iff.1 hγ) with rfl | rfl
    · simp [bf_zero_iff_eqPat]
    · simp [bf_one_iff_card]
  · simp [bf_iff_of_two_le_card hγ, hγ, (two_pos.trans_le hγ).ne', (one_lt_two.trans_le hγ).ne']

end BF

end WiderPureSets

end Language

end FirstOrder
