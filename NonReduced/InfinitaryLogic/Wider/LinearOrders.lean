/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth
import Mathlib.ModelTheory.Order
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Order

/-!
# Level 1 of the back-and-forth relations between linear orders

Linear orders are structures in Mathlib's `Language.order` (one binary relation symbol read as
`≤`, through `Language.order.OrderedStructure`). For linear orders `M`, `N`, tuples
`a : Fin n → M`, `b : Fin n → N`, and the library's relation `Language.order.BF γ a b`
(`(M, a) ≤_γ (N, b)`: challenges played in `N`, answered in `M`):

* level 0: `(M, a) ≤₀ (N, b)` iff `OrdPat a b` (same order pattern: `a i ≤ a j ↔ b i ≤ b j`);
* level 1, with tuples: `(M, a) ≤₁ (N, b)` iff `OrdPat a b` and, for every set `S` of indices,
  the cell `cell b S` of `N` (the points strictly above `b i` for `i ∈ S` and strictly below
  `b i` for `i ∉ S`) has at most as many elements as the cell `cell a S` of `M`, counted up to
  `ℵ₀`. The cells that can be nonempty are exactly the open intervals cut out by the tuple
  (below the least entry, between two consecutive entries, above the greatest); the other cells
  are empty on both sides once the order patterns agree.
* level 1, empty tuples: `(M) ≤₁ (N)` iff `min #N ℵ₀ ≤ min #M ℵ₀`.

The count "up to `ℵ₀`" is stated in two equivalent ways: `CellCond` (every finite number of
elements that fits into a cell of `b` fits into the same cell of `a`) and `CellCondCard`
(`min #(cell b S) ℵ₀ ≤ min #(cell a S) ℵ₀`).

## Main results
* `sameAtomicType_iff`, `bf_zero_iff_ordPat` (level 0)
* `bf_one_iff` (level 1, tuples, counting form), `bf_one_iff_card` (cardinal form)
* `bf_one_empty_iff`, `bf_one_empty_iff_card` (level 1, empty tuples)
-/

universe w

namespace FirstOrder

namespace Language

namespace WiderLinearOrders

open Structure Cardinal

/-- Same order pattern. -/
def OrdPat {X Y : Type*} [LE X] [LE Y] {n : ℕ} (a : Fin n → X) (b : Fin n → Y) : Prop :=
  ∀ i j, a i ≤ a j ↔ b i ≤ b j

section Pattern

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y] {n : ℕ} {a : Fin n → X} {b : Fin n → Y}

theorem OrdPat.lt_iff (h : OrdPat a b) (i j : Fin n) : a i < a j ↔ b i < b j := by
  rw [← not_le, ← not_le, h j i]

theorem OrdPat.eq_iff (h : OrdPat a b) (i j : Fin n) : a i = a j ↔ b i = b j := by
  rw [le_antisymm_iff, le_antisymm_iff, h i j, h j i]

end Pattern

/-- The cell of the tuple `a` named by the index set `S`: the points strictly above `a i` for
`i ∈ S` and strictly below `a i` for `i ∉ S`. -/
def cell {X : Type*} [LT X] {n : ℕ} (a : Fin n → X) (S : Finset (Fin n)) : Set X :=
  {x | ∀ i, (i ∈ S → a i < x) ∧ (i ∉ S → x < a i)}

/-- Each cell of `b` (in `N`) has at most as many elements as the same cell of `a` (in `M`),
counted up to `ℵ₀`, in the form "every finite number that fits on the right fits on the left". -/
def CellCond {M N : Type*} [LT M] [LT N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ (S : Finset (Fin n)) (k : ℕ), Nonempty (Fin k ↪ cell b S) → Nonempty (Fin k ↪ cell a S)

/-- The same condition with cardinals: `min #(cell b S) ℵ₀ ≤ min #(cell a S) ℵ₀`. -/
def CellCondCard {M N : Type w} [LT M] [LT N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ S : Finset (Fin n), min #(cell b S) ℵ₀ ≤ min #(cell a S) ℵ₀

section Cardinal

/-- `Fin k` embeds in `X` iff `k ≤ #X`. -/
theorem nonempty_fin_emb_iff (X : Type w) (k : ℕ) :
    Nonempty (Fin k ↪ X) ↔ (k : Cardinal.{w}) ≤ #X := by
  rw [← lift_mk_le', mk_fin, lift_natCast, lift_uzero]

/-- Comparing finite counts is comparing cardinals truncated at `ℵ₀`. -/
theorem forall_nat_le_iff_min (x y : Cardinal.{w}) :
    (∀ k : ℕ, (k : Cardinal.{w}) ≤ x → (k : Cardinal.{w}) ≤ y) ↔ min x ℵ₀ ≤ min y ℵ₀ := by
  constructor
  · intro h
    rcases lt_or_ge y ℵ₀ with hy | hy
    · obtain ⟨n, rfl⟩ := lt_aleph0.1 hy
      have hx : x ≤ n := by
        by_contra hx
        have := Nat.cast_le.1
          (h (n + 1) (by exact_mod_cast Cardinal.add_one_le_of_lt (not_le.1 hx)))
        omega
      exact (min_le_left _ _).trans (hx.trans (le_min le_rfl (natCast_lt_aleph0 (n := n)).le))
    · rw [min_eq_right hy]
      exact min_le_right _ _
  · intro h k hk
    have h1 : (k : Cardinal.{w}) ≤ min x ℵ₀ := le_min hk (natCast_lt_aleph0 (n := k)).le
    exact (h1.trans h).trans (min_le_left _ _)

theorem cellCond_iff_card {M N : Type w} [LT M] [LT N] {n : ℕ} (a : Fin n → M)
    (b : Fin n → N) : CellCond a b ↔ CellCondCard a b := by
  unfold CellCond CellCondCard
  refine forall_congr' fun S => ?_
  simp only [nonempty_fin_emb_iff]
  exact forall_nat_le_iff_min _ _

end Cardinal

variable {M N : Type w} [LinearOrder M] [LinearOrder N]
  [Language.order.Structure M] [Language.order.Structure N]
  [Language.order.OrderedStructure M] [Language.order.OrderedStructure N]

/-- In the language of orders every term is a variable. -/
theorem term_eq_var {α : Type*} (t : Language.order.Term α) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

/-- **Level 0.** Same atomic type is same order pattern. -/
theorem sameAtomicType_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [Language.order.Structure X] [Language.order.Structure Y]
    [Language.order.OrderedStructure X] [Language.order.OrderedStructure Y] {n : ℕ}
    {a : Fin n → X} {b : Fin n → Y} :
    Language.order.SameAtomicType a b ↔ OrdPat a b := by
  constructor
  · intro h i j
    have := h.2 (leSymb : Language.order.Relations 2) ![Term.var i, Term.var j]
    rw [relMap_leSymb, relMap_leSymb] at this
    simpa using this
  · intro h
    refine ⟨fun t₁ t₂ => ?_, fun {l} R ts => ?_⟩
    · obtain ⟨i, rfl⟩ := term_eq_var t₁
      obtain ⟨j, rfl⟩ := term_eq_var t₂
      simpa only [Term.realize_var] using h.eq_iff i j
    · cases R
      obtain ⟨i, hi⟩ := term_eq_var (ts 0)
      obtain ⟨j, hj⟩ := term_eq_var (ts 1)
      change RelMap (leSymb : Language.order.Relations 2) _ ↔
        RelMap (leSymb : Language.order.Relations 2) _
      rw [relMap_leSymb, relMap_leSymb, hi, hj]
      simpa only [Term.realize_var] using h i j

/-- **Level 0.** `(M, a) ≤₀ (N, b)` iff `a` and `b` have the same order pattern. -/
theorem bf_zero_iff_ordPat {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    Language.order.BF (0 : Ordinal.{w}) a b ↔ OrdPat a b :=
  bf_zero_iff.trans sameAtomicType_iff

omit [Language.order.Structure M] [Language.order.Structure N]
  [Language.order.OrderedStructure M] [Language.order.OrderedStructure N] in
/-- From a dependent function strictly monotone on its domain, `≤` is preserved and reflected. -/
theorem le_iff_of_strictMono' {F : Finset N} (φ : ∀ x, x ∈ F → M)
    (hφ : ∀ x hx y hy, x < y → φ x hx < φ y hy) {x y : N} (hx : x ∈ F) (hy : y ∈ F) :
    φ x hx ≤ φ y hy ↔ x ≤ y := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact ⟨fun _ => h.le, fun _ => (hφ _ _ _ _ h).le⟩
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun h' => absurd h' (not_le.2 (hφ _ _ _ _ h)), fun h' => absurd h' (not_le.2 h)⟩

omit [Language.order.Structure M] [Language.order.Structure N]
  [Language.order.OrderedStructure M] [Language.order.OrderedStructure N] in
/-- Necessity of the cell condition: answering every challenge at level 0 gives the counts. -/
theorem cellCond_of_answers {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ∀ (m : ℕ) (d : Fin m → N), ∃ c : Fin m → M,
      OrdPat (Fin.append b d) (Fin.append a c)) : CellCond a b := by
  rintro S k ⟨g⟩
  obtain ⟨c, hc⟩ := h k (fun j => (g j).1)
  have key : ∀ i j, (b i < (g j).1 ↔ a i < c j) := fun i j => by
    simpa only [Fin.append_left, Fin.append_right] using
      hc.lt_iff (Fin.castAdd k i) (Fin.natAdd n j)
  have key2 : ∀ i j, ((g j).1 < b i ↔ c j < a i) := fun i j => by
    simpa only [Fin.append_left, Fin.append_right] using
      hc.lt_iff (Fin.natAdd n j) (Fin.castAdd k i)
  refine ⟨⟨fun j => ⟨c j, fun i => ⟨fun hi => (key i j).1 (((g j).2 i).1 hi),
    fun hi => (key2 i j).1 (((g j).2 i).2 hi)⟩⟩, ?_⟩⟩
  intro j j' hjj
  have := hc.eq_iff (Fin.natAdd n j) (Fin.natAdd n j')
  simp only [Fin.append_right] at this
  have e : c j = c j' := congrArg Subtype.val hjj
  exact g.injective (Subtype.ext (this.2 e))

omit [Language.order.Structure M] [Language.order.Structure N]
  [Language.order.OrderedStructure M] [Language.order.OrderedStructure N] in
/-- Sufficiency of the cell condition: every challenge has an answer at level 0. -/
theorem exists_answer_of_cellCond {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hp : OrdPat a b) (hc : CellCond a b) {m : ℕ} (d : Fin m → N) :
    ∃ c : Fin m → M, OrdPat (Fin.append b d) (Fin.append a c) := by
  classical
  -- the finite set of points in play on the right
  set F : Finset N := Finset.univ.image (Fin.append b d) with hF
  -- the index set of the cell of a point
  let Sx : N → Finset (Fin n) := fun x => Finset.univ.filter (fun i => b i < x)
  -- the points of `F` outside `ran b` in the cell `S`
  let D : Finset (Fin n) → Finset N :=
    fun S => F.filter (fun y => y ∉ Set.range b ∧ Sx y = S)
  have memD : ∀ S y, y ∈ D S ↔ y ∈ F ∧ y ∉ Set.range b ∧ Sx y = S := fun _ _ =>
    Finset.mem_filter
  have D_cell : ∀ S y, y ∈ D S → y ∈ cell b S := by
    intro S y hy
    obtain ⟨-, hr, rfl⟩ := (memD S y).1 hy
    intro i
    refine ⟨fun hi => (Finset.mem_filter.1 hi).2, fun hi => lt_of_le_of_ne ?_ ?_⟩
    · exact not_lt.1 fun h' => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    · exact fun h' => hr ⟨i, h'.symm⟩
  -- inside each cell, an order embedding of `D S` into the cell of `a`
  have hg : ∀ S, ∃ g : {y // y ∈ D S} → M, StrictMono g ∧ ∀ y, g y ∈ cell a S := by
    intro S
    set k := (D S).card
    let iso : Fin k ≃o {y // y ∈ D S} := (D S).orderIsoOfFin rfl
    have emb : Fin k ↪ cell b S :=
      ⟨fun t => ⟨(iso t).1, D_cell S _ (iso t).2⟩, fun _ _ htt =>
        iso.injective (Subtype.ext (congrArg (fun z : cell b S => (z : N)) htt))⟩
    obtain ⟨f⟩ := hc S k ⟨emb⟩
    let T : Finset M := Finset.univ.map (f.trans (Function.Embedding.subtype _))
    have hT : T.card = k := by simp [T]
    refine ⟨fun y => T.orderEmbOfFin hT (iso.symm y), ?_, fun y => ?_⟩
    · exact (T.orderEmbOfFin hT).strictMono.comp iso.symm.strictMono
    · obtain ⟨t, -, ht⟩ := Finset.mem_map.1 (T.orderEmbOfFin_mem hT (iso.symm y))
      show T.orderEmbOfFin hT (iso.symm y) ∈ cell a S
      exact ht ▸ (f t).2
  choose g g_mono g_mem using hg
  -- the answer map, defined on `F`
  let φ : ∀ x, x ∈ F → M := fun x hx =>
    if hr : x ∈ Set.range b then a hr.choose
    else g (Sx x) ⟨x, (memD _ _).2 ⟨hx, hr, rfl⟩⟩
  have φ_b : ∀ i (hx : b i ∈ F), φ (b i) hx = a i := by
    intro i hx
    have hr : b i ∈ Set.range b := ⟨i, rfl⟩
    simp only [φ, hr, ↓reduceDIte]
    exact (hp.eq_iff _ _).2 hr.choose_spec
  have φ_cell : ∀ x (hx : x ∈ F) (hr : x ∉ Set.range b), φ x hx ∈ cell a (Sx x) := by
    intro x hx hr
    simp only [φ, hr, ↓reduceDIte]
    exact g_mem _ _
  have φ_D : ∀ x (hx : x ∈ F) (hr : x ∉ Set.range b) S (h : x ∈ D S),
      φ x hx = g S ⟨x, h⟩ := by
    intro x hx hr S h
    obtain ⟨-, -, hS⟩ := (memD S x).1 h
    subst hS
    simp only [φ, hr, ↓reduceDIte]
  have φ_mono : ∀ x hx y hy, x < y → φ x hx < φ y hy := by
    intro x hx y hy hxy
    by_cases hrx : x ∈ Set.range b <;> by_cases hry : y ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hrx
      obtain ⟨j, rfl⟩ := hry
      rw [φ_b i hx, φ_b j hy]
      exact (hp.lt_iff i j).2 hxy
    · obtain ⟨i, rfl⟩ := hrx
      rw [φ_b i hx]
      have hi : i ∈ Sx y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩
      exact ((φ_cell y hy hry i).1 hi)
    · obtain ⟨j, rfl⟩ := hry
      rw [φ_b j hy]
      have hj : j ∉ Sx x := fun h' =>
        (lt_asymm hxy) (Finset.mem_filter.1 h').2
      exact ((φ_cell x hx hrx j).2 hj)
    · by_cases hS : Sx x = Sx y
      · have hxD : x ∈ D (Sx x) := (memD _ _).2 ⟨hx, hrx, rfl⟩
        have hyD : y ∈ D (Sx x) := (memD _ _).2 ⟨hy, hry, hS.symm⟩
        rw [φ_D x hx hrx _ hxD, φ_D y hy hry _ hyD]
        exact g_mono _ (Subtype.mk_lt_mk.2 hxy)
      · have hsub : Sx x ⊆ Sx y := fun i hi =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans hxy⟩
        obtain ⟨i, hiy, hix⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hS⟩)
        exact ((φ_cell x hx hrx i).2 hix).trans ((φ_cell y hy hry i).1 hiy)
  have memF : ∀ p, Fin.append b d p ∈ F := fun p =>
    Finset.mem_image_of_mem _ (Finset.mem_univ p)
  set c : Fin m → M := fun j =>
    φ (d j) (by simpa only [Fin.append_right] using memF (Fin.natAdd n j))
  have hac : ∀ p, Fin.append a c p = φ (Fin.append b d p) (memF p) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) <;>
      simp only [Fin.append_left, Fin.append_right, c, φ_b]
  exact ⟨c, fun p q => by rw [hac p, hac q, le_iff_of_strictMono' φ φ_mono (memF p) (memF q)]⟩

/-- **Level 1, tuples.** `(M, a) ≤₁ (N, b)` iff the order patterns agree and every cell of `b`
in `N` has at most as many elements as the same cell of `a` in `M`, counted up to `ℵ₀`
(`CellCond`: each finite number of points that fits on the right fits on the left). -/
theorem bf_one_iff {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    Language.order.BF (1 : Ordinal.{w}) a b ↔ OrdPat a b ∧ CellCond a b := by
  rw [← zero_add (1 : Ordinal.{w}), bf_add_one_iff, sameAtomicType_iff]
  simp only [bf_zero_iff_ordPat]
  exact and_congr_right fun hp =>
    ⟨cellCond_of_answers, fun hc m d => exists_answer_of_cellCond hp hc d⟩

/-- **Level 1, tuples, cardinal form.** `(M, a) ≤₁ (N, b)` iff the order patterns agree and
`min #(cell b S) ℵ₀ ≤ min #(cell a S) ℵ₀` for every index set `S`. -/
theorem bf_one_iff_card {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    Language.order.BF (1 : Ordinal.{w}) a b ↔ OrdPat a b ∧ CellCondCard a b := by
  rw [bf_one_iff, cellCond_iff_card]

/-- The only cell of the empty tuple is the whole order. -/
theorem cell_elim0 {X : Type*} [LT X] (S : Finset (Fin 0)) :
    cell (Fin.elim0 : Fin 0 → X) S = Set.univ := by
  ext x
  simp only [cell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact fun i => i.elim0

/-- **Level 1, empty tuples.** `M ≤₁ N` iff every finite number of points of `N` fits in `M`. -/
theorem bf_one_empty_iff :
    Language.order.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ k : ℕ, Nonempty (Fin k ↪ N) → Nonempty (Fin k ↪ M) := by
  rw [bf_one_iff]
  have hp : OrdPat (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := fun i => i.elim0
  have e : ∀ (X : Type w) [LT X] (S : Finset (Fin 0)) (k : ℕ),
      Nonempty (Fin k ↪ cell (Fin.elim0 : Fin 0 → X) S) ↔ Nonempty (Fin k ↪ X) := by
    intro X _ S k
    rw [cell_elim0]
    exact ⟨fun ⟨f⟩ => ⟨f.trans (Function.Embedding.subtype _)⟩,
      fun ⟨f⟩ => ⟨f.trans (Equiv.Set.univ X).symm.toEmbedding⟩⟩
  simp only [CellCond, e]
  exact ⟨fun h => h.2 ∅, fun h => ⟨hp, fun _ => h⟩⟩

/-- **Level 1, empty tuples, cardinal form.** `M ≤₁ N` iff `min #N ℵ₀ ≤ min #M ℵ₀`. -/
theorem bf_one_empty_iff_card :
    Language.order.BF (1 : Ordinal.{w}) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      min #N ℵ₀ ≤ min #M ℵ₀ := by
  rw [bf_one_empty_iff]
  simp only [nonempty_fin_emb_iff]
  exact forall_nat_le_iff_min _ _

end WiderLinearOrders

end Language

end FirstOrder
