/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.OmittingGeneric

/-!
# Montalbán's theorem, the isolation lemma, stage 3: the limit structure and the truth lemma

From a generic sequence `G` (`OmittingGeneric.lean`) we read off a countable structure
`G.Model`: its elements are the constants ever introduced (`G.Dom`, wrapped in `ULift` to live in
the universe of `M`); a function symbol at constants takes the value named by the constant that the
closure task provided (`exists_closure`); a relation holds at constants iff the generic sequence
commits to it.

* `term_eventually`: from some stage on, every assignment satisfying the state sends the value of
  a term in `G.Model` to its value in `M`.
* **Truth lemma** (`truth`): a committed fact is true in `G.Model`, and the negation of a formula
  is never committed when the formula is true. By induction on the formula; the tasks of
  `OmittingForcing.lean` are exactly what each step needs (atomic facts are decided, so the
  satisfiability of the states settles them; `∀` and `⋀` facts are instantiated at every constant
  and index; implications and negated quantifiers are unfolded once).
-/

universe u v w w₁

namespace FirstOrder

namespace Language

namespace Montalban

namespace Henkin

open BoundedFormulaω

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {η : Ordinal.{w₁}} {n : ℕ}
  {ms : ℕ → ℕ} {a : Fin n → M} {σ : ∀ i, L.BoundedFormulaω Empty (0 + ms i)}

namespace Generic

variable (G : Generic M η a σ)

/-- The fact `f` is committed at some stage. -/
def Mem (f : Fact L) : Prop :=
  ∃ t, f ∈ (G.seq t).facts

/-- The constants ever introduced. -/
def Dom : Set ℕ :=
  {i | ∃ t, i < (G.seq t).k}

theorem exists_stage_of_dom {l : ℕ} {d : Fin l → ℕ} (hd : ∀ i, d i ∈ G.Dom) (t₀ : ℕ) :
    ∃ t ≥ t₀, ∀ i, d i < (G.seq t).k := by
  choose T hT using hd
  refine ⟨max t₀ (Finset.univ.sup T), le_max_left _ _, fun i => (hT i).trans_le (G.k_mono ?_)⟩
  exact (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)

theorem Mem.exists_ge {f : Fact L} (hf : G.Mem f) (t₀ : ℕ) : ∃ t ≥ t₀, f ∈ (G.seq t).facts := by
  obtain ⟨t₁, h⟩ := hf
  exact ⟨max t₀ t₁, le_max_left _ _, G.mem_mono (le_max_right _ _) h⟩

/-- Two committed facts hold together, at a stage as late as wanted, under one assignment. -/
theorem exists_sat {f₁ f₂ : Fact L} (h₁ : G.Mem f₁) (h₂ : G.Mem f₂) (t₀ : ℕ) :
    ∃ t ≥ t₀, ∃ v : ℕ → M, Set.InjOn v (Set.Iio (G.seq t).k) ∧
      (∀ f ∈ (G.seq t).facts, f.Holds v) ∧ f₁.Holds v ∧ f₂.Holds v := by
  obtain ⟨t₁, ht₁, h₁⟩ := Mem.exists_ge G h₁ t₀
  obtain ⟨t, ht, h₂⟩ := Mem.exists_ge G h₂ t₁
  obtain ⟨v, hv, hvf⟩ := (G.valid t).2
  exact ⟨t, ht₁.trans ht, v, hv, hvf, hvf _ (G.mem_mono ht h₁), hvf _ h₂⟩

theorem not_mem_falsum {m : ℕ} {e : Fin m → ℕ} : ¬G.Mem ⟨m, falsum, e⟩ := by
  rintro ⟨t, ht⟩
  obtain ⟨v, -, hv⟩ := (G.valid t).2
  exact realize_falsum.1 (hv _ ht)

/-- A committed fact is processed, with any parameter, at arbitrarily late stages. -/
theorem factDone {m : ℕ} {χ : L.BoundedFormulaω Empty m} {e : Fin m → ℕ}
    (h : G.Mem ⟨m, χ, e⟩) (r t₀ : ℕ) : ∃ t ≥ t₀, FactDone χ e r (G.seq t) (G.seq (t + 1)) := by
  obtain ⟨t₁, ht₁⟩ := h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht₁
  obtain ⟨t, ht, hach⟩ := G.achieve (Sum.inl (j, r)) (max t₀ t₁)
  exact ⟨t, (le_max_left _ _).trans ht, hach _ (G.getElem?_mono ((le_max_right _ _).trans ht) hj)⟩

/-- A committed negation `¬φ` is unfolded once, at some stage. -/
private theorem exists_negDone {m : ℕ} {φ : L.BoundedFormulaω Empty m} {e : Fin m → ℕ}
    (h : G.Mem ⟨m, φ.not, e⟩) : ∃ t, NegDone φ e (G.seq (t + 1)) := by
  obtain ⟨t, -, hd | hd⟩ := G.factDone h 0 0
  · exact ⟨t, hd.2⟩
  · exact absurd ⟨t + 1, hd⟩ G.not_mem_falsum

theorem exists_closure {l : ℕ} (f : L.Functions l) {d : Fin l → ℕ} (hd : ∀ i, d i ∈ G.Dom) :
    ∃ c ∈ G.Dom, G.Mem ⟨l + 1, closureFormula f, (Fin.snoc d c : Fin (l + 1) → ℕ)⟩ := by
  obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_of_dom hd 0
  obtain ⟨t, ht, hach⟩ := G.achieve (Sum.inr (Sum.inl ⟨l, f, d⟩)) t₀
  obtain ⟨c, hc, hmem⟩ := hach fun i => (ht₀ i).trans_le (G.k_mono ht)
  exact ⟨c, ⟨t + 1, hc⟩, ⟨t + 1, hmem⟩⟩

theorem decide {l : ℕ} (R : L.Relations l) {d : Fin l → ℕ} (hd : ∀ i, d i ∈ G.Dom) :
    G.Mem ⟨l, relFormula R, d⟩ ∨ G.Mem ⟨l, (relFormula R).not, d⟩ := by
  obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_of_dom hd 0
  obtain ⟨t, ht, hach⟩ := G.achieve (Sum.inr (Sum.inr (Sum.inl ⟨l, R, d⟩))) t₀
  exact (hach fun i => (ht₀ i).trans_le (G.k_mono ht)).imp (⟨t + 1, ·⟩) (⟨t + 1, ·⟩)

/-- The omitting tasks: at every tuple of constants, the negation of some `Π_η` formula true of
`a` is committed. -/
theorem exists_omitted {e : Fin n → ℕ} (he : ∀ i, e i ∈ G.Dom) :
    ∃ π : L.BoundedFormulaω Empty n, π.IsPi η ∧ π.Realize default a ∧ G.Mem ⟨n, π.not, e⟩ := by
  obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_of_dom he 0
  obtain ⟨t, ht, hach⟩ := G.achieve (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) t₀
  obtain ⟨π, hπ, hπa, hmem⟩ := hach fun i => (ht₀ i).trans_le (G.k_mono ht)
  exact ⟨π, hπ, hπa, ⟨t + 1, hmem⟩⟩

/-- The Scott tasks: every conjunct `σᵢ` is committed at every tuple of constants. -/
theorem scott (i : ℕ) {e : Fin (0 + ms i) → ℕ} (he : ∀ j, e j ∈ G.Dom) :
    G.Mem ⟨0 + ms i, σ i, e⟩ := by
  obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_of_dom he 0
  obtain ⟨t, ht, hach⟩ := G.achieve (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, e⟩)))) t₀
  exact ⟨t + 1, hach fun j => (ht₀ j).trans_le (G.k_mono ht)⟩

/-! ### The structure -/

/-- The limit structure: the constants ever introduced. -/
def Model : Type w :=
  {x : ULift.{w} ℕ // x.down ∈ G.Dom}

instance : Countable G.Model :=
  inferInstanceAs (Countable {x : ULift.{w} ℕ // x.down ∈ G.Dom})

/-- The indices of a tuple of elements. -/
def idx {m : ℕ} (xs : Fin m → G.Model) : Fin m → ℕ :=
  fun i => (xs i).1.down

theorem idx_snoc {m : ℕ} (xs : Fin m → G.Model) (x : G.Model) :
    G.idx (Fin.snoc xs x : Fin (m + 1) → G.Model) = Fin.snoc (G.idx xs) x.1.down :=
  Fin.comp_snoc (fun y : G.Model => y.1.down) xs x

noncomputable instance : L.Structure G.Model where
  funMap f xs := ⟨⟨Classical.choose (G.exists_closure f fun i => (xs i).2)⟩,
    (Classical.choose_spec (G.exists_closure f fun i => (xs i).2)).1⟩
  RelMap {l} R xs := G.Mem ⟨l, relFormula R, G.idx xs⟩

theorem funMap_spec {l : ℕ} (f : L.Functions l) (xs : Fin l → G.Model) :
    G.Mem ⟨l + 1, closureFormula f,
      (Fin.snoc (G.idx xs) (Structure.funMap f xs : G.Model).1.down : Fin (l + 1) → ℕ)⟩ :=
  (Classical.choose_spec (G.exists_closure f fun i => (xs i).2)).2

theorem relMap_iff {l : ℕ} (R : L.Relations l) (xs : Fin l → G.Model) :
    Structure.RelMap R xs ↔ G.Mem ⟨l, relFormula R, G.idx xs⟩ :=
  Iff.rfl

/-- From some stage on, an assignment satisfying the state sends the value of a term in the
limit structure to its value in `M`. -/
theorem term_eventually {m : ℕ} (τ : L.Term (Empty ⊕ Fin m)) (xs : Fin m → G.Model) :
    ∃ t₀, ∀ t ≥ t₀, ∀ v : ℕ → M, (∀ f ∈ (G.seq t).facts, f.Holds v) →
      v (τ.realize (Sum.elim default xs)).1.down =
        τ.realize (Sum.elim default (v ∘ G.idx xs)) := by
  induction τ with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · exact ⟨0, fun _ _ _ _ => rfl⟩
  | func f ts ih =>
    choose T hT using ih
    obtain ⟨tc, htc⟩ := G.funMap_spec f fun i => (ts i).realize (Sum.elim default xs)
    refine ⟨max tc (Finset.univ.sup T), fun t ht v hv => ?_⟩
    have hc := hv _ (G.mem_mono ((le_max_left _ _).trans ht) htc)
    rw [Fact.Holds, realize_closureFormula] at hc
    simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last] at hc
    simp only [Term.realize]
    rw [← hc]
    exact congrArg _ (funext fun i =>
      hT i t ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans ht)) v hv)

/-- Values of finitely many terms: a stage from which the term lemma applies to all of them and
their values are constants in use. -/
theorem exists_stage_terms {m l : ℕ} (ts : Fin l → L.Term (Empty ⊕ Fin m))
    (xs : Fin m → G.Model) (t₀ : ℕ) :
    ∃ t₁ ≥ t₀, ∀ t ≥ t₁, (∀ i, ((ts i).realize (Sum.elim default xs)).1.down < (G.seq t).k) ∧
      ∀ v : ℕ → M, (∀ f ∈ (G.seq t).facts, f.Holds v) →
        ∀ i, v ((ts i).realize (Sum.elim default xs)).1.down =
          (ts i).realize (Sum.elim default (v ∘ G.idx xs)) := by
  choose T hT using fun i => G.term_eventually (ts i) xs
  obtain ⟨t₂, ht₂, hk⟩ := G.exists_stage_of_dom
    (d := fun i => ((ts i).realize (Sum.elim default xs)).1.down)
    (fun i => ((ts i).realize (Sum.elim default xs) : G.Model).2)
    (max t₀ (Finset.univ.sup T))
  refine ⟨t₂, (le_max_left _ _).trans ht₂, fun t ht => ⟨fun i => (hk i).trans_le (G.k_mono ht),
    fun v hv i => hT i t ?_ v hv⟩⟩
  exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans (ht₂.trans ht))

/-- **The truth lemma.** A committed fact is true in the limit structure, and a formula whose
negation is committed is false there. -/
theorem truth {m : ℕ} (φ : L.BoundedFormulaω Empty m) :
    ∀ xs : Fin m → G.Model, (G.Mem ⟨m, φ, G.idx xs⟩ → φ.Realize default xs) ∧
      (G.Mem ⟨m, φ.not, G.idx xs⟩ → ¬φ.Realize default xs) := by
  induction φ with
  | falsum => exact fun _ => ⟨fun h => absurd h G.not_mem_falsum, fun _ h => h⟩
  | equal t₁ t₂ =>
    intro xs
    obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_terms ![t₁, t₂] xs 0
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ht₀
    refine ⟨fun h => ?_, fun h heq => ?_⟩
    · obtain ⟨t, ht, v, hinj, hall, hf, -⟩ := G.exists_sat h h t₀
      obtain ⟨⟨hk₁, hk₂⟩, hval⟩ := ht₀ t ht
      obtain ⟨hv₁, hv₂⟩ := hval v hall
      rw [Fact.Holds, realize_equal] at hf
      rw [realize_equal]
      exact Subtype.ext (ULift.ext (hinj hk₁ hk₂ (by rw [hv₁, hv₂]; exact hf)))
    · obtain ⟨t, ht, v, -, hall, hf, -⟩ := G.exists_sat h h t₀
      obtain ⟨hv₁, hv₂⟩ := (ht₀ t ht).2 v hall
      rw [Fact.Holds, realize_not, realize_equal, ← hv₁, ← hv₂] at hf
      rw [realize_equal] at heq
      exact hf (by rw [heq])
  | rel R ts =>
    intro xs
    obtain ⟨t₀, -, ht₀⟩ := G.exists_stage_terms ts xs 0
    let d : Fin _ → ℕ := fun i => ((ts i).realize (Sum.elim default xs)).1.down
    -- at a late stage, a satisfying assignment makes `R(ts)` true iff it makes `R` true at `d`
    have key : ∀ t ≥ t₀, ∀ v : ℕ → M, (∀ f ∈ (G.seq t).facts, f.Holds v) →
        (Fact.Holds v ⟨_, rel R ts, G.idx xs⟩ ↔ Fact.Holds v ⟨_, relFormula R, d⟩) := by
      intro t ht v hall
      unfold Fact.Holds
      rw [realize_rel, realize_relFormula]
      exact iff_of_eq (congrArg (Structure.RelMap R)
        (funext fun i => ((ht₀ t ht).2 v hall i).symm))
    refine ⟨fun h => ?_, fun h hR => ?_⟩
    · rw [realize_rel]
      refine (G.decide R (fun i => ((ts i).realize (Sum.elim default xs)).2)).resolve_right ?_
      intro h'
      obtain ⟨t, ht, v, -, hall, hf, hf'⟩ := G.exists_sat h h' t₀
      exact realize_not.1 hf' ((key t ht v hall).1 hf)
    · rw [realize_rel] at hR
      obtain ⟨t, ht, v, -, hall, hf, hf'⟩ := G.exists_sat h hR t₀
      exact realize_not.1 hf ((key t ht v hall).2 hf')
  | imp φ ψ ihφ ihψ =>
    intro xs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, -, hd⟩ := G.factDone h 0 0
      rw [realize_imp]
      rcases hd with ⟨h₁, -⟩ | h₂
      · exact fun hφ => absurd hφ ((ihφ xs).2 ⟨t + 1, h₁⟩)
      · exact fun _ => (ihψ xs).1 ⟨t + 1, h₂⟩
    · obtain ⟨t, h₁, h₂⟩ := exists_negDone G h
      rw [realize_imp, not_imp]
      exact ⟨(ihφ xs).1 ⟨t + 1, h₁⟩, (ihψ xs).2 ⟨t + 1, h₂⟩⟩
  | all φ ih =>
    intro xs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [realize_all]
      intro x
      obtain ⟨tx, hx⟩ := x.2
      obtain ⟨t, ht, hd⟩ := G.factDone h x.1.down tx
      have := (ih (Fin.snoc xs x)).1
      rw [idx_snoc] at this
      exact this ⟨t + 1, hd (hx.trans_le (G.k_mono ht))⟩
    · obtain ⟨t, d, hd, hmem⟩ := exists_negDone G h
      rw [realize_all]
      intro hall
      let x : G.Model := ⟨⟨d⟩, ⟨t + 1, hd⟩⟩
      have := (ih (Fin.snoc xs x)).2
      rw [idx_snoc] at this
      exact this ⟨t + 1, hmem⟩ (hall x)
  | iInf fs ih =>
    intro xs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [realize_iInf]
      intro i
      obtain ⟨t, -, hd⟩ := G.factDone h i 0
      exact (ih i xs).1 ⟨t + 1, hd⟩
    · obtain ⟨t, i, hmem⟩ := exists_negDone G h
      rw [realize_iInf]
      exact fun hall => (ih i xs).2 ⟨t + 1, hmem⟩ (hall i)

end Generic

end Henkin

end Montalban

end Language

end FirstOrder
