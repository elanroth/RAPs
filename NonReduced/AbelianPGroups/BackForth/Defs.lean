/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Tuples.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The back-and-forth relations `(A, ā) ≤_γ (B, b̄)` on abelian groups

[M] (= [ACM26, Definition 1.1]): `(A, ā) ≤_0 (B, b̄)` if `ā` and `b̄` satisfy the same
quantifier-free formulas; for `γ > 0`, `(A, ā) ≤_γ (B, b̄)` if for every `γ' < γ` and every tuple
`d̄` in `B` there is a tuple `c̄` in `A` with `(B, b̄d̄) ≤_{γ'} (A, āc̄)`.

**Orientation (fixed; do not re-derive it from the letters).** The challenge `d̄` is chosen in the
right-hand structure `B`, the answer `c̄` in the left-hand structure `A`, and the recursive call has
`B` on the left. The map `g` of Theorem W goes from `⟨b̄⟩ ≤ B` to `⟨ā⟩ ≤ A`. For `γ ≥ 1`,
`(A, ā) ≤_γ (B, b̄)` means every `Σ_γ` formula true of `b̄` in `B` is true of `ā` in `A`.

`BFRel γ a b` is defined directly on abelian groups, by well-founded recursion on `γ : Ordinal.{u}`,
over all tuples of all lengths. The language is `(0, +, -)`; the quantifier-free type is `QFEquiv`.
The two clauses below are exactly the two clauses of the definition in [M]: the first is vacuous for
`γ ≠ 0`, the second for `γ = 0`.

Both groups live in one universe `u` (the recursive call swaps them) and the levels are in
`Ordinal.{u}`. The relation does not depend on `p` and takes no `p` argument.

## Main definitions
* `AbelianPGroups.BFRel γ a b` (`(A, ā) ≤_γ (B, b̄)`)

## Main results
* `bfRel_iff` (unfolding), `bfRel_zero_iff`, `bfRel_iff_of_ne_zero`.
* `BFRel.qfEquiv` (`≤_γ` implies `≤_0`), `BFRel.mono` (`≤_γ` implies `≤_{γ'}` for `γ' ≤ γ`),
  `BFRel.swap_of_lt` (`≤_γ` implies the reversed `≤_{γ'}` for `γ' < γ`).
* Successor and limit forms: `bfRel_add_one_iff` (`≤_{γ+1}` is one round answered at `≤_γ`),
  `bfRel_iff_forall_lt_of_isSuccLimit` (at a limit, `≤_λ` iff `≤_γ` for every `γ < λ`),
  `BFRel.symm_of_isSuccLimit`; `BFRel.exists_snoc` (one-element challenge with `Fin.snoc`),
  `bfRel_elim0_add_one_iff` (empty tuples).
* `BFRel.refl`; reindexing `BFRel.comp` (along any `f : Fin k → Fin n`) and `BFRel.of_append`
  (restriction to an initial segment); permutations and associativity of `Fin.append` all reduce
  to `BFRel.comp`.

## Using `BFRel` in proofs
* `BFRel` is defined by well-founded recursion and is irreducible: unfold it only with
  `rw [bfRel_iff]`, `bfRel_zero_iff`, `bfRel_iff_of_ne_zero`, `bfRel_add_one_iff` or
  `bfRel_iff_forall_lt_of_isSuccLimit`.
* **Never** `simp [bfRel_iff]` or `simp only [bfRel_iff]`: the unfolding lemma has `BFRel` on both
  sides, so `simp` loops ("Possibly looping simp theorem", then "maximum recursion depth has been
  reached"). Use `rw`, once per unfolding.
* Successor levels are written `γ + 1` (never `Order.succ γ`; normalize with
  `Order.succ_eq_add_one`).
* State lemmas about `BFRel` with the level implicit (`{γ}`), so that dot notation `h.comp f` does
  not feed `f` to `γ`.
-/

universe u

namespace AbelianPGroups

/-- **The back-and-forth relation** `(A, ā) ≤_γ (B, b̄)` ([M]; [BF, Section 1,
Orientation]). Base case: `ā`, `b̄` satisfy the same quantifier-free formulas
(`QFEquiv a b`). For `γ > 0`: for every `γ' < γ` and every tuple `d : Fin m → B` there is
`c : Fin m → A` with `(B, b̄d̄) ≤_{γ'} (A, āc̄)`. Empty tuples (`n = 0`) give the parameter-free
relation `A ≤_γ B`. -/
def BFRel (γ : Ordinal.{u}) {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) : Prop :=
  (γ = 0 → QFEquiv a b) ∧
    ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
      BFRel γ' (Fin.append b d) (Fin.append a c)
termination_by γ

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

theorem bfRel_iff {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} :
    BFRel γ a b ↔ (γ = 0 → QFEquiv a b) ∧
      ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        BFRel γ' (Fin.append b d) (Fin.append a c) := by
  rw [BFRel]

/-- `≤_0` is quantifier-free equivalence. -/
theorem bfRel_zero_iff {a : Fin n → A} {b : Fin n → B} : BFRel 0 a b ↔ QFEquiv a b := by
  rw [bfRel_iff]
  exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun γ' hγ' => absurd hγ' not_lt_zero⟩⟩

/-- For `γ ≠ 0`, `≤_γ` is the back-and-forth clause alone. -/
theorem bfRel_iff_of_ne_zero {γ : Ordinal.{u}} (hγ : γ ≠ 0) {a : Fin n → A} {b : Fin n → B} :
    BFRel γ a b ↔ ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
      BFRel γ' (Fin.append b d) (Fin.append a c) := by
  rw [bfRel_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun h0 => absurd h0 hγ, h⟩⟩

/-- `≤_γ` implies `≤_0` ([M], after the definition). -/
theorem BFRel.qfEquiv {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b) :
    QFEquiv a b := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact bfRel_zero_iff.1 h
  · obtain ⟨c, hc⟩ := (bfRel_iff_of_ne_zero hγ).1 h 0 (pos_iff_ne_zero.2 hγ) 0 Fin.elim0
    exact (bfRel_zero_iff.1 hc).of_append.symm

/-- **Monotonicity** ([M], after the definition): `≤_γ` implies `≤_{γ'}` for `γ' ≤ γ`. -/
theorem BFRel.mono {γ γ' : Ordinal.{u}} (hγ' : γ' ≤ γ) {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) : BFRel γ' a b := by
  rcases eq_or_ne γ' 0 with rfl | h0
  · exact bfRel_zero_iff.2 h.qfEquiv
  · have hγ : γ ≠ 0 := fun hγ => h0 (le_antisymm (hγ ▸ hγ') zero_le)
    exact (bfRel_iff_of_ne_zero h0).2 fun δ hδ =>
      (bfRel_iff_of_ne_zero hγ).1 h δ (hδ.trans_le hγ')

theorem fin_append_elim0' {α : Type*} (u : Fin n → α) (v : Fin 0 → α) : Fin.append u v = u := by
  rw [Subsingleton.elim v Fin.elim0, Fin.append_elim0]
  rfl

/-- `(A, ā) ≤_γ (B, b̄)` and `γ' < γ` give `(B, b̄) ≤_{γ'} (A, ā)` (take the empty challenge). -/
theorem BFRel.swap_of_lt {γ γ' : Ordinal.{u}} (hγ' : γ' < γ) {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) : BFRel γ' b a := by
  have hγ : γ ≠ 0 := (lt_of_le_of_lt zero_le hγ').ne'
  obtain ⟨c, hc⟩ := (bfRel_iff_of_ne_zero hγ).1 h γ' hγ' 0 Fin.elim0
  rwa [fin_append_elim0', fin_append_elim0'] at hc

/-! ### Successor and limit forms, reflexivity, symmetry at limits -/

/-- **Successor form.** `≤_{γ+1}` is one round of challenges answered at `≤_γ`. -/
theorem bfRel_add_one_iff {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} :
    BFRel (γ + 1) a b ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A, BFRel γ (Fin.append b d) (Fin.append a c) := by
  rw [bfRel_iff_of_ne_zero (by simp)]
  refine ⟨fun h m d => h γ (Order.lt_add_one_iff.2 le_rfl) m d, fun h γ' hγ' m d => ?_⟩
  obtain ⟨c, hc⟩ := h m d
  exact ⟨c, hc.mono (Order.lt_add_one_iff.1 hγ')⟩

/-- **Limit form.** At a limit `λ`, `≤_λ` holds iff `≤_γ` holds for every `γ < λ`. -/
theorem bfRel_iff_forall_lt_of_isSuccLimit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    {a : Fin n → A} {b : Fin n → B} : BFRel l a b ↔ ∀ γ < l, BFRel γ a b := by
  refine ⟨fun h γ hγ => h.mono hγ.le, fun h => (bfRel_iff_of_ne_zero hl.ne_bot).2 ?_⟩
  exact fun γ hγ => bfRel_add_one_iff.1 (h (γ + 1) (hl.add_one_lt hγ))

/-- Reflexivity: `(A, ā) ≤_γ (A, ā)`. -/
theorem BFRel.refl (γ : Ordinal.{u}) (a : Fin n → A) : BFRel γ a a := by
  induction γ using WellFoundedLT.induction generalizing n with
  | ind γ ih =>
    rw [bfRel_iff]
    exact ⟨fun _ c => Iff.rfl, fun γ' hγ' m d => ⟨d, ih γ' hγ' _⟩⟩

/-- At a limit level the relation is symmetric. -/
theorem BFRel.symm_of_isSuccLimit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    {a : Fin n → A} {b : Fin n → B} (h : BFRel l a b) : BFRel l b a :=
  (bfRel_iff_forall_lt_of_isSuccLimit hl).2 fun _ hγ =>
    (h.mono (hl.add_one_lt hγ).le).swap_of_lt (Order.lt_add_one_iff.2 le_rfl)

/-! ### Reindexing -/

/-- The index map used at the recursive step of `BFRel.comp`. -/
theorem fin_append_comp {α : Type*} {k m : ℕ} (x : Fin n → α) (y : Fin m → α)
    (f : Fin k → Fin n) :
    Fin.append x y ∘ Fin.append (Fin.castAdd m ∘ f) (Fin.natAdd n) = Fin.append (x ∘ f) y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **Reindexing.** `≤_γ` is preserved by reindexing both tuples along the same map
`f : Fin k → Fin n` (restriction, permutation, duplication of entries). -/
theorem BFRel.comp {γ : Ordinal.{u}} {k : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (f : Fin k → Fin n) : BFRel γ (a ∘ f) (b ∘ f) := by
  induction γ using WellFoundedLT.induction generalizing A B n k with
  | ind γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨fun h0 => (h.1 h0).comp f, fun γ' hγ' m d => ?_⟩
    obtain ⟨c, hc⟩ := h.2 γ' hγ' m d
    refine ⟨c, ?_⟩
    have := ih γ' hγ' hc (Fin.append (Fin.castAdd m ∘ f) (Fin.natAdd n))
    rwa [fin_append_comp, fin_append_comp] at this

/-- Restriction to an initial segment. -/
theorem BFRel.of_append {γ : Ordinal.{u}} {m : ℕ} {a : Fin n → A} {a' : Fin m → A}
    {b : Fin n → B} {b' : Fin m → B} (h : BFRel γ (Fin.append a a') (Fin.append b b')) :
    BFRel γ a b := by
  have := h.comp (Fin.castAdd m)
  simpa [Function.comp_def] using this

/-! ### One-element and parameter-free successor forms -/

/-- One-element challenge in the successor form: from `(A, ā) ≤_{γ+1} (B, b̄)` and `d ∈ B`,
some `c ∈ A` gives `(B, b̄d) ≤_γ (A, āc)` (with `Fin.snoc`). -/
theorem BFRel.exists_snoc {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (γ + 1) a b) (d : B) :
    ∃ c : A, BFRel γ (Fin.snoc b d : Fin (n + 1) → B) (Fin.snoc a c : Fin (n + 1) → A) := by
  rw [bfRel_add_one_iff] at h
  obtain ⟨c, hc⟩ := h 1 (fun _ => d)
  refine ⟨c 0, ?_⟩
  have e : ∀ {X : Type u} (x : Fin n → X) (y : X),
      (Fin.snoc x y : Fin (n + 1) → X) = Fin.append x (fun _ : Fin 1 => y) := by
    intro X x y; rw [Fin.append_right_eq_snoc]
  rw [e, e]
  have hc0 : c = fun _ => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rwa [hc0] at hc

/-- Parameter-free successor form: `(A) ≤_{γ+1} (B)` (empty tuples) iff every tuple `d̄` of `B`
is answered by a tuple `c̄` of `A` with `(B, d̄) ≤_γ (A, c̄)`. -/
theorem bfRel_elim0_add_one_iff {γ : Ordinal.{u}} :
    BFRel (γ + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A, BFRel γ d c := by
  have e' : ∀ {X : Type u} {m : ℕ} (x : Fin m → X),
      (Fin.append (Fin.elim0 : Fin 0 → X) x) ∘ Fin.natAdd 0 = x := fun x => funext fun i => by simp
  rw [bfRel_add_one_iff]
  refine forall₂_congr fun m d => exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
  · have := h.comp (Fin.natAdd 0)
    rwa [e', e'] at this
  · rw [Fin.elim0_append, Fin.elim0_append]
    exact h.comp _

end AbelianPGroups
