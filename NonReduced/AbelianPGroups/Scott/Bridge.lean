/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.AddGroup
import InfinitaryLogic.BackForth
import AbelianPGroups.Tuples.Basic
import AbelianPGroups.BackForth.Defs
import AbelianPGroups.BackForth.Lemmas
import AbelianPGroups.Targets.Scott

/-!
# The bridge between the two halves

This file joins the language-generic library `InfinitaryLogic` to `AbelianPGroups`. In the language
`Language.addGroup = {0, -, +}`:

* every integer combination `∑ cᵢ • xᵢ` is the value of a term (`addGroup.comb c`), and every term
  in `Fin n` has the value `∑ cᵢ • xᵢ` for coefficients `termCoeff t` read off the term, the same in
  every abelian group (`realize_eq_tupleComb_termCoeff`);
* hence two tuples have the same atomic type iff they are `QFEquiv` (target
  `AbelianPGroups.SameAtomicTypeIff`, proved as `sameAtomicTypeIff`);
* hence the generic back-and-forth relation `Language.addGroup.BF γ a b` is `BFRel γ a b`, with the
  same orientation (challenges in the right-hand group, answers in the left) and the same ordinal
  universe (target `AbelianPGroups.Bridge`, proved as `bridge`);
* direct sums for `Language.addGroup.BF`, transported from `bfRelDirectSum`
  (`Targets.BFRelDirectSum`, [Sc, Lemma 2.7]) along the bridge (`BF.directSum`).

References: [Sc, Section 2.1]; [M, Definition 5.1].

## Main definitions
* (`FirstOrder.Language.addGroup.zsmul k t`, the term `k • t` for `k : ℤ`, and `realize_zsmul`
  are in `InfinitaryLogic/AddGroup.lean`)
* `FirstOrder.Language.addGroup.comb c`: the term `∑ i, c i • xᵢ` in the variables `Fin n`
* `FirstOrder.Language.addGroup.termCoeff t`: the integer coefficients of a term in `Fin n`

## Main results
* `realize_comb : (comb c).realize a = tupleComb a c`,
  `realize_eq_tupleComb_termCoeff`, `termCoeff_comb`
* `sameAtomicType_iff_qfEquiv`, `sameAtomicTypeIff : SameAtomicTypeIff`
* `bf_iff_bfRel`, `bridge : Bridge`
* `BF.directSum`
-/

universe u

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language.addGroup

variable {α : Type*}

/-! ### Integer multiples and integer combinations as terms -/

/-- The term `∑ i, c i • xᵢ` in the variables `Fin n`, as a right fold:
`comb c = zsmul (c 0) x₀ + (comb (c ∘ succ)).relabel succ`; `comb` of the empty family is `0`. -/
def comb : ∀ {n : ℕ}, (Fin n → ℤ) → Language.addGroup.Term (Fin n)
  | 0, _ => 0
  | _ + 1, c => zsmul (c 0) (Term.var 0) + (comb (fun i => c i.succ)).relabel Fin.succ

/-- The term `comb c` realizes as the integer combination `tupleComb a c`. -/
theorem realize_comb {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (c : Fin n → ℤ) (a : Fin n → G), (comb c).realize a = AbelianPGroups.tupleComb a c
  | 0, c, a => by simp [comb, AbelianPGroups.tupleComb_apply]
  | n + 1, c, a => by
    rw [comb, realize_add, realize_zsmul, Term.realize_relabel, Term.realize_var,
      AbelianPGroups.tupleComb_apply, Fin.sum_univ_succ, realize_comb,
      AbelianPGroups.tupleComb_apply]
    rfl

/-- Sanity: in `ℤ`, the term `comb ![2, -3]` evaluated at `(5, 1)` is `7`. -/
example : (comb (![2, -3] : Fin 2 → ℤ)).realize (![5, 1] : Fin 2 → ℤ) = 7 := by
  rw [realize_comb, AbelianPGroups.tupleComb_apply]
  simp [Fin.sum_univ_two]

/-! ### Coefficients of a term -/

/-- The integer coefficients of a term in the variables `Fin n`: a variable `xᵢ` has coefficient
vector `Pi.single i 1`, `0` has `0`, and `-`, `+` act coefficientwise. It does not depend on a
group: `realize_eq_tupleComb_termCoeff`. -/
def termCoeff {n : ℕ} : Language.addGroup.Term (Fin n) → (Fin n → ℤ)
  | .var i => Pi.single i 1
  | .func addGroupFunc.zero _ => 0
  | .func addGroupFunc.neg ts => -termCoeff (ts 0)
  | .func addGroupFunc.add ts => termCoeff (ts 0) + termCoeff (ts 1)

/-- Every term in `Fin n` realizes, in every abelian group, as the combination of the tuple with
the term's coefficients. -/
theorem realize_eq_tupleComb_termCoeff {G : Type*} [AddCommGroup G] {n : ℕ} (a : Fin n → G) :
    ∀ t : Language.addGroup.Term (Fin n), t.realize a = AbelianPGroups.tupleComb a (termCoeff t)
  | .var i => by rw [termCoeff, AbelianPGroups.tupleComb_single, Term.realize_var]
  | .func addGroupFunc.zero ts => by
    rw [termCoeff, map_zero]
    rfl
  | .func addGroupFunc.neg ts => by
    rw [termCoeff, map_neg, ← realize_eq_tupleComb_termCoeff a (ts 0)]
    rfl
  | .func addGroupFunc.add ts => by
    rw [termCoeff, map_add, ← realize_eq_tupleComb_termCoeff a (ts 0),
      ← realize_eq_tupleComb_termCoeff a (ts 1)]
    rfl

/-- Sanity: the coefficients of `comb c` are `c`, checked through a free group (`Fin n → ℤ` at the
standard basis). -/
theorem termCoeff_comb {n : ℕ} (c : Fin n → ℤ) : termCoeff (comb c) = c := by
  have h := realize_eq_tupleComb_termCoeff (fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) (comb c)
  rw [realize_comb] at h
  have key : ∀ d : Fin n → ℤ,
      AbelianPGroups.tupleComb (fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) d = d := by
    intro d
    rw [AbelianPGroups.tupleComb_apply]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [key, key] at h
  exact h.symm

end FirstOrder.Language.addGroup

namespace AbelianPGroups

open FirstOrder.Language.addGroup

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-! ### Same atomic type is `QFEquiv` -/

/-- Same atomic type in `{0, -, +}` gives the same integer linear relations (take `t₁ = comb c`,
`t₂ = 0`). -/
theorem qfEquiv_of_sameAtomicType {a : Fin n → A} {b : Fin n → B}
    (h : Language.addGroup.SameAtomicType a b) : QFEquiv a b := by
  intro c
  have := h.1 (comb c) 0
  rwa [realize_comb, realize_comb, realize_zero, realize_zero] at this

/-- The same integer linear relations give the same atomic type: `t₁ = t₂` holds at `a` iff the
combination with coefficients `termCoeff t₁ - termCoeff t₂` vanishes; there are no relation
symbols. -/
theorem sameAtomicType_of_qfEquiv {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) :
    Language.addGroup.SameAtomicType a b := by
  refine ⟨fun t₁ t₂ => ?_, fun R => isEmptyElim R⟩
  rw [realize_eq_tupleComb_termCoeff a, realize_eq_tupleComb_termCoeff a,
    realize_eq_tupleComb_termCoeff b, realize_eq_tupleComb_termCoeff b, ← sub_eq_zero,
    ← map_sub, ← sub_eq_zero (a := (tupleComb b) _), ← map_sub]
  exact h _

theorem sameAtomicType_iff_qfEquiv {a : Fin n → A} {b : Fin n → B} :
    Language.addGroup.SameAtomicType a b ↔ QFEquiv a b :=
  ⟨qfEquiv_of_sameAtomicType, sameAtomicType_of_qfEquiv⟩

/-- **Target `SameAtomicTypeIff`**, proved. -/
theorem sameAtomicTypeIff : SameAtomicTypeIff.{u} :=
  fun _ _ _ _ _ _ _ => sameAtomicType_iff_qfEquiv

/-! ### The bridge `Language.addGroup.BF = BFRel` -/

/-- The generic back-and-forth relation in `{0, -, +}` is `BFRel`, level by level, with the same
orientation. Induction on `γ`; the case `γ = 0` is `sameAtomicType_iff_qfEquiv`, and for `γ ≠ 0`
both relations are the game clause (`bf_iff_of_ne_zero`, `bfRel_iff_of_ne_zero`). -/
theorem bf_iff_bfRel (γ : Ordinal.{u}) :
    ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      Language.addGroup.BF γ a b ↔ BFRel γ a b := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro A B _ _ n a b
    rcases eq_or_ne γ 0 with rfl | hγ
    · rw [bf_zero_iff, bfRel_zero_iff]
      exact sameAtomicType_iff_qfEquiv
    · rw [bf_iff_of_ne_zero hγ, bfRel_iff_of_ne_zero hγ]
      exact forall₂_congr fun γ' hγ' => forall₂_congr fun m d => exists_congr fun c =>
        ih γ' hγ' (Fin.append b d) (Fin.append a c)

/-- **Target `Bridge`**, proved. -/
theorem bridge : Bridge.{u} :=
  fun _ _ _ _ γ _ a b => bf_iff_bfRel γ a b

/-- Sanity: at level `1` the bridge gives the one-round game with `QFEquiv` answers (the atomic
clause of `L.BF` is implied by the round with `m = 0`). -/
example {a : Fin n → A} {b : Fin n → B} :
    Language.addGroup.BF (1 : Ordinal.{u}) a b ↔
      ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        QFEquiv (Fin.append b d) (Fin.append a c) := by
  rw [bf_iff_bfRel, ← zero_add (1 : Ordinal.{u}), bfRel_add_one_iff]
  simp only [bfRel_zero_iff]

/-! ### Direct sums for `Language.addGroup.BF` -/

/-- **Direct sums** in the language `{0, -, +}` ([Sc, Lemma 2.7]): if
`(A, a) ≤_γ (B, b)` then `(C × A, (w, 0) ++ (0, a)) ≤_γ (C × B, (w, 0) ++ (0, b))`. The algebra
statement is `bfRelDirectSum` (`Targets.BFRelDirectSum`); this is its transport along `bridge`. -/
theorem BF.directSum {C : Type u} [AddCommGroup C] {γ : Ordinal.{u}} {k : ℕ} (w : Fin k → C)
    {a : Fin n → A} {b : Fin n → B} (h : Language.addGroup.BF γ a b) :
    Language.addGroup.BF γ
      (Fin.append (fun i => ((w i, 0) : C × A)) (fun i => ((0, a i) : C × A)))
      (Fin.append (fun i => ((w i, 0) : C × B)) (fun i => ((0, b i) : C × B))) := by
  rw [bf_iff_bfRel] at h ⊢
  exact bfRelDirectSum γ w a b h

end AbelianPGroups
