/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Formula
import InfinitaryLogic.AddGroup
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Arithmetic
import AbelianPGroups.ForMathlib.Ordinal

/-!
# Barker's formulas `φ_β`, `ψ_β`: syntax and classes

For an ordinal `β`, Barker's formula `φ_β(x)` says "`x ∈ G_β`" and `ψ_β(x)` says "`x ∈ P_β`",
`P_β = G_β[p]` ([Sc, Section 2.4], the display before Lemma 2.4;
[M, Definition 4.1]):

* `φ₀(x) ≡ x = x`,
* `φ_{β+1}(x) ≡ ∃ y (φ_β(y) ∧ p·y = x)`,
* `φ_λ(x) ≡ ⋀_{β < λ} φ_β(x)` for a limit `λ`,
* `ψ_β(x) ≡ p·x = 0 ∧ φ_β(x)`.

The formulas are **families indexed by terms**: `phi p β t` is
`φ_β(t)` for a term `t` in any number `n` of variables, so the sentences of the table
(`Scott/Definability/Table.lean`) apply them at any variable inside a block of quantifiers, and
no formula substitution is ever needed. The recursion is `Ordinal.limitRecOn` on `β`. At a limit
`λ` the conjunction runs over an enumeration `enumIio λ : ℕ → Ordinal` of `Iio λ`, which is onto
`Iio λ` when `λ` is countable (`exists_enumIio_eq`).

Only syntax and classes are here; the meanings (`φ_β` defines `G_β`) are in
`Scott/Definability/Meaning.lean`.

## Main definitions
* `enumIio β`: an enumeration of `Iio β` (onto when `Iio β` is countable and `β ≠ 0`)
* `phi p β t`, `psi p β t`

## Main results
* unfolding: `phi_zero`, `phi_add_one`, `phi_of_isSuccLimit`, `enumIio_lt`, `exists_enumIio_eq`,
  `countable_Iio_omega0_mul_add`
* classes ([Sc, Lemma 2.4]): `phi_isPi` (`φ_{ω·γ}` is `Π_{2γ}`), `phi_isSigma`
  (`φ_{ω·γ+k}`, `k ≥ 1`, is `Σ_{2γ+1}`), and the same for `psi`; `phi_isQF_zero`
* sanity: `realize_phi_one` (`φ₁(t)` says `t ∈ pH`), `phi_omega0_not_isQF`
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaω Ordinal

open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace Definability

/-- Terms of the language of groups in `n` variables (free variables `Empty`,
the `n` variables are bound variables read at a tuple). -/
abbrev GTerm (n : ℕ) := Language.addGroup.Term (Empty ⊕ Fin n)

/-- Formulas of `L_{ω₁ω}` in the language of groups in `n` variables. -/
abbrev GFormula (n : ℕ) := Language.addGroup.BoundedFormulaω Empty n

/-! ### Enumerating `Iio β` -/

/-- An enumeration `ℕ → Ordinal` of `Iio β`, used for Barker's conjunction at a limit. When
`Iio β` is countable and `β ≠ 0`, it is a chosen map onto `Iio β` (`exists_enumIio_eq`).
Degenerate cases: when `β = 0` or `Iio β` is uncountable it is the constant `0`. In every case
`enumIio β i < β` as soon as `β ≠ 0` (`enumIio_lt`), which is all the recursion needs; for an
uncountable limit `λ` the formula `φ_λ` is therefore junk (it is not a formula of `L_{ω₁ω}` in
[Sc] either), and every meaning statement assumes countability. -/
noncomputable def enumIio (β : Ordinal.{u}) : ℕ → Ordinal.{u} :=
  haveI := Classical.propDecidable
  if h : (Set.Iio β).Countable ∧ β ≠ 0 then
    Classical.choose (h.1.exists_eq_range ⟨0, Set.mem_Iio.2 (pos_iff_ne_zero.2 h.2)⟩)
  else fun _ => 0

private theorem enumIio_eq_choose {β : Ordinal.{u}} (h : (Set.Iio β).Countable ∧ β ≠ 0) :
    enumIio β = Classical.choose
      (h.1.exists_eq_range ⟨0, Set.mem_Iio.2 (pos_iff_ne_zero.2 h.2)⟩) := by
  rw [enumIio, dite_eq_left h]

private theorem range_enumIio {β : Ordinal.{u}} (h : (Set.Iio β).Countable ∧ β ≠ 0) :
    Set.Iio β = Set.range (enumIio β) := by
  rw [enumIio_eq_choose h]
  exact Classical.choose_spec
    (h.1.exists_eq_range ⟨0, Set.mem_Iio.2 (pos_iff_ne_zero.2 h.2)⟩)

theorem enumIio_lt {β : Ordinal.{u}} (hβ : β ≠ 0) (i : ℕ) : enumIio β i < β := by
  by_cases h : (Set.Iio β).Countable ∧ β ≠ 0
  · exact (Set.ext_iff.1 (range_enumIio h) _).2 ⟨i, rfl⟩
  · rw [enumIio, dite_eq_right h]
    exact pos_iff_ne_zero.2 hβ

/-- For countable `Iio β`, `enumIio β` is onto `Iio β`. -/
theorem exists_enumIio_eq {β β' : Ordinal.{u}} (hc : (Set.Iio β).Countable) (h : β' < β) :
    ∃ i, enumIio β i = β' :=
  (Set.ext_iff.1 (range_enumIio ⟨hc, ne_bot_of_gt h⟩) β').1 h

/-- The levels `ω·γ + k` of the table are countable when `γ` is: the hypothesis `γ.card ≤ ℵ₀` of
the targets gives the enumerations the meaning proofs need. -/
theorem countable_Iio_omega0_mul_add {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀) (k : ℕ) :
    (Set.Iio (ω * γ + k)).Countable := by
  rw [countable_Iio_iff, card_add, card_mul, card_omega0, card_nat]
  exact Cardinal.add_le_aleph0.2
    ⟨(mul_le_mul' le_rfl hγ).trans Cardinal.aleph0_mul_aleph0.le, Cardinal.natCast_le_aleph0⟩

/-! ### Barker's formulas -/

/-- The recursion behind `phi`, with the number of variables explicit. -/
noncomputable def phiAux (p : ℕ) (β : Ordinal.{u}) : ∀ n : ℕ, GTerm n → GFormula n :=
  Ordinal.limitRecOn (motive := fun _ => ∀ n : ℕ, GTerm n → GFormula n) β
    (fun _ t => equal t t)
    (fun _ φ n t =>
      (φ (n + 1) (Term.var (Sum.inr (Fin.last n))) ⊓
        equal (addGroup.smul p (Term.var (Sum.inr (Fin.last n)))) t.liftBound).ex)
    (fun β hβ φ n t => iInf fun i => φ (enumIio β i) (enumIio_lt hβ.ne_bot i) n t)

/-- **Barker's `φ_β(t)`**: "the value of the term `t` lies in `G_β`" (`p` is the prime). [Sc,
Section 2.4]: `φ₀(x) ≡ x = x`, `φ_{β+1}(x) ≡ ∃y (φ_β(y) ∧ p·y = x)`, `φ_λ ≡ ⋀_{β<λ} φ_β`; here
applied to a term `t` in `n` variables. The new variable `y` of the successor step is the bound
variable `n` (`Fin.last n`), and `t` is lifted past it (`Term.liftBound`). At a limit the
conjunction runs over `enumIio λ`. Degenerate cases: `φ₀(t)` is `t = t`; for an uncountable
limit see `enumIio`. -/
noncomputable def phi (p : ℕ) (β : Ordinal.{u}) {n : ℕ} (t : GTerm n) : GFormula n :=
  phiAux p β n t

/-- **Barker's `ψ_β(t)`**: `p·t = 0 ∧ φ_β(t)`, "the value of `t` lies in `P_β = G_β[p]`". -/
noncomputable def psi (p : ℕ) (β : Ordinal.{u}) {n : ℕ} (t : GTerm n) : GFormula n :=
  equal (addGroup.smul p t) 0 ⊓ phi p β t

variable (p : ℕ) {n : ℕ}

theorem phi_zero (t : GTerm n) : phi p (0 : Ordinal.{u}) t = equal t t := by
  rw [phi, phiAux, limitRecOn_zero]

theorem phi_add_one (β : Ordinal.{u}) (t : GTerm n) :
    phi p (β + 1) t =
      (phi p β (Term.var (Sum.inr (Fin.last n))) ⊓
        equal (addGroup.smul p (Term.var (Sum.inr (Fin.last n)))) t.liftBound).ex := by
  rw [phi, phiAux, limitRecOn_add_one]
  rfl

theorem phi_of_isSuccLimit {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (t : GTerm n) :
    phi p β t = iInf fun i => phi p (enumIio β i) t := by
  rw [phi, phiAux, limitRecOn_limit _ _ _ _ hβ]
  rfl

theorem psi_def (β : Ordinal.{u}) (t : GTerm n) :
    psi p β t = equal (addGroup.smul p t) 0 ⊓ phi p β t :=
  rfl

/-! ### Level arithmetic -/

private theorem two_mul_add_one_lt {δ γ : Ordinal.{u}} (h : δ < γ) : 2 * δ + 1 < 2 * γ := by
  calc 2 * δ + 1 < 2 * δ + 2 := (add_lt_add_iff_left _).2 one_lt_two
    _ = 2 * (δ + 1) := by rw [mul_add_one]
    _ ≤ 2 * γ := mul_le_mul_right (Order.add_one_le_of_lt h) 2

private theorem two_mul_lt {δ γ : Ordinal.{u}} (h : δ < γ) : 2 * δ < 2 * γ :=
  lt_of_le_of_lt (le_self_add) (two_mul_add_one_lt h)

/-- Every ordinal below `ω·γ` is `ω·δ + k` with `δ < γ` and `k` finite. -/
theorem exists_of_lt_omega0_mul {β γ : Ordinal.{u}} (h : β < ω * γ) :
    ∃ δ < γ, ∃ k : ℕ, β = ω * δ + k := by
  obtain ⟨δ, hδ, r, hr, rfl⟩ := lt_mul_iff.1 h
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  exact ⟨δ, hδ, k, rfl⟩

/-! ### Classes ([Sc, Lemma 2.4]) -/

/-- The class count of [Sc, Lemma 2.4], both halves at once, by induction on `γ` and then
on `k`. No countability is needed for the classes. -/
theorem phi_inClass (γ : Ordinal.{u}) : ∀ (k n : ℕ) (t : GTerm n),
    (k = 0 → (phi p (ω * γ + k) t).IsPi (2 * γ)) ∧
      (k ≠ 0 → (phi p (ω * γ + k) t).IsSigma (2 * γ + 1)) := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
  intro k
  induction k with
  | zero =>
    intro n t
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [Nat.cast_zero, add_zero]
    rcases eq_or_ne γ 0 with rfl | hγ
    · rw [mul_zero, phi_zero]
      exact InClass.qf (IsQF.equal _ _)
    · have hl := isSuccLimit_omega0_mul hγ
      rw [phi_of_isSuccLimit p hl]
      refine InClass.iInf (mul_ne_zero two_ne_zero hγ) fun i => ?_
      obtain ⟨δ, hδ, k', hk'⟩ := exists_of_lt_omega0_mul (enumIio_lt hl.ne_bot i)
      rw [hk']
      rcases eq_or_ne k' 0 with rfl | hk0
      · exact InClass.lift ((ih δ hδ 0 n t).1 rfl) (two_mul_lt hδ)
      · exact InClass.lift ((ih δ hδ k' n t).2 hk0) (two_mul_add_one_lt hδ)
  | succ k ihk =>
    intro n t
    refine ⟨fun h => absurd h (Nat.succ_ne_zero k), fun _ => ?_⟩
    rw [Nat.cast_succ, ← add_assoc, phi_add_one]
    have hy : (phi p (ω * γ + k) (Term.var (Sum.inr (Fin.last n)))).IsSigma (2 * γ + 1) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact InClass.lift_succ ((ihk (n + 1) _).1 rfl)
      · exact (ihk (n + 1) _).2 hk0
    exact InClass.ex (InClass.add_one_ne_zero _) (InClass.inf hy (InClass.qf (IsQF.equal _ _)))

/-- `φ_{ω·γ}` is `Π_{2γ}` ([Sc, Lemma 2.4], case `k = 0`;
quantifier-free when `γ = 0`, `phi_isQF_zero`). -/
theorem phi_isPi (γ : Ordinal.{u}) (t : GTerm n) : (phi p (ω * γ) t).IsPi (2 * γ) := by
  simpa using (phi_inClass p γ 0 n t).1 rfl

/-- `φ_{ω·γ+k}`, `k ≥ 1`, is `Σ_{2γ+1}` ([Sc, Lemma 2.4],
case `k ≥ 1`). -/
theorem phi_isSigma (γ : Ordinal.{u}) {k : ℕ} (hk : k ≠ 0) (t : GTerm n) :
    (phi p (ω * γ + k) t).IsSigma (2 * γ + 1) :=
  (phi_inClass p γ k n t).2 hk

/-- Every `φ_{ω·γ+k}` is `Σ_{2γ+1}` (for `k = 0` by lifting `Π_{2γ}`). -/
theorem phi_isSigma' (γ : Ordinal.{u}) (k : ℕ) (t : GTerm n) :
    (phi p (ω * γ + k) t).IsSigma (2 * γ + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact InClass.lift_succ ((phi_inClass p γ 0 n t).1 rfl)
  · exact phi_isSigma p γ hk t

/-- `ψ_{ω·γ}` is `Π_{2γ}` ([Sc, Lemma 2.4]: "both are"). -/
theorem psi_isPi (γ : Ordinal.{u}) (t : GTerm n) : (psi p (ω * γ) t).IsPi (2 * γ) :=
  InClass.inf (InClass.qf (IsQF.equal _ _)) (phi_isPi p γ t)

/-- `ψ_{ω·γ+k}`, `k ≥ 1`, is `Σ_{2γ+1}` ([Sc, Lemma 2.4]). -/
theorem psi_isSigma (γ : Ordinal.{u}) {k : ℕ} (hk : k ≠ 0) (t : GTerm n) :
    (psi p (ω * γ + k) t).IsSigma (2 * γ + 1) :=
  InClass.inf (InClass.qf (IsQF.equal _ _)) (phi_isSigma p γ hk t)

/-- Every `ψ_{ω·γ+k}` is `Σ_{2γ+1}`. -/
theorem psi_isSigma' (γ : Ordinal.{u}) (k : ℕ) (t : GTerm n) :
    (psi p (ω * γ + k) t).IsSigma (2 * γ + 1) :=
  InClass.inf (InClass.qf (IsQF.equal _ _)) (phi_isSigma' p γ k t)

/-! ### Sanity -/

/-- `φ₀` and `ψ₀` are quantifier-free ([Sc]: "quantifier-free when `γ = 0`"). -/
theorem phi_isQF_zero (t : GTerm n) : (phi p (0 : Ordinal.{u}) t).IsQF := by
  rw [phi_zero]; exact IsQF.equal _ _

theorem psi_isQF_zero (t : GTerm n) : (psi p (0 : Ordinal.{u}) t).IsQF :=
  IsQF.inf (IsQF.equal _ _) (phi_isQF_zero p t)

/-- `φ_ω` is a countable conjunction, so it is not quantifier-free: the class `Π₂ = Π_{2·1}` of
`phi_isPi` at `γ = 1` is not an accident of the closure rules. -/
theorem phi_omega0_not_isQF (t : GTerm n) : ¬(phi p (ω : Ordinal.{u}) t).IsQF := by
  rw [phi_of_isSuccLimit p isSuccLimit_omega0]
  exact IsQF.not_iInf _

/-- Sanity of the successor step: in any additive group, `φ₁(t)` says that `t` is divisible by
`p` (`t ∈ pH = H₁`). A wrong variable or a wrong lift in `phi_add_one` breaks this. -/
theorem realize_phi_one {H : Type*} [AddGroup H] (v : Empty → H) (t : GTerm n)
    (xs : Fin n → H) :
    (phi p (1 : Ordinal.{u}) t).Realize v xs ↔ ∃ y : H, p • y = t.realize (Sum.elim v xs) := by
  rw [← zero_add (1 : Ordinal.{u}), phi_add_one, phi_zero]
  simp [realize_ex, realize_inf, realize_equal]

end Definability

end AbelianPGroups
