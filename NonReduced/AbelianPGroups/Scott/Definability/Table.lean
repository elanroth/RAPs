/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Definability.Barker
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# The sentences of the definability table: syntax and classes

The sentences used
by the upper bound of [Sc] (Section 2.4, Lemma 2.5, and Section 3, paragraph "The
conjuncts"), built from Barker's `φ_β`, `ψ_β` (`Scott/Definability/Barker.lean`), each with the
theorem placing it in its class. Write
`β = ω·γ + k`, `m < ω`, `p` the prime.

| Lean | [Sc] | class ([Sc]) |
|---|---|---|
| `gammaHat p β m` | `Γ̂^m_β` | `Σ_{2γ+1}` |
| `thetaHat p β m` | `Θ̂^m_β` | `Σ_{2γ+2}` |
| `gammaEq p β m` | `Γ^m_β` | d-`Σ_{2γ+1}` (`Π_{2γ+1}` if `m = 0`) |
| `gammaInf p β` | `Γ^∞_β` | `Π_{2γ+2}` |
| `thetaEq p β m` | `Θ^m_β` | d-`Σ_{2γ+2}` (`Π_{2γ+2}` if `m = 0`) |
| `thetaInf p β` | `Θ^∞_β` | `Π_{2γ+3}` |
| `gammaOf p β c` | `Γ^c_β`, `c ∈ ℕ ∪ {ℵ₀}` | `Π_{2γ+2}` |
| `thetaOf p β c` | `Θ^c_β`, `c ∈ ℕ ∪ {ℵ₀}` | `Π_{2γ+3}` |
| `div p λ` | `Div_{γ,n}`, `λ = ω·γ + n` | `Π_{2γ+2}` |
| `ulmBelow p γ f` | `Ulm_{<ω·γ}` | `Π_{2γ+1}` |
| `ax p` | `Ax` | `Π₂` |

`AsGroup N` is a type synonym of an `addGroup`-structure `N`, with its operations `zero`, `neg`,
`add` read off the structure and the `realize` lemmas for the terms `0`, `-`, `+`, `k • ·` in an
arbitrary `addGroup`-structure. The group structure on
`AsGroup N` from the axioms, and every meaning, are in `Scott/Definability/Meaning.lean`.

The linear combinations `n̄ x̄` of [Sc] are the terms `combTerm c x` (`∑ cᵢ • xᵢ`) with
`c : Fin m → Fin p` not identically `0` (`nonzeroCoeffs p m`, a finite list, so the conjunction
over them is finite and does not raise the class).

## Main results
* the class theorems `gammaHat_isSigma`, `thetaHat_isSigma`, `gammaEq_isDSigma`,
  `gammaEq_zero_isPi`, `gammaInf_isPi`, `thetaEq_isDSigma`, `thetaEq_zero_isPi`, `thetaInf_isPi`,
  `gammaOf_isPi`, `thetaOf_isPi`, `div_isPi`, `ulmBelow_isPi`, `ax_isPi`
* sanity: `realize_combTerm`, `mem_nonzeroCoeffs`, `realize_gammaHat_zero`,
  `gammaInf_not_isQF`, `AsGroup.realize_zero`, `realize_neg`, `realize_add`, `realize_smul`
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaω Ordinal

open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace Definability

/-! ### Linear combinations and blocks of variables -/

/-- The term `∑ᵢ cᵢ • xᵢ` (`c : Fin m → ℕ`), built as `c₀ • x₀ + (c₁ • x₁ + ⋯ + 0)`. -/
def combTerm {n : ℕ} : ∀ {m : ℕ}, (Fin m → ℕ) → (Fin m → GTerm n) → GTerm n
  | 0, _, _ => 0
  | _ + 1, c, x => addGroup.smul (c 0) (x 0) + combTerm (Fin.tail c) (Fin.tail x)

/-- Sanity: `combTerm c x` evaluates to `∑ cᵢ • xᵢ` in every abelian group. -/
theorem realize_combTerm {H : Type*} [AddCommGroup H] {n : ℕ} (v : Empty ⊕ Fin n → H) :
    ∀ {m : ℕ} (c : Fin m → ℕ) (x : Fin m → GTerm n),
      (combTerm c x).realize v = ∑ i, c i • (x i).realize v
  | 0, _, _ => by simp [combTerm]
  | m + 1, c, x => by
    rw [combTerm, addGroup.realize_add, addGroup.realize_smul, realize_combTerm v,
      Fin.sum_univ_succ]
    rfl

/-- The coefficient vectors `n̄ ∈ (ℤ/p)^m ∖ {0̄}` of `Γ̂^m_β`, `Θ̂^m_β`, as a finite list of maps
`Fin m → Fin p` with some nonzero entry. -/
noncomputable def nonzeroCoeffs (p m : ℕ) : List (Fin m → Fin p) :=
  (Finset.univ.filter fun c : Fin m → Fin p => ∃ i, (c i : ℕ) ≠ 0).toList

theorem mem_nonzeroCoeffs {p m : ℕ} (c : Fin m → Fin p) :
    c ∈ nonzeroCoeffs p m ↔ ∃ i, (c i : ℕ) ≠ 0 := by
  simp [nonzeroCoeffs]

/-- The `i`-th variable of a block of `m` quantifiers opened at the start of a sentence
(variables `Fin (0 + m)`, `exs m` binds them). -/
def blockVar (m : ℕ) (i : Fin m) : GTerm (0 + m) :=
  Term.var (Sum.inr (Fin.natAdd 0 i))

/-! ### `Γ̂`, `Θ̂`, `Γ`, `Θ` -/

/-- **`Γ̂^m_β`** ([Sc, Section 2.4], display before Lemma 2.5; [M, Definition 4.1]):
`∃ x₁ … x_m (⋀ᵢ ψ_β(xᵢ) ∧ ⋀_{n̄ ≠ 0̄} n̄ x̄ ≠ 0)`, "`dim P_β ≥ m`". Class `Σ_{2γ+1}` for
`β = ω·γ + k` ([Sc, Lemma 2.5], row 1). Degenerate case `m = 0`: the sentence is `⊤ ⊓ ⊤` in
effect (empty conjunctions), true in every structure. -/
noncomputable def gammaHat (p : ℕ) (β : Ordinal.{u}) (m : ℕ) : Language.addGroup.Sentenceω :=
  exs m
    (finInf ((List.finRange m).map fun i => psi p β (blockVar m i)) ⊓
      finInf ((nonzeroCoeffs p m).map fun c =>
        (equal (combTerm (fun i => (c i : ℕ)) (blockVar m)) 0).not))

/-- **`Θ̂^m_β`**: `∃ x₁ … x_m (⋀ᵢ ψ_β(xᵢ) ∧ ⋀_{n̄ ≠ 0̄} ¬ψ_{β+1}(n̄ x̄))`, "`u_H(β) ≥ m`".
Class `Σ_{2γ+2}` ([Sc, Lemma 2.5], table row 2). -/
noncomputable def thetaHat (p : ℕ) (β : Ordinal.{u}) (m : ℕ) : Language.addGroup.Sentenceω :=
  exs m
    (finInf ((List.finRange m).map fun i => psi p β (blockVar m i)) ⊓
      finInf ((nonzeroCoeffs p m).map fun c =>
        (psi p (β + 1) (combTerm (fun i => (c i : ℕ)) (blockVar m))).not))

/-- **`Γ^m_β ≡ Γ̂^m_β ∧ ¬Γ̂^{m+1}_β`**, "`dim P_β = m`". Class d-`Σ_{2γ+1}`, and `Π_{2γ+1}` when
`m = 0` ([Sc, Lemma 2.5], row 3). -/
noncomputable def gammaEq (p : ℕ) (β : Ordinal.{u}) (m : ℕ) : Language.addGroup.Sentenceω :=
  gammaHat p β m ⊓ (gammaHat p β (m + 1)).not

/-- **`Γ^∞_β ≡ ⋀_m Γ̂^m_β`**, "`dim P_β` is infinite". Class `Π_{2γ+2}` ([Sc, Lemma 2.5], row 4). -/
noncomputable def gammaInf (p : ℕ) (β : Ordinal.{u}) : Language.addGroup.Sentenceω :=
  iInf fun m => gammaHat p β m

/-- **`Θ^m_β ≡ Θ̂^m_β ∧ ¬Θ̂^{m+1}_β`**, "`u_H(β) = m`". Class d-`Σ_{2γ+2}`, and `Π_{2γ+2}` when
`m = 0` ([Sc, Lemma 2.5], row 5). -/
noncomputable def thetaEq (p : ℕ) (β : Ordinal.{u}) (m : ℕ) : Language.addGroup.Sentenceω :=
  thetaHat p β m ⊓ (thetaHat p β (m + 1)).not

/-- **`Θ^∞_β ≡ ⋀_m Θ̂^m_β`**, "`u_H(β)` is infinite". Class `Π_{2γ+3}` ([Sc, Lemma 2.5], row 6). -/
noncomputable def thetaInf (p : ℕ) (β : Ordinal.{u}) : Language.addGroup.Sentenceω :=
  iInf fun m => thetaHat p β m

/-- **`Γ^c_β`** for a cardinal `c` ([Sc], after the definitions of `Γ`, `Θ`):
`Γ^m_β` when `c = m < ℵ₀`, and `Γ^∞_β` when `c ≥ ℵ₀`. The Scott sentence uses it for
`Γ^{s_j}_{ω·γ+j}` and `Γ^d_λ`, where `s_j` or `d` may be `ℵ₀`. Class `Π_{2γ+2}` in both cases
("`Π_{2γ+2}` in every case", `gammaOf_isPi`). -/
noncomputable def gammaOf (p : ℕ) (β : Ordinal.{u}) (c : Cardinal.{u}) :
    Language.addGroup.Sentenceω :=
  haveI := Classical.propDecidable
  if c < ℵ₀ then gammaEq p β c.toNat else gammaInf p β

/-- **`Θ^c_β`** for a cardinal `c` ([Sc], after the definitions of `Γ`, `Θ`: "`Θ^c_β` means
`Θ^∞_β` when `c = ℵ₀`"): `Θ^m_β` when `c = m < ℵ₀`, and `Θ^∞_β` when `c ≥ ℵ₀` (for the
countable groups of [Sc], `c ≤ ℵ₀`). Class `Π_{2γ+3}` in both cases. -/
noncomputable def thetaOf (p : ℕ) (β : Ordinal.{u}) (c : Cardinal.{u}) :
    Language.addGroup.Sentenceω :=
  haveI := Classical.propDecidable
  if c < ℵ₀ then thetaEq p β c.toNat else thetaInf p β

/-! ### `Div`, `Ulm_{<ω·γ}`, `Ax` -/

/-- **`Div_{γ,n} ≡ ∀x (¬φ_λ(x) ∨ φ_{λ+1}(x))`**, `λ = ω·γ + n`: "`G_λ = pG_λ`, i.e. `G_λ` is
divisible". Class `Π_{2γ+2}` ([Sc, Section 3], paragraph "The conjuncts" before Theorem 3.3,
item `Div_{γ,n}`). Here the argument is the ordinal `λ` itself. -/
noncomputable def div (p : ℕ) (lam : Ordinal.{u}) : Language.addGroup.Sentenceω :=
  ((phi p lam (Term.var (Sum.inr 0) : GTerm 1)).not ⊔
    phi p (lam + 1) (Term.var (Sum.inr 0) : GTerm 1)).all

/-- **`Ulm_{<ω·γ} ≡ ⋀_{β < ω·γ} Θ^{f(β)}_β`**, "the Ulm invariants below `ω·γ` are given by `f`".
Class `Π_{2γ+1}` ([Sc, Section 3], paragraph "The conjuncts", item `Ulm_{<ω·γ}`). The
conjunction runs over `enumIio (ω·γ)`, onto `Iio (ω·γ)` for countable `γ` (`exists_enumIio_eq`,
`countable_Iio_omega0_mul_add`). Degenerate case `γ = 0`: the empty conjunction `⊤` ([Sc]:
"empty when `γ = 0`"). -/
noncomputable def ulmBelow (p : ℕ) (γ : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}) :
    Language.addGroup.Sentenceω :=
  haveI := Classical.propDecidable
  if γ = 0 then ⊤ else
    iInf fun i => thetaOf p (enumIio (ω * γ) i) (f (enumIio (ω * γ) i))

/-- `∀x∀y∀z ((x + y) + z = x + (y + z))`. -/
def axAssoc : Language.addGroup.Sentenceω :=
  (equal ((Term.var (Sum.inr 0) + Term.var (Sum.inr 1)) + Term.var (Sum.inr 2) : GTerm 3)
    (Term.var (Sum.inr 0) + (Term.var (Sum.inr 1) + Term.var (Sum.inr 2)))).all.all.all

/-- `∀x (0 + x = x)`. -/
def axZeroAdd : Language.addGroup.Sentenceω :=
  (equal (0 + Term.var (Sum.inr 0) : GTerm 1) (Term.var (Sum.inr 0))).all

/-- `∀x (-x + x = 0)`. -/
def axNegAdd : Language.addGroup.Sentenceω :=
  (equal (-Term.var (Sum.inr 0) + Term.var (Sum.inr 0) : GTerm 1) 0).all

/-- `∀x∀y (x + y = y + x)`. -/
def axComm : Language.addGroup.Sentenceω :=
  (equal (Term.var (Sum.inr 0) + Term.var (Sum.inr 1) : GTerm 2)
    (Term.var (Sum.inr 1) + Term.var (Sum.inr 0))).all.all

/-- `∀x ⋁ₖ pᵏ • x = 0`: every element has `p`-power order. -/
def axTorsion (p : ℕ) : Language.addGroup.Sentenceω :=
  (iSup fun k => equal (addGroup.smul (p ^ k) (Term.var (Sum.inr 0) : GTerm 1)) 0).all

/-- **`Ax`**: the axioms of abelian groups (associativity, left identity, left inverse,
commutativity: Mathlib's `AddGroup.ofLeftAxioms` plus `add_comm`) and
`∀x ⋁_{k<ω} pᵏx = 0`. Class `Π₂` ([Sc, Section 3], paragraph "The conjuncts", item `Ax`). -/
def ax (p : ℕ) : Language.addGroup.Sentenceω :=
  finInf [axAssoc, axZeroAdd, axNegAdd, axComm, axTorsion p]

/-! ### Level arithmetic -/

private theorem two_mul_add_three (γ : Ordinal.{u}) : 2 * γ + 3 = 2 * γ + 2 + 1 := by
  rw [add_assoc, two_add_one_eq_three]

private theorem add_one_eq_natCast (γ : Ordinal.{u}) (k : ℕ) :
    ω * γ + k + 1 = ω * γ + ((k + 1 : ℕ) : Ordinal.{u}) := by
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem two_mul_add_three_le {δ γ : Ordinal.{u}} (h : δ < γ) :
    2 * δ + 3 ≤ 2 * γ + 1 := by
  rw [two_mul_add_three, ← mul_add_one]
  exact add_le_add_left (mul_le_mul_right (Order.add_one_le_of_lt h) 2) 1

/-! ### Classes -/

variable (p : ℕ)

private theorem finInf_map_inClass {s : Polarity} {η : Ordinal.{u}} {n : ℕ} {ι : Type*}
    (l : List ι) (f : ι → GFormula n) (h : ∀ i, InClass s η (f i)) :
    InClass s η (finInf (l.map f)) :=
  InClass.finInf fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact h i

/-- `¬ψ_{ω·γ+k+1}` is `Π_{2γ+1}`, hence in both classes at level `2γ + 2`. -/
private theorem not_psi_add_one_inClass (s : Polarity) (γ : Ordinal.{u}) (k : ℕ) {n : ℕ}
    (t : GTerm n) : InClass s (2 * γ + 1 + 1) (psi p (ω * γ + k + 1) t).not := by
  rw [add_one_eq_natCast]
  exact (InClass.not (s := .pi) (psi_isSigma p γ (Nat.succ_ne_zero k) _)).lift_succ

/-- `Γ̂^m_{ω·γ+k}` is `Σ_{2γ+1}` ([Sc, Lemma 2.5]). -/
theorem gammaHat_isSigma (γ : Ordinal.{u}) (k m : ℕ) :
    (gammaHat p (ω * γ + k) m).IsSigma (2 * γ + 1) :=
  InClass.exs (InClass.add_one_ne_zero _)
    (InClass.inf (finInf_map_inClass _ _ fun _ => psi_isSigma' p γ k _)
      (finInf_map_inClass _ _ fun _ => InClass.qf (IsQF.equal _ _).not))

/-- `Γ̂^0_β` is in both classes at every level: both conjunctions are over no `ψ` (and the
inequations are quantifier-free). -/
theorem gammaHat_zero_inClass (s : Polarity) (η β : Ordinal.{u}) :
    InClass s η (gammaHat p β 0) :=
  InClass.inf (finInf_map_inClass _ _ fun i => i.elim0)
    (finInf_map_inClass _ _ fun _ => InClass.qf (IsQF.equal _ _).not)

/-- `Θ̂^m_{ω·γ+k}` is `Σ_{2γ+2}` ([Sc, Lemma 2.5]): `ψ_β` is `Σ_{2γ+1}` and
`¬ψ_{β+1}` is `Π_{2γ+1}`, both lift to `Σ_{2γ+2}`. -/
theorem thetaHat_isSigma (γ : Ordinal.{u}) (k m : ℕ) :
    (thetaHat p (ω * γ + k) m).IsSigma (2 * γ + 2) := by
  rw [two_mul_add_two_eq]
  exact InClass.exs (InClass.add_one_ne_zero _)
    (InClass.inf (finInf_map_inClass _ _ fun _ => (psi_isSigma' p γ k _).lift_succ)
      (finInf_map_inClass _ _ fun _ => not_psi_add_one_inClass p _ γ k _))

/-- `Θ̂^0_{ω·γ+k}` is `Π_{2γ+2}` (no `ψ_β` conjunct; the `¬ψ_{β+1}` conjuncts are
`Π_{2γ+1}`). -/
theorem thetaHat_zero_isPi (γ : Ordinal.{u}) (k : ℕ) :
    (thetaHat p (ω * γ + k) 0).IsPi (2 * γ + 2) := by
  rw [two_mul_add_two_eq]
  exact InClass.inf (finInf_map_inClass _ _ fun i => i.elim0)
    (finInf_map_inClass _ _ fun _ => not_psi_add_one_inClass p _ γ k _)

/-- `Γ^m_{ω·γ+k}` is d-`Σ_{2γ+1}` ([Sc, Lemma 2.5], row 3). -/
theorem gammaEq_isDSigma (γ : Ordinal.{u}) (k m : ℕ) :
    IsDSigma (2 * γ + 1) (gammaEq p (ω * γ + k) m) :=
  IsDSigma.inf (.sigma (gammaHat_isSigma p γ k m))
    (.pi (InClass.not (s := .pi) (gammaHat_isSigma p γ k (m + 1))))

/-- `Γ^0_{ω·γ+k}` is `Π_{2γ+1}` ([Sc, Lemma 2.5], row 3, `m = 0`). -/
theorem gammaEq_zero_isPi (γ : Ordinal.{u}) (k : ℕ) :
    (gammaEq p (ω * γ + k) 0).IsPi (2 * γ + 1) :=
  InClass.inf (gammaHat_zero_inClass p _ _ _)
    (InClass.not (s := .pi) (gammaHat_isSigma p γ k 1))

/-- `Γ^∞_{ω·γ+k}` is `Π_{2γ+2}` ([Sc, Lemma 2.5], row 4). -/
theorem gammaInf_isPi (γ : Ordinal.{u}) (k : ℕ) :
    (gammaInf p (ω * γ + k)).IsPi (2 * γ + 2) := by
  rw [two_mul_add_two_eq]
  exact InClass.iInf_of_lt (lt_add_one _) fun m => gammaHat_isSigma p γ k m

/-- `Θ^m_{ω·γ+k}` is d-`Σ_{2γ+2}` ([Sc, Lemma 2.5], row 5). -/
theorem thetaEq_isDSigma (γ : Ordinal.{u}) (k m : ℕ) :
    IsDSigma (2 * γ + 2) (thetaEq p (ω * γ + k) m) :=
  IsDSigma.inf (.sigma (thetaHat_isSigma p γ k m))
    (.pi (InClass.not (s := .pi) (thetaHat_isSigma p γ k (m + 1))))

/-- `Θ^0_{ω·γ+k}` is `Π_{2γ+2}` ([Sc, Lemma 2.5], row 5, `m = 0`). -/
theorem thetaEq_zero_isPi (γ : Ordinal.{u}) (k : ℕ) :
    (thetaEq p (ω * γ + k) 0).IsPi (2 * γ + 2) :=
  InClass.inf (thetaHat_zero_isPi p γ k)
    (InClass.not (s := .pi) (thetaHat_isSigma p γ k 1))

/-- `Θ^∞_{ω·γ+k}` is `Π_{2γ+3}` ([Sc, Lemma 2.5], row 6). -/
theorem thetaInf_isPi (γ : Ordinal.{u}) (k : ℕ) :
    (thetaInf p (ω * γ + k)).IsPi (2 * γ + 3) := by
  rw [two_mul_add_three]
  exact InClass.iInf_of_lt (lt_add_one _) fun m => thetaHat_isSigma p γ k m

/-- `Θ^c_{ω·γ+k}` is `Π_{2γ+3}` for every cardinal `c`. -/
theorem thetaOf_isPi (γ : Ordinal.{u}) (k : ℕ) (c : Cardinal.{u}) :
    (thetaOf p (ω * γ + k) c).IsPi (2 * γ + 3) := by
  unfold thetaOf
  split_ifs
  · exact (thetaEq_isDSigma p γ k _).inClass_of_lt
      (by rw [two_mul_add_three]; exact lt_add_one _) _
  · exact thetaInf_isPi p γ k

/-- `Γ^c_{ω·γ+k}` is `Π_{2γ+2}` for every cardinal `c` ([Sc]: "`Π_{2γ+2}` in every
case"): `Γ^m` is d-`Σ_{2γ+1}`, below `Π_{2γ+2}`, and `Γ^∞` is `Π_{2γ+2}`. -/
theorem gammaOf_isPi (γ : Ordinal.{u}) (k : ℕ) (c : Cardinal.{u}) :
    (gammaOf p (ω * γ + k) c).IsPi (2 * γ + 2) := by
  unfold gammaOf
  split_ifs
  · exact (gammaEq_isDSigma p γ k _).inClass_of_lt
      (by rw [two_mul_add_two_eq]; exact lt_add_one _) _
  · exact gammaInf_isPi p γ k

/-- `Div_{γ,n}` is `Π_{2γ+2}` ([Sc, Section 3], "The conjuncts"): `¬φ_λ` and `φ_{λ+1}` are
both in `Π_{2γ+2}` (they are `Π_{2γ+1}` or `Σ_{2γ}`, and `Σ_{2γ+1}`). -/
theorem div_isPi (γ : Ordinal.{u}) (n : ℕ) : (div p (ω * γ + n)).IsPi (2 * γ + 2) := by
  rw [two_mul_add_two_eq]
  refine InClass.all (InClass.add_one_ne_zero _) (InClass.sup ?_ ?_)
  · exact (InClass.not (s := .pi) (phi_isSigma' p γ n _)).lift_succ
  · rw [add_one_eq_natCast]
    exact (phi_isSigma' p γ (n + 1) _).lift_succ

/-- `Ulm_{<ω·γ}` is `Π_{2γ+1}` ([Sc, Section 3], "The conjuncts"): each conjunct sits at
`β = ω·δ + k` with `δ < γ`, so it is at most `Π_{2δ+3}`, and `2δ + 3 ≤ 2γ + 1`. -/
theorem ulmBelow_isPi (γ : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}) :
    (ulmBelow p γ f).IsPi (2 * γ + 1) := by
  unfold ulmBelow
  split_ifs with hγ
  · exact InClass.top
  · refine InClass.iInf (InClass.add_one_ne_zero _) fun i => ?_
    obtain ⟨δ, hδ, k, hk⟩ :=
      exists_of_lt_omega0_mul (enumIio_lt (isSuccLimit_omega0_mul hγ).ne_bot i)
    rw [hk]
    exact (thetaOf_isPi p δ k _).mono (two_mul_add_three_le hδ)

/-- `Ax` is `Π₂` ([Sc, Section 3], "The conjuncts"): the group axioms are `Π₁`, and
`∀x ⋁ₖ pᵏx = 0` is `∀` over a `Σ₁` formula. -/
theorem ax_isPi : (ax p).IsPi (2 : Ordinal.{u}) := by
  have h2 : (2 : Ordinal.{u}) ≠ 0 := two_ne_zero
  refine InClass.finInf fun φ hφ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact InClass.all h2 (InClass.all h2 (InClass.all h2 (InClass.qf (IsQF.equal _ _))))
  · exact InClass.all h2 (InClass.qf (IsQF.equal _ _))
  · exact InClass.all h2 (InClass.qf (IsQF.equal _ _))
  · exact InClass.all h2 (InClass.all h2 (InClass.qf (IsQF.equal _ _)))
  · exact InClass.all h2 (InClass.lift
      (InClass.iSup_of_lt (β := (0 : Ordinal.{u})) (t := .sigma) zero_lt_one
        fun _ => InClass.qf (IsQF.equal _ _)) one_lt_two)

/-! ### Sanity -/

/-- `Γ̂^0_β` holds in every abelian group (`dim P_β ≥ 0`). -/
theorem realize_gammaHat_zero (β : Ordinal.{u}) (H : Type*) [AddCommGroup H] :
    H ⊨ω gammaHat p β 0 := by
  rw [Sentenceω.realize_iff, gammaHat, realize_exs]
  refine ⟨default, (realize_inf ..).2 ⟨(realize_finInf _ ..).2 fun φ hφ => ?_,
    (realize_finInf _ ..).2 fun φ hφ => ?_⟩⟩
  · obtain ⟨i, -, -⟩ := List.mem_map.1 hφ
    exact i.elim0
  · obtain ⟨c, hc, -⟩ := List.mem_map.1 hφ
    obtain ⟨i, -⟩ := (mem_nonzeroCoeffs c).1 hc
    exact i.elim0

/-- `Γ^∞_β` is a countable conjunction, not quantifier-free, so its class is not `0`. -/
theorem gammaInf_not_isQF (β : Ordinal.{u}) : ¬(gammaInf p β).IsQF :=
  IsQF.not_iInf _

/-! ### `AsGroup`: reading an `addGroup`-structure as a group -/

end Definability

/-- A type synonym for an `addGroup`-structure `N`, on which `Scott/Definability/Meaning.lean`
puts the group structure coming from a model of `Ax`. It is a synonym so that no `AddGroup`
instance ever sits on a type that already carries `Language.addGroup.Structure` through the
global `addGroupStructure` instance. -/
def AsGroup (N : Type u) : Type u := N

namespace AsGroup

variable {N : Type u} [Language.addGroup.Structure N]

/-- The constant `0` of the structure `N`. -/
def zero : N := Structure.funMap (L := Language.addGroup) addGroupFunc.zero default

/-- The operation `-` of the structure `N`. -/
def neg (x : N) : N := Structure.funMap (L := Language.addGroup) addGroupFunc.neg ![x]

/-- The operation `+` of the structure `N`. -/
def add (x y : N) : N := Structure.funMap (L := Language.addGroup) addGroupFunc.add ![x, y]

/-- `k • x` computed with the operations of `N`, as the term `addGroup.smul k`:
`((0 + x) + x) + ⋯`. -/
def nsmul : ℕ → N → N
  | 0, _ => zero
  | k + 1, x => add (nsmul k x) x

variable {α : Type*} (v : α → N)

/-- The term `0` evaluates to the constant `0` of any `addGroup`-structure. -/
theorem realize_zero : (0 : Language.addGroup.Term α).realize v = (zero : N) := by
  change Structure.funMap _ _ = _
  exact congrArg _ (Subsingleton.elim _ _)

/-- The term `-t` evaluates with the operation `-` of the structure. -/
theorem realize_neg (t : Language.addGroup.Term α) :
    (-t).realize v = neg (t.realize v) := by
  change Structure.funMap _ _ = Structure.funMap _ _
  exact congrArg _ (funext fun i => by fin_cases i; rfl)

/-- The term `t₁ + t₂` evaluates with the operation `+` of the structure. -/
theorem realize_add (t₁ t₂ : Language.addGroup.Term α) :
    (t₁ + t₂).realize v = add (t₁.realize v) (t₂.realize v) := by
  change Structure.funMap _ _ = Structure.funMap _ _
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The term `k • t` evaluates to `nsmul k` of the value of `t`. -/
theorem realize_smul (k : ℕ) (t : Language.addGroup.Term α) :
    (addGroup.smul k t).realize v = nsmul k (t.realize v) := by
  induction k with
  | zero => exact realize_zero v
  | succ k ih => rw [addGroup.smul, realize_add, ih, nsmul]

/-- Sanity: on an additive group with its own structure, the operations of `AsGroup` are the
group's. -/
theorem add_eq {G : Type u} [AddGroup G] (x y : G) : add x y = x + y := rfl

theorem zero_eq {G : Type u} [AddGroup G] : (zero : G) = 0 := rfl

theorem neg_eq {G : Type u} [AddGroup G] (x : G) : neg x = -x := rfl

end AsGroup

end AbelianPGroups
