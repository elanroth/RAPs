/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Remaining.Reduced

/-!
# Realizability of the successor classes by reduced groups

The target `Realizability` (`Targets/Scott.lean`; [M], answer to Question 6.5): for every
countable `β`, the classes `Π_{β+1}` and d-`Σ_{β+1}` are Scott complexities of countable reduced
abelian `p`-groups. Proved here with **no hypothesis**.

Write `β = 2γ + e` with `e ∈ {0, 1}` and `γ` countable (`exists_eq_two_mul_add`). Zippin's
existence theorem (`Classical.zippinA`, proved) gives reduced groups `G(γ, n, a, b)` of length
`ω·γ + n` (`n ≤ 2`), with `u(β) = 1` for `β < ω·γ`, `u(ω·γ) = a`, `u(ω·γ+1) = b`
(`exists_reduced`). The cases of `Scott/Remaining/Reduced.lean` that are proved with no
hypothesis then give:

| class | group | case |
|---|---|---|
| `Π_{2γ+1}` | `n = 0` | 1 |
| d-`Σ_{2γ+1}` | `n = 1`, `a = 1` | 2(a) |
| `Π_{2γ+2}` | `n = 2`, `a = 0`, `b = ℵ₀` | 2(b) with `k = 1` |
| d-`Σ_{2γ+2}` | `n = 2`, `a = 1`, `b = ℵ₀` | 2(c) with `k = 1`, `j = 0` |

(2(b) with `k = 0` is not needed: putting the infinite invariant at `k = 1`, over a zero, avoids
the chain case, `redCase2bZero`.)

## Main results
* `exists_eq_two_mul_add`: every countable ordinal is `2γ` or `2γ + 1` with `γ` countable.
* `realizability : Realizability`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace ReducedScott

/-- Every ordinal `β` is `2γ + e` with `e ∈ {0, 1}` and `γ ≤ β`. -/
theorem exists_eq_two_mul_add (β : Ordinal.{u}) :
    ∃ γ ≤ β, β = 2 * γ ∨ β = 2 * γ + 1 := by
  obtain ⟨δ, m, rfl⟩ := Ordinal.exists_eq_omega0_mul_add_natCast β
  have h2ω : (2 : Ordinal.{u}) * ω = ω := by
    exact_mod_cast Ordinal.natCast_mul_omega0 (n := 2) (by norm_num)
  have key : ∀ k : ℕ, (2 : Ordinal.{u}) * (ω * δ + k) = ω * δ + ((2 * k : ℕ) : Ordinal.{u}) := by
    intro k
    rw [mul_add, ← mul_assoc, h2ω, Ordinal.natCast_mul]
    norm_cast
  refine ⟨ω * δ + (m / 2 : ℕ), (add_le_add_iff_left _).2 (Nat.cast_le.2 (Nat.div_le_self m 2)),
    ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · left
    rw [key, Nat.mul_div_cancel_left k two_pos]
  · right
    rw [key, show (2 * k + 1) / 2 = k by omega, add_assoc, Nat.cast_add, Nat.cast_one]

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ω·γ + n < ω₁` for countable `γ`. -/
theorem omega0_mul_add_lt_omega_one {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀) (n : ℕ) :
    ω * γ + n < Ordinal.omega 1 := by
  rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff, Ordinal.card_add,
    Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_nat]
  exact Cardinal.add_le_aleph0.2
    ⟨(mul_le_mul' le_rfl hγ).trans Cardinal.aleph0_mul_aleph0.le, Cardinal.natCast_lt_aleph0.le⟩

/-- A limit `β + ω` below `ω·γ + n` is below `ω·γ`. -/
theorem add_omega0_le_of_le_add {β γ : Ordinal.{u}} {n : ℕ} (h : β + ω ≤ ω * γ + n) :
    β + ω ≤ ω * γ := by
  rcases lt_or_ge β (ω * γ) with hβ | hβ
  · exact Ordinal.add_omega0_le_omega0_mul hβ
  · have : ω * γ + ω ≤ ω * γ + n := (add_le_add hβ le_rfl).trans h
    exact absurd ((add_le_add_iff_left _).1 this) (not_le.2 (Ordinal.natCast_lt_omega0 n))

/-- **The model groups**, from Zippin's existence theorem: for countable `γ`, `n ≤ 2` and cardinals
`a, b ≤ ℵ₀` that vanish above the length and are nonzero at the top, a countable reduced
`p`-group of length `ω·γ + n` with `u(β) = 1` below `ω·γ`, `u(ω·γ) = a`, `u(ω·γ+1) = b`. -/
theorem exists_reduced {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀) (n : ℕ) (hn : n ≤ 2)
    (a b : Cardinal.{u}) (ha : a ≤ ℵ₀) (hb : b ≤ ℵ₀) (ha0 : n = 0 → a = 0) (hb0 : n ≤ 1 → b = 0)
    (ha1 : n = 1 → a ≠ 0) (hb2 : n = 2 → b ≠ 0) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : Countable G), IsPPrimary p G ∧
      divisibleRank p G = 0 ∧ reducedLength p G = ω * γ + n ∧
      ulmDim p G (ω * γ + ((0 : ℕ) : Ordinal.{u})) = a ∧
      ulmDim p G (ω * γ + ((1 : ℕ) : Ordinal.{u})) = b ∧
      ∀ i : ℕ, 2 ≤ i → ulmDim p G (ω * γ + i) = 0 := by
  classical
  have hne : ω * γ + 1 ≠ ω * γ := (Order.lt_add_one_iff.2 le_rfl).ne'
  let f : Ordinal.{u} → Cardinal.{u} := fun β =>
    if β < ω * γ then 1 else if β = ω * γ then a else if β = ω * γ + 1 then b else 0
  have hf0 : f (ω * γ) = a := by simp [f]
  have hf1 : f (ω * γ + 1) = b := by simp [f, hne]
  have hfge : ∀ i : ℕ, 2 ≤ i → f (ω * γ + i) = 0 := by
    intro i hi
    have h1 : ω * γ + (i : Ordinal.{u}) ≠ ω * γ := fun h =>
      absurd (Nat.cast_eq_zero.1 (add_left_cancel (h.trans (add_zero _).symm))) (by omega)
    have h2 : ω * γ + (i : Ordinal.{u}) ≠ ω * γ + 1 := fun h =>
      absurd (Nat.cast_eq_one.1 (add_left_cancel h)) (by omega)
    simp [f, h1, h2]
  obtain ⟨G, _, _, _, hR, hl, hu⟩ := Classical.zippinA (p := p) (ω * γ + n) f
    (omega0_mul_add_lt_omega_one hγ n)
    (fun β => by
      simp only [f]
      split_ifs
      · exact Cardinal.one_lt_aleph0.le
      · exact ha
      · exact hb
      · exact zero_le)
    (fun β hβ => by
      have hθβ : ω * γ ≤ β := le_self_add.trans hβ
      rcases lt_or_ge β (ω * γ + ω) with hβω | hβω
      · obtain ⟨i, rfl⟩ := Ordinal.exists_natCast_of_le_of_lt hθβ hβω
        have hin : n ≤ i := by exact_mod_cast (add_le_add_iff_left _).1 hβ
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · rw [Nat.cast_zero, add_zero, hf0]; exact ha0 (by omega)
          · rw [Nat.cast_one, hf1]; exact hb0 (by omega)
        · exact hfge i hi
      · have h2 : β ≠ ω * γ := ((lt_add_of_pos_right _ Ordinal.omega0_pos).trans_le hβω).ne'
        have h3 : β ≠ ω * γ + 1 :=
          (((add_lt_add_iff_left _).2 Ordinal.one_lt_omega0).trans_le hβω).ne'
        simp [f, not_lt.2 hθβ, h2, h3])
    (fun β hβ => by
      have hβ' := add_omega0_le_of_le_add hβ
      have hall : ∀ i : ℕ, f (β + i) = 1 := fun i => by
        have : β + (i : Ordinal.{u}) < ω * γ :=
          ((add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 i)).trans_le hβ'
        simp [f, this]
      simp [hall, Set.infinite_univ])
    (fun δ hδ => by
      interval_cases n
      · rw [Nat.cast_zero, add_zero] at hδ
        exact absurd hδ (omega0_mul_ne_add_one γ δ)
      · rw [Nat.cast_one, Order.add_one_inj] at hδ
        rw [← hδ, hf0]
        exact ha1 rfl
      · have : ω * γ + ((2 : ℕ) : Ordinal.{u}) = (ω * γ + 1) + 1 := by
          rw [add_assoc]; norm_num
        rw [this, Order.add_one_inj] at hδ
        rw [← hδ, hf1]
        exact hb2 rfl)
  refine ⟨G, inferInstance, inferInstance, inferInstance, divisibleRank_eq_zero_of_isReduced hR,
    hl, ?_, ?_, fun i hi => by rw [hu]; exact hfge i hi⟩
  · rw [hu, Nat.cast_zero, add_zero, hf0]
  · rw [hu, Nat.cast_one, hf1]

/-- `dim P_{ω·γ} < ℵ₀` for the model group of length `ω·γ + 1` with `u(ω·γ) = 1`. -/
private theorem socleDim_lt_of_length_one {G : Type u} [AddCommGroup G] [IsPPrimary p G]
    {γ : Ordinal.{u}} (hd : divisibleRank p G = 0)
    (hl : reducedLength p G = ω * γ + ((1 : ℕ) : Ordinal.{u}))
    (hu : ulmDim p G (ω * γ + ((0 : ℕ) : Ordinal.{u})) = 1) : socleDim p G (ω * γ) < ℵ₀ := by
  rw [socleDim_eq_ulmDim_add_socleDim_add_one, ← add_zero (ω * γ), ← Nat.cast_zero, hu,
    Nat.cast_zero, add_zero, socleDim_of_reducedLength_le (by rw [hl, Nat.cast_one]), hd, add_zero]
  exact Cardinal.one_lt_aleph0

end ReducedScott

open ReducedScott

/-- **Target `Realizability`**, proved with no hypothesis. -/
theorem realizability : Realizability.{u} := by
  intro p _ β hβ
  obtain ⟨γ, hγβ, hβeq⟩ := exists_eq_two_mul_add β
  have hγ : γ.card ≤ ℵ₀ := (Ordinal.card_le_card hγβ).trans hβ
  rcases hβeq with rfl | rfl
  · -- `Π_{2γ+1}`: case 1 (`n = 0`); d-`Σ_{2γ+1}`: case 2(a) (`n = 1`, `a = 1`)
    constructor
    · obtain ⟨G, _, _, _, hd, hl, -, -, -⟩ := exists_reduced (p := p) hγ 0 (by omega) 0 0 zero_le
        zero_le (fun _ => rfl) (fun _ => rfl) (by omega) (by omega)
      exact ⟨G, inferInstance, inferInstance, inferInstance, hd, reduced_case1 hd γ 0 hl rfl⟩
    · obtain ⟨G, _, _, _, hd, hl, hu0, -, -⟩ := exists_reduced (p := p) hγ 1 (by omega) 1 0
        Cardinal.one_lt_aleph0.le zero_le (by omega) (fun _ => rfl) (fun _ => one_ne_zero)
        (by omega)
      exact ⟨G, inferInstance, inferInstance, inferInstance, hd,
        reduced_case2a hd γ 1 hl one_ne_zero (socleDim_lt_of_length_one hd hl hu0)⟩
  · -- `Π_{2γ+2}`: case 2(b) (`a = 0`, `b = ℵ₀`); d-`Σ_{2γ+2}`: case 2(c) (`a = 1`, `b = ℵ₀`)
    rw [add_assoc, one_add_one_eq_two]
    constructor
    · obtain ⟨G, _, _, _, hd, hl, hu0, hu1, -⟩ := exists_reduced (p := p) hγ 2 le_rfl 0 ℵ₀
        zero_le le_rfl (by omega) (by omega) (by omega) (fun _ => Cardinal.aleph0_ne_zero)
      refine ⟨G, inferInstance, inferInstance, inferInstance, hd,
        reduced_case2b hd γ 2 hl 1 (by omega) hu1.ge (fun i hi hi1 => ?_) (fun j hj => ?_)
          (Or.inl one_ne_zero)⟩
      · obtain rfl : i = 0 := by omega
        rw [hu0]; exact Cardinal.aleph0_pos
      · obtain rfl : j = 0 := by omega
        exact hu0
    · obtain ⟨G, _, _, _, hd, hl, hu0, hu1, -⟩ := exists_reduced (p := p) hγ 2 le_rfl 1 ℵ₀
        Cardinal.one_lt_aleph0.le le_rfl (by omega) (by omega) (by omega)
        (fun _ => Cardinal.aleph0_ne_zero)
      refine ⟨G, inferInstance, inferInstance, inferInstance, hd,
        reduced_case2c hd γ 2 hl 1 (by omega) hu1.ge (fun i hi hi1 => ?_)
          ⟨0, by omega, by rw [hu0]; exact one_ne_zero⟩⟩
      obtain rfl : i = 0 := by omega
      rw [hu0]; exact Cardinal.one_lt_aleph0

end AbelianPGroups
