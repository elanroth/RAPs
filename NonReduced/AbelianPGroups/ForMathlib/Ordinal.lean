/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Ordinal facts used across the library

General facts about ordinals, stated Mathlib-style in the namespace `Ordinal` as candidates for
upstreaming (some, at the end, in namespaces under `AbelianPGroups`). None mentions groups.

* `Ordinal.countable_Iio_iff`: the set of ordinals below `β` is countable iff `β.card ≤ ℵ₀`,
  with `countable_Iio_add_one`, `countable_Iio_of_le`.
* **Levels `ω·δ + k`**: `isSuccLimit_omega0_mul`, `isSuccLimit_omega0_mul_add_omega0`,
  `lt_omega0_mul_div_add`, `exists_natCast_eq_omega0_mul_div_add`,
  `exists_eq_omega0_mul_add_natCast`, `exists_natCast_of_le_of_lt` (the window `[ω·δ, ω·δ + ω)`),
  `div_omega0_le_of_lt`, `lt_of_omega0_mul_add_natCast_lt`, `le_of_omega0_mul_add_natCast_lt`,
  `omega0_mul_add_natCast_lt`, `omega0_mul_add_natCast_add_one`, `add_two_lt_omega0_mul_add_omega0`,
  `add_omega0_le_omega0_mul`, `add_omega0_le_omega0_mul_add_omega0`.
* **Game levels `2·δ + n`**: `two_mul_add_one_lt_two_mul_add_two`, `two_mul_add_two_le`,
  `two_mul_add_one_lt_two_mul`, `two_mul_add_one_lt_two_mul_add_one`,
  `two_mul_add_one_lt_two_mul_add_two_of_lt`, `two_mul_of_isSuccLimit` (`2·l = l` at a limit),
  `two_mul_add_natCast_lt`, and `cases_two_mul_add` (every ordinal is `2α + 1`, `2α + 2`, a limit
  or `0`).
* In namespace `AbelianPGroups`: `omega0_mul_ne_add_one` (`ω·γ` is not a successor);
  `two_mul_add_two_eq` (`2·γ + 2 = 2·γ + 1 + 1`).
* In namespace `AbelianPGroups.ZippinA`: `omega0_mul_add_natCast_inj` (`ω·α + n` determines `α`
  and `n`), `omega0_mul_add_natCast_add_omega0` (`(ω·α + n) + ω = ω·α + ω`).
* In namespace `AbelianPGroups.TheoremAChain`: `natPart β` (the finite part `β % ω` as a natural
  number), `natPart_spec` (`β = ω·(β/ω) + natPart β`), `div_omega0_mul_add`,
  `natPart_omega0_mul_add`.

`2 * δ` is the ordinal product `2·δ` (left multiplication), so `2 * l = l` at a limit `l`.
-/

universe u

open Order

open scoped Cardinal

namespace Ordinal

/-! ### Countable initial segments -/

/-- `Iio β` is countable iff `β` is a countable ordinal. -/
theorem countable_Iio_iff {β : Ordinal.{u}} : (Set.Iio β).Countable ↔ β.card ≤ ℵ₀ := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le]

theorem countable_Iio_add_one {β : Ordinal.{u}} (h : (Set.Iio β).Countable) :
    (Set.Iio (β + 1)).Countable := by
  rw [← Order.succ_eq_add_one, Order.Iio_succ, ← Set.Iio_insert]
  exact h.insert β

theorem countable_Iio_of_le {β β' : Ordinal.{u}} (h : (Set.Iio β).Countable) (hle : β' ≤ β) :
    (Set.Iio β').Countable :=
  h.mono (Set.Iio_subset_Iio hle)

/-! ### Levels `ω·δ + k` -/

/-- `ω * α` is a limit for `α ≠ 0`. -/
theorem isSuccLimit_omega0_mul {α : Ordinal.{u}} (hα : α ≠ 0) : IsSuccLimit (ω * α) :=
  isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hα)

/-- `ω * α + ω` is a limit. -/
theorem isSuccLimit_omega0_mul_add_omega0 (α : Ordinal.{u}) : IsSuccLimit (ω * α + ω) :=
  isSuccLimit_add _ isSuccLimit_omega0

/-- Every `β` is below `ω·(β/ω) + ω`. -/
theorem lt_omega0_mul_div_add (β : Ordinal.{u}) : β < ω * (β / ω) + ω :=
  lt_mul_div_add β omega0_ne_zero

/-- `β = ω·(β/ω) + k` with `k` finite. -/
theorem exists_natCast_eq_omega0_mul_div_add (β : Ordinal.{u}) :
    ∃ k : ℕ, β = ω * (β / ω) + k := by
  obtain ⟨k, hk⟩ := lt_omega0.1 (mod_lt β omega0_ne_zero)
  exact ⟨k, by rw [← hk, div_add_mod]⟩

/-- Every ordinal is `ω * δ + k` with `k` natural. -/
theorem exists_eq_omega0_mul_add_natCast (β : Ordinal.{u}) :
    ∃ (δ : Ordinal.{u}) (k : ℕ), β = ω * δ + k :=
  let ⟨k, hk⟩ := exists_natCast_eq_omega0_mul_div_add β
  ⟨β / ω, k, hk⟩

/-- On the window `[ω·δ, ω·δ + ω)` every ordinal is `ω·δ + k` with `k` finite. -/
theorem exists_natCast_of_le_of_lt {β δ : Ordinal.{u}} (h1 : ω * δ ≤ β) (h2 : β < ω * δ + ω) :
    ∃ k : ℕ, β = ω * δ + k := by
  have hlt : β - ω * δ < ω := by
    rwa [← add_lt_add_iff_left (ω * δ), Ordinal.add_sub_cancel_of_le h1]
  obtain ⟨k, hk⟩ := lt_omega0.1 hlt
  exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le h1]⟩

/-- `β < ω * δ + ω` gives `β / ω ≤ δ`. -/
theorem div_omega0_le_of_lt {β δ : Ordinal.{u}} (h : β < ω * δ + ω) : β / ω ≤ δ := by
  rwa [← mul_add_one, lt_mul_iff_div_lt omega0_ne_zero, Order.lt_add_one_iff] at h

/-- `ω * δ + k < ω * α` forces `δ < α`. -/
theorem lt_of_omega0_mul_add_natCast_lt {δ α : Ordinal.{u}} {k : ℕ} (h : ω * δ + k < ω * α) :
    δ < α :=
  not_le.1 fun hle => (h.trans_le ((mul_le_mul_right hle ω).trans le_self_add)).false

/-- `ω * δ + k < ω * α + ω` forces `δ ≤ α`. -/
theorem le_of_omega0_mul_add_natCast_lt {δ α : Ordinal.{u}} {k : ℕ}
    (h : ω * δ + k < ω * α + ω) : δ ≤ α := by
  rw [← mul_add_one] at h
  exact Order.lt_add_one_iff.1 (lt_of_omega0_mul_add_natCast_lt h)

theorem omega0_mul_add_natCast_lt (δ : Ordinal.{u}) (k : ℕ) : ω * δ + k < ω * δ + ω :=
  (add_lt_add_iff_left _).2 (natCast_lt_omega0 k)

theorem omega0_mul_add_natCast_add_one (δ : Ordinal.{u}) (k : ℕ) :
    ω * δ + k + 1 = ω * δ + ((k + 1 : ℕ) : Ordinal.{u}) := by
  rw [Nat.cast_succ, add_assoc]

/-- Every level `β` of the window `[θ, θ + ω)` has `β + 2 < θ + ω`. -/
theorem add_two_lt_omega0_mul_add_omega0 {α β : Ordinal.{u}} (h : β < ω * α + ω) :
    β + 2 < ω * α + ω := by
  have hl := isSuccLimit_omega0_mul_add_omega0 α
  rw [← one_add_one_eq_two, ← add_assoc]
  exact hl.add_one_lt (hl.add_one_lt h)

/-- Below a multiple of `ω` there is room for a whole `ω`-block: `β < ω·α → β + ω ≤ ω·α`. -/
theorem add_omega0_le_omega0_mul {β α : Ordinal.{u}} (h : β < ω * α) : β + ω ≤ ω * α := by
  have hq : β / ω < α := (lt_mul_iff_div_lt omega0_ne_zero).1 h
  calc β + ω = ω * (β / ω) + (β % ω + ω) := by rw [← add_assoc, div_add_mod]
    _ = ω * (β / ω) + ω := by rw [add_omega0 (mod_lt β omega0_ne_zero)]
    _ = ω * (β / ω + 1) := by rw [mul_add_one]
    _ ≤ ω * α := mul_le_mul_right (Order.add_one_le_of_lt hq) ω

/-- The window form: `β < ω·α + ω → β + ω ≤ ω·α + ω`. -/
theorem add_omega0_le_omega0_mul_add_omega0 {β α : Ordinal.{u}} (h : β < ω * α + ω) :
    β + ω ≤ ω * α + ω := by
  rw [← mul_add_one] at h ⊢
  exact add_omega0_le_omega0_mul h

/-! ### Game levels `2·δ + n` -/

theorem two_mul_add_one_lt_two_mul_add_two (δ : Ordinal.{u}) : 2 * δ + 1 < 2 * δ + 2 :=
  (add_lt_add_iff_left _).2 one_lt_two

/-- `δ < α` gives `2δ + 2 ≤ 2α`. -/
theorem two_mul_add_two_le {δ α : Ordinal.{u}} (h : δ < α) : 2 * δ + 2 ≤ 2 * α := by
  have : 2 * (δ + 1) ≤ 2 * α := mul_le_mul_right (Order.add_one_le_of_lt h) 2
  rwa [mul_add_one] at this

theorem two_mul_add_one_lt_two_mul {δ α : Ordinal.{u}} (h : δ < α) : 2 * δ + 1 < 2 * α :=
  (two_mul_add_one_lt_two_mul_add_two δ).trans_le (two_mul_add_two_le h)

theorem two_mul_add_one_lt_two_mul_add_one {δ α : Ordinal.{u}} (h : δ < α) :
    2 * δ + 1 < 2 * α + 1 :=
  (two_mul_add_one_lt_two_mul h).trans (Order.lt_add_one_iff.2 le_rfl)

theorem two_mul_add_one_lt_two_mul_add_two_of_lt {δ α : Ordinal.{u}} (h : δ < α) :
    2 * δ + 1 < 2 * α + 2 :=
  (two_mul_add_one_lt_two_mul_add_one h).trans (two_mul_add_one_lt_two_mul_add_two α)

/-- `2 * l = l` at a limit (`l` is a multiple of `ω`). -/
theorem two_mul_of_isSuccLimit {l : Ordinal.{u}} (hl : IsSuccLimit l) : 2 * l = l :=
  mul_omega0_dvd zero_lt_two (by simpa using natCast_lt_omega0 2)
    ((isSuccPrelimit_iff_omega0_dvd).1 hl.isSuccPrelimit)

/-- Below a limit `l`, `2 * δ + n < l` for every `δ < l` and finite `n`. -/
theorem two_mul_add_natCast_lt {l δ : Ordinal.{u}} (hl : IsSuccLimit l) (hδ : δ < l) (n : ℕ) :
    2 * δ + n < l := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    calc 2 * δ < 2 * l := mul_lt_mul_of_pos_left hδ zero_lt_two
      _ = l := two_mul_of_isSuccLimit hl
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hl.add_one_lt ih

/-- Every ordinal is `2α + 1`, `2α + 2`, or a limit or `0` (the three parts of Theorem W). -/
theorem cases_two_mul_add (γ : Ordinal.{u}) :
    (∃ α, γ = 2 * α + 1) ∨ (∃ α, γ = 2 * α + 2) ∨ (IsSuccLimit γ ∨ γ = 0) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    rcases zero_or_succ_or_isSuccLimit γ with rfl | ⟨η, rfl⟩ | hl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [Order.succ_eq_add_one]
      rcases ih η (Order.lt_add_one_iff.2 le_rfl) with ⟨α, rfl⟩ | ⟨α, rfl⟩ | hη | rfl
      · exact Or.inr (Or.inl ⟨α, by rw [add_assoc, one_add_one_eq_two]⟩)
      · exact Or.inl ⟨α + 1, by rw [mul_add_one]⟩
      · exact Or.inl ⟨η, by rw [two_mul_of_isSuccLimit hη]⟩
      · exact Or.inl ⟨0, by rw [mul_zero]⟩
    · exact Or.inr (Or.inr (Or.inl hl))

end Ordinal

/-! ### Facts kept in the project namespace -/

namespace AbelianPGroups

open scoped Ordinal

/-- `ω·γ` is not a successor. -/
theorem omega0_mul_ne_add_one (γ δ : Ordinal.{u}) : ω * γ ≠ δ + 1 := by
  intro h
  have hδ : δ < ω * γ := h ▸ Order.lt_add_one_iff.2 le_rfl
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp at hδ
  · exact ((Ordinal.isSuccLimit_omega0_mul hγ).add_one_lt hδ).ne h.symm

/-- `2·γ + 2 = (2·γ + 1) + 1`, the even level as a successor. -/
theorem two_mul_add_two_eq (γ : Ordinal.{u}) : 2 * γ + 2 = 2 * γ + 1 + 1 := by
  rw [add_assoc, one_add_one_eq_two]

end AbelianPGroups

namespace AbelianPGroups.ZippinA

open Ordinal

/-- `ω·α + n` determines `α` and `n`. -/
theorem omega0_mul_add_natCast_inj {α α' : Ordinal.{u}} {n n' : ℕ}
    (h : ω * α + n = ω * α' + n') : α = α' ∧ n = n' := by
  have hd : ∀ (β : Ordinal.{u}) (m : ℕ), (ω * β + m) / ω = β := fun β m => by
    rw [mul_add_div _ omega0_ne_zero, div_eq_zero_of_lt (natCast_lt_omega0 m), add_zero]
  have hm : ∀ (β : Ordinal.{u}) (m : ℕ), (ω * β + m) % ω = m := fun β m => by
    rw [mul_add_mod_self, mod_eq_of_lt (natCast_lt_omega0 m)]
  refine ⟨by rw [← hd α n, h, hd], ?_⟩
  have := congrArg (· % ω) h
  simp only [hm] at this
  exact_mod_cast this

/-- `(ω·α + n) + ω = ω·α + ω`. -/
theorem omega0_mul_add_natCast_add_omega0 (α : Ordinal.{u}) (n : ℕ) :
    ω * α + n + ω = ω * α + ω := by
  rw [add_assoc, natCast_add_omega0]

end AbelianPGroups.ZippinA

namespace AbelianPGroups.TheoremAChain

open Ordinal

open scoped _root_.Classical in
/-- The natural-number part of `β`, i.e. `n` with `β % ω = n`. -/
noncomputable def natPart (β : Ordinal.{u}) : ℕ :=
  if h : ∃ n : ℕ, β % ω = n then h.choose else 0

/-- `β = ω·(β/ω) + natPart β`. -/
theorem natPart_spec (β : Ordinal.{u}) : β = ω * (β / ω) + (natPart β : Ordinal.{u}) := by
  have h : ∃ n : ℕ, β % ω = n := Ordinal.lt_omega0.1 (mod_lt β omega0_ne_zero)
  rw [natPart, dite_eq_left h, ← h.choose_spec, div_add_mod]

/-- `(ω·η + n)/ω = η`. -/
theorem div_omega0_mul_add (η : Ordinal.{u}) (n : ℕ) : (ω * η + n) / ω = η := by
  rw [mul_add_div _ omega0_ne_zero, div_eq_zero_of_lt (natCast_lt_omega0 n), add_zero]

/-- `natPart (ω·η + n) = n`. -/
theorem natPart_omega0_mul_add (η : Ordinal.{u}) (n : ℕ) : natPart (ω * η + n) = n := by
  have h := natPart_spec (ω * η + n)
  rw [div_omega0_mul_add] at h
  exact_mod_cast ((add_left_cancel_iff).1 h).symm

end AbelianPGroups.TheoremAChain
