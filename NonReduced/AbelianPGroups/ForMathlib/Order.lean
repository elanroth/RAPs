/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Order.MinMax
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Facts about `min`

`eq_of_min_eq_min_of_lt`: if `min u l = min v l` and `v < l`, then `u = v`; a candidate for
Mathlib.

`AbelianPGroups.withTop_eq_of_forall_min_eq`: two elements of `WithTop Ordinal` whose minima
with every ordinal agree are equal.
-/

/-- If `min u l = min v l` and `v < l`, then `u = v`. -/
theorem eq_of_min_eq_min_of_lt {α : Type*} [LinearOrder α] {u v l : α} (h : min u l = min v l)
    (hv : v < l) : u = v := by
  rw [min_eq_left hv.le] at h
  rcases le_total u l with hu | hu
  · rwa [min_eq_left hu] at h
  · rw [min_eq_right hu] at h
    exact absurd h hv.ne'

universe u

namespace AbelianPGroups

/-- Two heights that agree below every ordinal are equal. -/
theorem withTop_eq_of_forall_min_eq {u v : WithTop Ordinal.{u}}
    (h : ∀ l : Ordinal.{u}, min u (l : WithTop Ordinal.{u}) = min v l) : u = v := by
  rcases eq_or_ne v ⊤ with rfl | hv
  · rcases eq_or_ne u ⊤ with rfl | hu
    · rfl
    · obtain ⟨γ, rfl⟩ := WithTop.ne_top_iff_exists.1 hu
      exact (eq_of_min_eq_min_of_lt (h (γ + 1)).symm
        (WithTop.coe_lt_coe.2 (Order.lt_add_one_iff.2 le_rfl))).symm
  · obtain ⟨β, rfl⟩ := WithTop.ne_top_iff_exists.1 hv
    exact eq_of_min_eq_min_of_lt (h (β + 1)) (WithTop.coe_lt_coe.2 (Order.lt_add_one_iff.2 le_rfl))

end AbelianPGroups
