/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.BlockSucc
import AbelianPGroups.Classical.ZippinA.BlockLimit

/-!
# Zippin's existence theorem: the induction, and `TopBlockExistence`

* `blockReal_of_lt_omega1` : for every countable `β`, every `m` and every top block `S` below
  `β`, `BlockReal p β m S` (transfinite induction: `blockReal_zero`, `blockReal_succ`,
  `blockReal_limit`).
* `topBlockExistence : TopBlockExistence p` : every countable top block is realized.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.ZippinA

variable {p : ℕ} [Fact p.Prime]

/-- **Every countable block with a cyclic top is realized.** -/
theorem blockReal_of_lt_omega1 :
    ∀ β : Ordinal.{u}, β < ω₁ → ∀ (m : ℕ) (S : Set Ordinal.{u}), IsTopBlock β S →
      BlockReal p β m S := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ m S hS
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hl
    · exact blockReal_zero m S
    · rw [Order.succ_eq_add_one] at hβ hS ⊢
      refine blockReal_succ hβ (fun t ht => ?_) m S hS
      have htδ : t < Order.succ δ := Order.lt_succ_iff.2 ht
      exact ih t htδ (htδ.trans (by rwa [Order.succ_eq_add_one]))
    · exact blockReal_limit hl hβ (fun t ht => ih t ht (ht.trans hβ)) m S hS

/-- **`TopBlockExistence p`**: every countable top block is realized by a countable
reduced `p`-group. -/
theorem topBlockExistence : TopBlockExistence.{u} p := fun β S hβ hS =>
  topBlock_of_blockReal (blockReal_of_lt_omega1 β hβ 0 S hS) hS.1

end AbelianPGroups.ZippinA
