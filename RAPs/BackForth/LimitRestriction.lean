/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Algebraic

/-!
# Restricting the limit condition to smaller levels

At a limit level `α`, `(A, ā) ≤_α (B, b̄)` means `(A, ā) ≤_β (B, b̄)` for every `β < α`. To
prove that the limit condition of the main theorem (at base `ω·α`) is sufficient, one derives
from it the algebraic condition at each smaller level and applies the induction hypothesis. This
file does the algebra of that step.

* The limit condition at `α` implies the limit condition at every `β ≤ α`: the isomorphism and
  the Ulm and height clauses restrict directly, and the length clause is re-split at the
  smaller base `ω·β`.
* If `δ + 1 ≤ α`, the limit condition at `α` implies the strengthened even condition at `δ`.
  The restriction to `δ + 1` has base `ω·(δ + 1) = ω·δ + ω`, which is the end of the even
  window `[ω·δ, ω·δ + ω)`; the Ulm invariants agree on the window, and since the heights of the
  tuples agree below `ω·δ + ω` the marked-graded invariants agree as well, so the window clause
  holds with equality.

No back-and-forth relation appears in this file.

## Main statements

* `AlgBFLimitCondData.restrict`, `AlgBFLimitCond.antitone`: restriction of the limit
  condition to a smaller level.
* `AlgBFLimitCondData.toEvenStrong`, `AlgBFLimitCond.toEvenStrong`: from the limit condition at
  `α` to the strengthened even condition at `δ` when `δ + 1 ≤ α`.
-/
open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- The limit condition at `α` (base `ω·α`) gives the limit condition at every `β ≤ α`
(base `ω·β`), with the same isomorphism `⟨b̄⟩ ≅ ⟨ā⟩`. -/
noncomputable def AlgBFLimitCondData.restrict
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α β : Ordinal.{0}} (hβα : β ≤ α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFLimitCondData p hG hH α a b) :
    AlgBFLimitCondData p hG hH β a b := by
  have hbase : ω * β ≤ ω * α := mul_le_mul_right hβα ω
  refine {
    iso := C.iso
    lengths := ?_
    ulm_below := ?_
    heights := ?_ }
  · rcases C.lengths with h | h
    · exact (lt_or_ge _ _).imp (⟨h.1, ·⟩) fun hge ↦ ⟨hge, h.1 ▸ hge⟩
    · exact .inr ⟨hbase.trans h.1, hbase.trans h.2⟩
  · exact fun γ hγ ↦ C.ulm_below γ (hγ.trans_le hbase)
  · intro x
    rcases C.heights x with h | h
    · exact (lt_or_ge _ _).imp (⟨h.1, ·⟩) fun hge ↦ ⟨hge, h.1 ▸ hge⟩
    · exact .inr ⟨(WithTop.coe_le_coe.2 hbase).trans h.1, (WithTop.coe_le_coe.2 hbase).trans h.2⟩

/-- The limit condition at `α` implies the limit condition at every `β ≤ α`. -/
theorem AlgBFLimitCond.antitone
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α β : Ordinal.{0}} (hβα : β ≤ α)
    {a : Fin n → G} {b : Fin n → H} :
    AlgBFLimitCond p hG hH α a b → AlgBFLimitCond p hG hH β a b :=
  fun ⟨C⟩ ↦ ⟨C.restrict p hG hH hβα⟩

/-- If `δ + 1 ≤ α`, the limit condition at `α` gives the strengthened even condition at `δ`,
with the same isomorphism. Restricted to `δ + 1`, the limit condition has base
`ω·(δ + 1) = ω·δ + ω`, the end of the even window; on the window the Ulm invariants agree, and
because the isomorphism preserves heights below `ω·δ + ω` the marked-graded invariants of the
tuple subgroups agree too. -/
noncomputable def AlgBFLimitCondData.toEvenStrong
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α δ : Ordinal.{0}} (hδα : Order.succ δ ≤ α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFLimitCondData p hG hH α a b) :
    AlgBFEvenStrongCondData p hG hH δ a b := by
  let L : AlgBFLimitCondData p hG hH (Order.succ δ) a b :=
    C.restrict p hG hH hδα
  have hcut : ω * Order.succ δ = ω * δ + ω := Ordinal.mul_succ _ _
  refine {
    iso := L.iso
    lengths := ?_
    ulm_below := ?_
    window := ?_
    heights := ?_ }
  · exact hcut ▸ L.lengths
  · exact fun β hβ ↦ L.ulm_below β (hβ.trans_le (by rw [hcut]; exact le_self_add))
  · apply EvenWindowCrossed.of_eq
    · intro β _hbase hβ
      exact L.ulm_below β (hcut.symm ▸ hβ)
    · intro β _hbase hβ
      refine (markedGradedInvariant_eq_iff_of_finiteHeightEquiv p _ _
        (tupleSubgroup_finite p hG.primary a)
        L.iso.equiv.symm (ω * Order.succ δ) (fun x ↦ ?_) β (hcut.symm ▸ hβ)).mp
          (L.ulm_below β (hcut.symm ▸ hβ)).symm
      have hy := L.iso.equiv.apply_symm_apply x
      rcases L.heights (L.iso.equiv.symm x) with h | h
      · refine .inl ⟨by simpa [hy] using h.1, ?_⟩
        rw [← hy, ← h.1]
        exact h.2
      · exact .inr ⟨by simpa [hy] using h.2, h.1⟩
  · exact hcut ▸ L.heights

/-- If `δ + 1 ≤ α`, the limit condition at `α` implies the strengthened even condition
`AlgBFEvenStrongCond` at `δ`. -/
theorem AlgBFLimitCond.toEvenStrong
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α δ : Ordinal.{0}} (hδα : Order.succ δ ≤ α)
    {a : Fin n → G} {b : Fin n → H} :
    AlgBFLimitCond p hG hH α a b → AlgBFEvenStrongCond p hG hH δ a b :=
  fun ⟨C⟩ ↦ ⟨C.toEvenStrong p hG hH hδα⟩
