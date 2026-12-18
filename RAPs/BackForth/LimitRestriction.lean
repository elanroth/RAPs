import RAPs.BackForth.Algebraic

/-!
# Restricting limit algebraic data to a smaller cutoff

This module isolates the monotonicity step needed by the limit back-and-forth
assembly.  Limit data at `α` yields limit data at every `β ≤ α`: the Ulm and
height clauses restrict directly, while the length dichotomy is re-split at the
smaller cutoff.

No back-and-forth characterization theorem is used here.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- Restrict limit-condition data from `α` to a smaller index `β`. -/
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

/-- Proposition-level monotonicity of the limit algebraic condition. -/
theorem AlgBFLimitCond.antitone
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α β : Ordinal.{0}} (hβα : β ≤ α)
    {a : Fin n → G} {b : Fin n → H} :
    AlgBFLimitCond p hG hH α a b → AlgBFLimitCond p hG hH β a b :=
  fun ⟨C⟩ ↦ ⟨C.restrict p hG hH hβα⟩

/-- Limit data at `α` restricts to the complete even package at every
successor cutoff `succ δ ≤ α`.

After restricting the limit cutoff to `succ δ`, its base is
`ω * succ δ = ω * δ + ω`, exactly the cap in the even condition.  Absolute
Ulm equality below that cap and the marked height equivalence turn the crossed
even window into pointwise equality. -/
noncomputable def AlgBFLimitCondData.toEven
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
      refine (markedGradedInvariant_eq_iff_of_heightPres p hG hH _ _
        (tupleSubgroup_finite p hG.primary a) (tupleSubgroup_finite p hH.primary b)
        L.iso.equiv.symm (ω * Order.succ δ) (fun x ↦ ?_) β (hcut.symm ▸ hβ)).mp
          (L.ulm_below β (hcut.symm ▸ hβ)).symm
      have hy := L.iso.equiv.apply_symm_apply x
      rcases L.heights (L.iso.equiv.symm x) with h | h
      · refine .inl ⟨by simpa [hy] using h.1, ?_⟩
        rw [← hy, ← h.1]
        exact h.2
      · exact .inr ⟨by simpa [hy] using h.2, h.1⟩
  · exact hcut ▸ L.heights

/-- Proposition-level limit-to-even restriction. -/
theorem AlgBFLimitCond.toEven
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α δ : Ordinal.{0}} (hδα : Order.succ δ ≤ α)
    {a : Fin n → G} {b : Fin n → H} :
    AlgBFLimitCond p hG hH α a b → AlgBFEvenStrongCond p hG hH δ a b :=
  fun ⟨C⟩ ↦ ⟨C.toEven p hG hH hδα⟩
