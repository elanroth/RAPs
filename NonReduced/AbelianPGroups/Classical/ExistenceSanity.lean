/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.Existence
import AbelianPGroups.Classical.Zippin
import AbelianPGroups.Examples.Basic

/-!
# Sanity lemmas for the existence targets

These lemmas pin the meaning of `Targets.ZippinA` and `Targets.PruferBounded`
(`Targets/Existence.lean`). Both targets are proved elsewhere (`Classical.zippinA`,
`Classical.pruferBounded`); the lemmas here do not use those proofs.

* `zippinA_hyps_two` : the hypotheses of `ZippinA` hold for the finite sequence `l = 2`,
  `f 0 = ℵ₀`, `f 1 = 1`, `f β = 0` for `β ≥ 2` (the invariants of `(ℤ/p)^{(ℵ₀)} ⊕ ℤ/p²`), so the
  target is not vacuous.
* `zippinA_not_vacuous` : the same, packaged: from `ZippinA` one gets a countable reduced group of
  length `2` with those invariants.
* `zippinA_output_zippinB` : any group produced by `ZippinA` satisfies the conclusion of `zippinB`
  (consistency: the admissibility assumed is what `zippinB` shows is necessary).
  Conversely, `zippinB` itself says that the length and Ulm invariants of every countable reduced
  group satisfy that hypothesis of `ZippinA`, so it is not too strong.
* `pruferBounded_conclusion_zmod` : the conclusion of `PruferBounded` holds for `ZMod (p ^ (k + 1))`
  with `n = k + 1` (one summand).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Classical

variable {p : ℕ}

/-- The finite sequence `f 0 = ℵ₀`, `f 1 = 1`, `0` elsewhere. -/
noncomputable def finSeqTwo : Ordinal.{u} → Cardinal.{u} :=
  fun β => if β = 0 then ℵ₀ else if β = 1 then 1 else 0

theorem two_lt_omega_one : (2 : Ordinal.{u}) < ω₁ :=
  (Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one

/-- The hypotheses of `Targets.ZippinA` hold for `l = 2` and `finSeqTwo`. -/
theorem zippinA_hyps_two :
    (2 : Ordinal.{u}) < ω₁ ∧
    (∀ β, finSeqTwo.{u} β ≤ ℵ₀) ∧
    (∀ β, (2 : Ordinal.{u}) ≤ β → finSeqTwo.{u} β = 0) ∧
    (∀ β : Ordinal.{u}, β + ω ≤ 2 → Set.Infinite {j : ℕ | finSeqTwo.{u} (β + j) ≠ 0}) ∧
    (∀ δ : Ordinal.{u}, (2 : Ordinal.{u}) = δ + 1 → finSeqTwo.{u} δ ≠ 0) := by
  refine ⟨two_lt_omega_one, ?_, ?_, ?_, ?_⟩
  · intro β
    unfold finSeqTwo
    split_ifs
    exacts [le_rfl, one_le_aleph0, bot_le]
  · intro β hβ
    simp [finSeqTwo, (zero_lt_two.trans_le hβ).ne', (one_lt_two.trans_le hβ).ne']
  · exact fun β hβ => absurd (le_add_self.trans hβ) (not_le.2 (Ordinal.natCast_lt_omega0 2))
  · intro δ hδ
    rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm] at hδ
    obtain rfl : δ = 1 := (Order.succ_injective (by simpa [Order.succ_eq_add_one] using hδ)).symm
    simp [finSeqTwo]

/-- `ZippinA` is not vacuous: it yields a countable reduced group of length `2` with
`u(0) = ℵ₀`, `u(1) = 1`. -/
theorem zippinA_not_vacuous [Fact p.Prime] (hZ : Targets.ZippinA.{u} p) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : IsPPrimary p G) (_ : Countable G),
      IsReduced p G ∧ reducedLength p G = 2 ∧ ulmDim p G 0 = ℵ₀ ∧ ulmDim p G 1 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := zippinA_hyps_two.{u}
  obtain ⟨G, iG, iP, iC, hR, hl, hu⟩ := hZ 2 finSeqTwo h1 h2 h3 h4 h5
  exact ⟨G, iG, iP, iC, hR, hl, by rw [hu]; simp [finSeqTwo], by rw [hu]; simp [finSeqTwo]⟩

/-- **Consistency with `zippinB`.** A group with the invariants and length that `ZippinA`
produces satisfies the conclusion of `ZippinB`; with `zippinB` this holds for every countable
reduced group, and here it is read off the hypotheses of `ZippinA`. -/
theorem zippinA_output_zippinB [Fact p.Prime] {l : Ordinal.{u}} {f : Ordinal.{u} → Cardinal.{u}}
    (hf : ∀ β, β + ω ≤ l → Set.Infinite {j : ℕ | f (β + j) ≠ 0})
    {G : Type u} [AddCommGroup G] (hl : reducedLength p G = l) (hu : ∀ β, ulmDim p G β = f β) :
    ∀ β : Ordinal.{u}, β + ω ≤ reducedLength p G →
      Set.Infinite {j : ℕ | ulmDim p G (β + j) ≠ 0} := by
  intro β hβ
  simp only [hu]
  exact hf β (hl ▸ hβ)

/-- The conclusion of `Targets.PruferBounded` for `ZMod (p ^ (k + 1))`, `n = k + 1`: one summand,
indexed by `Unit`. Universe 0 only (`ι : Type`): it matches the conclusion of
`PruferBounded.{0}`, not of `PruferBounded.{u}`. -/
theorem pruferBounded_conclusion_zmod (k : ℕ) :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → ℕ), (∀ i, e i + 1 ≤ k + 1) ∧
      Nonempty (ZMod (p ^ (k + 1)) ≃+ DirectSum ι fun i => ZMod (p ^ (e i + 1))) :=
  ⟨Unit, inferInstance, fun _ => k, fun _ => le_rfl,
    ⟨(DirectSum.id (ZMod (p ^ (k + 1))) Unit).symm⟩⟩

/-- `ZMod (p ^ (k + 1))` satisfies the hypothesis of `Targets.PruferBounded` with `n = k + 1`. -/
theorem pow_nsmul_zmod_pow_succ (k : ℕ) (x : ZMod (p ^ (k + 1))) :
    (p ^ (k + 1) : ℕ) • x = 0 := by
  rw [_root_.nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end AbelianPGroups.Classical
