/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# Upper bound: odd levels in both directions inside one group of short length

Let `G` be a countable abelian `p`-group (divisible part allowed) whose reduced length is below
`ω * γ + ω`. If `(G, ā) ≤_{2γ+1} (G, b̄)` and `(G, b̄) ≤_{2γ+1} (G, ā)`, then some automorphism of
`G` carries `b̄` to `ā`. This is the upper bound for `n ≥ 1`:
`ρ_↔ ≤ 2γ + 1` when `λ < ω * γ + ω`. The bounds `2γ − 1` (for `n = 0`, `γ` a successor) and `2γ`
(for `n = 0`, `γ` zero or a limit) are not formalised.

Proof. Lower the level to `2γ' + 1` with `γ' = λ / ω`, so that
`ω * γ' ≤ λ < ω * γ' + ω` and `γ' < ω₁`. Theorem W part 1 (`TheoremW.oddPart`) in both directions
gives the height clause 1(e) both ways; together they say: `h(b') = h(a') < ω * γ' + ω`, or both
heights are `≥ ω * γ' + ω` (`heights_of_odd_both`). Since `λ < ω * (γ' + 1)`, [BF, Proposition 4.3]
(`Unconditional.isoCase` at `γ' + 1`, with the height clause of part 3) gives the automorphism.
That proposition contains Lemma V (heights above `λ` are `∞`).

The matching lower bounds are not formalised here, and neither are the two `n = 0` upper bounds
above.

## Main results
* `heights_of_odd_both` : the two height clauses 1(e), read both ways, in any linear order.
* `exists_addEquiv_of_bfRel_odd_symm` : the upper bound.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Next.T05

/-- **The height clause 1(e) in both directions.** In a linear order, let `t ≤ w` (for us
`t = θ`, `w = θ + ω`). If `x = y < t` or (`t ≤ x` and `min x w ≤ y`), and symmetrically with `x`,
`y` exchanged, then `x = y < w`, or `x` and `y` are both `≥ w`. -/
theorem heights_of_odd_both {X : Type*} [LinearOrder X] {x y t w : X} (htw : t ≤ w)
    (h1 : (x = y ∧ x < t) ∨ (t ≤ x ∧ min x w ≤ y))
    (h2 : (y = x ∧ y < t) ∨ (t ≤ y ∧ min y w ≤ x)) :
    (x = y ∧ x < w) ∨ (w ≤ x ∧ w ≤ y) := by
  rcases h1 with ⟨rfl, hx⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨rfl, hx.trans_le htw⟩
  rcases h2 with ⟨rfl, hy⟩ | ⟨-, h2⟩
  · exact Or.inl ⟨rfl, hy.trans_le htw⟩
  rcases lt_or_ge x w with hx | hx
  · rw [min_eq_left hx.le] at h1
    rcases lt_or_ge y w with hy | hy
    · rw [min_eq_left hy.le] at h2
      exact Or.inl ⟨le_antisymm h1 h2, hx⟩
    · rw [min_eq_right hy] at h2
      exact absurd (h2.trans_lt hx) (lt_irrefl w)
  · rw [min_eq_right hx] at h1
    exact Or.inr ⟨hx, h1⟩

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

/-- **Upper bound for odd levels in both directions.** Let `G` be a countable abelian `p`-group (not
necessarily reduced), `γ` an ordinal with `λ_G < ω * γ + ω`, and `ā`, `b̄` `n`-tuples of `G`. If
`(G, ā) ≤_{2γ+1} (G, b̄)` and `(G, b̄) ≤_{2γ+1} (G, ā)` (`BFRel (2 * γ + 1)` both ways), then there is
an automorphism `σ` of `G` with `σ (b i) = a i` for every `i`. -/
theorem exists_addEquiv_of_bfRel_odd_symm {γ : Ordinal.{u}}
    (hl : reducedLength p G < ω * γ + ω) {n : ℕ} {a b : Fin n → G}
    (hab : BFRel (2 * γ + 1) a b) (hba : BFRel (2 * γ + 1) b a) :
    ∃ σ : G ≃+ G, ∀ i, σ (b i) = a i := by
  set γ' := reducedLength p G / ω
  have hle : ω * γ' ≤ reducedLength p G := Ordinal.mul_div_le _ _
  have hlt : reducedLength p G < ω * γ' + ω :=
    Ordinal.lt_mul_div_add _ Ordinal.omega0_ne_zero
  -- `γ' ≤ γ`, so the level can be lowered to `2γ' + 1`.
  have hγγ : γ' ≤ γ :=
    (Ordinal.div_le omega0_ne_zero).2 (by rwa [Order.succ_eq_add_one, mul_add_one])
  have hω₁ : γ' < ω₁ :=
    ((Ordinal.le_mul_right γ' Ordinal.omega0_pos).trans hle).trans_lt reducedLength_lt_omega_one
  have hlev : 2 * γ' + 1 ≤ 2 * γ + 1 := by gcongr
  have hcab : OddClauses p γ' a b := (TheoremW.oddPart p γ' hω₁ a b).1 (hab.mono hlev)
  have hcba : OddClauses p γ' b a := (TheoremW.oddPart p γ' hω₁ b a).1 (hba.mono hlev)
  -- Apply [BF, Proposition 4.3] at `γ' + 1`, where `λ_G < ω * (γ' + 1)`.
  have hω₁' : γ' + 1 < ω₁ := by
    rw [← Order.succ_eq_add_one]
    exact (Cardinal.isSuccLimit_omega 1).succ_lt hω₁
  have hl' : reducedLength p G < ω * (γ' + 1) := by rwa [mul_add_one]
  have hht : Targets.HeightClauseLimit p (γ' + 1) a b := by
    intro c
    rw [mul_add_one]
    exact heights_of_odd_both (WithTop.coe_le_coe.2 le_self_add) (hcab.e_height c)
      (hcba.e_height c)
  exact (Unconditional.isoCase p (γ' + 1) hω₁' le_add_self hl' a b hcab.a_iso
    (fun _ _ => rfl) (fun _ _ => rfl) (Or.inr (Or.inr hht))).1

end AbelianPGroups.Next.T05
