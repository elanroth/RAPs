/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# Level 2 in both directions is the finite-level invariant data

For countable abelian `p`-groups `A`, `B`, Theorem C part 2 at `α = 0` (`θ = 0`, window
`[0, ω)`) reads: `A ≤₂ B` iff `u_B(k) ≤ u_A(k)` and `dim P^B_k = dim P^A_k` for every `k < ω`.
Asked in both directions, this is: the Ulm invariants `u(k)` and the socle dimensions
`dim P_k` of `A` and `B` agree at every finite level `k`.

A further step, that this data is exactly Szmielew's elementary invariants (so that
`≤₂` both ways is first-order elementary equivalence), uses finitary logic and the Baur–Monk
theorem; neither is in the library, and that step is not stated here.

## Main results
* `bfRel_two_iff` : `A ≤₂ B` (empty tuples) by invariants at finite levels.
* `bfRel_two_symm_iff` : `A ≤₂ B` and `B ≤₂ A` iff `u_A(k) = u_B(k)` and
  `dim P^A_k = dim P^B_k` for every `k : ℕ`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Next.T15

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]

/-- **Level 2, one direction.** For countable `p`-groups `A`, `B`: `A ≤₂ B` (the back-and-forth
relation of level `2` between the empty tuples; challenges in `B`) iff for every `k : ℕ`,
`u_B(k) ≤ u_A(k)` and `dim P^B_k = dim P^A_k`. This is Theorem C part 2 (`TheoremC.evenPart`) at
`α = 0`, where clauses (a) and (c) are empty. -/
theorem bfRel_two_iff :
    BFRel 2 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      ∀ k : ℕ, ulmDim p B k ≤ ulmDim p A k ∧ socleDim p B k = socleDim p A k := by
  have h := TheoremC.evenPart p (A := A) (B := B) 0 (omega_pos 1)
  rw [mul_zero, zero_add] at h
  rw [h]
  constructor
  · intro hc k
    have hk : (k : Ordinal.{u}) < ω * 0 + ω := by simp
    exact ⟨hc.b2_ulm k (by simp) hk, hc.b2_socle k (by simp) hk⟩
  · intro hk
    have hnat : ∀ β : Ordinal.{u}, β < ω * 0 + ω → ∃ k : ℕ, β = k := fun β hβ =>
      Ordinal.lt_omega0.1 (by simpa using hβ)
    refine ⟨⟨fun β hβ => by simp at hβ, fun β hβ => by simp at hβ⟩, fun β _ hβ => ?_,
      fun β _ hβ => ?_⟩ <;> obtain ⟨k, rfl⟩ := hnat β hβ
    exacts [(hk k).1, (hk k).2]

/-- **Level 2 in both directions.** For countable `p`-groups `A`, `B`: `A ≤₂ B` and
`B ≤₂ A` (the back-and-forth relation of level `2` between the empty tuples, both ways) iff
`u_A(k) = u_B(k)` and `dim P^A_k = dim P^B_k` for every `k : ℕ`. -/
theorem bfRel_two_symm_iff :
    (BFRel 2 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        BFRel 2 (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A)) ↔
      ∀ k : ℕ, ulmDim p A k = ulmDim p B k ∧ socleDim p A k = socleDim p B k := by
  rw [bfRel_two_iff (p := p), bfRel_two_iff (p := p)]
  constructor
  · rintro ⟨hAB, hBA⟩ k
    exact ⟨le_antisymm (hBA k).1 (hAB k).1, (hAB k).2.symm⟩
  · intro h
    exact ⟨fun k => ⟨(h k).1.ge, (h k).2.symm⟩, fun k => ⟨(h k).1.le, (h k).2⟩⟩

end AbelianPGroups.Next.T15
