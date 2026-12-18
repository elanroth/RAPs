/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Targets.Classical
import AbelianPGroups.Structure.Splitting

/-!
# Zippin (b): infinitely many nonzero Ulm invariants in every block `β + ω` below the length

Reference: Zippin's theorem in [M], part (b) (the necessity half), used for [M, Proposition 3.4]
(`Targets.InfiniteRoom`).

The argument proves more than the target: neither countability nor `β + ω < λ` is needed, only
that `G` is a reduced `p`-group and `β + ω ≤ λ_G`.

**Proof.** Suppose `u_G(β + j) = 0` for every `j ≥ N`, and put `H = G_{β+N}`. Then
`P_{β+N} ≤ P_{β+N+n}` for every `n`, and `G_{β+N+n} = p^n H`; so every element of order `p`
in `H` is divisible in `H` by every power of `p` (the socle hypothesis of
`forall_exists_pow_nsmul_eq_of_socle`, in `Structure/Splitting.lean`). By induction on the
order, *every* element of `H` is then divisible in `H` by every power of `p`: if
`p x = p^{n+1} w` with `w ∈ H`, then
`x - p^n w` has order `p`, so it is `p^n v` with `v ∈ H`, and `x = p^n (w + v)`. In particular
`H ≤ pH`, so `H` lies in the divisible part, which is `0`. Hence `G_{β+N} = 0`, i.e.
`λ_G ≤ β + N < β + ω`, against the hypothesis.

## Main results
* `socle_le_socle_add_natCast_of_ulmDim_eq_zero` : vanishing Ulm invariants keep the socle.
* `ulmSubgroup_add_natCast_eq_bot_of_ulmDim_eq_zero` : `u_G(β+j) = 0` for `j ≥ N` forces
  `G_{β+N} = 0` on a reduced group.
* `reducedLength_le_of_ulmDim_add_natCast_eq_zero` : the same, read as `λ_G ≤ β + N`.
* target `Classical.zippinB : Targets.ZippinB p`.
-/

universe u

open Ordinal Order

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-- If `u_G(β + j) = 0` for every `j ≥ N`, then `P_{β+N} ≤ P_{β+(N+n)}` for every `n`. -/
theorem socle_le_socle_add_natCast_of_ulmDim_eq_zero [Fact p.Prime] {β : Ordinal.{u}} {N : ℕ}
    (h : ∀ j : ℕ, N ≤ j → ulmDim p G (β + j) = 0) (n : ℕ) :
    socle p G (β + N) ≤ socle p G (β + (N + n : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have h0 := ulmDim_eq_zero_iff.1 (h (N + n) (Nat.le_add_right N n))
    rwa [← add_assoc N n 1, Nat.cast_succ (N + n), ← add_assoc]

/-- **The core of Zippin (b).** On a reduced `p`-group, if `u_G(β + j) = 0` for every `j ≥ N`,
then `G_{β+N} = 0`. No countability is needed. -/
theorem ulmSubgroup_add_natCast_eq_bot_of_ulmDim_eq_zero [Fact p.Prime] [IsPPrimary p G]
    (hG : IsReduced p G) {β : Ordinal.{u}} {N : ℕ}
    (h : ∀ j : ℕ, N ≤ j → ulmDim p G (β + j) = 0) :
    ulmSubgroup p G (β + N) = ⊥ := by
  set H := ulmSubgroup p G (β + N) with hHdef
  -- every element of order `p` in `H` is divisible in `H` by every `p ^ n`
  have hsoc : ∀ y ∈ H, p • y = 0 → ∀ n : ℕ, ∃ z ∈ H, p ^ n • z = y := by
    intro y hy hpy n
    have hy' : y ∈ socle p G (β + (N + n : ℕ)) :=
      socle_le_socle_add_natCast_of_ulmDim_eq_zero h n (mem_socle.2 ⟨hy, hpy⟩)
    have hy'' := socle_le_ulmSubgroup _ hy'
    rw [Nat.cast_add, ← add_assoc] at hy''
    exact mem_ulmSubgroup_add_natCast.1 hy''
  have hall := forall_exists_pow_nsmul_eq_of_socle hsoc
  -- so `H ≤ pH`, and `H` lies in the divisible part
  have hle : H ≤ mulP p G H := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hall x hx 1
    exact mem_mulP.2 ⟨z, hz, by rwa [pow_one] at hzx⟩
  rw [← le_bot_iff, ← hG]
  exact le_divisiblePart_of_le_mulP hle

/-- Zippin (b), read on the length: on a reduced `p`-group, if `u_G(β + j) = 0` for every
`j ≥ N`, then `λ_G ≤ β + N`. -/
theorem reducedLength_le_of_ulmDim_add_natCast_eq_zero [Fact p.Prime] [IsPPrimary p G]
    (hG : IsReduced p G) {β : Ordinal.{u}} {N : ℕ}
    (h : ∀ j : ℕ, N ≤ j → ulmDim p G (β + j) = 0) :
    reducedLength p G ≤ β + N := by
  rw [← ulmSubgroup_eq_divisiblePart_iff, ulmSubgroup_add_natCast_eq_bot_of_ulmDim_eq_zero hG h]
  exact hG.symm

namespace Classical

/-- **Target `ZippinB`** (Zippin's theorem in [M], part (b)): in a countable reduced `p`-group, for
every `β` with `β + ω ≤ λ_G`, infinitely many `j < ω` have `u_G(β + j) ≠ 0`. Countability is not
used. -/
theorem zippinB [Fact p.Prime] : Targets.ZippinB.{u} p := by
  intro G _ _ _ hG β hβ
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have h : ∀ j : ℕ, M + 1 ≤ j → ulmDim p G (β + j) = 0 := fun j hj => by
    by_contra hne
    have := hM hne
    omega
  exact (hβ.trans (reducedLength_le_of_ulmDim_add_natCast_eq_zero hG h)).not_gt
    ((add_lt_add_iff_left β).2 (natCast_lt_omega0 _))

end Classical

end AbelianPGroups
