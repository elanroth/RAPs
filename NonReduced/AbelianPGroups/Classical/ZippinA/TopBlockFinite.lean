/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.Reduction
import AbelianPGroups.Invariants.DirectSum
import AbelianPGroups.Examples.Basic

/-!
# Zippin's existence theorem: top blocks with a finite top

For `β = n < ω` and `S ⊆ [0, n)`, the group
`D = ⨁_{m ∈ insert n S} ZMod (p ^ (m + 1))`
is countable, reduced, `p`-primary, of length `n + 1`, and has `u_D(γ) = 1` for
`γ ∈ insert n S` and `0` otherwise (`CyclicSum.ulmDim_natCast`: `u_D(j) = #{m | m = j}`).

## Main result
* `topBlockExistence_of_lt_omega0` : the statement of `ZippinA.TopBlockExistence p` for every
  top `β < ω` (where `IsTopBlock β S` says only `S ⊆ [0, β)`).
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ}

open scoped Classical in
/-- **Top blocks with finite top.** For `β < ω` and `S ⊆ [0, β)`, the direct sum of the cyclic
groups `ZMod (p ^ (m + 1))`, `m ∈ insert β S`, realizes the top block `(β, S)`. -/
theorem topBlockExistence_of_lt_omega0 [hp : Fact p.Prime] (β : Ordinal.{u})
    (S : Set Ordinal.{u}) (hβ : β < ω) (hS : IsTopBlock β S) :
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : IsPPrimary p H) (_ : Countable H),
      IsReduced p H ∧ reducedLength p H = β + 1 ∧
        ∀ γ, ulmDim p H γ = if γ ∈ insert β S then 1 else 0 := by
  classical
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
  let ι : Type u := ULift.{u} {m : ℕ // ((m : Ordinal.{u}) ∈ insert (n : Ordinal.{u}) S)}
  let k : ι → ℕ := fun i => i.down.1
  have hk : ∀ i, k i ≤ n := fun i => by
    rcases i.down.2 with h | h
    · exact_mod_cast h.le
    · exact_mod_cast (show ((i.down.1 : ℕ) : Ordinal.{u}) < n from hS.1 h).le
  -- the Ulm invariants
  have hu : ∀ γ : Ordinal.{u},
      ulmDim p (⨁ i, ZMod (p ^ (k i + 1))) γ = if γ ∈ insert (n : Ordinal.{u}) S then 1 else 0 := by
    intro γ
    rcases lt_or_ge γ ω with hγ | hγ
    · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 hγ
      rw [CyclicSum.ulmDim_natCast k j]
      split_ifs with hj
      · have : Unique {i // k i = j} :=
          { default := ⟨⟨⟨j, hj⟩⟩, rfl⟩
            uniq := fun i => Subtype.ext (ULift.ext (Subtype.ext i.2)) }
        exact Cardinal.mk_eq_one _
      · have : IsEmpty {i // k i = j} := ⟨fun i => hj (i.2 ▸ i.1.down.2)⟩
        exact Cardinal.mk_eq_zero _
    · rw [CyclicSum.ulmDim_of_omega0_le k hγ]
      split_ifs with h
      · exfalso
        rcases h with h | h
        · exact (not_le.2 (h ▸ natCast_lt_omega0 n)) hγ
        · exact (not_le.2 ((hS.1 h).trans (natCast_lt_omega0 n))) hγ
      · rfl
  refine ⟨⨁ i, ZMod (p ^ (k i + 1)), inferInstance, inferInstance,
    inferInstanceAs (Countable (Π₀ i, ZMod (p ^ (k i + 1)))), CyclicSum.isReduced k, ?_, hu⟩
  -- the length
  refine le_antisymm ?_ ?_
  · have := CyclicSum.reducedLength_le_natCast (p := p) k (n := n + 1) fun i => by
      have := hk i; omega
    simpa using this
  · by_contra hlt
    have h0 := ulmDim_of_reducedLength_le (p := p) (Order.lt_add_one_iff.1 (not_le.1 hlt))
    rw [hu] at h0
    simp at h0

end AbelianPGroups.ZippinA
