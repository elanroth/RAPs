/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# Clause (b*) of Theorem W is the divisible-rank clause ("the Ulm invariant at ∞")

In each part of Theorem W, clause (b*) (socle equality below `θ = ω * α`)
may be replaced, given the other clauses, by "if `λ_B < θ` then `d_A = d_B`": the divisible part
counts as one more Ulm invariant, at the level `∞`, and it is visible below `θ` exactly when the
reduced length is below `θ`.

These are corollaries of `Unconditional.socleClause_iff` (`Assembly/Main.lean`), applied to the
Ulm clause (c) of the core, symmetrised. Range: countable groups and `α < ω₁`, as in that theorem.

## Main results
* `oddClauses_iff_core_and_divRank`, `evenClauses_iff_core_and_divRank`,
  `limitClauses_iff_core_and_divRank`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Applications.T08

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B] {α : Ordinal.{u}} {n : ℕ}

/-- Given the Ulm clause (c) of Theorem W (`u_B(β) = u_A(β)` for `β < θ`), clause (b*) holds iff
"if `λ_B < θ` then `d_A = d_B`". -/
theorem bstar_iff_divRank (hα : α < ω₁) (hc : ∀ β < ω * α, ulmDim p B β = ulmDim p A β) :
    (∀ β < ω * α, socleDim p A β = socleDim p B β) ↔
      (reducedLength p B < ω * α → divisibleRank p A = divisibleRank p B) :=
  Unconditional.socleClause_iff p α hα fun β hβ => (hc β hβ).symm

/-- **Theorem W, part 1 with (b*) read at ∞.** For countable `p`-groups and `α < ω₁`, the clauses
of part 1 (level `2α + 1`) hold iff the core clauses (a), (c), (d), (e) hold and, when the reduced
length of `B` is below `θ = ω * α`, the divisible ranks of `A` and `B` agree. -/
theorem oddClauses_iff_core_and_divRank (hα : α < ω₁) (a : Fin n → A) (b : Fin n → B) :
    OddClauses p α a b ↔ OddCore p α a b ∧
      (reducedLength p B < ω * α → divisibleRank p A = divisibleRank p B) :=
  ⟨fun h => ⟨h.toOddCore, (bstar_iff_divRank hα h.c_ulm).1 h.bstar_socle⟩,
    fun ⟨h, hd⟩ => ⟨h, (bstar_iff_divRank hα h.c_ulm).2 hd⟩⟩

/-- **Theorem W, part 2 with (b*) read at ∞.** Same as `oddClauses_iff_core_and_divRank` for the
clauses of part 2 (level `2α + 2`). -/
theorem evenClauses_iff_core_and_divRank (hα : α < ω₁) (a : Fin n → A) (b : Fin n → B) :
    EvenClauses p α a b ↔ EvenCore p α a b ∧
      (reducedLength p B < ω * α → divisibleRank p A = divisibleRank p B) :=
  ⟨fun h => ⟨h.toEvenCore, (bstar_iff_divRank hα h.c_ulm).1 h.bstar_socle⟩,
    fun ⟨h, hd⟩ => ⟨h, (bstar_iff_divRank hα h.c_ulm).2 hd⟩⟩

/-- **Theorem W, part 3 with (b*) read at ∞.** Same as `oddClauses_iff_core_and_divRank` for the
clauses of part 3 (level `α`, `α` a limit or `0`). -/
theorem limitClauses_iff_core_and_divRank (hα : α < ω₁) (a : Fin n → A) (b : Fin n → B) :
    LimitClauses p α a b ↔ LimitCore p α a b ∧
      (reducedLength p B < ω * α → divisibleRank p A = divisibleRank p B) :=
  ⟨fun h => ⟨h.toLimitCore, (bstar_iff_divRank hα h.c_ulm).1 h.bstar_socle⟩,
    fun ⟨h, hd⟩ => ⟨h, (bstar_iff_divRank hα h.c_ulm).2 hd⟩⟩

end AbelianPGroups.Applications.T08
