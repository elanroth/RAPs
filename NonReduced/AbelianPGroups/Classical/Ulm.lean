/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.Kaplansky

/-!
# Ulm's theorem for countable reduced `p`-groups

[K] = Kaplansky, *Infinite abelian groups*, Theorem 14; [U] = Ulm (1933). Countable reduced
`p`-primary groups are isomorphic iff their Ulm invariants `u_G(β) = ulmDim p G β` agree.

The forward direction is isomorphism invariance (`ulmDim_map_equiv`). The backward direction is
Kaplansky's extension theorem (`exists_addEquiv_of_isHeightGraph`, `Classical/Kaplansky.lean`)
applied to the trivial partial isomorphism (the height graph `⊥ ≤ G × H`).

## Main results
* `nonempty_addEquiv_of_ulmDim_eq_of_isReduced` : equal Ulm invariants give an isomorphism.
* `Classical.ulm : Targets.Ulm p`.
-/

universe u

namespace AbelianPGroups

/-- **Ulm's theorem, hard direction**: countable reduced `p`-groups with the same Ulm invariants are
isomorphic. -/
theorem nonempty_addEquiv_of_ulmDim_eq_of_isReduced {p : ℕ} [Fact p.Prime] {G H : Type u}
    [AddCommGroup G] [AddCommGroup H] [IsPPrimary p G] [IsPPrimary p H] [Countable G]
    [Countable H] (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p G β = ulmDim p H β) : Nonempty (G ≃+ H) :=
  let ⟨Φ, _⟩ := exists_addEquiv_of_isHeightGraph hG hH hU (Γ := ⊥) isHeightGraph_bot
  ⟨Φ⟩

namespace Classical

/-- **`Targets.Ulm` holds** (Ulm's theorem, [K] Theorem 14): countable reduced `p`-groups are
isomorphic iff their Ulm invariants agree. -/
theorem ulm (p : ℕ) [Fact p.Prime] : Targets.Ulm.{u} p := by
  intro A B _ _ _ _ _ _ hA hB
  exact ⟨fun ⟨e⟩ β => ulmDim_map_equiv e β, nonempty_addEquiv_of_ulmDim_eq_of_isReduced hA hB⟩

end Classical

end AbelianPGroups
