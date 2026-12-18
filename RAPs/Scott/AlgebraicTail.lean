/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Ulm.PGroups.UlmInvariants

/-!
# Socle dimensions and the tail of the Ulm sequence

For an abelian `p`-group `G`, write `P_β = G[p] ∩ p^β G`, `f_β(G) = dim (P_β / P_{β+1})` for the
Ulm invariants and `f_β(G, C)` for the Hill invariants relative to a subgroup `C ≤ G`. This
file names some cardinal invariants built from them: the dimensions of `P_k` and of `F ∩ P_k`
at finite heights `k`, and the invariants from height `ω·γ` on together with their sums.

If `G` has length `ω·γ + n` with `n < ω`, the Ulm invariants `f_{ω·γ+i}(G)` with `i < n` form
the *tail* of its Ulm sequence. The case distinction on the tail recorded in
`RAPs.Scott.Complexity` is stated with `tailInvariant`. The characterization of the
back-and-forth relations does not use the definitions of this file.

## Main definitions

* `socleDim p k`: `s_k(G) = dim P_k`, for finite `k`.
* `ambientSocleDim p F k`: `s_k(F; G) = dim (F ∩ P_k)`, for a subgroup `F ≤ G`.
* `tailInvariant p γ i`: the Ulm invariant `f_{ω·γ+i}(G)`.
* `tailRelInvariant p γ C i`: the Hill invariant `f_{ω·γ+i}(G, C)`.
* `tailSum p γ k`: `∑_{i ≥ k} f_{ω·γ+i}(G)`.
* `tailRelSum p γ C k`: `∑_{i ≥ k} f_{ω·γ+i}(G, C)`.
-/
open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

section SocleDimensions

variable {G : Type u} [AddCommGroup G]

/-- The socle dimension `s_k(G) = dim P_k`, where `P_k = G[p] ∩ p^k G` and `k` is finite. -/
noncomputable def socleDim (k : ℕ) : Cardinal := by
  let Pk := pSocleAt p (k : Ordinal.{0}) (G := G)
  let _ : Module (ZMod p) Pk := pSocleAt_ZMod_module (p := p) (G := G) (k : Ordinal.{0})
  exact Module.rank (ZMod p) Pk

/-- For a subgroup `F ≤ G`, the dimension `s_k(F; G) = dim (F ∩ P_k)`, where
`P_k = G[p] ∩ p^k G` and `k` is finite. -/
noncomputable def ambientSocleDim (F : AddSubgroup G) (k : ℕ) : Cardinal := by
  let Pk := F ⊓ pSocleAt p (k : Ordinal.{0}) (G := G)
  let _ : Module (ZMod p) Pk := by
    refine AddCommGroup.zmodModule (n := p) (G := Pk) fun x ↦ Subtype.ext ?_
    simpa using ((mem_pSocleAt p (k : Ordinal) (x : G)).1 x.property.2).1
  exact Module.rank (ZMod p) Pk

end SocleDimensions

section TailData

variable {G : Type u} [AddCommGroup G]

/-- The Ulm invariant `f_{ω·γ+i}(G)`. -/
noncomputable def tailInvariant (γ : Ordinal.{0}) (i : ℕ) : Cardinal :=
  ulmInvariant p (ω * γ + i) (G := G)

/-- The Hill invariant `f_{ω·γ+i}(G, C)` of `G` relative to a subgroup `C`. -/
noncomputable def tailRelInvariant (γ : Ordinal.{0}) (C : AddSubgroup G) (i : ℕ) : Cardinal :=
  relativeUlmInvariant p C (ω * γ + i)

/-- The cardinal sum `∑_{i ≥ k} f_{ω·γ+i}(G)` of the Ulm invariants from `ω·γ + k` on, below
`ω·γ + ω`. -/
noncomputable def tailSum (γ : Ordinal.{0}) (k : ℕ) : Cardinal :=
  Cardinal.sum fun i : ℕ => tailInvariant p (G := G) γ (i + k)

/-- The cardinal sum `∑_{i ≥ k} f_{ω·γ+i}(G, C)` of the Hill invariants relative to `C` from
`ω·γ + k` on, below `ω·γ + ω`. -/
noncomputable def tailRelSum (γ : Ordinal.{0}) (C : AddSubgroup G) (k : ℕ) : Cardinal :=
  Cardinal.sum fun i : ℕ => tailRelInvariant p (G := G) γ C (i + k)

end TailData
