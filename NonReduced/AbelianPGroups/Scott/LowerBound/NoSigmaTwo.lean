/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Transfer
import AbelianPGroups.Scott.Substructure
import AbelianPGroups.Targets.Scott
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# No `Σ₂` Scott sentence for an infinite torsion group

[Div, Lemma 2.2], the group case of AGHT Theorem 5.1: an infinite
countable torsion abelian group has no `Σ₂` Scott sentence. The classification uses it at `γ = 0`
(cases 1 and 2 with `d ≥ 1`, and the `Σ₂` half of case 3).

Proof (no saturation). Let `φ` be a `Σ₂` Scott sentence of `G`. By the witness invariant of (T1)
(`TransferWitness.statement`) there are a tuple `d` of `G` and a level `β < 2` such that `φ` holds
in every `(M, c)` with `(G, d) ≤_β (M, c)`. Let `H = ⟨d⟩`; it is finite (finitely generated and
torsion). The identity answers every challenge from `H` in `G`, so `(G, d) ≤₁ (H, d)`
(`bf_one_of_subgroup`), hence `H ⊨ φ`, so `H ≅ G`, which is impossible since `G` is infinite.

## Main results
* (`AbelianPGroups.bf_one_of_subgroup`, `(G, d) ≤₁ (H, d)` for a subgroup `H` containing `d`, is
  in `Scott/Substructure.lean`.)
* `AbelianPGroups.noSigmaTwoTorsion : NoSigmaTwoTorsion` (target, no hypothesis).
* `AbelianPGroups.not_hasScottSentenceIn_of_le_sigma_two`: every class `c ≤ Σ₂` is excluded.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups

/-- **`NoSigmaTwoTorsion` is proved** ([Div, Lemma 2.2]): an infinite countable torsion abelian
group has no `Σ₂` Scott sentence. -/
theorem noSigmaTwoTorsion : NoSigmaTwoTorsion.{u} := by
  intro G _ _ _ hT ⟨φ, hφ, hs⟩
  have hG : G ⊨ω φ := hs.realize_self
  have h2 : (2 : Ordinal.{u}) ≠ 0 := two_ne_zero
  obtain ⟨m, d, β, hβ, H⟩ :=
    (TransferWitness.statement (L := Language.addGroup) φ 2 h2).1 hφ G default hG
  let K : AddSubgroup G := AddSubgroup.closure (Set.range d)
  let c : Fin m → K := fun i => ⟨d i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hβ1 : β ≤ 1 := Order.lt_add_one_iff.1 (by rwa [one_add_one_eq_two])
  have hbf : Language.addGroup.BF β (Fin.append (default : Fin 0 → G) d)
      (Fin.append (default : Fin 0 → K) c) := by
    have e' : (fun i => ((Fin.append (default : Fin 0 → K) c i : K) : G)) =
        Fin.append (default : Fin 0 → G) d := by
      change Subtype.val ∘ Fin.append (default : Fin 0 → K) c = _
      rw [Fin.comp_append]
      congr 1
      exact Subsingleton.elim _ _
    have := (bf_one_of_subgroup K (Fin.append (default : Fin 0 → K) c)).mono hβ1
    rwa [e'] at this
  have hK : K ⊨ω φ := H K default c hbf
  have hfin : Finite K := by
    have : AddGroup.FG K := AddGroup.closure_finite_fg (Set.range d)
    exact AddCommGroup.finite_of_fg_isAddTorsion K (hT.addSubgroup K)
  obtain ⟨e⟩ := hs.nonempty_equiv hK
  have : Finite G := Finite.of_injective e e.injective
  exact not_finite G

/-- Every class below `Σ₂` is excluded for an infinite countable torsion group: `Σ_η`, `Π_η`,
d-`Σ_η` for `η ≤ 1`, and `Σ₂`. -/
theorem not_hasScottSentenceIn_of_le_sigma_two {G : Type u} [AddCommGroup G] [Countable G]
    [Infinite G] (hT : IsAddTorsion G) {c : ComplexityClass.{u}} (hc : c ≤ sigma 2) :
    ¬Language.addGroup.HasScottSentenceIn c G :=
  fun h => noSigmaTwoTorsion G hT (h.mono hc)

end AbelianPGroups
