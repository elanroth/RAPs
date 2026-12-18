/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.OddFiniteExtension

/-!
# Finite challenges in arbitrary groups

This file pins the finite embedding theorem for a finite subgroup `D` of an arbitrary
reduced group, with heights computed in the ambient groups, and the way the odd condition
feeds it: the odd condition supplies the room–kernel budget on its window, and when
`λ_G < ω·α + ω` it answers every finite challenge with a tuple isomorphism that satisfies
the height floor and preserves heights below `ω·α`. The test fails if any of these
statements acquires a finiteness hypothesis on the ambient groups, or if its height
conclusion is weakened.
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- A finite subgroup `D ⊇ F` of an arbitrary reduced group `B` embeds in `A`, extending
`φ` with the height floor, when the room–kernel budget holds; heights are those of `B` and
`A`, which need not be finite. -/
example (hB : IsReducedPGroup p B)
    (F D : AddSubgroup B) (hFD : F ≤ D)
    (hD : Set.Finite (D : Set B))
    (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F, (f ⟨(x : B), hFD x.property⟩ : A) = (φ x : A) :=
  LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_kernelRoomBudget
    p hB F D hFD hD E φ hφ hfloor hbudget

namespace AlgebraicBFConditions

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- The room–kernel clause of the odd condition is the budget `KernelRoomBudgetAt` at every
`β` in the window. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (β : Ordinal.{0}) (hβ : KernelRoom.InWindow α β) :
    KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β
      (heightFloorAt_of_heights p C.iso C.heights (Order.succ β)
        (Order.succ_le_of_lt hβ.2))
      (heightFloorAt_of_heights p C.iso C.heights β
        (le_of_lt hβ.2)) :=
  AlgBFOddCondData.kernelRoomBudgetAt p hG hH C β hβ

/-- A finite tuple generates a finite subgroup of any `p`-group. -/
example (hH : IsReducedPGroup p H) {m : ℕ} (d : Fin m → H) :
    Set.Finite (tupleSubgroup d : Set H) :=
  tupleSubgroup_finite p hH.primary d

/-- If `λ_G < ω·α + ω`, the length clause gives `p^(ω·α + ω) H = 0`, and the height clause
then gives the height floor at every level. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) :
    ulmSubgroup p (ω * α + ω) (G := H) = ⊥ ∧
      IsHeightFloorOn p C.iso.equiv.toAddMonoidHom :=
  ⟨AlgBFOddCondData.sourceTail_eq_bot_of_targetLength_lt_cap p hG hH C hGcap,
    AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hG hH C hGcap⟩

/-- If `λ_G < ω·α + ω` and the room–kernel budget holds below `ω·α`, every finite challenge
from `H` has a response with a tuple isomorphism satisfying the height floor. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (hbelow : ∀ (β : Ordinal.{0}) (_hβ : β < ω * α)
      (hsucc : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom (Order.succ β))
      (hβfloor : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom β),
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β hsucc hβfloor)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorOn p C'.equiv.toAddMonoidHom :=
  exists_finiteTuple_heightFloorResponse_of_oddData_of_boundedTarget
    p hG hH C hGcap hbelow d

/-- If `λ_G < ω·α + ω`, the odd condition alone answers every finite challenge, with the
height floor and heights preserved below `ω·α`. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorOn p C'.equiv.toAddMonoidHom ∧
      IsHeightPresBelowOn p C'.equiv.toAddMonoidHom (ω * α) :=
  exists_finiteTuple_cutoffResponse_of_oddData_of_boundedTarget_from_odd
    p hG hH C hGcap d

/-- The same response in the form of the height clause of the even and limit conditions:
heights agree below `ω·α`, and above it both are at least `ω·α`. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorOn p C'.equiv.toAddMonoidHom ∧
      ∀ x : tupleSubgroup (Fin.append b d),
        (ulmHeight p (x : H) = ulmHeight p (C'.equiv x : G) ∧
          ulmHeight p (x : H) < ω * α) ∨
        (ω * α ≤ ulmHeight p (x : H) ∧
          ω * α ≤ ulmHeight p (C'.equiv x : G)) :=
  exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget
    p hG hH C hGcap d

/-- At `α = 0` with `λ_G < ω`, odd data gives `≤_1`, since the relation one level down is
`BFBase`. -/
example (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH 0 a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω) :
    BFRel 1 n a b :=
  bf_one_of_oddData_of_boundedTarget p hG hH C hGcap

end AlgebraicBFConditions
