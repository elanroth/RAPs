/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.FiniteEmbedding

/-!
# Embeddings of finite groups

This file pins the finite embedding criterion behind sufficiency of the odd condition. For
finite `A`, `B` and an isomorphism `φ : F → E` of subgroups satisfying the height floor,
`φ` extends to an injective height-floor map `B → A` exactly when the room–kernel budget
holds at every height. The test fails if the criterion is weakened to one direction or
its hypotheses change; necessity uses that `E` is the image of `φ`, not just a subgroup
containing it.
-/

noncomputable section

open Module Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- An injective height-floor map defined on a subgroup containing the socle of a finite
reduced `p`-group `B` extends to all of `B`. -/
example [Finite B] (hB : IsReducedPGroup p B)
    (H : AddSubgroup B)
    (hSocle : pSocleAt p (0 : Ordinal.{0}) (G := B) ≤ H)
    (φ : H →+ (⊤ : AddSubgroup A))
    (hφ : Function.Injective φ) (hfloor : IsHeightFloorOn p φ) :
    ∃ f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : H, (f ⟨(x : B), trivial⟩ : A) = (φ x : A) :=
  FiniteEmbedding.finite_free_climb p hB H hSocle φ hφ hfloor

/-- For finite groups, and `E` the image of `F`, an embedding extending `φ` exists iff the
room–kernel budget holds at every height. -/
example [Finite A] [Finite B]
    (hB : IsReducedPGroup p B)
    (F : AddSubgroup B) (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hφsurj : Function.Surjective φ)
    (hfloor : IsHeightFloorOn p φ) :
    (∃ f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F, (f ⟨(x : B), trivial⟩ : A) = (φ x : A)) ↔
    ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β) :=
  FiniteEmbedding.finite_embedding_iff_kernelRoomBudget
    p hB F E φ hφ hφsurj hfloor

