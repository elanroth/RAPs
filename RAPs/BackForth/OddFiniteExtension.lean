/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.LocalFiniteEmbedding
import RAPs.BackForth.OddLongCountdown

/-!
# The odd case: answering a finite challenge

This file proves one level of the sufficiency direction of the odd case of the main theorem:
the odd algebraic condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`, given the sufficiency
direction at level `2α`.

Suppose the odd condition holds, with data `C : AlgBFOddCondData p hG hH α a b`: an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩`, the length condition, equality of the Ulm invariants of `G` and `H` below
`ω·α`, the height condition (`g` preserves heights below `ω·α` and does not lower them up to the
cap `ω·α + ω`), and the room–kernel inequality
`dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)` for `ω·α ≤ β < ω·α + ω`. To show
`(G, ā) ≤_{2α+1} (H, b̄)` one answers every finite tuple `d̄` in `H` with a tuple `c̄` in `G`
such that `(H, b̄d̄) ≤_{2α} (G, āc̄)`. The file constructs `c̄` together with an isomorphism
`⟨b̄d̄⟩ → ⟨āc̄⟩` that extends `g`, preserves heights below `ω·α` and keeps heights at least `ω·α`
when they are, and then checks that this isomorphism satisfies the algebraic condition at level
`2α` with the two groups exchanged: the limit condition at `α` when `α` is a limit or zero
(then `2α = α`), and the strong even condition at `δ` when `α = δ + 1`. The relation itself
follows from the sufficiency direction at level `2α`, which the relation-level theorems take as
a hypothesis; `RAPs.BackForth.Characterization` supplies it by induction.

The construction depends on the length of `G`.

* **Bounded target**, `λ_G < ω·α + ω` (the short and middle cases of the paper). The length
  condition then gives `λ_H < ω·α + ω`, so `H_{ω·α+ω} = 0` and the height condition is a height
  floor at every level. Let `D = ⟨b̄d̄⟩`. First the part `⟨b̄⟩ + (D ∩ H_{ω·α})` is embedded by the
  Height–Rado construction of `RAPs.BackForth.LocalFiniteEmbedding`. It needs the room–kernel
  inequality only at the reaches of the new directions; these lie in the window, where `C`
  supplies it, or at or above the cap, where it is automatic. Then the rest of `D`, whose new
  elements have height below `ω·α`, is added one element at a time by Kaplansky's method, which
  uses the equality of Ulm invariants below `ω·α`.
* **Long target**, `ω·α + ω ≤ λ_G`: the countdown of `RAPs.BackForth.OddLongCountdown`.

## Main statements

* `exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget_from_odd`: in the bounded
  case, an embedding of any finite `D ⊇ ⟨b̄⟩` extending `g`, preserving heights below `ω·α` and
  not lowering heights.
* `exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget`,
  `exists_finiteTuple_predecessorHeightResponse_of_oddData_of_longTarget`: the response `c̄` and
  the isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩`, with its height condition at `ω·α`.
* `exists_finiteTuple_limitPredecessorData_of_oddData_of_boundedTarget` and its long-target
  version: the response satisfies the limit condition at `α`, with the groups exchanged.
* `exists_finiteTuple_evenPredecessorData_of_oddData_of_boundedTarget` and its long-target
  version: for `α = δ + 1`, the response satisfies the strong even condition at `δ`.
* `bf_odd_limit_of_oddData_of_boundedTarget_of_limitSufficiency`,
  `bf_odd_succ_of_oddData_of_boundedTarget_of_evenSufficiency`,
  `bf_one_of_oddData_of_boundedTarget` and their long-target versions: the odd condition
  implies `(G, ā) ≤_{2α+1} (H, b̄)`, for `α` a limit, a successor, or zero.

## Implementation notes

`H` is the challenger's group (the *source*) and `G` the responder's (the *target*); the given
isomorphism `C.iso` goes from `⟨b̄⟩ ≤ H` to `⟨ā⟩ ≤ G`. Height conditions on maps are stated by
membership in the Ulm subgroups `G_β = p^β G` (`IsHeightFloorOn`, `IsHeightPresBelowOn`).
Several theorems take, as an extra hypothesis `hbelow`, the room–kernel inequality below `ω·α`;
the theorems whose names end in `_from_odd` show that it is not needed.
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

namespace AlgebraicBFConditions

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- The room–kernel inequality of the odd condition, at a height `β` in the window
`[ω·α, ω·α + ω)`, as the budget `KernelRoom.KernelRoomBudgetAt` used by the extension
constructions. -/
theorem AlgBFOddCondData.kernelRoomBudgetAt
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (β : Ordinal.{0}) (hβ : KernelRoom.InWindow α β) :
    KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β
      (heightFloorAt_of_heights p C.iso C.heights (Order.succ β)
        (Order.succ_le_of_lt hβ.2))
      (heightFloorAt_of_heights p C.iso C.heights β
        (le_of_lt hβ.2)) :=
  C.kernel_room β hβ.1 hβ.2

/-! ### The bounded case: the source vanishes at the cap -/

/-- If `λ_G < ω·α + ω`, the length condition gives `λ_H < ω·α + ω` as well. -/
theorem AlgBFOddCondData.sourceLength_lt_cap_of_targetLength_lt_cap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) :
    (ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω := by
  rcases C.lengths with hshort | hlong
  · exact hshort.1 ▸ hshort.2.trans_le le_self_add
  · exact not_le.mp fun h ↦ hGcap.not_ge (by simpa [min_eq_right h] using hlong.2)

/-- If `λ_G < ω·α + ω`, then `H_{ω·α+ω} = 0`. -/
theorem AlgBFOddCondData.sourceTail_eq_bot_of_targetLength_lt_cap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) :
    ulmSubgroup p (ω * α + ω) (G := H) = ⊥ :=
  le_bot_iff.mp <| (ulmSubgroup_antitone p
    (AlgBFOddCondData.sourceLength_lt_cap_of_targetLength_lt_cap p hG hH C hGcap).le).trans
      (ulmLength.at_ulmLength (p := p) (hred := hH)).le

/-- If `H_{ω·α+ω} = 0`, the height condition of the odd condition makes `g` a map that does
not lower heights at any level: up to the cap this is the height condition, and above it the
only element of `H_γ` is `0`. -/
theorem AlgBFOddCondData.heightFloorOn_of_sourceTail_eq_bot
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (htail : ulmSubgroup p (ω * α + ω) (G := H) = ⊥) :
    IsHeightFloorOn p C.iso.equiv.toAddMonoidHom := by
  intro γ x hx
  by_cases hγ : γ ≤ ω * α + ω
  · exact heightFloorAt_of_heights p C.iso C.heights γ hγ x hx
  · obtain rfl : x = 0 :=
      Subtype.ext (by simpa [htail] using ulmSubgroup_antitone p (le_of_not_ge hγ) hx)
    simp

/-- If `λ_G < ω·α + ω`, the isomorphism `g` does not lower heights at any level. -/
theorem AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) :
    IsHeightFloorOn p C.iso.equiv.toAddMonoidHom :=
  AlgBFOddCondData.heightFloorOn_of_sourceTail_eq_bot p hG hH C
    (AlgBFOddCondData.sourceTail_eq_bot_of_targetLength_lt_cap
      p hG hH C hGcap)

/-- The isomorphism `g` of the odd condition preserves membership in `H_γ` for every
`γ < ω·α`. -/
theorem AlgBFOddCondData.isHeightPresBelowOn
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b) :
    IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom (ω * α) :=
  heightPresBelowOn_of_heights p C.iso C.heights

/-- A map on `⟨b̄⟩ + (D ∩ H_{ω·α})` that extends `g` and does not lower heights preserves
membership in `H_γ` for `γ < ω·α`: the second summand lies in `H_γ` and so does its image. -/
private theorem presBelow_hi
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b) (D : AddSubgroup H)
    (f : ↥(tupleSubgroup b ⊔ (D ⊓ ulmSubgroup p (ω * α) (G := H))) →+
      (⊤ : AddSubgroup G))
    (hf : IsHeightFloorOn p f)
    (hmark : ∀ x : tupleSubgroup b,
      (f ⟨(x : H), AddSubgroup.mem_sup_left x.property⟩ : G) = (C.iso.equiv x : G)) :
    IsHeightPresBelowOn p f (ω * α) := by
  rintro γ hγ ⟨_, hz⟩
  refine ⟨(hf γ _ ·), fun hfz ↦ ?_⟩
  obtain ⟨e, he, x, hx, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [show (⟨e + x, hz⟩ : ↥(tupleSubgroup b ⊔ _)) =
      ⟨e, AddSubgroup.mem_sup_left he⟩ + ⟨x, AddSubgroup.mem_sup_right hx⟩ from rfl,
    map_add, AddSubgroup.coe_add, hmark ⟨e, he⟩] at hfz
  refine add_mem ((AlgBFOddCondData.isHeightPresBelowOn p hG hH C γ hγ ⟨e, he⟩).mpr ?_)
    (ulmSubgroup_antitone p hγ.le hx.2)
  exact (add_mem_cancel_right
    (ulmSubgroup_antitone p hγ.le (hf _ ⟨x, AddSubgroup.mem_sup_right hx⟩ hx.2))).mp hfz

/-- In the bounded case the room–kernel budget holds at every `β ≥ ω·α`: in the window by the
odd condition, above it because `H_β = 0`. -/
private theorem budget_of_base_le
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {β : Ordinal.{0}} (hβ : ω * α ≤ β)
    (hs : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom (Order.succ β))
    (hb : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom β) :
    KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β hs hb := by
  by_cases hw : β < ω * α + ω
  · exact AlgBFOddCondData.kernelRoomBudgetAt p hG hH C β ⟨hβ, hw⟩
  · refine KernelRoom.KernelRoomBudgetAt.of_ulmSubgroup_le p _ _ _ _
      ((ulmSubgroup_antitone p (not_lt.mp hw)).trans ?_)
    simp [AlgBFOddCondData.sourceTail_eq_bot_of_targetLength_lt_cap p hG hH C hGcap]

/-- Kaplansky's method below `ω·α` extends an embedding of the high part
`⟨b̄⟩ + (D ∩ H_{ω·α})` to all of `D`. -/
private theorem cutoff_of_hi
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D) (hD : Set.Finite (D : Set H))
    (h : ∃ f : ↥(tupleSubgroup b ⊔ (D ⊓ ulmSubgroup p (ω * α) (G := H))) →+
        (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧ IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), AddSubgroup.mem_sup_left x.property⟩ : G) = (C.iso.equiv x : G)) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧ IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b, (f ⟨(x : H), hFD x.property⟩ : G) = (C.iso.equiv x : G) := by
  obtain ⟨fhi, hinj, hfloor, hpres, hmark⟩ := h
  obtain ⟨f, hfinj, hffloor, hfpres, hfhi⟩ :=
    LocalFiniteEmbedding.finite_cutoff_climb_within p hH hD
      (Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0) C.ulm_below
      ⟨_, sup_le hFD inf_le_left, hD.subset (sup_le hFD inf_le_left), fhi, hinj, hfloor,
        hpres, fun _ ↦ AddSubgroup.mem_sup_right⟩
  exact ⟨f, hfinj, hffloor, hfpres, fun x ↦ (hfhi ⟨x, _⟩).trans (hmark x)⟩

/-- **Embedding a finite challenge, bounded case, with a budget below `ω·α`.** Suppose
`λ_G < ω·α + ω` and the room–kernel inequality also holds below `ω·α` (`hbelow`). Then `g`
extends to an injective homomorphism from any finite `D ⊇ ⟨b̄⟩` into `G` that does not lower
heights.

Since `H_{ω·α+ω} = 0`, `g` does not lower heights and the budget at and above the cap is
automatic; the window is the room–kernel inequality of the odd condition. The finite-challenge
theorem of `RAPs.BackForth.LocalFiniteEmbedding` then applies.
`exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget_from_odd` does without
`hbelow` and also preserves heights below `ω·α`. -/
theorem exists_finiteChallenge_embedding_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H))
    (hbelow : ∀ (β : Ordinal.{0}) (_hβ : β < ω * α)
      (hsucc : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom (Order.succ β))
      (hβfloor : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom β),
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β hsucc hβfloor) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hFD x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  refine LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_kernelRoomBudget
    p hH (tupleSubgroup b) D hFD hD (tupleSubgroup a) C.iso.equiv.toAddMonoidHom
    C.iso.equiv.injective
    (AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hG hH C hGcap) fun β ↦ ?_
  by_cases hlow : β < ω * α
  · exact hbelow β hlow _ _
  · exact budget_of_base_le p hG hH C hGcap (not_lt.mp hlow) _ _

/-- **The high part of a challenge, with a budget below `ω·α`.** Suppose `λ_G < ω·α + ω` and
`hbelow`. Then `g` extends to an injective homomorphism on `⟨b̄⟩ + (D ∩ H_{ω·α})` that does not
lower heights and preserves membership in `H_γ` for every `γ < ω·α`.

The new elements lie in `H_{ω·α}` modulo `⟨b̄⟩`, so adding them does not change any height
below `ω·α`. `exists_highChallenge_embedding_of_oddData_of_boundedTarget_from_odd` does without
`hbelow`. -/
theorem exists_highChallenge_embedding_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H))
    (hbelow : ∀ (β : Ordinal.{0}) (_hβ : β < ω * α)
      (hsucc : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom (Order.succ β))
      (hβfloor : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom β),
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β hsucc hβfloor) :
    let Dhi : AddSubgroup H :=
      tupleSubgroup b ⊔ (D ⊓ ulmSubgroup p (ω * α) (G := H))
    ∃ f : Dhi →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), AddSubgroup.mem_sup_left x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  obtain ⟨f, hfinj, hffloor, hfmark⟩ :=
    exists_finiteChallenge_embedding_of_oddData_of_boundedTarget
      p hG hH C hGcap _ le_sup_left (hD.subset (sup_le hFD inf_le_left)) hbelow
  exact ⟨f, hfinj, hffloor, presBelow_hi p hG hH C D f hffloor hfmark, hfmark⟩

/-- **The high part of a challenge.** If `λ_G < ω·α + ω`, then `g` extends to an injective
homomorphism on `⟨b̄⟩ + (D ∩ H_{ω·α})`, for any finite `D ⊇ ⟨b̄⟩`, that does not lower heights
and preserves membership in `H_γ` for every `γ < ω·α`.

The Height–Rado step needs the room–kernel inequality only at the reaches of the new directions
of order `p`. These have representatives in `H_{ω·α}`, so every reach is at least `ω·α`: it lies
in the window, where the odd condition gives the inequality, or at or above the cap, where
`H_{ω·α+ω} = 0` makes it automatic. -/
theorem exists_highChallenge_embedding_of_oddData_of_boundedTarget_from_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H)) :
    let Dhi : AddSubgroup H :=
      tupleSubgroup b ⊔ (D ⊓ ulmSubgroup p (ω * α) (G := H))
    ∃ f : Dhi →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), AddSubgroup.mem_sup_left x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  intro Dhi
  have hfloor := AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hG hH C hGcap
  obtain ⟨f, hfinj, hffloor, hfmark⟩ :=
    LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_reachableKernelRoomBudget
      p hH (tupleSubgroup b) Dhi le_sup_left (hD.subset (sup_le hFD inf_le_left)) _
      C.iso.equiv.toAddMonoidHom C.iso.equiv.injective hfloor (by
        rintro β ⟨q, -, -, hqSucc⟩
        refine budget_of_base_le p hG hH C hGcap (not_lt.mp fun hlt ↦ hqSucc <|
          FiniteChallenge.challengeReach_antitone p (tupleSubgroup b) Dhi
            ((Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0).succ_lt hlt).le
            ?_) _ _
        obtain ⟨x, rfl⟩ :=
          FiniteChallenge.challengeQuotientMap_surjective p (tupleSubgroup b) Dhi q
        obtain ⟨e, he, y, hy, hey⟩ := AddSubgroup.mem_sup.mp x.property
        refine (FiniteChallenge.mem_challengeReach_iff p _ _).mpr ⟨⟨e, he⟩, ?_⟩
        rw [show (x : H) = e + y from hey.symm]
        simpa using hy.2)
  exact ⟨f, hfinj, hffloor, presBelow_hi p hG hH C D f hffloor hfmark, hfmark⟩

/-- **Embedding a finite challenge, bounded case, with a budget below `ω·α`.** Under `hbelow`,
the conclusion of `exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget_from_odd`
holds; that theorem shows that `hbelow` is not needed.

First the high part `⟨b̄⟩ + (D ∩ H_{ω·α})` is embedded. Then the remaining elements of `D` are
added one at a time by Kaplansky's method: a normalized new element has height below `ω·α`, since
`D ∩ H_{ω·α}` is already in the domain, and there the Ulm invariants of `G` and `H` agree. -/
theorem exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H))
    (hbelow : ∀ (β : Ordinal.{0}) (_hβ : β < ω * α)
      (hsucc : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom (Order.succ β))
      (hβfloor : IsHeightFloorAt p C.iso.equiv.toAddMonoidHom β),
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β hsucc hβfloor) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hFD x.property⟩ : G) =
          (C.iso.equiv x : G) :=
  cutoff_of_hi p hG hH C D hFD hD
    (exists_highChallenge_embedding_of_oddData_of_boundedTarget p hG hH C hGcap D hFD hD hbelow)

/-- **Embedding a finite challenge, bounded case.** If `λ_G < ω·α + ω`, then for every finite
`D ⊇ ⟨b̄⟩` in `H`, the isomorphism `g` extends to an injective homomorphism `D → G` that does not
lower heights and preserves membership in `H_γ` for every `γ < ω·α`.

The high part `⟨b̄⟩ + (D ∩ H_{ω·α})` is embedded by
`exists_highChallenge_embedding_of_oddData_of_boundedTarget_from_odd`, and the rest of `D` by
Kaplansky's method below `ω·α`, using the equality of Ulm invariants there. -/
theorem exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget_from_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H)) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hFD x.property⟩ : G) =
          (C.iso.equiv x : G) :=
  cutoff_of_hi p hG hH C D hFD hD
    (exists_highChallenge_embedding_of_oddData_of_boundedTarget_from_odd p hG hH C hGcap D hFD hD)

/-- **Embedding a finite challenge, given a height floor and the budget off the window.**
Suppose `g` does not lower heights at any level and the room–kernel inequality holds at every
`β` outside the window `[ω·α, ω·α + ω)` (`hoffWindow`); in the window the odd condition supplies
it. Then `g` extends to an injective homomorphism from any finite `D ⊇ ⟨b̄⟩` into `G` that does
not lower heights. Both hypotheses are assumed here, not derived from the odd condition. -/
theorem exists_finiteChallenge_embedding_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (D : AddSubgroup H) (hFD : tupleSubgroup b ≤ D)
    (hD : Set.Finite (D : Set H))
    (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom)
    (hoffWindow : ∀ β : Ordinal.{0}, ¬ KernelRoom.InWindow α β →
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hFD x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  refine LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_kernelRoomBudget
    p hH (tupleSubgroup b) D hFD hD (tupleSubgroup a)
    C.iso.equiv.toAddMonoidHom C.iso.equiv.injective hfloor fun β ↦ ?_
  by_cases hβ : KernelRoom.InWindow α β
  · exact AlgBFOddCondData.kernelRoomBudgetAt p hG hH C β hβ
  · exact hoffWindow β hβ

/-! ### From embeddings of subgroups to responses to tuples -/

/-- An injective homomorphism on `⟨b̄d̄⟩` extending `g` gives a response `c̄`, the image of `d̄`,
and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` that agrees with it. -/
private theorem tupleResponse {a : Fin n → G} {b : Fin n → H} (φ : TupleIsoMap a b)
    {m : ℕ} (d : Fin m → H)
    (f : tupleSubgroup (Fin.append b d) →+ (⊤ : AddSubgroup G)) (hf : Function.Injective f)
    (hmark : ∀ x : tupleSubgroup b,
      (f ⟨x, tupleSubgroup_le_append_left b d x.2⟩ : G) = φ.equiv x) :
    ∃ (c : Fin m → G) (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      ∀ x, (C'.equiv.toAddMonoidHom x : G) = f x := by
  let fG := (⊤ : AddSubgroup G).subtype.comp f
  refine ⟨fun i ↦ fG ⟨d i, AddSubgroup.subset_closure ⟨Fin.natAdd n i, by simp⟩⟩,
    .ofInjectiveOnGenerators fG (fun x y h ↦ hf (Subtype.ext h)) fun i ↦ ?_, fun _ ↦ rfl⟩
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [fG, hmark ⟨b j, AddSubgroup.subset_closure (Set.mem_range_self j)⟩] using
      congrArg Subtype.val (φ.map_gen j)
  · simp only [Fin.append_right]

/-- **Answering a tuple, given a height floor and the budget off the window.** Under the
hypotheses of `exists_finiteChallenge_embedding_of_oddData`, every tuple `d̄` in `H` has a
response `c̄` in `G` and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` that does not lower
heights. (`⟨b̄d̄⟩` is finite because `H` is a `p`-group.) A height floor alone is weaker than the
height condition needed at level `2α`. -/
theorem exists_finiteTuple_heightFloorResponse_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    {m : ℕ} (d : Fin m → H)
    (hfloor : IsHeightFloorOn p C.iso.equiv.toAddMonoidHom)
    (hoffWindow : ∀ β : Ordinal.{0}, ¬ KernelRoom.InWindow α β →
      KernelRoom.KernelRoomBudgetAt p C.iso.equiv.toAddMonoidHom β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorOn p C'.equiv.toAddMonoidHom := by
  obtain ⟨f, hfinj, hffloor, hfmark⟩ :=
    exists_finiteChallenge_embedding_of_oddData p hG hH C _ (tupleSubgroup_le_append_left b d)
      (tupleSubgroup_finite p hH.primary _) hfloor hoffWindow
  obtain ⟨c, C', hC'⟩ := tupleResponse C.iso d f hfinj hfmark
  exact ⟨c, C', fun β x hx ↦ by rw [hC']; exact hffloor β x hx⟩

/-- **Answering a tuple, bounded case, with a budget below `ω·α`.** Under `hbelow`, the
conclusion of `exists_finiteTuple_cutoffResponse_of_oddData_of_boundedTarget_from_odd` holds;
that theorem shows that `hbelow` is not needed. -/
theorem exists_finiteTuple_cutoffResponse_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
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
      IsHeightFloorOn p C'.equiv.toAddMonoidHom ∧
      IsHeightPresBelowOn p C'.equiv.toAddMonoidHom (ω * α) := by
  obtain ⟨f, hfinj, hffloor, hfpres, hfmark⟩ :=
    exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget p hG hH C hGcap _
      (tupleSubgroup_le_append_left b d) (tupleSubgroup_finite p hH.primary _) hbelow
  obtain ⟨c, C', hC'⟩ := tupleResponse C.iso d f hfinj hfmark
  exact ⟨c, C', fun β x hx ↦ by rw [hC']; exact hffloor β x hx,
    fun β hβ x ↦ by rw [hC']; exact hfpres β hβ x⟩

/-- **Answering a tuple, bounded case.** If `λ_G < ω·α + ω`, every tuple `d̄` in `H` has a
response `c̄` in `G` and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` that does not lower
heights and preserves membership in `H_γ` for every `γ < ω·α`. -/
theorem exists_finiteTuple_cutoffResponse_of_oddData_of_boundedTarget_from_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorOn p C'.equiv.toAddMonoidHom ∧
      IsHeightPresBelowOn p C'.equiv.toAddMonoidHom (ω * α) := by
  obtain ⟨f, hfinj, hffloor, hfpres, hfmark⟩ :=
    exists_finiteChallenge_cutoffEmbedding_of_oddData_of_boundedTarget_from_odd p hG hH C hGcap _
      (tupleSubgroup_le_append_left b d) (tupleSubgroup_finite p hH.primary _)
  obtain ⟨c, C', hC'⟩ := tupleResponse C.iso d f hfinj hfmark
  exact ⟨c, C', fun β x hx ↦ by rw [hC']; exact hffloor β x hx,
    fun β hβ x ↦ by rw [hC']; exact hfpres β hβ x⟩

/-! ### The long case -/

/-- **Answering a tuple, long case.** If `ω·α + ω ≤ λ_G`, every tuple `d̄` in `H` has a
response `c̄` in `G` and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` that preserves
membership in `H_γ` for every `γ < ω·α` and maps `H_{ω·α}` into `G_{ω·α}`.

This is the countdown of `RAPs.BackForth.OddLongCountdown`: it starts with a height floor up to
`ω·α + N`, where `N` bounds the number of elements to be adjoined, and spends one level for each
of them. -/
theorem exists_finiteTuple_cutoffResponse_of_oddData_of_longTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      IsHeightFloorAt p C'.equiv.toAddMonoidHom (ω * α) ∧
      IsHeightPresBelowOn p C'.equiv.toAddMonoidHom (ω * α) := by
  obtain ⟨f, hfinj, hfpres, hffloor, hfmark⟩ := OddLongCountdown.finite_countdown_within
    p hG hH C hlong _ (tupleSubgroup_finite p hH.primary _) (tupleSubgroup_le_append_left b d)
  obtain ⟨c, C', hC'⟩ := tupleResponse C.iso d f hfinj hfmark
  exact ⟨c, C', fun x hx ↦ by rw [hC']; exact hffloor x hx,
    fun β hβ x ↦ by rw [hC']; exact hfpres β hβ x⟩

/-- **Answering a tuple, long case, in terms of heights.** If `ω·α + ω ≤ λ_G`, every tuple
`d̄` in `H` has a response `c̄` in `G` and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` such that each `x`
either has the same height as its image, below `ω·α`, or both have height at least `ω·α`. This
is the height condition of the conditions at level `2α`. -/
theorem exists_finiteTuple_predecessorHeightResponse_of_oddData_of_longTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G)
      (C' : TupleIsoMap (Fin.append a c) (Fin.append b d)),
      ∀ x : tupleSubgroup (Fin.append b d),
        (ulmHeight p (x : H) = ulmHeight p (C'.equiv x : G) ∧
          ulmHeight p (x : H) < ω * α) ∨
        (ω * α ≤ ulmHeight p (x : H) ∧
          ω * α ≤ ulmHeight p (C'.equiv x : G)) := by
  obtain ⟨c, C', -, hpres⟩ :=
    exists_finiteTuple_cutoffResponse_of_oddData_of_longTarget p hG hH C hlong d
  exact ⟨c, C', heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0) C' hpres⟩

/-- **Answering a tuple, bounded case, in terms of heights.** If `λ_G < ω·α + ω`, every tuple
`d̄` in `H` has a response `c̄` in `G` and an isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` that does not lower
heights and such that each `x` either has the same height as its image, below `ω·α`, or both
have height at least `ω·α`.

Preservation of the subgroups `H_γ` for `γ < ω·α` gives this height condition because `ω·α`
is not a successor: an element of height `β < ω·α` is detected by the two levels `β` and
`β + 1`, both below `ω·α`. -/
theorem exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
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
          ω * α ≤ ulmHeight p (C'.equiv x : G)) := by
  obtain ⟨c, C', hfloor, hpres⟩ :=
    exists_finiteTuple_cutoffResponse_of_oddData_of_boundedTarget_from_odd p hG hH C hGcap d
  exact ⟨c, C', hfloor, heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0) C' hpres⟩

/-! ### Limit parameters: the limit condition at level `2α = α` -/

omit hp in
/-- The height condition at a cutoff `κ` passes to the inverse isomorphism. -/
private theorem heightsSymm {k : ℕ} {a : Fin k → G} {b : Fin k → H} (C' : TupleIsoMap a b)
    {κ : Ordinal.{0}}
    (h : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C'.equiv x : G) ∧ ulmHeight p (x : H) < κ) ∨
        (κ ≤ ulmHeight p (x : H) ∧ κ ≤ ulmHeight p (C'.equiv x : G)))
    (x : tupleSubgroup a) :
    (ulmHeight p (x : G) = ulmHeight p (C'.symm.equiv x : H) ∧ ulmHeight p (x : G) < κ) ∨
      (κ ≤ ulmHeight p (x : G) ∧ κ ≤ ulmHeight p (C'.symm.equiv x : H)) := by
  obtain ⟨y, rfl⟩ := C'.equiv.surjective x
  rcases h y with h | h
  · exact .inl ⟨by simp [h.1], by simpa [← h.1] using h.2⟩
  · exact .inr ⟨h.2, by simpa using h.1⟩

/-- The limit condition at `α`, with the groups exchanged, for a response satisfying the height
condition at `ω·α`. -/
private theorem limitData_of_heights (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b) {m : ℕ} {c : Fin m → G} {d : Fin m → H}
    (C' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hheight : ∀ x : tupleSubgroup (Fin.append b d),
      (ulmHeight p (x : H) = ulmHeight p (C'.equiv x : G) ∧ ulmHeight p (x : H) < ω * α) ∨
        (ω * α ≤ ulmHeight p (x : H) ∧ ω * α ≤ ulmHeight p (C'.equiv x : G))) :
    Nonempty (AlgBFLimitCondData p hH hG α (Fin.append b d) (Fin.append a c)) := by
  refine ⟨{ iso := C'.symm, lengths := ?_, ulm_below := fun β hβ ↦ (C.ulm_below β hβ).symm,
            heights := heightsSymm p C' hheight }⟩
  rcases C.lengths with h | h
  · exact .inl ⟨h.1.symm, h.1 ▸ h.2⟩
  · exact .inr ⟨h.1, (le_min h.1 le_self_add).trans h.2⟩

/-- The strong even condition at `δ`, with the groups exchanged, for a response satisfying the
height condition at `ω·(δ + 1)`. -/
private theorem evenStrongData_of_heights [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b) {m : ℕ} {c : Fin m → G} {d : Fin m → H}
    (C' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (hheight : ∀ x : tupleSubgroup (Fin.append b d),
      (ulmHeight p (x : H) = ulmHeight p (C'.equiv x : G) ∧
        ulmHeight p (x : H) < ω * Order.succ δ) ∨
        (ω * Order.succ δ ≤ ulmHeight p (x : H) ∧
          ω * Order.succ δ ≤ ulmHeight p (C'.equiv x : G))) :
    Nonempty (AlgBFEvenStrongCondData p hH hG δ (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨-, hlen, hulm, -, -⟩ := C
  rw [Ordinal.mul_succ] at hlen hulm
  refine ⟨{ iso := C'.symm, lengths := ?_,
            ulm_below := fun β hβ ↦ (hulm β (hβ.trans_le le_self_add)).symm
            window := .of_eq p (fun β _ hβ ↦ (hulm β hβ).symm) fun β _ hβ ↦
              (markedGradedInvariant_eq_iff_of_finiteHeightEquiv p _ _
                (tupleSubgroup_finite p hH.primary _)
                C'.equiv _ (fun x ↦ (hheight x).imp_left fun h ↦ ⟨h.1.symm, h.2⟩) β
                (by rwa [Ordinal.mul_succ])).mp (hulm β hβ),
            heights := Ordinal.mul_succ ω δ ▸ heightsSymm p C' hheight }⟩
  rcases hlen with h | h
  · exact .inl ⟨h.1.symm, h.1 ▸ h.2⟩
  · exact .inr ⟨h.1, (le_min h.1 le_self_add).trans h.2⟩

/-- **The response satisfies the limit condition, bounded case.** If `λ_G < ω·α + ω`, every
tuple `d̄` in `H` has a response `c̄` in `G` such that `(H, b̄d̄)` and `(G, āc̄)` satisfy the limit
condition at `α`. The length and Ulm-invariant parts come from the odd condition, the height
part from `exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget`. Nothing is
assumed about `α`; the identity `2α = α` for limit `α` is used only in
`bf_odd_limit_of_oddData_of_boundedTarget_of_limitSufficiency`. -/
theorem exists_finiteTuple_limitPredecessorData_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G),
      Nonempty
        (AlgBFLimitCondData p hH hG α
          (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨c, C', -, hheight⟩ :=
    exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget p hG hH C hGcap d
  exact ⟨c, limitData_of_heights p hG hH C C' hheight⟩

/-- **The response satisfies the limit condition, long case.** If `ω·α + ω ≤ λ_G`, every
tuple `d̄` in `H` has a response `c̄` in `G` such that `(H, b̄d̄)` and `(G, āc̄)` satisfy the limit
condition at `α`. -/
theorem exists_finiteTuple_limitPredecessorData_of_oddData_of_longTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlongTarget : ω * α + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G),
      Nonempty
        (AlgBFLimitCondData p hH hG α
          (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨c, C', hheight⟩ :=
    exists_finiteTuple_predecessorHeightResponse_of_oddData_of_longTarget p hG hH C hlongTarget d
  exact ⟨c, limitData_of_heights p hG hH C C' hheight⟩

/-- **The odd case at a limit parameter, bounded case.** Let `α` be a limit and
`λ_G < ω·α + ω`. If the limit condition at `α` implies `≤_α` (`hLimit`, for the groups
exchanged), then the odd condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. Here `2α = α`. -/
theorem bf_odd_limit_of_oddData_of_boundedTarget_of_limitSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω)
    (hLimit : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFLimitCond p hH hG α u v → BFRel α k u v) :
    BFRel (2 * α + 1) n a b := by
  rw [show 2 * α + 1 = Order.succ α by
    rw [Ordinal.two_mul_eq_self_of_isSuccLimit hα]
    rfl, bfRel_succ]
  intro m d
  obtain ⟨c, hpred⟩ :=
    exists_finiteTuple_limitPredecessorData_of_oddData_of_boundedTarget p hG hH C hGcap d
  exact ⟨c, (bfRelReverse_iff_bfRel_swap ..).2 (hLimit _ _ hpred)⟩

/-- **The odd case at a limit parameter, long case.** Let `α` be a limit and
`ω·α + ω ≤ λ_G`. If the limit condition at `α` implies `≤_α` (`hLimit`), then the odd
condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. -/
theorem bf_odd_limit_of_oddData_of_longTarget_of_limitSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlongTarget : ω * α + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    (hLimit : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFLimitCond p hH hG α u v → BFRel α k u v) :
    BFRel (2 * α + 1) n a b := by
  rw [show 2 * α + 1 = Order.succ α by
    rw [Ordinal.two_mul_eq_self_of_isSuccLimit hα]
    rfl, bfRel_succ]
  intro m d
  obtain ⟨c, hpred⟩ :=
    exists_finiteTuple_limitPredecessorData_of_oddData_of_longTarget p hG hH C hlongTarget d
  exact ⟨c, (bfRelReverse_iff_bfRel_swap ..).2 (hLimit _ _ hpred)⟩

/-! ### Successor parameters: the strong even condition at level `2α = 2δ + 2` -/

/-- **The response satisfies the strong even condition, bounded case.** Let `α = δ + 1` and
`λ_G < ω·α + ω`. Every tuple `d̄` in `H` has a response `c̄` in `G` such that `(H, b̄d̄)` and
`(G, āc̄)` satisfy the strong even condition at `δ`.

The Ulm invariants agree below `ω·α = ω·δ + ω` by the odd condition. The comparison of the
marked graded invariants on the window `[ω·δ, ω·δ + ω)` follows from this agreement and the
fact that the response preserves heights below `ω·α`
(`markedGradedInvariant_eq_iff_of_finiteHeightEquiv`). The statement is purely algebraic; the
back-and-forth relation enters only in
`bf_odd_succ_of_oddData_of_boundedTarget_of_evenSufficiency`. -/
theorem exists_finiteTuple_evenPredecessorData_of_oddData_of_boundedTarget
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) <
      ω * Order.succ δ + ω)
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G),
      Nonempty
        (AlgBFEvenStrongCondData p hH hG δ (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨c, C', -, hheight⟩ :=
    exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget p hG hH C hGcap d
  exact ⟨c, evenStrongData_of_heights p hG hH C C' hheight⟩

/-- **The response satisfies the strong even condition, long case.** Let `α = δ + 1` and
`ω·α + ω ≤ λ_G`. Every tuple `d̄` in `H` has a response `c̄` in `G` such that `(H, b̄d̄)` and
`(G, āc̄)` satisfy the strong even condition at `δ`. -/
theorem exists_finiteTuple_evenPredecessorData_of_oddData_of_longTarget
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hlongTarget : ω * Order.succ δ + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    {m : ℕ} (d : Fin m → H) :
    ∃ (c : Fin m → G),
      Nonempty
        (AlgBFEvenStrongCondData p hH hG δ (Fin.append b d) (Fin.append a c)) := by
  obtain ⟨c, C', hheight⟩ :=
    exists_finiteTuple_predecessorHeightResponse_of_oddData_of_longTarget p hG hH C hlongTarget d
  exact ⟨c, evenStrongData_of_heights p hG hH C C' hheight⟩

/-- **The odd case at a successor parameter, bounded case.** Let `α = δ + 1` and
`λ_G < ω·α + ω`. If the strong even condition at `δ` implies `≤_{2δ+2}` (`hEven`, for the
groups exchanged), then the odd condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. -/
theorem bf_odd_succ_of_oddData_of_boundedTarget_of_evenSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) <
      ω * Order.succ δ + ω)
    (hEven : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFEvenStrongCond p hH hG δ u v →
        BFRel (2 * δ + 2) k u v) :
    BFRel (2 * Order.succ δ + 1) n a b := by
  rw [show 2 * Order.succ δ + 1 = Order.succ (2 * δ + 2) by
    rw [Ordinal.mul_succ]
    rfl, bfRel_succ]
  intro m d
  obtain ⟨c, hpred⟩ :=
    exists_finiteTuple_evenPredecessorData_of_oddData_of_boundedTarget p hG hH C hGcap d
  exact ⟨c, (bfRelReverse_iff_bfRel_swap ..).2 (hEven _ _ hpred)⟩

/-- **The odd case at a successor parameter, long case.** Let `α = δ + 1` and
`ω·α + ω ≤ λ_G`. If the strong even condition at `δ` implies `≤_{2δ+2}` (`hEven`), then the odd
condition at `α` implies `(G, ā) ≤_{2α+1} (H, b̄)`. -/
theorem bf_odd_succ_of_oddData_of_longTarget_of_evenSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {δ : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH (Order.succ δ) a b)
    (hlongTarget : ω * Order.succ δ + ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}))
    (hEven : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFEvenStrongCond p hH hG δ u v →
        BFRel (2 * δ + 2) k u v) :
    BFRel (2 * Order.succ δ + 1) n a b := by
  rw [show 2 * Order.succ δ + 1 = Order.succ (2 * δ + 2) by
    rw [Ordinal.mul_succ]
    rfl, bfRel_succ]
  intro m d
  obtain ⟨c, hpred⟩ :=
    exists_finiteTuple_evenPredecessorData_of_oddData_of_longTarget p hG hH C hlongTarget d
  exact ⟨c, (bfRelReverse_iff_bfRel_swap ..).2 (hEven _ _ hpred)⟩

/-- **The odd case at `α = 0`, bounded case.** If `λ_G < ω`, the odd condition at `0` implies
`(G, ā) ≤_1 (H, b̄)`. At level `0` the relation only asks that `b̄d̄ ↦ āc̄` extend to an
isomorphism of the generated subgroups, so no hypothesis about a lower level is needed. -/
theorem bf_one_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH 0 a b)
    (hGcap : (ulmLength p (G := G) hG : Ordinal.{0}) < ω) :
    BFRel 1 n a b := by
  rw [show (1 : Ordinal.{0}) = Order.succ 0 by simp, bfRel_succ]
  intro m d
  obtain ⟨c, C', -⟩ := exists_finiteTuple_predecessorHeightResponse_of_oddData_of_boundedTarget
    p hG hH C (by simpa using hGcap) d
  exact ⟨c, (bfRelReverse_zero ..).2 ⟨C'.equiv, C'.map_gen⟩⟩

/-- **The odd case at `α = 0`, long case.** If `ω ≤ λ_G`, the odd condition at `0` implies
`(G, ā) ≤_1 (H, b̄)`. -/
theorem bf_one_of_oddData_of_longTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH 0 a b)
    (hlongTarget : ω ≤ (ulmLength p (G := G) hG : Ordinal.{0})) :
    BFRel 1 n a b := by
  rw [show (1 : Ordinal.{0}) = Order.succ 0 by simp, bfRel_succ]
  intro m d
  obtain ⟨c, C', -⟩ := exists_finiteTuple_predecessorHeightResponse_of_oddData_of_longTarget
    p hG hH C (by simpa using hlongTarget) d
  exact ⟨c, (bfRelReverse_zero ..).2 ⟨C'.equiv, C'.map_gen⟩⟩

/-- **Answering a tuple with a height floor, bounded case, with a budget below `ω·α`.** If
`λ_G < ω·α + ω` and `hbelow` holds, every tuple `d̄` in `H` has a response `c̄` in `G` and an
isomorphism `⟨b̄d̄⟩ → ⟨āc̄⟩` sending `b̄d̄` to `āc̄` that does not lower heights. The odd condition
gives the height floor and the budget at and above `ω·α`. -/
theorem exists_finiteTuple_heightFloorResponse_of_oddData_of_boundedTarget
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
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
      IsHeightFloorOn p C'.equiv.toAddMonoidHom := by
  refine exists_finiteTuple_heightFloorResponse_of_oddData p hG hH C d
    (AlgBFOddCondData.heightFloorOn_of_targetLength_lt_cap p hG hH C hGcap) fun β _ ↦ ?_
  by_cases hlow : β < ω * α
  · exact hbelow β hlow _ _
  · exact budget_of_base_le p hG hH C hGcap (not_lt.mp hlow) _ _

end AlgebraicBFConditions
