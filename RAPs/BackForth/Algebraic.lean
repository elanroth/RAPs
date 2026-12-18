/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenWindow
import RAPs.BackForth.JumpMap
import RAPs.BackForth.MarkedGradedTransfer
import RAPs.BackForth.Relations

/-!
# The algebraic conditions characterizing the back-and-forth relations

Let `G` and `H` be countable reduced abelian `p`-groups, `ā` and `b̄` tuples of the same length in
`G` and `H`, and `g : ⟨b̄⟩ → ⟨ā⟩` the isomorphism with `g(bᵢ) = aᵢ`, when there is one. The main
theorem of the paper characterizes `(G, ā) ≤_γ (H, b̄)` by conditions on the Ulm lengths, on the
Ulm invariants below `ω·α`, on invariants of the marked subgroups `⟨ā⟩` and `⟨b̄⟩` in the window
`[ω·α, ω·α + ω)`, and on the heights of `x ∈ ⟨b̄⟩` against those of `g x`. Every rank `γ` is
`2α + 1`, `2α + 2`, or `α` with `α` a limit or zero (`Ordinal.zero_odd_even_limit_cases`). This
file states the three conditions; the theorem is in `RAPs.BackForth.Characterization`.

* `AlgBFOddCond α` (`γ = 2α + 1`), clauses (a)–(e): the isomorphism, the lengths, Ulm equality
  below `ω·α`, the room–kernel inequality in the window, and a directional height condition up to
  `ω·α + ω`.
* `AlgBFEvenCond α` (`γ = 2α + 2`), clauses (a)–(e): the isomorphism, the lengths, Ulm equality
  below `ω·α`, Hill domination and a room inequality in the window, and exact heights below
  `ω·α + ω`.
* `AlgBFLimitCond α` (`γ = α` a limit or zero), clauses (a)–(d): the isomorphism, the lengths,
  Ulm equality below `ω·α`, and exact heights below `ω·α`. There is no window clause.

Each condition is `Nonempty` of a structure (`AlgBFOddCondData`, …) whose first field is the
isomorphism `g` itself, so that the later clauses speak about that one `g`. The clause letters
are those of the paper.

The file also states `AlgBFEvenStrongCond`, a stronger form of the even condition whose window
compares Ulm invariants and marked-graded invariants. It implies `≤_{2α+2}`
(`bf_even_of_strong_algebraic`) and is used in the proof of the main theorem, but it is not
necessary. For `H = ⊕_ℕ ℤ/p²` and `G = H ⊕ ℤ/p` with empty tuples, `G ≤_2 H` holds, since
the extra element of order `p` can always be sent to `p` times an unused coordinate; but the
marked-graded clause fails at height `0`, where the Ulm invariant is `1` for `G` and `0` for `H`
(see the remark in `RAPs.BackForth.Necessity`).

## Notation

The paper's groups `A` and `B` are `G` and `H` here: `ā` and the left-hand side of `≤_γ` live in
`G`, the challenges are posed in `H`.

* `G_β = p^β G` and `P_β = G[p] ∩ G_β` (`ulmSubgroup`, `pSocleAt`); `h(x)` is the height
  (`ulmHeight`, with `h(0) = ∞`).
* `λ_G` is the Ulm length (`ulmLength`) and `f_β(G) = dim P_β / P_{β+1}` the Ulm invariant
  (`ulmInvariant`).
* For a subgroup `E ≤ G`: the room `R_β(G, E) = P_β / (E ∩ P_β)` (`room`, dimension
  `roomInvariant`); the jump space `S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)` (`jumpSpace`); the
  Hill invariant `f_β(G, E) = dim P_β / (P_β ∩ (E + G_{β+1}))` (`hillInvariant`); the
  marked-graded invariant `dim P_β / (P_{β+1} + (E ∩ P_β))` (`markedGradedInvariant`).
* If `g` does not lower heights up to `β + 1`, the jump map `ḡ_β : S_β(H, ⟨b̄⟩) → S_β(G, ⟨ā⟩)`
  is `[c] ↦ [g c]` (`jumpLinearMap`); `dim ker ḡ_β` is `jumpKernelInvariant`.

All dimensions are over `ℤ/p` and are cardinals.

## Main definitions

* `AlgBFOddCondData`, `AlgBFOddCond`: the odd condition.
* `AlgBFEvenCondData`, `AlgBFEvenCond`: the even condition.
* `AlgBFLimitCondData`, `AlgBFLimitCond`: the condition at limits and zero.
* `AlgBFEvenStrongCondData`, `AlgBFEvenStrongCond`: the stronger, sufficient even condition.
* `GeneratedHeightsDirectional`: the directional height condition as a standalone predicate.

## Main statements

* `bf_limit_iff_algebraic_zero`: the characterization at rank `0`.
* `heightFloorAt_of_heights`: the odd height clause makes the jump maps `ḡ_β` well defined for
  `β < ω·α + ω`.
* `heightsMatchBelow_of_heightPresBelowOn`: for `θ` zero or a limit, a map that preserves the
  filtration below `θ` preserves heights below `θ`.

## References

* R. Alvir, B. F. Csima and L. MacLean, *Scott complexity of reduced abelian `p`-groups*,
  Ann. Pure Appl. Logic 177 (2026).
* E. J. Barker, *Back and forth relations for reduced abelian `p`-groups*, Ann. Pure Appl.
  Logic 75 (1995), 223–249.
-/

open Ordinal Cardinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

section Lengths

variable {G : Type u} [AddCommGroup G]

/-- The filtered socle `P_{ω·α+k}` of `G` is infinite. -/
def InfiniteAtLevel (α : Ordinal) (k : ℕ) : Prop :=
  Set.Infinite (pSocleAt p (ω * α + k) (G := G) : Set G)

/-- The filtered socle `P_{ω·α+k}` of `G` is finite. -/
def FiniteAtLevel (α : Ordinal) (k : ℕ) : Prop :=
  Set.Finite (pSocleAt p (ω * α + k) (G := G) : Set G)

/-- The least `k` such that `P_{ω·α+k+1}` is finite, or `⊤` if every `P_{ω·α+k+1}` is
infinite. -/
noncomputable def criticalIndex (α : Ordinal) : ℕ∞ :=
  by
    classical
    exact if h : ∃ k : ℕ, FiniteAtLevel p (G := G) α (k + 1)
      then Nat.find h
      else ⊤

end Lengths

section AlgebraicBFConditions

variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]
variable {n : ℕ}

/-! ### Height conditions on generated subgroups -/

/-- The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ` exists and preserves heights:
`h(x) = h(g x)` for every `x ∈ ⟨b̄⟩`. -/
def GeneratedHeightsExact (a : Fin n → G) (b : Fin n → H) : Prop :=
  ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      ulmHeight p (x : H) = ulmHeight p (g.equiv x : G)

/-- The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ` exists and preserves heights below `θ`:
for every `x ∈ ⟨b̄⟩` (not only the generators), `h(x) = h(g x) < θ` or `h(x), h(g x) ≥ θ`. -/
def GeneratedHeightsMatchBelow
    (θ : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < θ) ∨
      (θ ≤ ulmHeight p (x : H) ∧ θ ≤ ulmHeight p (g.equiv x : G))

/-- The directional height condition: the isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ` exists,
and for every `x ∈ ⟨b̄⟩`, `h(x) = h(g x) < base`, or `h(x) ≥ base` and
`h(g x) ≥ min {h(x), cap}`. With `base = ω·α` and `cap = ω·α + ω` this is clause (e) of the odd
condition. -/
def GeneratedHeightsDirectional
    (base cap : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < base) ∨
      (base ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H)) (cap : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : G))

/-- A three-band height condition: the isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ` exists, and
for every `x ∈ ⟨b̄⟩`, either `h(x) = h(g x) < base`, or `base ≤ h(x) ≤ h(g x) ≤ cap`, or
`h(x) = h(g x) > cap`. -/
def GeneratedHeightsThreeBand
    (base cap : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  ∃ g : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < base) ∨
      (base ≤ ulmHeight p (x : H) ∧
        ulmHeight p (x : H) ≤ ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (g.equiv x : G) ≤ cap) ∨
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        cap < ulmHeight p (x : H))

/-! ### The even condition and its strong form

Clause (a) of every condition is a `TupleIsoMap a b`: an isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with
`g(bᵢ) = aᵢ`, kept as data so that the height clause speaks about this `g`. -/

/-- **The strong even condition** at `α`, a sufficient condition for `(G, ā) ≤_{2α+2} (H, b̄)`
used inside the proof of the main theorem. It is the even condition `AlgBFEvenCondData` with the
window clause (d) replaced by two comparisons in opposite directions, of the Ulm invariants of the
ambient groups and of the marked-graded invariants of the marked subgroups. Its converse fails
for some countable groups (see the module docstring). -/
structure AlgBFEvenStrongCondData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Type u where
  /-- (a) The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ`. -/
  iso : TupleIsoMap a b
  /-- (b) `λ_G = λ_H < ω·α + ω`, or `λ_G ≥ ω·α + ω` and `λ_H ≥ ω·α + ω`. -/
  lengths :
    ((ulmLength p (G := G) hG : Ordinal.{0}) = (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) ∨
    (ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * α + ω ≤ (ulmLength p (G := H) hH : Ordinal.{0}))
  /-- (c) `f_β(H) = f_β(G)` for every `β < ω·α`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * α →
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G)
  /-- (d) For every `β ∈ [ω·α, ω·α + ω)`: `f_β(H) ≤ f_β(G)`, and the marked-graded invariants
  satisfy `dim P_β(G) / (P_{β+1}(G) + (⟨ā⟩ ∩ P_β(G))) ≤ dim P_β(H) / (P_{β+1}(H) + (⟨b̄⟩ ∩ P_β(H)))`
  (`EvenWindowCrossed`). -/
  window : EvenWindowCrossed p (ω * α) (ω * α + ω)
    (tupleSubgroup a) (tupleSubgroup b)
  /-- (e) For every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α + ω`, or `h(x) ≥ ω·α + ω` and
  `h(g x) ≥ ω·α + ω`. -/
  heights : ∀ x : tupleSubgroup b,
    (ulmHeight p (x : H) = ulmHeight p (iso.equiv x : G) ∧
      ulmHeight p (x : H) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
    (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : H) ∧
      ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (iso.equiv x : G))

/-- The strong even condition at `α` holds: `AlgBFEvenStrongCondData` is nonempty. It implies
`(G, ā) ≤_{2α+2} (H, b̄)` (`bf_even_of_strong_algebraic`) but is not implied by it; the
characterizing condition is `AlgBFEvenCond`. -/
def AlgBFEvenStrongCond
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  Nonempty (AlgBFEvenStrongCondData p hG hH α a b)

/-- **The even condition** at `α`, clauses (a)–(e), which characterizes
`(G, ā) ≤_{2α+2} (H, b̄)` (`bf_even_iff_algebraic`). Everything is measured up to the cap
`ω·α + ω`: the lengths, exact heights below the cap, and in the window `[ω·α, ω·α + ω)` Hill
domination and one room inequality. Clauses (a), (b), (c) and (e) are those of
`AlgBFEvenStrongCondData`; only the window clause (d) differs. -/
structure AlgBFEvenCondData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Type u where
  /-- (a) The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ`. -/
  iso : TupleIsoMap a b
  /-- (b) `λ_G = λ_H < ω·α + ω`, or `λ_G ≥ ω·α + ω` and `λ_H ≥ ω·α + ω`. -/
  lengths :
    ((ulmLength p (G := G) hG : Ordinal.{0}) = (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) ∨
    (ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * α + ω ≤ (ulmLength p (G := H) hH : Ordinal.{0}))
  /-- (c) `f_β(H) = f_β(G)` for every `β < ω·α`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * α →
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G)
  /-- (d) For every `β ∈ [ω·α, ω·α + ω)`: Hill domination `f_β(H, ⟨b̄⟩) ≤ f_β(G, ⟨ā⟩)` and the
  room inequality `dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` (`EvenWindowHillRoom`). -/
  window : EvenWindowHillRoom p (ω * α) (ω * α + ω)
    (tupleSubgroup a) (tupleSubgroup b)
  /-- (e) For every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α + ω`, or `h(x) ≥ ω·α + ω` and
  `h(g x) ≥ ω·α + ω`. -/
  heights : ∀ x : tupleSubgroup b,
    (ulmHeight p (x : H) = ulmHeight p (iso.equiv x : G) ∧
      ulmHeight p (x : H) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
    (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : H) ∧
      ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (iso.equiv x : G))

/-- The even condition at `α` holds: `AlgBFEvenCondData` is nonempty. By
`bf_even_iff_algebraic` this is equivalent to `(G, ā) ≤_{2α+2} (H, b̄)` for countable `G`, `H`. -/
def AlgBFEvenCond
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  Nonempty (AlgBFEvenCondData p hG hH α a b)

namespace AlgBFEvenCondData

/-- Clause (e) of the even condition says that `g` preserves the filtration below the cap:
`x ∈ H_γ ↔ g x ∈ G_γ` for every `x ∈ ⟨b̄⟩` and every `γ < ω·α + ω`. -/
theorem isHeightPresBelowOn_cap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b) :
    IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom (ω * α + ω) := by
  intro γ hγ x
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  rcases C.heights x with h | h
  · exact iff_of_eq (congrArg (_ ≤ ·) h.1)
  · have hγ : (γ : WithTop Ordinal.{0}) ≤ ↑(ω * α + ω) := WithTop.coe_le_coe.mpr hγ.le
    exact iff_of_true (hγ.trans h.1) (hγ.trans h.2)

end AlgBFEvenCondData

namespace AlgBFEvenStrongCondData

/-- Strong even data gives even data when the Hill invariants `f_β(H, ⟨b̄⟩) = f_β(G, ⟨ā⟩)` and
the rooms `dim R_β(G, ⟨ā⟩) = dim R_β(H, ⟨b̄⟩)` agree for all `β ∈ [ω·α, ω·α + ω)`. Clauses
(a), (b), (c), (e) are copied; the window of `C` is not used, since the marked-graded comparisons
do not determine the Hill invariants. -/
noncomputable def toEvenCondData_of_windowEq
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hhill : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      hillInvariant p (tupleSubgroup b) β = hillInvariant p (tupleSubgroup a) β)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β = roomInvariant p (tupleSubgroup b) β) :
    AlgBFEvenCondData p hG hH α a b where
  iso := C.iso
  lengths := C.lengths
  ulm_below := C.ulm_below
  window := EvenWindowHillRoom.of_eq p hhill hroom
  heights := C.heights

end AlgBFEvenStrongCondData

/-! ### The condition at limits and zero -/

/-- **The condition at limits and zero** at `α`, clauses (a)–(d), which characterizes
`(G, ā) ≤_α (H, b̄)` when `α` is a limit or zero (`bf_limit_iff_algebraic`). Everything is
measured at `ω·α`; there is no window, so the height clause is (d). -/
structure AlgBFLimitCondData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Type u where
  /-- (a) The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ`. -/
  iso : TupleIsoMap a b
  /-- (b) `λ_G = λ_H < ω·α`, or `λ_G ≥ ω·α` and `λ_H ≥ ω·α`. -/
  lengths :
    ((ulmLength p (G := G) hG : Ordinal.{0}) = (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α) ∨
    (ω * α ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * α ≤ (ulmLength p (G := H) hH : Ordinal.{0}))
  /-- (c) `f_β(H) = f_β(G)` for every `β < ω·α`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * α →
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G)
  /-- (d) For every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and `h(g x) ≥ ω·α`. -/
  heights : ∀ x : tupleSubgroup b,
    (ulmHeight p (x : H) = ulmHeight p (iso.equiv x : G) ∧
      ulmHeight p (x : H) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
    (((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : H) ∧
      ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (iso.equiv x : G))

/-- The condition at limits and zero holds at `α`: `AlgBFLimitCondData` is nonempty. By
`bf_limit_iff_algebraic` it is equivalent to `(G, ā) ≤_α (H, b̄)` when `α` is a limit or zero and
`G`, `H` are countable. -/
def AlgBFLimitCond
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  Nonempty (AlgBFLimitCondData p hG hH α a b)

/-! ### The odd condition -/

/-- The odd height clause (e) makes `g` a height floor at every `γ ≤ ω·α + ω`: if `x ∈ ⟨b̄⟩` lies
in `H_γ` then `g x ∈ G_γ`. At a window level `β < ω·α + ω` the jump map `ḡ_β` needs this at `β`
and `β + 1`, both at most `ω·α + ω`; above the cap, (e) gives only `h(g x) ≥ ω·α + ω`. -/
lemma heightFloorAt_of_heights {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (g : TupleIsoMap a b)
    (hh : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : G)))
    (γ : Ordinal.{0}) (hγ : γ ≤ ω * α + ω) :
    IsHeightFloorAt p (G := H) (H := G) (g.equiv.toAddMonoidHom) γ := by
  intro x hx
  rw [mem_ulmSubgroup_iff_le_ulmHeight] at hx ⊢
  rcases hh x with ⟨heq, _⟩ | ⟨_, hmin⟩
  · exact heq ▸ hx
  · exact (le_min hx (WithTop.coe_le_coe.mpr hγ)).trans hmin

/-- The odd height clause (e) makes `g` preserve the filtration below `ω·α`:
`x ∈ H_γ ↔ g x ∈ G_γ` for every `x ∈ ⟨b̄⟩` and every `γ < ω·α`. -/
lemma heightPresBelowOn_of_heights
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (g : TupleIsoMap a b)
    (hh : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * α + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (g.equiv x : G))) :
    IsHeightPresBelowOn p g.equiv.toAddMonoidHom (ω * α) := by
  intro γ hγ x
  rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
  rcases hh x with h | h
  · exact iff_of_eq (congrArg (_ ≤ ·) h.1)
  · have hγ : (γ : WithTop Ordinal.{0}) ≤ ↑(ω * α) := WithTop.coe_le_coe.mpr hγ.le
    exact iff_of_true (hγ.trans h.1)
      (hγ.trans ((le_min h.1 (WithTop.coe_le_coe.mpr le_self_add)).trans h.2))

private lemma ulmHeight_eq_of_lt_of_iff {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (hA : IsReducedPGroup p A) {θ : Ordinal.{0}} (hθ : Order.IsSuccPrelimit θ) {y : A} {z : B}
    (hlt : ulmHeight p y < θ)
    (hiff : ∀ γ < θ, y ∈ ulmSubgroup p γ (G := A) ↔ z ∈ ulmSubgroup p γ (G := B)) :
    ulmHeight p y = ulmHeight p z := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact (coe_le_ulmHeight_of_mem p (0 : A) θ (by simp)).not_gt hlt
  obtain ⟨β, hβ, hβs⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hA hy
  rw [ulmHeight_eq_of_mem_not_mem_succ p y β hβ hβs] at hlt ⊢
  have hβθ := WithTop.coe_lt_coe.mp hlt
  exact (ulmHeight_eq_of_mem_not_mem_succ p z β ((hiff β hβθ).mp hβ)
    (mt (hiff _ (hθ.succ_lt hβθ)).mpr hβs)).symm

/-- Let `θ` be zero or a limit, and let `g : ⟨b̄⟩ → ⟨ā⟩` preserve the filtration below `θ`
(`x ∈ H_γ ↔ g x ∈ G_γ` for `γ < θ`). Then for every `x ∈ ⟨b̄⟩`, `h(x) = h(g x) < θ` or
`h(x), h(g x) ≥ θ`: the height clause of the even and limit conditions.

The hypothesis on `θ` is what makes this work: an element of height `β < θ` has `β + 1 < θ`, so
the filtration at `β` and `β + 1` detects its exact height on both sides. -/
lemma heightsMatchBelow_of_heightPresBelowOn
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {θ : Ordinal.{0}} (hθ : Order.IsSuccPrelimit θ)
    {a : Fin n → G} {b : Fin n → H}
    (g : TupleIsoMap a b)
    (hpres : IsHeightPresBelowOn p g.equiv.toAddMonoidHom θ) :
    ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (g.equiv x : G) ∧
        ulmHeight p (x : H) < θ) ∨
      (θ ≤ ulmHeight p (x : H) ∧
        θ ≤ ulmHeight p (g.equiv x : G)) := by
  intro x
  by_cases hx : ulmHeight p (x : H) < θ
  · exact .inl ⟨ulmHeight_eq_of_lt_of_iff p hH hθ hx (hpres · · x), hx⟩
  · refine .inr ⟨le_of_not_gt hx, le_of_not_gt fun hg => hx ?_⟩
    rwa [← ulmHeight_eq_of_lt_of_iff p hG hθ hg fun γ hγ => (hpres γ hγ x).symm]

/-- `heightsMatchBelow_of_heightPresBelowOn` stated as `GeneratedHeightsMatchBelow`, with the
same isomorphism `g`. -/
lemma generatedHeightsMatchBelow_of_heightPresBelowOn
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {θ : Ordinal.{0}} (hθ : Order.IsSuccPrelimit θ)
    {a : Fin n → G} {b : Fin n → H}
    (g : TupleIsoMap a b)
    (hpres : IsHeightPresBelowOn p g.equiv.toAddMonoidHom θ) :
    GeneratedHeightsMatchBelow p θ a b :=
  ⟨g, heightsMatchBelow_of_heightPresBelowOn p hG hH hθ g hpres⟩

/-- **The odd condition** at `α`, clauses (a)–(e), which characterizes `(G, ā) ≤_{2α+1} (H, b̄)`
(`bf_odd_iff_algebraic`). The lengths and heights are compared directionally up to the cap
`ω·α + ω`, and in the window `[ω·α, ω·α + ω)` the room of `⟨b̄⟩` in `H` together with the kernel
of the jump map must fit into the room of `⟨ā⟩` in `G`.

The height clause (e) is a field before (d), because (d) is stated with the jump maps `ḡ_β`, which
are defined only for a map that does not lower heights up to `β + 1`; (e) supplies this
(`heightFloorAt_of_heights`). -/
structure AlgBFOddCondData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Type u where
  /-- (a) The isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` with `g(bᵢ) = aᵢ`. -/
  iso : TupleIsoMap a b
  /-- (b) `λ_G = λ_H < ω·α`, or `λ_H ≥ ω·α` and `λ_G ≥ min {λ_H, ω·α + ω}`. -/
  lengths :
    ((ulmLength p (G := G) hG : Ordinal.{0}) = (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α) ∨
    (ω * α ≤ (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      min (ulmLength p (G := H) hH : Ordinal.{0}) (ω * α + ω) ≤
        (ulmLength p (G := G) hG : Ordinal.{0}))
  /-- (c) `f_β(H) = f_β(G)` for every `β < ω·α`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * α →
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G)
  /-- (e) For every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and
  `h(g x) ≥ min {h(x), ω·α + ω}`. -/
  heights : ∀ x : tupleSubgroup b,
    (ulmHeight p (x : H) = ulmHeight p (iso.equiv x : G) ∧
      ulmHeight p (x : H) < ω * α) ∨
    (ω * α ≤ ulmHeight p (x : H) ∧
      min (ulmHeight p (x : H)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        ulmHeight p (iso.equiv x : G))
  /-- (d) For every `β ∈ [ω·α, ω·α + ω)`: `dim R_β(H, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(G, ⟨ā⟩)`,
  where `ḡ_β : S_β(H, ⟨b̄⟩) → S_β(G, ⟨ā⟩)` is the jump map of `g`, defined thanks to (e). -/
  kernel_room :
    ∀ (β : Ordinal.{0}) (_hβ : ω * α ≤ β) (hβ' : β < ω * α + ω),
      roomInvariant p (tupleSubgroup b) β +
        jumpKernelInvariant p (iso.equiv.toAddMonoidHom)
          (heightFloorAt_of_heights p iso heights (Order.succ β)
            (Order.succ_le_of_lt hβ'))
          (heightFloorAt_of_heights p iso heights β (le_of_lt hβ')) ≤
        roomInvariant p (tupleSubgroup a) β

/-- The odd condition holds at `α`: `AlgBFOddCondData` is nonempty. By `bf_odd_iff_algebraic`
this is equivalent to `(G, ā) ≤_{2α+1} (H, b̄)` for countable `G`, `H`. -/
def AlgBFOddCond
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  Nonempty (AlgBFOddCondData p hG hH α a b)

end AlgebraicBFConditions

section MainTheorem

variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]
variable {n : ℕ}

/-! ### Rank zero -/

/-- **The characterization at rank `0`.** `(G, ā) ≤_0 (H, b̄)` iff the condition at limits and
zero holds for `α = 0`. At `α = 0` clauses (b), (c), (d) hold trivially, since every length and
every height is at least `ω·0 = 0`, so only the isomorphism (a) remains, which is the rank-zero
relation read in the opposite direction. -/
theorem bf_limit_iff_algebraic_zero
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel 0 n a b ↔ AlgBFLimitCond p hG hH 0 a b := by
  rw [bfRel_zero]
  exact ⟨fun ⟨φ, hφ⟩ => ⟨{
      iso := TupleIsoMap.ofBase φ hφ
      lengths := Or.inr ⟨by simp, by simp⟩
      ulm_below := by simp
      heights := fun _ => Or.inr ⟨by simp, by simp⟩ }⟩,
    fun ⟨C⟩ => ⟨_, C.iso.toBase.2⟩⟩

end MainTheorem
