/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.KernelRoom
import RAPs.BackForth.RoomTail
import RAPs.PGroups.FiniteSocle
import RAPs.Paper.Claim
import RAPs.Paper.HillInvariants

/-!
# Induced vector spaces: the room, the jump space and the jump map

This file follows the first half of Section 4 of the paper ("Induced Vector Spaces"), claim by
claim. It builds on `RAPs.Paper.HillInvariants` (Sections 2 and 3), whose height conditions in min
form, Hill representatives and normalizing step it uses. Throughout, `p` is a prime, `A` and `B`
are abelian groups (in the paper, countable reduced `p`-groups), `A_β = p^β A` are the Ulm
subgroups and `P_β = A[p] ∩ A_β`; heights are written `h(x)`. A map `g : F → E` between
subgroups `F ≤ B` and `E ≤ A` goes from the challenge side `B` to the answer side `A`, as in the
paper. Each section below states its own standing assumptions once, as `variable`s.

## The room

For `E ≤ A`, the room is `R_β(A,E) = P_β / (E ∩ P_β)`, the library's `room` (tagged from here).
Lifting independent vectors of the Hill space gives independent elements of order `p`, height
exactly `β` and proper over `E`, while lifting independent vectors of the room gives independent
elements of order `p`, height at least `β`, outside `E` (`lifts_of_hill_and_room_families`).
The room is zero exactly
when `P_β ⊆ E` (`room_eq_zero_iff`), because a quotient of vector spaces is zero exactly when the
subspace is everything (`room_eq_zero_iff_steps`), and the room of the zero subgroup is `P_β`
itself (`room_bot`). When `β + ω` is at most the length, the room of every finite subgroup has
dimension `ℵ₀` (`roomInvariant_eq_aleph0_of_long`, stated after Proposition `prop:inf-room`,
on which it rests).

## Zippin's theorem and the dimension of `P_β`

Zippin's theorem says which lengths and Ulm invariants occur. Two remarks after it are checked:
condition (b) cannot be asked at every `β < λ` when `λ = ω·α + k` with `k > 0`
(`zippin_b_fails_in_last_block`), and condition (c) is necessary
(`ulmInvariant_ne_zero_at_last`). The necessity half of condition (b), which the paper uses in
Propositions `prop:dim-p-sum` and `prop:inf-room`, is proved here: if `β + ω ≤ λ`, infinitely
many of `f_{β+i}(A)` are nonzero (`infinite_ulmInvariant_ne_zero`, tagged as
`infinitely_many_nonzero_in_block`). The proof: if they all vanish from `δ = β + N` on, then
every element of order `p` of `A_δ` lies in every `A_{δ+n}`, so `A_δ = A_{δ+1}`, so the
filtration is stuck at `δ` and `A_δ = 0`. The whole necessity direction of Zippin's theorem is
collected, untagged, in `zippin_necessary`.

For Proposition `prop:dim-p-sum` (`dim P_β = ∑_{β ≤ γ < λ} f_γ(A)`), dimensions add along a
finite chain `P_β ⊇ P_{β+1} ⊇ ⋯ ⊇ P_{β+j}` (`rank_pSocleAt_ge_finite_sum`). In the first case,
`β + ω ≤ λ`, the sum is `ℵ₀` (`sum_ulmInvariant_eq_aleph0`), and so is `dim P_β`: it is at
least every finite partial sum, infinitely many terms are nonzero, and `A` is countable
(`rank_pSocleAt_eq_aleph0_of_finite_sums`). In the second case some `P_{β+j}` is zero
(`exists_nat_pSocleAt_eq_bot`), the chain gives `dim P_β = ∑_{i<j} f_{β+i}(A)`
(`rank_pSocleAt_eq_finite_sum`), and this finite sum is the sum over `[β, λ)`
(`finite_sum_eq_sum_Ico`). The proposition is `rank_pSocleAt_eq_sum_ulmInvariant`; the two sides
are cardinals in different universes, so `dim P_β` is lifted. Proposition `prop:inf-room`
(`dim P_β = ℵ₀` when `β + ω ≤ λ`) is `rank_pSocleAt_eq_aleph0`, proved as in the paper from the
sum formula (`rank_pSocleAt_ge_block_sum`) and the bound from countability
(`rank_pSocleAt_le_aleph0`). It gives the remark of the room section that a long tail leaves
infinite room (`roomInvariant_eq_aleph0_of_long`, placed after it for that reason). The library
also proves `dim P_β = ℵ₀` by another route (a reduced group with finite socle is finite,
`infinite_pSocleAt_of_add_omega_le_ulmLength`), which this file does not use.

## The jump space

An element `x` jumps when `h(p x) > h(x) + 1` (`Jumps`). The jump space of `E ≤ A` at `β` is
`S_β(A,E) = (pE ∩ A_{β+1}) / p(E ∩ A_β)`, the library's `jumpSpace`. Its denominator lies in its
numerator (`jumpDen_le_jumpNum_of_mem`, `jumpDen_le_jumpNum'`) and `p` kills every class
(`p_smul_jumpSpace`), so it is a `ℤ/p`-space (the instance `jumpSpace_module`). A class `[y]` is
nonzero exactly when `y` has no root of height at least `β` in `E`
(`jumpSpace_mk_ne_zero_iff`), and then every root of `y` in `E` jumps (`root_jumps`).

## The jump map

The paper's height conditions are stated with heights: `g` is height nondecreasing (preserving)
below `λ` if `min {h(x), λ} ≤ min {h(g x), λ}` (respectively `=`) for every `x ∈ F`
(`HillInvariants.HeightNondecreasingBelow`, `HillInvariants.HeightPreservingBelow`, owned by
`RAPs.Paper.HillInvariants`, whose `heightForms` turns them into statements about the
filtration; `mem_of_nondecreasingBelow` and `mem_of_preservingBelow` restate the pointwise
consequences). For an isomorphism `g : F → E` that is
height nondecreasing below `β + 1`, the jump map `ḡ_β : S_β(B,F) → S_β(A,E)`, `[x] ↦ [g(x)]`, is
`jumpMapOf` (`jumpMapOf_mk`), built on the library's `jumpLinearMap`. Without the hypothesis the
rule need not be well defined (`rule_not_well_defined_without_floor`, in the example below). The
verification follows the paper: `g(F ∩ B_δ) ⊆ E ∩ A_δ` for `δ ≤ β + 1` (`map_inf_ulmSubgroup_le`),
so numerators go to numerators (`map_mem_jumpNum`); two representatives of one class differ by
`p z` with `z ∈ F ∩ B_β` (`sub_eq_p_smul_of_mk_eq`), `g(x) - g(x') = p g(z)`
(`map_sub_eq_p_smul`), `g(z) ∈ E ∩ A_β` (`map_mem_inf_ulmSubgroup`), so the map is well defined
(`jumpMap_well_defined`) and linear (`jumpMap_isLinear`).

A nonzero class `[y]` of the kernel has no root of height at least `β` in `F`, while `g(y) = p e`
with `e ∈ E ∩ A_β` (`ker_class_roots`). An injective extension of `g` sends a root `x ∈ B_β` of
such a `y` outside `E` (`extension_root_notMem`), and then `w - e ∈ P_β ∖ E`
(`sub_mem_pSocleAt_notMem`). If `g` is height preserving below `β + 1`, the jump map is injective
(Lemma `lemma:g-bar-inj`, `jumpMapOf_injective`), so its kernel is zero
(`jumpMapOf_ker_eq_bot`). The paper's proof of the lemma by contradiction is checked step by
step: a nonzero kernel gives a witness `z` (`exists_witness_of_ker_ne_zero`); height preservation
gives `g(F ∩ B_β) = E ∩ A_β` and `g(p(F ∩ B_β)) = p(E ∩ A_β)`
(`map_inf_eq_and_map_jumpDen_eq`); so `g(z)` is the image of an element of `p(F ∩ B_β)`
(`map_mem_map_jumpDen`), and injectivity of `g` puts `z` there (`mem_jumpDen_of_map_eq`).

## The example `ex:kernel`

`KernelExample` works out the paper's example for an arbitrary prime `p`. The group is
`M = ℤ/p ⊕ ℤ/p³`, playing both `A` and `B`, with `b = (1, p)`, `a = (0, p)`, and `g : ⟨b⟩ → ⟨a⟩`
the restriction of the projection `(u, v) ↦ (0, v)`. Both have order `p²` (`orders_and_iso`);
`h(b) = 0`, `h(a) = 1` and `p b = p a = (0, p²)` has height `2` (`heights`); so `g` is height
nondecreasing below every ordinal but not height preserving below `1` (`g_heights`). The socle is
generated by `(1, 0)` and `(0, p²)`, with `dim P_0 = 2`, `P_1 = P_2 = ⟨(0, p²)⟩` and `P_3 = 0`
(`socles`); `⟨b⟩` and `⟨a⟩` meet the socle in the same subgroup, so their rooms agree at every
`β` (`rooms_agree`), with dimension `1` at `0` and `0` above (`room_dims`). At `β = 1`, the
jump space of `⟨b⟩` is spanned by the nonzero class of `p b` (`source_jump_parts`,
`source_jumpInvariant`) while that of `⟨a⟩` is zero (`target_jump_parts`), so `ḡ_1 = 0` and
`dim ker ḡ_1 = 1` (`jumpMap_zero_and_kernel`). The element `x = (0, p)` of `B` has `p x = p b`,
`h(x) = 1` and `x ∉ ⟨b⟩` (`xB_facts`); an injective height nondecreasing extension of `g` would
send it to some `w ∉ ⟨a⟩` with `p w = p a` and `h(w) ≥ 1` (`extension_image`), then
`w - a ∈ P_1 ∖ ⟨a⟩` (`sub_a_mem`), which is impossible since `P_1 ⊆ ⟨a⟩` (`no_fresh_root`). So
there is no such extension although the rooms agree (`no_extension`), and condition 1(d) of the
main theorem fails at `α = 0`, `β = 1` (`budget_fails`). The whole example is
`kernel_example`.

## Fuchs' extension lemma

Of the remarks after Fuchs' lemma, one is checked: a finite subgroup is nice, since every coset
has a proper element (`exists_proper_mem_coset`).

## Claims that Lean checks by a different argument

- `ex:kernel/c03`: the paper gets the isomorphism `⟨b⟩ → ⟨a⟩` from `a` and `b` having the same
  order `p²`; Lean computes both orders but builds `g` as the restriction of the projection
  `(u, v) ↦ (0, v)` of `M`, shown bijective on `⟨b⟩ → ⟨a⟩` directly.
- `ex:kernel/c05`: the paper reads "height nondecreasing below every ordinal" off the heights
  `h(b) = 0`, `h(a) = 1`, `h(p b) = 2`; Lean uses that `g` is the restriction of an endomorphism
  of `M`, and homomorphisms never lower heights (`map_ulmSubgroup_le`). The failure of height
  preservation below `1` is read off `h(b) = 0`, `h(a) = 1`, as in the paper.
- `prop:dim-p-sum/c02`: the paper cites Zippin's theorem, part (b), whose existence half is not
  formalized (`thm:zippin/c01`); Lean uses only the necessity half of (b), which is proved in
  this file (`infinite_ulmInvariant_ne_zero`), and is the part the sentence needs.
- `prop:inf-room/c02`: the same citation of Zippin's theorem, part (b), replaced by the same
  in-file proof of its necessity half.

## Claims of this part that Lean does not check

* `def:room/c03`: "properness is the tool that ensures height preservation". A heuristic with
  no precise statement: read precisely it asserts no particular implication. (One precise
  instance is Kaplansky's one-element step, `socle_extend_build_map_heightPres` in the Ulm
  library, and the paper's later Lemma `lemma:proper-adjoin`, checked in
  `RAPs.Paper.HillInvariants`; neither is what the sentence says.)
* `def:room/c04`: height preservation in the window is a `Σ₂` property relative to `A_{ω·α}`,
  which is why the even case needs it and the odd (`Σ₁`) case cannot. This is a statement about
  the complexity of infinitary formulas; the library has no infinitary logic.
* `thm:zippin/c01`: Zippin's theorem. Its existence half (every admissible length and sequence
  of invariants is realized by a countable reduced `p`-group) needs a construction of groups by
  transfinite recursion that is not formalized. The necessity half is proved here and stated,
  untagged, as `zippin_necessary`.
* `def:inducedmap/c10`: the heuristic that the kernel of the jump map uses up independent
  directions on the `B` side beyond the room. It has no precise statement in the paper; its
  content is the argument of `def:inducedmap/c11`–`c13` (checked here) and the necessity of the
  room–kernel inequality, which the library proves by another route
  (`FiniteEmbedding.kernelRoomBudget_of_finite_embedding`, through whole socle maps and Rado's
  theorem).
* `ex:kernel/c19`: the heuristic that, under Hill domination, a height preserving extension just
  uses up Hill directions. No precise statement is given in the paper.
* `lemma:nice-extend/c01`: Fuchs' extension lemma (finite `F`, height preserving `g`, Hill
  domination at every `β` give a height preserving extension to all of `B`). Not formalized; the
  library's even case uses its own countdown and climb instead, and the Ulm library only has
  Kaplansky's extension for equal Ulm invariants.
* `lemma:nice-extend/c03`: a countable `p`-group admits a nice system, hence a nice composition
  chain. Nice systems and composition chains are not in the library or Mathlib.
-/

open Ordinal Cardinal

universe u v

namespace RAPs.Paper.InducedSpaces

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The room -/

section Room

variable {A : Type u} [AddCommGroup A]

-- def:room/c01: the room `R_β(A,E) = P_β / (E ∩ P_β)` is the library's `room`, and its
-- dimension `dim R_β(A,E)` is `roomInvariant`.
attribute [paper_claim "def:room/c01"] room roomInvariant

/-- Membership in the denominator `E ∩ P_β` of the room. -/
lemma mem_roomSubmodule (E : AddSubgroup A) (β : Ordinal.{0}) (x : pSocleAt p β (G := A)) :
    x ∈ roomSubmodule p E β ↔ (x : A) ∈ E :=
  ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

/-- **The room and the Hill space, read through lifts.** Lifting a linearly independent family
of the Hill space `P_β / ((E + A_{β+1}) ∩ P_β)` (for instance a basis) to `P_β` gives linearly
independent elements of order `p`, height exactly `β`, proper with respect to `E`; lifting a
linearly independent family of the room `R_β(A,E) = P_β / (E ∩ P_β)` gives linearly independent
elements of order `p`, height at least `β`, not in `E`.

The lifts are independent because their images are; a lift of a nonzero class of the Hill
space has height exactly `β` and is proper (`HillInvariants.hill_rep_of_ne_zero`). -/
@[paper_claim "def:room/c02"]
theorem lifts_of_hill_and_room_families (E : AddSubgroup A) (β : Ordinal.{0}) :
    (∀ {ι : Type v} (q : ι → hillQuotient p E β), LinearIndependent (ZMod p) q →
      ∀ x : ι → pSocleAt p β (G := A), (∀ i, Submodule.Quotient.mk (x i) = q i) →
        LinearIndependent (ZMod p) x ∧
          ∀ i, p • (x i : A) = 0 ∧ (x i : A) ∈ ulmSubgroup p β ∧
            (x i : A) ∉ ulmSubgroup p (Order.succ β) ∧ IsProper p E (x i : A)) ∧
    (∀ {ι : Type v} (q : ι → room p E β), LinearIndependent (ZMod p) q →
      ∀ x : ι → pSocleAt p β (G := A), (∀ i, Submodule.Quotient.mk (x i) = q i) →
        LinearIndependent (ZMod p) x ∧
          ∀ i, p • (x i : A) = 0 ∧ (x i : A) ∈ ulmSubgroup p β ∧ (x i : A) ∉ E) := by
  constructor
  · intro ι q hq x hx
    have hcomp : (hillSubmodule p E β).mkQ ∘ x = q := funext hx
    refine ⟨LinearIndependent.of_comp (hillSubmodule p E β).mkQ (hcomp ▸ hq), fun i => ?_⟩
    obtain ⟨hsup, -, -, hprop⟩ := HillInvariants.hill_rep_of_ne_zero p E β (x i)
      (by rw [hx i]; exact hq.ne_zero i)
    exact ⟨(x i).2.1, (x i).2.2, fun h => hsup (AddSubgroup.mem_sup_right h), hprop⟩
  · intro ι q hq x hx
    have hcomp : (roomSubmodule p E β).mkQ ∘ x = q := funext hx
    refine ⟨LinearIndependent.of_comp (roomSubmodule p E β).mkQ (hcomp ▸ hq), fun i =>
      ⟨(x i).2.1, (x i).2.2, fun h => hq.ne_zero i ?_⟩⟩
    rw [← hx i]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_roomSubmodule p E β (x i)).2 h)

/-- **The room vanishes exactly when `P_β ⊆ E`:** `R_β(A,E) = 0` if and only if `P_β ⊆ E`.
This is the library's `room_subsingleton_iff` (a zero space is encoded as `Subsingleton`). -/
@[paper_claim "def:room/c05"]
theorem room_eq_zero_iff (E : AddSubgroup A) (β : Ordinal.{0}) :
    Subsingleton (room p E β) ↔ pSocleAt p β (G := A) ≤ E :=
  room_subsingleton_iff p E β

/-- **Why the room vanishes exactly when `P_β ⊆ E`.** A quotient `V/W` of vector spaces is zero
if and only if `W = V`; so `R_β(A,E) = 0` if and only if `E ∩ P_β = P_β`, which holds if and
only if `P_β ⊆ E`. -/
@[paper_claim "def:room/c06"]
theorem room_eq_zero_iff_steps (E : AddSubgroup A) (β : Ordinal.{0}) :
    (∀ {V : Type v} [AddCommGroup V] [Module (ZMod p) V] (W : Submodule (ZMod p) V),
      Subsingleton (V ⧸ W) ↔ W = ⊤) ∧
    (Subsingleton (room p E β) ↔ E ⊓ pSocleAt p β = pSocleAt p β (G := A)) ∧
    (E ⊓ pSocleAt p β = pSocleAt p β (G := A) ↔ pSocleAt p β (G := A) ≤ E) :=
  ⟨fun W => Submodule.Quotient.subsingleton_iff (p := W),
    (room_subsingleton_iff p E β).trans inf_eq_right.symm, inf_eq_right⟩

/-- The denominator of the room of the zero subgroup is zero. -/
lemma roomSubmodule_bot (β : Ordinal.{0}) :
    roomSubmodule p (⊥ : AddSubgroup A) β = ⊥ := by
  ext x
  rw [mem_roomSubmodule, Submodule.mem_bot, AddSubgroup.mem_bot, ← ZeroMemClass.coe_eq_zero]

/-- The room of the zero subgroup is `P_β`: `R_β(A,{0}) = P_β / {0} ≅ P_β`. -/
noncomputable def roomBotEquiv (β : Ordinal.{0}) :
    room p (⊥ : AddSubgroup A) β ≃ₗ[ZMod p] pSocleAt p β (G := A) :=
  Submodule.quotEquivOfEqBot _ (roomSubmodule_bot p β)

/-- **The room of the zero subgroup.** `{0} ∩ P_β = {0}`, so
`R_β(A,{0}) = P_β / {0} ≅ P_β`; the isomorphism is `roomBotEquiv`. -/
@[paper_claim "def:room/c07"]
theorem room_bot (β : Ordinal.{0}) :
    (⊥ : AddSubgroup A) ⊓ pSocleAt p β = ⊥ ∧
      Nonempty (room p (⊥ : AddSubgroup A) β ≃ₗ[ZMod p] pSocleAt p β (G := A)) :=
  ⟨bot_inf_eq _, ⟨roomBotEquiv p β⟩⟩

/-- `dim R_β(A,{0}) = dim P_β`. -/
lemma roomInvariant_bot (β : Ordinal.{0}) :
    roomInvariant p (⊥ : AddSubgroup A) β = Module.rank (ZMod p) (pSocleAt p β (G := A)) :=
  (roomBotEquiv p β).rank_eq

end Room

/-! ### Remarks on Zippin's theorem -/

section Zippin

variable {A : Type u} [AddCommGroup A]

omit hp in
/-- **Condition (b) cannot be asked at every `β < λ`.** If `λ = ω·α + k` with `0 < k`, then
`ω·α < λ`, but only the finitely many invariants `n_{ω·α + j}` with `ω·α + j < λ` (that is,
`j < k`) exist above `ω·α`; so "infinitely many `j < ω` with `n_{ω·α+j} ≠ 0`" fails at
`β = ω·α`. -/
@[paper_claim "thm:zippin/c02"]
theorem zippin_b_fails_in_last_block (α : Ordinal.{0}) (k : ℕ) (hk : 0 < k)
    (n : Ordinal.{0} → Cardinal.{v}) :
    ω * α < ω * α + k ∧
      ¬ Set.Infinite {j : ℕ | ω * α + j < ω * α + k ∧ n (ω * α + j) ≠ 0} := by
  refine ⟨lt_add_of_pos_right _ (by exact_mod_cast hk), fun h => h ?_⟩
  refine (Set.finite_lt_nat k).subset fun j hj => ?_
  exact_mod_cast (add_lt_add_iff_left _).1 hj.1

omit hp in
/-- A nonzero element of a subgroup of a `p`-primary group has a multiple in the subgroup that
is nonzero and killed by `p`. -/
lemma exists_ne_zero_smul_eq_zero (hprim : IsPrimaryPGroup p A) (K : AddSubgroup A) {x : A}
    (hx : x ∈ K) (hx0 : x ≠ 0) : ∃ y ∈ K, y ≠ 0 ∧ p • y = 0 := by
  classical
  have hex : ∃ n, p ^ n • x = 0 := hprim x
  have hm : p ^ Nat.find hex • x = 0 := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h => hx0 (by simpa [h] using hm)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hm0
  refine ⟨p ^ k • x, K.nsmul_mem hx _, Nat.find_min hex (by omega), ?_⟩
  rw [smul_smul, ← pow_succ', ← hk]
  exact hm

/-- **Condition (c) of Zippin's theorem is necessary.** If a reduced `p`-group has length
`ω·α + k` with `0 < k`, then its Ulm invariant at `ω·α + k - 1` is nonzero: `A_{ω·α+k-1} ≠ 0`
and `p A_{ω·α+k-1} = A_{ω·α+k} = 0`, so `P_{ω·α+k-1}` is nonzero while `P_{ω·α+k} = 0`. -/
@[paper_claim "thm:zippin/c03"]
theorem ulmInvariant_ne_zero_at_last (hA : IsReducedPGroup p A) (α : Ordinal.{0}) (k : ℕ)
    (hk : 0 < k) (hlen : ulmLength p hA = ω * α + k) :
    ulmInvariant p (ω * α + (k - 1 : ℕ)) (G := A) ≠ 0 := by
  set γ : Ordinal.{0} := ω * α + (k - 1 : ℕ) with hγ
  have hsucc : ulmLength p hA = Order.succ γ := by
    rw [hlen, hγ, Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hk]
  have hbot : ulmSubgroup p (Order.succ γ) (G := A) = ⊥ := hsucc ▸ ulmLength.at_ulmLength p hA
  have hne : ulmSubgroup p γ (G := A) ≠ ⊥ := fun h =>
    (Order.lt_succ γ).not_ge (hsucc ▸ csInf_le' h)
  obtain ⟨⟨x, hxγ⟩, hx0⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 hne
  obtain ⟨y, hyγ, hy0, hpy⟩ := exists_ne_zero_smul_eq_zero p hA.primary _ hxγ
    (fun h => hx0 (Subtype.ext h))
  have hmk : (Submodule.Quotient.mk ⟨y, hpy, hyγ⟩ : ulmQuotient p γ (G := A)) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have : y ∈ ulmSubgroup p (Order.succ γ) (G := A) := h.2
    rw [hbot] at this
    exact hy0 this
  intro h0
  have : Subsingleton (ulmQuotient p γ (G := A)) := rank_zero_iff.mp h0
  exact hmk (Subsingleton.elim _ _)

end Zippin

/-! ### The necessity half of Zippin's condition (b) -/

section ZippinNecessity

variable {A : Type u} [AddCommGroup A]

omit hp in
/-- If `A_{δ+1} = A_δ`, then `A_δ ≤ A_γ` for every `γ`: the filtration is stuck at `δ`. -/
lemma ulmSubgroup_le_of_succ_eq (δ : Ordinal.{0})
    (h : ulmSubgroup p (Order.succ δ) (G := A) = ulmSubgroup p δ) (γ : Ordinal.{0}) :
    ulmSubgroup p δ (G := A) ≤ ulmSubgroup p γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    rw [← Order.succ_eq_add_one, ulmSubgroup_succ, ← h, ulmSubgroup_succ]
    exact fun x ⟨y, hy, hyx⟩ => ⟨y, ih hy, hyx⟩
  | limit o ho ih =>
    exact fun x hx => (mem_ulmSubgroup_limit_iff p ho x).2 fun β hβ => ih β hβ hx

omit hp in
/-- In a reduced group, if `A_{δ+1} = A_δ`, then `A_δ = 0`. -/
lemma ulmSubgroup_eq_bot_of_succ_eq (hA : IsReducedPGroup p A) (δ : Ordinal.{0})
    (h : ulmSubgroup p (Order.succ δ) (G := A) = ulmSubgroup p δ) :
    ulmSubgroup p δ (G := A) = ⊥ := by
  obtain ⟨α, hα⟩ := hA.reduced
  exact le_bot_iff.1 (hα ▸ ulmSubgroup_le_of_succ_eq p δ h α)

omit hp in
/-- If every element of order `p` of `A_δ` lies in `A_{δ+n}` for every `n < ω`, then
`A_δ ≤ A_{δ+n}` for every `n < ω`. By induction on the order `p^m` of `x ∈ A_δ`:
`p^{m-1} x` has order `p`, so it is `p^{m-1} z` for some `z ∈ A_{δ+n}`, and `x - z` has smaller
order. -/
lemma ulmSubgroup_le_add_nat_of_pSocleAt_le (hprim : IsPrimaryPGroup p A) (δ : Ordinal.{0})
    (hP : ∀ n : ℕ, pSocleAt p δ (G := A) ≤ ulmSubgroup p (δ + n)) (n : ℕ) :
    ulmSubgroup p δ (G := A) ≤ ulmSubgroup p (δ + n) := by
  intro x hx
  obtain ⟨m, hm⟩ := hprim x
  induction m generalizing x n with
  | zero =>
    rw [pow_zero, one_smul] at hm
    rw [hm]
    exact zero_mem _
  | succ m ih =>
    have hy : p ^ m • x ∈ pSocleAt p δ (G := A) :=
      ⟨by change p • (p ^ m • x) = 0; rw [smul_smul, ← pow_succ']; exact hm,
        (ulmSubgroup p δ).nsmul_mem hx _⟩
    have h := hP (n + m) hy
    rw [Nat.cast_add, ← add_assoc, mem_ulmSubgroup_add_nat_iff] at h
    obtain ⟨z, hz, hzx⟩ := h
    have hzδ : z ∈ ulmSubgroup p δ (G := A) :=
      ulmSubgroup_antitone p le_self_add hz
    have hxz := ih n ((ulmSubgroup p δ).sub_mem hx hzδ)
      (by rw [smul_sub, hzx]; exact sub_self _)
    simpa using (ulmSubgroup p (δ + n)).add_mem hxz hz

/-- **Necessity of Zippin's condition (b).** In a reduced `p`-group of length `λ`, if
`β + ω ≤ λ`, then infinitely many of the Ulm invariants `f_{β+i}(A)`, `i < ω`, are nonzero.
If `f_{β+i}(A) = 0` for all `i ≥ N`, then with `δ = β + N` every element of order `p` of `A_δ`
lies in every `A_{δ+n}`; then `A_δ = A_{δ+1}` (`ulmSubgroup_le_add_nat_of_pSocleAt_le`), so
`A_δ = 0` and `λ ≤ δ < β + ω`. -/
theorem infinite_ulmInvariant_ne_zero (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hlong : β + ω ≤ ulmLength p hA) :
    Set.Infinite {i : ℕ | ulmInvariant p (β + i) (G := A) ≠ 0} := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  set δ : Ordinal.{0} := β + ((N + 1 : ℕ) : Ordinal.{0}) with hδ
  have hzero : ∀ n : ℕ, ulmInvariant p (δ + n) (G := A) = 0 := fun n => by
    by_contra h
    have hmem : N + 1 + n ∈ {i : ℕ | ulmInvariant p (β + i) (G := A) ≠ 0} := by
      change ulmInvariant p (β + ((N + 1 + n : ℕ) : Ordinal.{0})) (G := A) ≠ 0
      rwa [Nat.cast_add (N + 1) n, ← add_assoc]
    have := hN hmem
    omega
  have hstep : ∀ n : ℕ, pSocleAt p (δ + n) (G := A) ≤ pSocleAt p (δ + (n + 1 : ℕ)) := by
    intro n x hx
    have hs : Subsingleton (ulmQuotient p (δ + n) (G := A)) := rank_zero_iff.1 (hzero n)
    have htop := (Submodule.Quotient.subsingleton_iff (p := ulmDenSubmodule p (δ + n))).1 hs
    have hmem : (⟨x, hx⟩ : pSocleAt p (δ + n) (G := A)) ∈ ulmDenSubmodule p (δ + n) :=
      htop ▸ Submodule.mem_top
    have h' : x ∈ pSocleAt p (Order.succ (δ + n)) (G := A) := hmem
    rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one] at h'
  have hP : ∀ n : ℕ, pSocleAt p δ (G := A) ≤ ulmSubgroup p (δ + n) := by
    intro n
    refine le_trans ?_ (inf_le_right : pSocleAt p (δ + n) (G := A) ≤ ulmSubgroup p (δ + n))
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero]; exact le_rfl
    | succ n ih => exact ih.trans (hstep n)
  have hle := ulmSubgroup_le_add_nat_of_pSocleAt_le p hA.primary δ hP 1
  have heq : ulmSubgroup p (Order.succ δ) (G := A) = ulmSubgroup p δ := by
    refine le_antisymm (ulmSubgroup_antitone p (Order.le_succ δ)) ?_
    rwa [Order.succ_eq_add_one, ← Nat.cast_one]
  have hbot := ulmSubgroup_eq_bot_of_succ_eq p hA δ heq
  have hlen : ulmLength p hA ≤ δ := csInf_le' hbot
  have hδω : δ < β + ω := (add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 _)
  exact absurd hlong (not_le.2 (hlen.trans_lt hδω))

/-- **Infinitely many nonzero invariants in a long tail** (proof of Proposition `prop:inf-room`,
and of the first case of `prop:dim-p-sum`): if `β + ω ≤ λ`, infinitely many of the Ulm
invariants `f_γ(A)` with `β ≤ γ < β + ω` are nonzero. The paper cites Zippin's theorem (b); here
the necessity half of (b) is proved (`infinite_ulmInvariant_ne_zero`). -/
@[paper_claim "prop:inf-room/c02"]
theorem infinitely_many_nonzero_in_block (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hlong : β + ω ≤ ulmLength p hA) :
    Set.Infinite {i : ℕ | ulmInvariant p (β + i) (G := A) ≠ 0} :=
  infinite_ulmInvariant_ne_zero p hA β hlong

end ZippinNecessity

/-! ### Dimensions of the filtered socles -/

section DimSum

variable {A : Type u} [AddCommGroup A]

/-- Dimensions add along the chain `P_β ⊇ P_{β+1} ⊇ ⋯ ⊇ P_{β+j}`:
`dim P_β = ∑_{i<j} f_{β+i}(A) + dim P_{β+j}`. This is the library's one-step identity
`markedGradedInvariant_add_roomInvariant_succ` for the zero subgroup, iterated. -/
theorem rank_pSocleAt_eq_sum_add (β : Ordinal.{0}) (j : ℕ) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) =
      (∑ i ∈ Finset.range j, ulmInvariant p (β + i) (G := A)) +
        Module.rank (ZMod p) (pSocleAt p (β + j) (G := A)) := by
  induction j with
  | zero => rw [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, add_zero]
  | succ j ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, ← roomInvariant_bot p (β + j),
      ← markedGradedInvariant_add_roomInvariant_succ p ⊥ (β + j), markedGradedInvariant_bot,
      roomInvariant_bot, Order.succ_eq_add_one, add_assoc, Nat.cast_succ]

/-- **Dimensions add along a finite chain** (proof of Proposition `prop:dim-p-sum`, first
case): for every `j < ω`, `dim P_β = ∑_{i<j} f_{β+i}(A) + dim P_{β+j}`, so
`dim P_β ≥ ∑_{i<j} f_{β+i}(A)`. No hypothesis on `β` is needed. -/
@[paper_claim "prop:dim-p-sum/c03"]
theorem rank_pSocleAt_ge_finite_sum (β : Ordinal.{0}) (j : ℕ) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) =
        (∑ i ∈ Finset.range j, ulmInvariant p (β + i) (G := A)) +
          Module.rank (ZMod p) (pSocleAt p (β + j) (G := A)) ∧
      ∑ i ∈ Finset.range j, ulmInvariant p (β + i) (G := A) ≤
        Module.rank (ZMod p) (pSocleAt p β (G := A)) := by
  refine ⟨rank_pSocleAt_eq_sum_add p β j, ?_⟩
  rw [rank_pSocleAt_eq_sum_add p β j]
  exact le_self_add

omit hp in
/-- **Short tails reach zero** (proof of Proposition `prop:dim-p-sum`, second case): if
`β + ω > λ`, then `λ ≤ β + j` for some `j < ω`, and `P_{β+j} ⊆ A_λ = 0`. -/
@[paper_claim "prop:dim-p-sum/c05"]
theorem exists_nat_pSocleAt_eq_bot (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hshort : ulmLength p hA < β + ω) :
    ∃ j : ℕ, ulmLength p hA ≤ β + j ∧
      pSocleAt p (β + j) (G := A) ≤ ulmSubgroup p (ulmLength p hA) ∧
      ulmSubgroup p (ulmLength p hA) (G := A) = ⊥ := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ulmLength p hA ≤ β + j := by
    rcases le_or_gt (ulmLength p hA) β with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨n, hn⟩ :=
        Ordinal.lt_omega0.1 (Ordinal.sub_lt_of_lt_add hshort Ordinal.omega0_pos)
      exact ⟨n, by rw [← hn, Ordinal.add_sub_cancel_of_le h.le]⟩
  exact ⟨j, hj, inf_le_right.trans (ulmSubgroup_antitone p hj), ulmLength.at_ulmLength p hA⟩

/-- **The finite sum** (proof of Proposition `prop:dim-p-sum`, second case): if
`P_{β+j} = 0`, then `dim P_β = ∑_{i<j} f_{β+i}(A)`. -/
@[paper_claim "prop:dim-p-sum/c06"]
theorem rank_pSocleAt_eq_finite_sum (β : Ordinal.{0}) (j : ℕ)
    (hj : pSocleAt p (β + j) (G := A) = ⊥) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) =
      ∑ i ∈ Finset.range j, ulmInvariant p (β + i) (G := A) := by
  have : Subsingleton (pSocleAt p (β + j) (G := A)) :=
    ⟨fun x y => Subtype.ext (by
      rw [AddSubgroup.mem_bot.1 (hj.le x.2), AddSubgroup.mem_bot.1 (hj.le y.2)])⟩
  rw [rank_pSocleAt_eq_sum_add p β j, rank_subsingleton', add_zero]

/-! #### Auxiliary: sums of cardinals over intervals of ordinals -/

section SumAux

omit hp in
lemma sum_eq_mk_sigma_out {ι : Type*} (F : ι → Cardinal.{u}) :
    #(Σ i, (F i).out) = Cardinal.sum F := by
  rw [Cardinal.mk_sigma]
  simp only [Cardinal.mk_out]

omit hp in
/-- Splitting off the first term: `∑_{β ≤ γ < l} F γ = F β + ∑_{β+1 ≤ γ < l} F γ` for `β < l`. -/
lemma sum_Ico_eq_add (F : Ordinal.{0} → Cardinal.{u}) {β l : Ordinal.{0}} (h : β < l) :
    Cardinal.sum (fun γ : Set.Ico β l => F γ) =
      Cardinal.lift.{1} (F β) + Cardinal.sum (fun γ : Set.Ico (Order.succ β) l => F γ) := by
  classical
  let e : Unit ⊕ Set.Ico (Order.succ β) l ≃ Set.Ico β l :=
    { toFun := fun x => match x with
        | .inl _ => ⟨β, le_rfl, h⟩
        | .inr γ => ⟨γ, (Order.le_succ β).trans γ.2.1, γ.2.2⟩
      invFun := fun γ => if hγ : (γ : Ordinal.{0}) = β then .inl () else
        .inr ⟨γ, Order.succ_le_of_lt (lt_of_le_of_ne γ.2.1 (Ne.symm hγ)), γ.2.2⟩
      left_inv := by
        rintro (_ | γ)
        · simp
        · have : (γ : Ordinal.{0}) ≠ β := ((Order.lt_succ β).trans_le γ.2.1).ne'
          simp [this]
      right_inv := by
        rintro ⟨γ, h1, h2⟩
        by_cases hγ : γ = β
        · subst hγ; simp
        · simp [hγ] }
  rw [← sum_eq_mk_sigma_out, ← sum_eq_mk_sigma_out,
    ← Cardinal.mk_congr (Equiv.sigmaCongrLeft (β := fun γ : Set.Ico β l => (F γ).out) e),
    Cardinal.mk_congr (Equiv.sumSigmaDistrib _), Cardinal.mk_sum,
    Cardinal.mk_congr (Equiv.uniqueSigma _)]
  change Cardinal.lift.{max 1 u, u} #(F β).out +
      Cardinal.lift.{u, max 1 u} #(Σ γ : Set.Ico (Order.succ β) l, (F γ).out) = _
  rw [Cardinal.mk_out, Cardinal.lift_umax.{u, 1}, Cardinal.lift_id'.{u, 1}]

omit hp in
/-- An empty interval has sum `0`. -/
lemma sum_Ico_eq_zero_of_le (F : Ordinal.{0} → Cardinal.{u}) {β l : Ordinal.{0}} (h : l ≤ β) :
    Cardinal.sum (fun γ : Set.Ico β l => F γ) = 0 := by
  have : IsEmpty (Set.Ico β l) := ⟨fun γ => absurd (γ.2.1.trans_lt γ.2.2) (not_lt.2 h)⟩
  rw [← sum_eq_mk_sigma_out, Cardinal.mk_eq_zero]

omit hp in
/-- **Reindexing a finite sum.** If `F` vanishes from `l` on and `l ≤ β + j`, then
`∑_{i<j} F(β + i) = ∑_{β ≤ γ < l} F γ`. -/
lemma lift_sum_range_eq_sum_Ico (F : Ordinal.{0} → Cardinal.{u}) (l : Ordinal.{0})
    (hF : ∀ γ, l ≤ γ → F γ = 0) (j : ℕ) (β : Ordinal.{0}) (hj : l ≤ β + j) :
    Cardinal.lift.{1} (∑ i ∈ Finset.range j, F (β + i)) =
      Cardinal.sum (fun γ : Set.Ico β l => F γ) := by
  induction j generalizing β with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hj
    rw [Finset.range_zero, Finset.sum_empty, Cardinal.lift_zero, sum_Ico_eq_zero_of_le F hj]
  | succ j ih =>
    rcases lt_or_ge β l with hβ | hβ
    · have hsucc : ∀ i : ℕ, β + ((i + 1 : ℕ) : Ordinal.{0}) = Order.succ β + i := fun i => by
        rw [show ((i + 1 : ℕ) : Ordinal.{0}) = 1 + (i : Ordinal.{0}) by
          rw [add_comm i 1, Nat.cast_add, Nat.cast_one], ← add_assoc, Order.succ_eq_add_one]
      have hj' : l ≤ Order.succ β + j := by rwa [← hsucc]
      rw [Finset.sum_range_succ', sum_Ico_eq_add F hβ, ← ih (Order.succ β) hj',
        Nat.cast_zero, add_zero, Cardinal.lift_add, add_comm]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by rw [hsucc]
    · rw [sum_Ico_eq_zero_of_le F hβ, Finset.sum_eq_zero fun i _ => hF _ (hβ.trans le_self_add),
        Cardinal.lift_zero]

omit hp in
/-- `ℵ₀ ≤ ∑_{β ≤ γ < l} F γ` when `β + ω ≤ l` and infinitely many `F(β + i)` are nonzero. -/
lemma aleph0_le_sum_Ico (F : Ordinal.{0} → Cardinal.{u}) {β l : Ordinal.{0}}
    (hl : β + ω ≤ l) (hinf : Set.Infinite {i : ℕ | F (β + i) ≠ 0}) :
    ℵ₀ ≤ Cardinal.sum (fun γ : Set.Ico β l => F γ) := by
  classical
  set T := {i : ℕ | F (β + i) ≠ 0}
  have hne : ∀ i : T, Nonempty (F (β + (i : ℕ))).out := fun i =>
    Cardinal.mk_ne_zero_iff.1 (by rw [Cardinal.mk_out]; exact i.2)
  let φ : T → Σ γ : Set.Ico β l, (F γ).out := fun i =>
    ⟨⟨β + (i : ℕ), le_self_add,
      ((add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 i)).trans_le hl⟩,
      Classical.choice (hne i)⟩
  have hφ : Function.Injective φ := by
    intro i i' hii'
    have h1 := congrArg (fun x => ((x.1 : Set.Ico β l) : Ordinal.{0})) hii'
    simp only [φ, add_right_inj, Nat.cast_inj] at h1
    exact Subtype.ext h1
  have hT : ℵ₀ ≤ #T := Cardinal.infinite_iff.1 hinf.to_subtype
  rw [← sum_eq_mk_sigma_out]
  calc ℵ₀ ≤ Cardinal.lift.{max 1 u} #T := Cardinal.aleph0_le_lift.2 hT
    _ ≤ Cardinal.lift.{0} #(Σ γ : Set.Ico β l, (F γ).out) :=
      Cardinal.lift_mk_le_lift_mk_of_injective hφ
    _ = #(Σ γ : Set.Ico β l, (F γ).out) := Cardinal.lift_uzero _

omit hp in
/-- `∑_{β ≤ γ < l} F γ ≤ ℵ₀` when there are at most `ℵ₀` indices and each term is at most `ℵ₀`. -/
lemma sum_Ico_le_aleph0 (F : Ordinal.{0} → Cardinal.{u}) {β l : Ordinal.{0}}
    (hι : #(Set.Ico β l) ≤ ℵ₀) (hF : ∀ γ, F γ ≤ ℵ₀) :
    Cardinal.sum (fun γ : Set.Ico β l => F γ) ≤ ℵ₀ := by
  refine (Cardinal.sum_le_lift_mk_mul_iSup_lift _).trans ?_
  rw [← Cardinal.aleph0_mul_aleph0]
  exact mul_le_mul' (Cardinal.lift_le_aleph0.2 hι)
    (ciSup_le' fun γ => Cardinal.lift_le_aleph0.2 (hF γ))

end SumAux

/-- In a countable reduced `p`-group of length `λ`, there are at most `ℵ₀` ordinals `γ < λ`:
each has an element of height exactly `γ` (otherwise `A_γ = A_{γ+1}` and then `A_γ = 0`). -/
lemma mk_Ico_le_aleph0 [Countable A] (hA : IsReducedPGroup p A) (β : Ordinal.{0}) :
    #(Set.Ico β (ulmLength p hA)) ≤ ℵ₀ := by
  classical
  have hex : ∀ γ : Set.Ico β (ulmLength p hA), ∃ x : A,
      x ∈ ulmSubgroup p (γ : Ordinal.{0}) ∧ x ∉ ulmSubgroup p (Order.succ (γ : Ordinal.{0})) := by
    intro γ
    by_contra hcon
    push Not at hcon
    have heq : ulmSubgroup p (Order.succ (γ : Ordinal.{0})) (G := A) = ulmSubgroup p γ :=
      le_antisymm (ulmSubgroup_antitone p (Order.le_succ _)) hcon
    have hle : ulmLength p hA ≤ γ := csInf_le' (ulmSubgroup_eq_bot_of_succ_eq p hA _ heq)
    exact absurd γ.2.2 (not_lt.2 hle)
  choose x hx using hex
  have hinj : Function.Injective x := by
    intro γ γ' h
    have h1 := ulmHeight_eq_of_mem_not_mem_succ p _ _ (hx γ).1 (hx γ).2
    have h2 := ulmHeight_eq_of_mem_not_mem_succ p _ _ (hx γ').1 (hx γ').2
    rw [h] at h1
    exact Subtype.ext (WithTop.coe_injective (h1.symm.trans h2))
  exact Cardinal.lift_le_aleph0.1 ((Cardinal.lift_mk_le_lift_mk_of_injective hinj).trans
    (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0))

/-- In a countable group, every Ulm invariant is at most `ℵ₀`. -/
lemma ulmInvariant_le_aleph0 [Countable A] (γ : Ordinal.{0}) :
    ulmInvariant p γ (G := A) ≤ ℵ₀ :=
  (rank_le_card (ZMod p) _).trans ((Cardinal.mk_le_of_surjective
    (ulmDenSubmodule p γ (G := A)).mkQ_surjective).trans Cardinal.mk_le_aleph0)

/-- **The sum in a long tail is `ℵ₀`** (proof of Proposition `prop:dim-p-sum`, first case): if
`A` is countable, reduced, of length `λ`, and `β + ω ≤ λ`, then infinitely many `f_{β+i}(A)`,
`i < ω`, are nonzero, so `∑_{β ≤ γ < λ} f_γ(A) = ℵ₀`. The lower bound uses the necessity half of
Zippin's condition (b) (`infinite_ulmInvariant_ne_zero`); the upper bound uses that there are at
most `ℵ₀` heights below `λ` and that each term is at most `ℵ₀`, which the paper leaves implicit. -/
@[paper_claim "prop:dim-p-sum/c02"]
theorem sum_ulmInvariant_eq_aleph0 [Countable A] (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hlong : β + ω ≤ ulmLength p hA) :
    Set.Infinite {i : ℕ | ulmInvariant p (β + i) (G := A) ≠ 0} ∧
      Cardinal.sum (fun γ : Set.Ico β (ulmLength p hA) => ulmInvariant p (γ : Ordinal.{0}) (G := A))
        = ℵ₀ :=
  ⟨infinite_ulmInvariant_ne_zero p hA β hlong,
    le_antisymm (sum_Ico_le_aleph0 _ (mk_Ico_le_aleph0 p hA β) (ulmInvariant_le_aleph0 p))
      (aleph0_le_sum_Ico _ hlong (infinite_ulmInvariant_ne_zero p hA β hlong))⟩

/-- **The first case of Proposition `prop:dim-p-sum`: `dim P_β` is `ℵ₀`.** If `A` is countable,
reduced, of length `λ`, and `β + ω ≤ λ`, then `dim P_β = ℵ₀`. As in the paper: for every `j`,
`dim P_β ≥ ∑_{i<j} f_{β+i}(A)` (`rank_pSocleAt_ge_finite_sum`), and infinitely many of these
terms are nonzero (`infinite_ulmInvariant_ne_zero`), so `dim P_β` is infinite; it is at most
`ℵ₀` since `A` is countable. -/
@[paper_claim "prop:dim-p-sum/c04"]
theorem rank_pSocleAt_eq_aleph0_of_finite_sums [Countable A] (hA : IsReducedPGroup p A)
    (β : Ordinal.{0}) (hlong : β + ω ≤ ulmLength p hA) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) = ℵ₀ := by
  classical
  refine le_antisymm ((rank_le_card (ZMod p) _).trans Cardinal.mk_le_aleph0) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
  obtain ⟨S, hS, hcard⟩ :=
    (infinite_ulmInvariant_ne_zero p hA β hlong).exists_subset_card_eq (n + 1)
  have h1 : ((n + 1 : ℕ) : Cardinal) ≤ ∑ i ∈ S, ulmInvariant p (β + i) (G := A) := by
    have := Finset.card_nsmul_le_sum S (fun i => ulmInvariant p (β + i) (G := A)) 1
      fun i hi => Cardinal.one_le_iff_ne_zero.2 (hS hi)
    rwa [nsmul_one, hcard] at this
  have h2 : ∑ i ∈ S, ulmInvariant p (β + i) (G := A) ≤
      ∑ i ∈ Finset.range (S.sup id + 1), ulmInvariant p (β + i) (G := A) :=
    Finset.sum_le_sum_of_subset (Finset.subset_range_sup_succ S)
  have h3 := (rank_pSocleAt_ge_finite_sum p (A := A) β (S.sup id + 1)).2
  have h4 := (h1.trans h2).trans h3
  rw [hn, Nat.cast_le] at h4
  omega

/-- **Reindexing the finite sum** (proof of Proposition `prop:dim-p-sum`, second case): if
`λ ≤ β + j`, then `∑_{i<j} f_{β+i}(A) = ∑_{β ≤ γ < λ} f_γ(A)`, since `f_{β+i}(A) = 0` when
`β + i ≥ λ` (`ulmInvariant_eq_zero_of_ulmLength_le`). The finite sum is lifted to the universe
of the transfinite one. -/
@[paper_claim "prop:dim-p-sum/c07"]
theorem finite_sum_eq_sum_Ico (hA : IsReducedPGroup p A) (β : Ordinal.{0}) (j : ℕ)
    (hj : ulmLength p hA ≤ β + j) :
    Cardinal.lift.{1} (∑ i ∈ Finset.range j, ulmInvariant p (β + i) (G := A)) =
      Cardinal.sum (fun γ : Set.Ico β (ulmLength p hA) =>
        ulmInvariant p (γ : Ordinal.{0}) (G := A)) :=
  lift_sum_range_eq_sum_Ico (fun γ => ulmInvariant p γ (G := A)) _
    (fun γ hγ => ulmInvariant_eq_zero_of_ulmLength_le p hA γ hγ) j β hj

/-- **Proposition `prop:dim-p-sum`.** Let `A` be a countable reduced `p`-group of length `λ`.
Then for every `β`, `dim P_β = ∑_{β ≤ γ < λ} f_γ(A)` (both sides lifted to a common universe).
If `β + ω ≤ λ`, both sides are `ℵ₀` (`rank_pSocleAt_eq_aleph0_of_finite_sums`,
`sum_ulmInvariant_eq_aleph0`);
otherwise `P_{β+j} = 0` for some `j < ω` and the finite telescoping applies
(`exists_nat_pSocleAt_eq_bot`, `rank_pSocleAt_eq_finite_sum`, `finite_sum_eq_sum_Ico`). -/
@[paper_claim "prop:dim-p-sum/c01"]
theorem rank_pSocleAt_eq_sum_ulmInvariant [Countable A] (hA : IsReducedPGroup p A)
    (β : Ordinal.{0}) :
    Cardinal.lift.{1} (Module.rank (ZMod p) (pSocleAt p β (G := A))) =
      Cardinal.sum (fun γ : Set.Ico β (ulmLength p hA) =>
        ulmInvariant p (γ : Ordinal.{0}) (G := A)) := by
  rcases le_or_gt (β + ω) (ulmLength p hA) with hlong | hshort
  · rw [rank_pSocleAt_eq_aleph0_of_finite_sums p hA β hlong,
      (sum_ulmInvariant_eq_aleph0 p hA β hlong).2,
      Cardinal.lift_aleph0]
  · obtain ⟨j, hj, hle, hbot⟩ := exists_nat_pSocleAt_eq_bot p hA β hshort
    rw [rank_pSocleAt_eq_finite_sum p β j (le_bot_iff.1 (hbot ▸ hle)),
      finite_sum_eq_sum_Ico p hA β j hj]

omit hp in
lemma sum_Ico_mono (F : Ordinal.{0} → Cardinal.{u}) {β l l' : Ordinal.{0}} (h : l ≤ l') :
    Cardinal.sum (fun γ : Set.Ico β l => F γ) ≤ Cardinal.sum (fun γ : Set.Ico β l' => F γ) := by
  rw [← sum_eq_mk_sigma_out, ← sum_eq_mk_sigma_out]
  exact Cardinal.mk_le_of_injective
    (f := Sigma.map (Set.inclusion (Set.Ico_subset_Ico_right h)) fun _ x => x)
    ((Set.inclusion_injective _).sigma_map fun _ => Function.injective_id)

/-- **The sum formula gives `ℵ₀`** (proof of Proposition `prop:inf-room`): if `β + ω ≤ λ`, then
`dim P_β = ∑_{β ≤ γ < λ} f_γ(A) ≥ ∑_{β ≤ γ < β + ω} f_γ(A) = ℵ₀`. -/
@[paper_claim "prop:inf-room/c03"]
theorem rank_pSocleAt_ge_block_sum [Countable A] (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hlong : β + ω ≤ ulmLength p hA) :
    Cardinal.lift.{1} (Module.rank (ZMod p) (pSocleAt p β (G := A))) =
        Cardinal.sum (fun γ : Set.Ico β (ulmLength p hA) =>
          ulmInvariant p (γ : Ordinal.{0}) (G := A)) ∧
      Cardinal.sum (fun γ : Set.Ico β (β + ω) => ulmInvariant p (γ : Ordinal.{0}) (G := A)) ≤
        Cardinal.sum (fun γ : Set.Ico β (ulmLength p hA) =>
          ulmInvariant p (γ : Ordinal.{0}) (G := A)) ∧
      Cardinal.sum (fun γ : Set.Ico β (β + ω) => ulmInvariant p (γ : Ordinal.{0}) (G := A)) =
        ℵ₀ := by
  refine ⟨rank_pSocleAt_eq_sum_ulmInvariant p hA β, sum_Ico_mono _ hlong,
    le_antisymm (sum_Ico_le_aleph0 _ ?_ (ulmInvariant_le_aleph0 p))
      (aleph0_le_sum_Ico _ le_rfl (infinite_ulmInvariant_ne_zero p hA β hlong))⟩
  exact (Cardinal.mk_le_mk_of_subset (Set.Ico_subset_Ico_right hlong)).trans
    (mk_Ico_le_aleph0 p hA β)

/-- **Proposition `prop:inf-room`.** Let `A` be a countable reduced `p`-group of length `λ` and
`β + ω ≤ λ`. Then `dim P_β = ℵ₀`. As in the paper: by the sum formula,
`dim P_β = ∑_{β ≤ γ < λ} f_γ(A) ≥ ∑_{β ≤ γ < β+ω} f_γ(A) = ℵ₀`, the last by Zippin's (b)
(`rank_pSocleAt_ge_block_sum`); and `dim P_β ≤ ℵ₀` since `A` is countable. -/
@[paper_claim "prop:inf-room/c01"]
theorem rank_pSocleAt_eq_aleph0 [Countable A] (hA : IsReducedPGroup p A) (β : Ordinal.{0})
    (hlong : β + ω ≤ ulmLength p hA) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) = ℵ₀ := by
  obtain ⟨heq, hle, hblock⟩ := rank_pSocleAt_ge_block_sum p hA β hlong
  refine le_antisymm ((rank_le_card (ZMod p) _).trans Cardinal.mk_le_aleph0) ?_
  have h : ℵ₀ ≤ Cardinal.lift.{1} (Module.rank (ZMod p) (pSocleAt p β (G := A))) := by
    rw [heq, ← hblock]; exact hle
  exact Cardinal.aleph0_le_lift.1 h

/-- **A long tail leaves infinite room.** Let `A` be a countable reduced `p`-group of length
`λ`, and `β + ω ≤ λ`. Then the room of every finite subgroup `E` at `β` has dimension `ℵ₀`; in
particular a finite subgroup cannot use it up. As the paper says, this is what Proposition
`prop:inf-room` gives: `P_β` has dimension `ℵ₀` (`rank_pSocleAt_eq_aleph0`), so it is infinite,
and the room of a finite subgroup of a countable group with infinite `P_β` has dimension `ℵ₀`
(`roomInvariant_eq_aleph0_of_infinite`). -/
@[paper_claim "def:room/c08"]
theorem roomInvariant_eq_aleph0_of_long [Countable A] (hA : IsReducedPGroup p A)
    (β : Ordinal.{0}) (hlong : β + ω ≤ ulmLength p hA) (E : AddSubgroup A)
    (hE : Set.Finite (E : Set A)) :
    roomInvariant p E β = ℵ₀ := by
  refine roomInvariant_eq_aleph0_of_infinite p E hE β fun hfin => ?_
  have : Finite (pSocleAt p β (G := A)) := hfin.to_subtype
  have : Module.Finite (ZMod p) (pSocleAt p β (G := A)) := Module.Finite.of_finite
  exact (Module.rank_lt_aleph0 (ZMod p) _).ne (rank_pSocleAt_eq_aleph0 p hA β hlong)

/-- **The upper bound in Proposition `prop:inf-room`.** Since `A` is countable,
`dim P_β ≤ ℵ₀`; so once `dim P_β ≥ ℵ₀`, `dim P_β = ℵ₀`. -/
@[paper_claim "prop:inf-room/c04"]
theorem rank_pSocleAt_le_aleph0 [Countable A] (β : Ordinal.{0}) :
    Module.rank (ZMod p) (pSocleAt p β (G := A)) ≤ ℵ₀ ∧
      (ℵ₀ ≤ Module.rank (ZMod p) (pSocleAt p β (G := A)) →
        Module.rank (ZMod p) (pSocleAt p β (G := A)) = ℵ₀) := by
  have hle : Module.rank (ZMod p) (pSocleAt p β (G := A)) ≤ ℵ₀ :=
    (rank_le_card (ZMod p) _).trans Cardinal.mk_le_aleph0
  exact ⟨hle, fun h => le_antisymm hle h⟩

/-- **The necessity half of Zippin's theorem.** This is a variant of `thm:zippin` and is not
tagged: the paper's theorem is an equivalence, and its other half (every admissible sequence is
realized by a group) needs a construction that is not formalized. For a countable reduced
`p`-group `A` of length `λ`: (a) `λ = ω·α + k` with `k < ω`, and `λ` is countable; (b) every Ulm
invariant is at most `ℵ₀`, and whenever `β + ω ≤ λ` infinitely many of `f_{β+j}(A)`, `j < ω`,
are nonzero; (c) if `λ = ω·α + k` with `k > 0`, then `f_{ω·α+k-1}(A) ≠ 0`. -/
theorem zippin_necessary [Countable A] (hA : IsReducedPGroup p A) :
    (∃ (α : Ordinal.{0}) (k : ℕ), ulmLength p hA = ω * α + k) ∧
      #(Set.Iio (ulmLength p hA)) ≤ ℵ₀ ∧
      (∀ σ : Ordinal.{0}, ulmInvariant p σ (G := A) ≤ ℵ₀) ∧
      (∀ β : Ordinal.{0}, β + ω ≤ ulmLength p hA →
        Set.Infinite {j : ℕ | ulmInvariant p (β + j) (G := A) ≠ 0}) ∧
      (∀ (α : Ordinal.{0}) (k : ℕ), 0 < k → ulmLength p hA = ω * α + k →
        ulmInvariant p (ω * α + (k - 1 : ℕ)) (G := A) ≠ 0) := by
  refine ⟨?_, ?_, ulmInvariant_le_aleph0 p, infinite_ulmInvariant_ne_zero p hA,
    fun α k hk hlen => ulmInvariant_ne_zero_at_last p hA α k hk hlen⟩
  · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt (ulmLength p hA) Ordinal.omega0_ne_zero)
    exact ⟨ulmLength p hA / ω, k, by rw [← hk, Ordinal.div_add_mod]⟩
  · have hIio : Set.Iio (ulmLength p hA) = Set.Ico 0 (ulmLength p hA) := by
      ext γ; simp
    rw [hIio]
    exact mk_Ico_le_aleph0 p hA 0

end DimSum

/-! ### The jump space -/

section JumpSpace

variable {A : Type u} [AddCommGroup A]

omit hp in
/-- `x` **jumps** when its height jumps under multiplication by `p`: `h(p x) > h(x) + 1`.
This is the second case of Kaplansky's proof of Ulm's theorem, and Fuchs' gap. -/
@[paper_claim "prop:inf-room/c05"]
def Jumps (x : A) : Prop :=
  ulmHeight p x + 1 < ulmHeight p (p • x)

-- def:rootspace/c01: the jump space `S_β(A,E) = (pE ∩ A_{β+1}) / p(E ∩ A_β)` is the library's
-- `jumpSpace` (numerator `jumpNum`, denominator `jumpDen`); its dimension is `jumpInvariant`.
attribute [paper_claim "def:rootspace/c01"] jumpSpace jumpNum jumpDen jumpInvariant

-- def:rootspace/c02: the jump space is a `ℤ/p`-vector space; this is the library's instance
-- `jumpSpace_module`, which rests on `p` killing every class (`def:rootspace/c05` below).
attribute [paper_claim "def:rootspace/c02"] jumpSpace_module

omit hp in
/-- **The denominator lies in the numerator, elementwise:** `p(E ∩ A_β) ⊆ pE ∩ A_{β+1}`, since
`z ∈ E ∩ A_β` gives `p z ∈ pE` and `p z ∈ p A_β = A_{β+1}`. -/
@[paper_claim "def:rootspace/c03"]
theorem jumpDen_le_jumpNum_of_mem (E : AddSubgroup A) (β : Ordinal.{0}) :
    (∀ z ∈ E ⊓ ulmSubgroup p β,
      p • z ∈ pImage p E ∧ p • z ∈ ulmSubgroup p (Order.succ β)) ∧
    jumpDen p E β ≤ jumpNum p E β :=
  ⟨fun z hz => ⟨⟨z, hz.1, rfl⟩, (mem_ulmSubgroup_succ_iff p β _).2 ⟨z, hz.2, rfl⟩⟩,
    jumpDen_le_jumpNum p E β⟩

omit hp in
/-- **The denominator of the jump space is a subgroup of its numerator:**
`p(E ∩ A_β) ≤ pE ∩ A_{β+1}` (`jumpDen_le_jumpNum`). -/
@[paper_claim "def:rootspace/c04"]
theorem jumpDen_le_jumpNum' (E : AddSubgroup A) (β : Ordinal.{0}) :
    jumpDen p E β ≤ jumpNum p E β :=
  jumpDen_le_jumpNum p E β

omit hp in
/-- **`p` kills the jump space:** `p` times any class of `S_β(A,E)` is zero. An element `c` of
the numerator lies in `pE ⊆ E` and in `A_{β+1} ⊆ A_β`, so `p c ∈ p(E ∩ A_β)`
(`smul_mem_jumpDen`). -/
@[paper_claim "def:rootspace/c05"]
theorem p_smul_jumpSpace (E : AddSubgroup A) (β : Ordinal.{0}) (q : jumpSpace p E β) :
    p • q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H c =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change ((p • c : jumpNum p E β) : A) ∈ jumpDen p E β
    rw [AddSubgroup.coe_nsmul]
    exact smul_mem_jumpDen p E β c.2

omit hp in
/-- **Nonzero classes of the jump space.** The class of `y ∈ pE ∩ A_{β+1}` in `S_β(A,E)` is
nonzero exactly when `y` (which lies in `pE` and has height at least `β + 1`) has no `p`-th
root of height at least `β` inside `E`. -/
@[paper_claim "def:rootspace/c07"]
theorem jumpSpace_mk_ne_zero_iff (E : AddSubgroup A) (β : Ordinal.{0}) (c : jumpNum p E β) :
    (QuotientAddGroup.mk c : jumpSpace p E β) ≠ 0 ↔
      (c : A) ∈ pImage p E ∧ (c : A) ∈ ulmSubgroup p (Order.succ β) ∧
        ¬ ∃ z ∈ E, z ∈ ulmSubgroup p β ∧ p • z = c := by
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun h => ⟨c.2.1, c.2.2, fun ⟨z, hzE, hzβ, hz⟩ => h ⟨z, ⟨hzE, hzβ⟩, hz⟩⟩,
    fun ⟨_, _, h⟩ ⟨z, hz, hzc⟩ => h ⟨z, hz.1, hz.2, hzc⟩⟩

/-- **Roots of a nonzero class jump.** If the class of `y ∈ pE ∩ A_{β+1}` in `S_β(A,E)` is
nonzero and `e ∈ E` is a root of `y` (`p e = y`), then `h(p e) ≥ β + 1 > h(e) + 1`; so `e`
jumps. The root `e` cannot have height at least `β`, by `jumpSpace_mk_ne_zero_iff`. -/
@[paper_claim "def:rootspace/c08"]
theorem root_jumps (E : AddSubgroup A) (β : Ordinal.{0}) (c : jumpNum p E β)
    (hc : (QuotientAddGroup.mk c : jumpSpace p E β) ≠ 0) {e : A} (he : e ∈ E)
    (hpe : p • e = c) :
    ((Order.succ β : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (p • e) ∧
      ulmHeight p e + 1 < ((Order.succ β : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      Jumps p e := by
  have heβ : e ∉ ulmSubgroup p β := fun h =>
    ((jumpSpace_mk_ne_zero_iff p E β c).1 hc).2.2 ⟨e, he, h, hpe⟩
  have hlt : ulmHeight p e < (β : WithTop Ordinal.{0}) :=
    lt_of_not_ge fun h => heβ ((mem_ulmSubgroup_iff_le_ulmHeight p e β).2 h)
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hδ, WithTop.coe_lt_coe] at hlt
  have h1 : ulmHeight p e + 1 < ((Order.succ β : Ordinal.{0}) : WithTop Ordinal.{0}) := by
    rw [← hδ, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe, ← Order.succ_eq_add_one]
    exact Order.succ_lt_succ hlt
  have h2 : ((Order.succ β : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (p • e) := by
    rw [hpe]
    exact coe_le_ulmHeight_of_mem p _ _ c.2.2
  exact ⟨h2, h1, h1.trans_le h2⟩

end JumpSpace

/-! ### Height conditions on a map -/

section HeightConditions

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

variable {E : AddSubgroup A} {F : AddSubgroup B}

/-! The paper's height conditions in min form are owned by `RAPs.Paper.HillInvariants`
(`HillInvariants.HeightNondecreasingBelow`, `HillInvariants.HeightPreservingBelow`, with
Proposition `prop:height-forms` as `HillInvariants.heightForms`). The three lemmas below only
restate the pointwise consequences used in this file. -/

omit hp in
/-- Height preserving below `λ` implies height nondecreasing below `λ`. -/
lemma nondecreasingBelow_of_preservingBelow {g : F ≃+ E} {l : Ordinal.{0}}
    (hg : HillInvariants.HeightPreservingBelow p g l) :
    HillInvariants.HeightNondecreasingBelow p g l :=
  fun x => (hg x).le

/-- A map that is height nondecreasing below `λ` sends `F ∩ B_γ` into `A_γ` for `γ ≤ λ`
(Proposition `prop:height-forms`(1), `HillInvariants.heightNondecreasingBelow_iff`). -/
lemma mem_of_nondecreasingBelow {g : F ≃+ E} {l : Ordinal.{0}}
    (hg : HillInvariants.HeightNondecreasingBelow p g l) {γ : Ordinal.{0}} (hγ : γ ≤ l)
    (x : F) (hx : (x : B) ∈ ulmSubgroup p γ) : (g x : A) ∈ ulmSubgroup p γ :=
  ((HillInvariants.heightNondecreasingBelow_iff p g l).1 hg γ hγ ⟨x, hx, rfl⟩).2

/-- A map that is height preserving below `λ` reflects membership in `A_γ` for `γ ≤ λ`
(Proposition `prop:height-forms`(2), `HillInvariants.heightPreservingBelow_iff`). -/
lemma mem_of_preservingBelow {g : F ≃+ E} {l : Ordinal.{0}}
    (hg : HillInvariants.HeightPreservingBelow p g l) {γ : Ordinal.{0}} (hγ : γ ≤ l) (x : F)
    (hx : (g x : A) ∈ ulmSubgroup p γ) : (x : B) ∈ ulmSubgroup p γ := by
  obtain ⟨x', hx', h⟩ :=
    ((HillInvariants.heightPreservingBelow_iff p g l).1 hg γ hγ).symm.subset ⟨(g x).2, hx⟩
  rwa [g.injective (Subtype.ext h)] at hx'

end HeightConditions

/-! ### The jump map -/

section JumpMap

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {E : AddSubgroup A} {F : AddSubgroup B}

/-- An isomorphism `g : F → E` that is height nondecreasing below `β + 1` is height
nondecreasing at every `γ ≤ β + 1` in the sense of the library (`IsHeightFloorAt`). -/
lemma floorAt_of_below (g : F ≃+ E) {β γ : Ordinal.{0}}
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (hγ : γ ≤ Order.succ β) : IsHeightFloorAt p g.toAddMonoidHom γ :=
  fun x hx => mem_of_nondecreasingBelow p hg hγ x hx

/-- **The jump map** `ḡ_β : S_β(B,F) → S_β(A,E)`, `[x] ↦ [g x]`, of an isomorphism `g : F → E`
that is height nondecreasing below `β + 1`. It is the library's `jumpLinearMap`, which only
needs the height floors at `β` and `β + 1`. -/
@[paper_claim "def:inducedmap/c01"]
noncomputable def jumpMapOf (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β)) :
    jumpSpace p F β →ₗ[ZMod p] jumpSpace p E β :=
  jumpLinearMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl)
    (floorAt_of_below p g hg (Order.le_succ β))

/-- **The rule of the jump map:** `ḡ_β([x]) = [g(x)]`. -/
@[paper_claim "def:inducedmap/c01"]
theorem jumpMapOf_mk (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (c : jumpNum p F β) :
    ∃ c' : jumpNum p E β, (c' : A) = g ⟨c, jumpNum_le_self p F β c.2⟩ ∧
      jumpMapOf p g β hg (QuotientAddGroup.mk c) = QuotientAddGroup.mk c' :=
  ⟨jumpNumMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl) c, rfl, rfl⟩

/-- **The appeal to Proposition `prop:height-forms`(1):** if `g` is height nondecreasing below
`β + 1`, then `g(F ∩ B_δ) ⊆ E ∩ A_δ` for every `δ ≤ β + 1`. -/
@[paper_claim "def:inducedmap/c03"]
theorem map_inf_ulmSubgroup_le (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    {δ : Ordinal.{0}} (hδ : δ ≤ Order.succ β) (x : F) (hx : (x : B) ∈ ulmSubgroup p δ) :
    (g x : A) ∈ E ⊓ ulmSubgroup p δ :=
  ⟨(g x).2, mem_of_nondecreasingBelow p hg hδ x hx⟩

/-- **The numerator goes to the numerator:** for `x ∈ pF ∩ B_{β+1}`, `g(x) ∈ pE ∩ A_{β+1}`. -/
@[paper_claim "def:inducedmap/c04"]
theorem map_mem_jumpNum (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (x : F) (hx : (x : B) ∈ jumpNum p F β) : (g x : A) ∈ jumpNum p E β := by
  obtain ⟨⟨y, hyF, hyx⟩, hxs⟩ := hx
  refine ⟨⟨g ⟨y, hyF⟩, (g ⟨y, hyF⟩).2, ?_⟩, (map_inf_ulmSubgroup_le p g β hg le_rfl x hxs).2⟩
  have hx' : x = p • (⟨y, hyF⟩ : F) := Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hyx.symm)
  rw [hx', map_nsmul, AddSubgroup.coe_nsmul]

omit hp in
/-- **Two representatives of one class differ by `p` times an element of `F ∩ B_β`:** if
`[x] = [x']` in `S_β(B,F)`, then `x - x' = p z` for some `z ∈ F ∩ B_β`. -/
@[paper_claim "def:inducedmap/c05"]
theorem sub_eq_p_smul_of_mk_eq (β : Ordinal.{0}) (x x' : jumpNum p F β)
    (h : (QuotientAddGroup.mk x : jumpSpace p F β) = QuotientAddGroup.mk x') :
    ∃ z ∈ F, z ∈ ulmSubgroup p β ∧ (x : B) - x' = p • z := by
  obtain ⟨y, hy, hyx⟩ := QuotientAddGroup.eq.1 h
  refine ⟨-y, F.neg_mem hy.1, (ulmSubgroup p β).neg_mem hy.2, ?_⟩
  rw [smul_neg, hyx, map_add, map_neg, AddSubgroup.coe_subtype]
  abel

omit hp in
/-- **`g` commutes with `p`:** if `x - x' = p z` in `F`, then `g(x) - g(x') = g(p z) = p g(z)`,
since `g` is a homomorphism. -/
@[paper_claim "def:inducedmap/c06"]
theorem map_sub_eq_p_smul (g : F ≃+ E) (x x' z : F) (h : (x : B) - x' = p • (z : B)) :
    (g x : A) - g x' = p • (g z : A) := by
  have hz : x - x' = p • z :=
    Subtype.ext (by rw [AddSubgroup.coe_sub, AddSubgroup.coe_nsmul]; exact h)
  rw [← AddSubgroup.coe_sub, ← map_sub, hz, map_nsmul, AddSubgroup.coe_nsmul]

/-- **`g` keeps `F ∩ B_β` in `E ∩ A_β`:** for `z ∈ F ∩ B_β`, `g(z) ∈ E ∩ A_β`, because `g`
is height nondecreasing (at `β ≤ β + 1`). -/
@[paper_claim "def:inducedmap/c07"]
theorem map_mem_inf_ulmSubgroup (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (z : F) (hz : (z : B) ∈ ulmSubgroup p β) : (g z : A) ∈ E ⊓ ulmSubgroup p β :=
  map_inf_ulmSubgroup_le p g β hg (Order.le_succ β) z hz

/-- **The jump map is well defined.** If `[x] = [x']` in `S_β(B,F)`, then
`g(x) - g(x') = p g(z) ∈ p(E ∩ A_β)`, so `[g(x)] = [g(x')]` in `S_β(A,E)`. -/
@[paper_claim "def:inducedmap/c08"]
theorem jumpMap_well_defined (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (x x' : jumpNum p F β)
    (h : (QuotientAddGroup.mk x : jumpSpace p F β) = QuotientAddGroup.mk x') :
    (g ⟨x, jumpNum_le_self p F β x.2⟩ : A) - g ⟨x', jumpNum_le_self p F β x'.2⟩ ∈
        jumpDen p E β ∧
      (QuotientAddGroup.mk (jumpNumMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl) x) :
          jumpSpace p E β) =
        QuotientAddGroup.mk
          (jumpNumMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl) x') := by
  obtain ⟨z, hzF, hzβ, hxz⟩ := sub_eq_p_smul_of_mk_eq p β x x' h
  have hmem : (g ⟨x, jumpNum_le_self p F β x.2⟩ : A) - g ⟨x', jumpNum_le_self p F β x'.2⟩ ∈
      jumpDen p E β := by
    rw [map_sub_eq_p_smul p g _ _ ⟨z, hzF⟩ hxz]
    exact ⟨_, map_mem_inf_ulmSubgroup p g β hg ⟨z, hzF⟩ hzβ, rfl⟩
  refine ⟨hmem, QuotientAddGroup.eq.2 ?_⟩
  change -(g ⟨x, _⟩ : A) + g ⟨x', _⟩ ∈ jumpDen p E β
  rw [neg_add_eq_sub, ← neg_sub]
  exact (jumpDen p E β).neg_mem hmem

/-- **The jump map is `ℤ/p`-linear**, since `g` is a homomorphism. -/
@[paper_claim "def:inducedmap/c09"]
theorem jumpMap_isLinear (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β)) :
    IsLinearMap (ZMod p) (jumpMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl)
      (floorAt_of_below p g hg (Order.le_succ β))) :=
  (jumpMapOf p g β hg).isLinear

/-- **A nonzero class of the kernel.** If `[y]` is a nonzero class of `ker ḡ_β`, then `y` has no
`p`-th root of height at least `β` in `F`, while `g(y) = p e` for some `e ∈ E ∩ A_β`. -/
@[paper_claim "def:inducedmap/c11"]
theorem ker_class_roots (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (c : jumpNum p F β) (hc : (QuotientAddGroup.mk c : jumpSpace p F β) ≠ 0)
    (hker : jumpMapOf p g β hg (QuotientAddGroup.mk c) = 0) :
    (¬ ∃ z ∈ F, z ∈ ulmSubgroup p β ∧ p • z = (c : B)) ∧
      ∃ e ∈ E, e ∈ ulmSubgroup p β ∧ p • e = (g ⟨c, jumpNum_le_self p F β c.2⟩ : A) := by
  refine ⟨((jumpSpace_mk_ne_zero_iff p F β c).1 hc).2.2, ?_⟩
  obtain ⟨e, he, hpe⟩ := (QuotientAddGroup.eq_zero_iff _).1 hker
  exact ⟨e, he.1, he.2, hpe⟩

omit hp in
/-- **The image of a root is outside `E`.** Let `[y]` be a nonzero class of `S_β(B,F)` and let
`f : D → A` be an injective extension of `g` to a subgroup `D ⊇ F`. If `x ∈ D ∩ B_β` is a root of
`y`, then `x ∉ F` (`y` has no root of height at least `β` in `F`), so `f(x) ∉ E`: an element of
`E` is `g(z) = f(z)` for some `z ∈ F`. -/
@[paper_claim "def:inducedmap/c12"]
theorem extension_root_notMem (g : F ≃+ E) (β : Ordinal.{0}) (c : jumpNum p F β)
    (hc : (QuotientAddGroup.mk c : jumpSpace p F β) ≠ 0) (D : AddSubgroup B) (hFD : F ≤ D)
    (f : D →+ A) (hf : Function.Injective f) (hfg : ∀ z : F, f ⟨z, hFD z.2⟩ = g z)
    (x : D) (hxβ : (x : B) ∈ ulmSubgroup p β) (hpx : p • (x : B) = c) :
    f x ∉ E := by
  intro hxE
  set z : F := g.symm ⟨f x, hxE⟩
  have hz : f ⟨z, hFD z.2⟩ = f x := by rw [hfg z, g.apply_symm_apply]
  have hxz : (x : B) = z := congrArg Subtype.val (hf hz).symm
  exact ((jumpSpace_mk_ne_zero_iff p F β c).1 hc).2.2 ⟨z, z.2, hxz ▸ hxβ, hxz ▸ hpx⟩

omit hp in
/-- **The difference with the root in `E` is a fresh direction of the room.** If `w ∉ E` and
`e ∈ E` both have height at least `β` and `p w = p e`, then `w - e` is an element of `P_β` that is
not in `E`; so its class in `R_β(A,E)` is nonzero. -/
@[paper_claim "def:inducedmap/c13"]
theorem sub_mem_pSocleAt_notMem (E : AddSubgroup A) (β : Ordinal.{0}) {w e : A} (hw : w ∉ E)
    (hwβ : w ∈ ulmSubgroup p β) (he : e ∈ E) (heβ : e ∈ ulmSubgroup p β)
    (hpw : p • w = p • e) :
    w - e ∈ pSocleAt p β ∧ w - e ∉ E :=
  ⟨⟨by simp [smul_sub, hpw], (ulmSubgroup p β).sub_mem hwβ heβ⟩,
    fun h => hw (by simpa using E.add_mem h he)⟩

/-- **Lemma `lemma:g-bar-inj`.** If `g : F → E` is an isomorphism that is height preserving
below `β + 1`, then the jump map `ḡ_β` is injective. The library's
`jumpMap_injective_of_equiv_of_reflectsAt` only needs that `g` reflects `A_β`. -/
@[paper_claim "lemma:g-bar-inj/c01"]
theorem jumpMapOf_injective (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightPreservingBelow p g (Order.succ β)) :
    Function.Injective (jumpMapOf p g β (nondecreasingBelow_of_preservingBelow p hg)) :=
  jumpMap_injective_of_equiv_of_reflectsAt p g
    (floorAt_of_below p g (nondecreasingBelow_of_preservingBelow p hg) le_rfl)
    (floorAt_of_below p g (nondecreasingBelow_of_preservingBelow p hg) (Order.le_succ β))
    fun x hx => mem_of_preservingBelow p hg (Order.le_succ β) x hx

/-- **Height preserving maps have no jump kernel:** if `g` is height preserving below `β + 1`,
then `ker ḡ_β = 0` (by `lemma:g-bar-inj`). -/
@[paper_claim "def:inducedmap/c14"]
theorem jumpMapOf_ker_eq_bot (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightPreservingBelow p g (Order.succ β)) :
    LinearMap.ker (jumpMapOf p g β (nondecreasingBelow_of_preservingBelow p hg)) = ⊥ ∧
      Module.rank (ZMod p)
        (LinearMap.ker (jumpMapOf p g β (nondecreasingBelow_of_preservingBelow p hg))) = 0 := by
  have hker := LinearMap.ker_eq_bot.2 (jumpMapOf_injective p g β hg)
  exact ⟨hker, by rw [hker, rank_bot]⟩

/-- **A nonzero kernel gives a witness** (proof of `lemma:g-bar-inj`): if `ker ḡ_β ≠ 0`, there
is `z ∈ pF ∩ B_{β+1}` with `z ∉ p(F ∩ B_β)` and `g(z) ∈ p(E ∩ A_β)`. -/
@[paper_claim "lemma:g-bar-inj/c02"]
theorem exists_witness_of_ker_ne_zero (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightNondecreasingBelow p g (Order.succ β))
    (hker : ∃ q, q ≠ 0 ∧ jumpMapOf p g β hg q = 0) :
    ∃ z : jumpNum p F β, (z : B) ∉ jumpDen p F β ∧
      (g ⟨z, jumpNum_le_self p F β z.2⟩ : A) ∈ jumpDen p E β := by
  obtain ⟨q, hq, hgq⟩ := hker
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨z, fun h => hq ((QuotientAddGroup.eq_zero_iff _).2 h),
    (QuotientAddGroup.eq_zero_iff
      (jumpNumMap p g.toAddMonoidHom (floorAt_of_below p g hg le_rfl) z)).1 hgq⟩

/-- **The appeal to Proposition `prop:height-forms`(2)** (proof of `lemma:g-bar-inj`): if `g`
is height preserving below `β + 1`, then `g(F ∩ B_β) = E ∩ A_β`, and hence
`g(p(F ∩ B_β)) = p(E ∩ A_β)`. -/
@[paper_claim "lemma:g-bar-inj/c03"]
theorem map_inf_eq_and_map_jumpDen_eq (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightPreservingBelow p g (Order.succ β)) :
    (∀ y : A, (y ∈ E ∧ y ∈ ulmSubgroup p β) ↔
      ∃ x : F, (x : B) ∈ ulmSubgroup p β ∧ (g x : A) = y) ∧
    (∀ y : A, y ∈ jumpDen p E β ↔ ∃ z : F, (z : B) ∈ jumpDen p F β ∧ (g z : A) = y) := by
  have h1 : ∀ y : A, (y ∈ E ∧ y ∈ ulmSubgroup p β) ↔
      ∃ x : F, (x : B) ∈ ulmSubgroup p β ∧ (g x : A) = y := by
    intro y
    refine ⟨fun ⟨hyE, hyβ⟩ => ⟨g.symm ⟨y, hyE⟩, mem_of_preservingBelow p hg (Order.le_succ β) _
      (by rw [g.apply_symm_apply]; exact hyβ), by rw [g.apply_symm_apply]⟩, ?_⟩
    rintro ⟨x, hxβ, rfl⟩
    exact map_mem_inf_ulmSubgroup p g β (nondecreasingBelow_of_preservingBelow p hg) x hxβ
  refine ⟨h1, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, hxβ, hxe⟩ := (h1 e).1 he
    refine ⟨p • x, ⟨x, ⟨x.2, hxβ⟩, by rw [AddSubgroup.coe_nsmul]⟩, ?_⟩
    rw [map_nsmul, AddSubgroup.coe_nsmul, hxe]
  · rintro ⟨z, ⟨x, ⟨hxF, hxβ⟩, hxz⟩, rfl⟩
    have hz : z = p • (⟨x, hxF⟩ : F) :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hxz.symm)
    rw [hz, map_nsmul, AddSubgroup.coe_nsmul]
    exact ⟨_, map_mem_inf_ulmSubgroup p g β (nondecreasingBelow_of_preservingBelow p hg)
      ⟨x, hxF⟩ hxβ, rfl⟩

/-- **`g(z)` lies in the image of the denominator** (proof of `lemma:g-bar-inj`): if `g` is height
preserving below `β + 1` and `g(z) ∈ p(E ∩ A_β)`, then `g(z) ∈ g(p(F ∩ B_β))`. -/
@[paper_claim "lemma:g-bar-inj/c04"]
theorem map_mem_map_jumpDen (g : F ≃+ E) (β : Ordinal.{0})
    (hg : HillInvariants.HeightPreservingBelow p g (Order.succ β)) (z : F)
    (hz : (g z : A) ∈ jumpDen p E β) :
    ∃ z' : F, (z' : B) ∈ jumpDen p F β ∧ g z' = g z := by
  obtain ⟨z', hz', h⟩ := ((map_inf_eq_and_map_jumpDen_eq p g β hg).2 _).1 hz
  exact ⟨z', hz', Subtype.ext h⟩

omit hp in
/-- **Injectivity of `g` finishes the proof** of `lemma:g-bar-inj`: if `g(z) = g(z')` with
`z' ∈ p(F ∩ B_β)`, then `z ∈ p(F ∩ B_β)`. -/
@[paper_claim "lemma:g-bar-inj/c05"]
theorem mem_jumpDen_of_map_eq (g : F ≃+ E) (β : Ordinal.{0}) (z z' : F)
    (hz' : (z' : B) ∈ jumpDen p F β) (h : g z' = g z) : (z : B) ∈ jumpDen p F β := by
  rwa [← g.injective h]

end JumpMap

/-! ### Fuchs' extension lemma: finite subgroups are nice -/

section Nice

variable {B : Type u} [AddCommGroup B]

omit hp in
/-- **Every finite subgroup is nice:** for finite `F ≤ B`, every coset `x + F` contains an
element proper with respect to `F` (an element of largest height in the coset). This is
`HillInvariants.exists_add_isProper` (the normalizing step of Lemma `lemma:normalize`). -/
@[paper_claim "lemma:nice-extend/c02"]
theorem exists_proper_mem_coset (F : AddSubgroup B) (hF : Set.Finite (F : Set B)) (x : B) :
    ∃ y : B, y - x ∈ F ∧ IsProper p F y := by
  obtain ⟨b, hb, hP⟩ := HillInvariants.exists_add_isProper p hF x
  exact ⟨x + b, by simpa using hb, hP⟩

end Nice

/-! ### The example: a jump map with a kernel -/

namespace KernelExample

/-! #### Arithmetic in `ℤ/p` and `ℤ/p³` -/

/-- The group `ℤ/p ⊕ ℤ/p³` of the example; it is both `A` and `B`. -/
abbrev M (p : ℕ) : Type := ZMod p × ZMod (p ^ 3)

/-- `b = (1, p)`, the generator of the subgroup on the `B` side. -/
def b : M p := (1, (p : ZMod (p ^ 3)))

/-- `a = (0, p)`, the generator of the subgroup on the `A` side. -/
def a : M p := (0, (p : ZMod (p ^ 3)))

/-- `s = (0, p²)`, the common value of `p b` and `p a`. -/
def s : M p := (0, (p : ZMod (p ^ 3)) ^ 2)

-- ex:kernel/c02: the groups `A = B = ℤ/p ⊕ ℤ/p³` and the elements `b = (1,p)`, `a = (0,p)`.
attribute [paper_claim "ex:kernel/c02"] M b a

lemma p_smul_fst (u : ZMod p) : p • u = 0 := by
  rw [_root_.nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma p_smul_eq (x : M p) : p • x = (0, (p : ZMod (p ^ 3)) * x.2) :=
  Prod.ext (by rw [Prod.smul_fst, p_smul_fst]) (by rw [Prod.smul_snd, _root_.nsmul_eq_mul])

lemma one_lt_p : 1 < p := hp.out.one_lt

/-- `p ≠ p² t` in `ℤ/p³`. -/
lemma p_ne_p_sq_mul (t : ZMod (p ^ 3)) : (p : ZMod (p ^ 3)) ≠ (p : ZMod (p ^ 3)) ^ 2 * t := by
  intro h
  have hd : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by norm_num)
  have h' := congrArg (ZMod.castHom hd (ZMod (p ^ 2))) h
  rw [map_natCast, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
    ZMod.natCast_eq_zero_iff] at h'
  have hlt : p < p ^ 2 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ 2 := Nat.pow_lt_pow_right (one_lt_p p) (by norm_num)
  exact absurd (Nat.le_of_dvd hp.out.pos h') (not_le.2 hlt)

/-- `p² ≠ 0` in `ℤ/p³`. -/
lemma p_sq_ne_zero : (p : ZMod (p ^ 3)) ^ 2 ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd (pow_pos hp.out.pos 2) h)
    (not_le.2 (Nat.pow_lt_pow_right (one_lt_p p) (by norm_num)))

omit hp in
lemma p_cube_eq_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- In `ℤ/p³`, `p v = 0` forces `v = p² t`. -/
lemma eq_p_sq_mul_of_p_mul_eq_zero {v : ZMod (p ^ 3)} (hv : (p : ZMod (p ^ 3)) * v = 0) :
    ∃ t : ZMod (p ^ 3), v = (p : ZMod (p ^ 3)) ^ 2 * t := by
  rw [← ZMod.natCast_zmod_val v, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hv
  have hv' : p * p ^ 2 ∣ p * v.val := by rwa [show p * p ^ 2 = p ^ 3 by ring]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hp.out.pos hv'
  exact ⟨m, by rw [← ZMod.natCast_zmod_val v, hm, Nat.cast_mul, Nat.cast_pow]⟩

/-- In `ℤ/p³`, `k p² = 0` forces `p ∣ k`. -/
lemma dvd_of_mul_p_sq_eq_zero {k : ℤ} (h : (k : ZMod (p ^ 3)) * p ^ 2 = 0) : (p : ℤ) ∣ k := by
  have h' : ((k * (p : ℤ) ^ 2 : ℤ) : ZMod (p ^ 3)) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, show ((p ^ 3 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ 2 by
    push_cast; ring] at h'
  exact (mul_dvd_mul_iff_right (pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero))).1 h'

/-! #### The Ulm subgroups of `M` -/

/-- For `n ≥ 1`, `x ∈ p^n M` iff `x = (0, p^n t)`. -/
lemma mem_ulm_iff (n : ℕ) (hn : 1 ≤ n) (x : M p) :
    x ∈ ulmSubgroup p (n : Ordinal.{0}) ↔
      x.1 = 0 ∧ ∃ t : ZMod (p ^ 3), x.2 = (p : ZMod (p ^ 3)) ^ n * t := by
  rw [mem_ulmSubgroup_nat_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, y.2, by rw [Prod.smul_snd, _root_.nsmul_eq_mul, Nat.cast_pow]⟩
    rw [Prod.smul_fst, _root_.nsmul_eq_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega),
      zero_mul]
  · rintro ⟨h1, t, ht⟩
    refine ⟨(0, t), Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst, smul_zero, h1]
    · rw [Prod.smul_snd, _root_.nsmul_eq_mul, Nat.cast_pow, ht]

lemma ord_one : (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) := Nat.cast_one.symm

lemma succ_zero : Order.succ (0 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) := by
  rw [Order.succ_eq_add_one, zero_add, Nat.cast_one]

lemma succ_one : Order.succ (1 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) := by
  rw [Order.succ_eq_add_one, one_add_one_eq_two, Nat.cast_ofNat]

lemma succ_two : Order.succ ((2 : ℕ) : Ordinal.{0}) = ((3 : ℕ) : Ordinal.{0}) := by
  rw [Order.succ_eq_add_one, ← Nat.cast_add_one]

/-- `p³ M = 0`. -/
lemma ulm_three_eq_bot : ulmSubgroup p ((3 : ℕ) : Ordinal.{0}) (G := M p) = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  obtain ⟨h1, t, ht⟩ := (mem_ulm_iff p 3 (by norm_num) x).1 hx
  rw [p_cube_eq_zero, zero_mul] at ht
  exact Prod.ext h1 ht

lemma b_notMem_ulm_one : b p ∉ ulmSubgroup p ((1 : ℕ) : Ordinal.{0}) := fun h =>
  one_ne_zero ((mem_ulm_iff p 1 le_rfl (b p)).1 h).1

lemma a_mem_ulm_one : a p ∈ ulmSubgroup p ((1 : ℕ) : Ordinal.{0}) :=
  (mem_ulm_iff p 1 le_rfl (a p)).2 ⟨rfl, 1, by simp [a]⟩

lemma a_notMem_ulm_two : a p ∉ ulmSubgroup p ((2 : ℕ) : Ordinal.{0}) := fun h => by
  obtain ⟨-, t, ht⟩ := (mem_ulm_iff p 2 (by norm_num) (a p)).1 h
  exact p_ne_p_sq_mul p t ht

lemma s_mem_ulm_two : s p ∈ ulmSubgroup p ((2 : ℕ) : Ordinal.{0}) :=
  (mem_ulm_iff p 2 (by norm_num) (s p)).2 ⟨rfl, 1, by simp [s]⟩

lemma s_mem_ulm_one : s p ∈ ulmSubgroup p ((1 : ℕ) : Ordinal.{0}) :=
  ulmSubgroup_antitone p (by norm_num) (s_mem_ulm_two p)

lemma s_ne_zero : s p ≠ 0 := fun h => p_sq_ne_zero p (congrArg Prod.snd h)

lemma s_notMem_ulm_three : s p ∉ ulmSubgroup p ((3 : ℕ) : Ordinal.{0}) := by
  rw [ulm_three_eq_bot, AddSubgroup.mem_bot]
  exact s_ne_zero p

lemma p_smul_b : p • b p = s p := by
  rw [p_smul_eq]; simp [b, s, sq]

lemma p_smul_a : p • a p = s p := by
  rw [p_smul_eq]; simp [a, s, sq]

lemma p_smul_s : p • s p = 0 := by
  rw [p_smul_eq]; simp [s, ← pow_succ', p_cube_eq_zero]

lemma zsmul_b (k : ℤ) : k • b p = ((k : ZMod p), (k : ZMod (p ^ 3)) * p) :=
  Prod.ext (by simp [b]) (by simp [b])

lemma zsmul_a (k : ℤ) : k • a p = (0, (k : ZMod (p ^ 3)) * p) :=
  Prod.ext (by simp [a]) (by simp [a])

lemma zsmul_s (k : ℤ) : k • s p = (0, (k : ZMod (p ^ 3)) * p ^ 2) :=
  Prod.ext (by simp [s]) (by simp [s])

/-- `(0, p² t)` is a multiple of `s`. -/
lemma mem_zmultiples_s (t : ZMod (p ^ 3)) :
    ((0, (p : ZMod (p ^ 3)) ^ 2 * t) : M p) ∈ AddSubgroup.zmultiples (s p) :=
  AddSubgroup.mem_zmultiples_iff.2
    ⟨(t.val : ℤ), by rw [zsmul_s, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩

lemma pImage_zmultiples (x : M p) :
    pImage p (AddSubgroup.zmultiples x) = AddSubgroup.zmultiples (p • x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, smul_comm k p x⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k • x, ⟨k, rfl⟩, smul_comm p k x⟩

/-! #### The isomorphism `g : ⟨b⟩ → ⟨a⟩` -/

/-- The projection `(u, v) ↦ (0, v)` of `M`; it sends `b` to `a`. -/
def proj : M p →+ M p :=
  (AddMonoidHom.inr (ZMod p) (ZMod (p ^ 3))).comp (AddMonoidHom.snd (ZMod p) (ZMod (p ^ 3)))

lemma proj_apply (x : M p) : proj p x = (0, x.2) := rfl

/-- `⟨b⟩ ≤ B`. -/
abbrev Bsub : AddSubgroup (M p) := AddSubgroup.zmultiples (b p)

/-- `⟨a⟩ ≤ A`. -/
abbrev Asub : AddSubgroup (M p) := AddSubgroup.zmultiples (a p)

lemma proj_mem (x : Bsub p) : proj p x ∈ Asub p := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 x.2
  rw [← hk, map_zsmul]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, rfl⟩

/-- The projection restricted to `⟨b⟩ → ⟨a⟩`. -/
def gHom : Bsub p →+ Asub p :=
  ((proj p).comp (Bsub p).subtype).codRestrict (Asub p) (proj_mem p)

lemma gHom_bijective : Function.Bijective (gHom p) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 x.2
    have h2 : (k : ZMod (p ^ 3)) * p = 0 := by
      have h0 : (proj p (x : M p)).2 = 0 := congrArg (fun z : Asub p => (z : M p).2) hx
      rwa [proj_apply, ← hk, zsmul_b] at h0
    obtain ⟨t, ht⟩ := eq_p_sq_mul_of_p_mul_eq_zero p (v := (k : ZMod (p ^ 3)))
      (by rw [mul_comm]; exact h2)
    have h1 : (k : ZMod p) = 0 := by
      have := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ht
      rwa [map_intCast, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow
        (by norm_num), zero_mul] at this
    refine Subtype.ext ?_
    rw [← hk, zsmul_b, h1, h2]
    rfl
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 y.2
    refine ⟨⟨k • b p, ⟨k, rfl⟩⟩, Subtype.ext ?_⟩
    change proj p (k • b p) = (y : M p)
    rw [map_zsmul, ← hk]
    rfl

/-- The isomorphism `g : ⟨b⟩ → ⟨a⟩`, `b ↦ a`: the projection `(u, v) ↦ (0, v)`. -/
noncomputable def g : Bsub p ≃+ Asub p :=
  AddEquiv.ofBijective (gHom p) (gHom_bijective p)

lemma g_apply (x : Bsub p) : ((g p x : Asub p) : M p) = proj p x := rfl

lemma g_b : ((g p ⟨b p, AddSubgroup.mem_zmultiples _⟩ : Asub p) : M p) = a p := rfl

/-- **`a` and `b` have order `p²`, so `b ↦ a` extends to an isomorphism**
`g : ⟨b⟩ → ⟨a⟩`. -/
@[paper_claim "ex:kernel/c03"]
theorem orders_and_iso :
    addOrderOf (b p) = p ^ 2 ∧ addOrderOf (a p) = p ^ 2 ∧
      ∃ e : Bsub p ≃+ Asub p, (e ⟨b p, AddSubgroup.mem_zmultiples _⟩ : M p) = a p := by
  have hb : p ^ 2 • b p = 0 := by rw [sq, mul_nsmul', p_smul_b, p_smul_s]
  have ha : p ^ 2 • a p = 0 := by rw [sq, mul_nsmul', p_smul_a, p_smul_s]
  refine ⟨addOrderOf_eq_prime_pow (n := 1) ?_ hb, addOrderOf_eq_prime_pow (n := 1) ?_ ha,
    g p, g_b p⟩
  · rw [pow_one, p_smul_b]; exact s_ne_zero p
  · rw [pow_one, p_smul_a]; exact s_ne_zero p

/-- **The heights:** `h(b) = 0`, `h(a) = 1`, and `p b = p a = (0, p²)` has height `2`. -/
@[paper_claim "ex:kernel/c04"]
theorem heights :
    ulmHeight p (b p) = ((0 : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      ulmHeight p (a p) = ((1 : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      p • b p = ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      p • a p = ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      ulmHeight p (p • b p) = ((2 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  refine ⟨ulmHeight_eq_of_mem_not_mem_succ p _ 0 (by simp) (by
      rw [succ_zero]; exact b_notMem_ulm_one p),
    ulmHeight_eq_of_mem_not_mem_succ p _ 1 (by rw [ord_one]; exact a_mem_ulm_one p) (by
      rw [succ_one]; exact a_notMem_ulm_two p), p_smul_b p, p_smul_a p, ?_⟩
  rw [p_smul_b, show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from Nat.cast_ofNat.symm]
  exact ulmHeight_eq_of_mem_not_mem_succ p _ _ (s_mem_ulm_two p) (by
    rw [succ_two]; exact s_notMem_ulm_three p)

/-- `g` never lowers heights: it is the restriction of a homomorphism of `M`. -/
lemma ulmHeight_le_g (x : Bsub p) : ulmHeight p (x : M p) ≤ ulmHeight p ((g p x : Asub p) : M p) :=
  ulmHeight_le_of_mem_imp p _ _ fun α hx => map_ulmSubgroup_le p (proj p) α ⟨_, hx, rfl⟩

/-- **`g` is height nondecreasing below every ordinal, but not height preserving below `1`.** -/
@[paper_claim "ex:kernel/c05"]
theorem g_heights :
    (∀ l : Ordinal.{0}, HillInvariants.HeightNondecreasingBelow p (g p) l) ∧
      ¬ HillInvariants.HeightPreservingBelow p (g p) 1 := by
  refine ⟨fun l x => min_le_min_right _ (ulmHeight_le_g p x), fun h => ?_⟩
  have hb := h ⟨b p, AddSubgroup.mem_zmultiples _⟩
  simp only [g_b] at hb
  rw [(heights p).1, (heights p).2.1] at hb
  simp at hb

/-! #### The socles and the rooms -/

/-- `e₁ = (1, 0)`, the other generator of the socle. -/
def e1 : M p := (1, 0)

lemma mem_pSocle_iff (x : M p) :
    p • x = 0 ↔ ∃ t : ZMod (p ^ 3), x.2 = (p : ZMod (p ^ 3)) ^ 2 * t := by
  rw [p_smul_eq]
  constructor
  · intro h
    exact eq_p_sq_mul_of_p_mul_eq_zero p (congrArg Prod.snd h)
  · rintro ⟨t, ht⟩
    refine Prod.ext rfl ?_
    change (p : ZMod (p ^ 3)) * x.2 = 0
    rw [ht, ← mul_assoc, ← pow_succ', p_cube_eq_zero, zero_mul]

lemma s_mem_pSocleAt (n : ℕ) (hn : n ≤ 2) : s p ∈ pSocleAt p (n : Ordinal.{0}) :=
  ⟨p_smul_s p, ulmSubgroup_antitone p (by exact_mod_cast hn) (s_mem_ulm_two p)⟩

lemma p_smul_e1 : p • e1 p = 0 := by
  rw [p_smul_eq]; simp [e1]

lemma e1_mem_pSocleAt : e1 p ∈ pSocleAt p (0 : Ordinal.{0}) :=
  ⟨p_smul_e1 p, by simp⟩

lemma zsmul_e1 (k : ℤ) : k • e1 p = ((k : ZMod p), 0) :=
  Prod.ext (by simp [e1]) (by simp [e1])

/-- For `1 ≤ n ≤ 2`, `P_n = ⟨(0, p²)⟩`. -/
lemma pSocleAt_eq_zmultiples_s (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    pSocleAt p (n : Ordinal.{0}) (G := M p) = AddSubgroup.zmultiples (s p) := by
  refine le_antisymm (fun x hx => ?_) (AddSubgroup.zmultiples_le.2 (s_mem_pSocleAt p n hn2))
  obtain ⟨h1, -⟩ := (mem_ulm_iff p n hn1 x).1 hx.2
  obtain ⟨t, ht⟩ := (mem_pSocle_iff p x).1 hx.1
  rw [show x = (0, (p : ZMod (p ^ 3)) ^ 2 * t) from Prod.ext h1 ht]
  exact mem_zmultiples_s p t

lemma pSocleAt_three_eq_bot : pSocleAt p ((3 : ℕ) : Ordinal.{0}) (G := M p) = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans (ulm_three_eq_bot p).le)

lemma pSocleAt_zero_eq :
    pSocleAt p (0 : Ordinal.{0}) (G := M p) = AddSubgroup.closure {e1 p, s p} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨t, ht⟩ := (mem_pSocle_iff p x).1 hx.1
    refine AddSubgroup.mem_closure_pair.2 ⟨(x.1.val : ℤ), (t.val : ℤ), ?_⟩
    rw [zsmul_e1, zsmul_s, Prod.mk_add_mk, add_zero, zero_add, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, ← ht]
  · rw [AddSubgroup.closure_le]
    rintro y (rfl | rfl)
    · exact e1_mem_pSocleAt p
    · exact_mod_cast s_mem_pSocleAt p 0 (by norm_num)

lemma coe_smul_pSocleAt (β : Ordinal.{0}) (c : ZMod p) (y : pSocleAt p β (G := M p)) :
    ((c • y : pSocleAt p β (G := M p)) : M p) = c.val • (y : M p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]

lemma nsmul_e1 (n : ℕ) : n • e1 p = ((n : ZMod p), 0) :=
  Prod.ext (by simp [e1]) (by simp [e1])

lemma rank_pSocleAt_zero :
    Module.rank (ZMod p) (pSocleAt p (0 : Ordinal.{0}) (G := M p)) = 2 := by
  have hs0 : s p ∈ pSocleAt p (0 : Ordinal.{0}) := by
    exact_mod_cast s_mem_pSocleAt p 0 (by norm_num)
  set v1 : pSocleAt p (0 : Ordinal.{0}) (G := M p) := ⟨e1 p, e1_mem_pSocleAt p⟩
  set v2 : pSocleAt p (0 : Ordinal.{0}) (G := M p) := ⟨s p, hs0⟩
  have hv1 : v1 ≠ 0 := fun h => one_ne_zero (congrArg (fun z : pSocleAt p 0 => (z : M p).1) h)
  have hli : LinearIndependent (ZMod p) ![v1, v2] := (LinearIndependent.pair_iff' hv1).2
    fun c h => p_sq_ne_zero p (by
      have := congrArg (fun z : pSocleAt p 0 => (z : M p).2) h
      change ((c • v1 : pSocleAt p (0 : Ordinal.{0}) (G := M p)) : M p).2 = (s p).2 at this
      rw [coe_smul_pSocleAt, nsmul_e1] at this
      exact this.symm)
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range ![v1, v2]) := by
    rintro y -
    obtain ⟨t, ht⟩ := (mem_pSocle_iff p y).1 y.2.1
    have hy : y = (y : M p).1 • v1 + (t.val : ℤ) • v2 := by
      refine Subtype.ext ?_
      rw [AddSubgroup.coe_add, coe_smul_pSocleAt, AddSubgroup.coe_zsmul, nsmul_e1, zsmul_s,
        Prod.mk_add_mk, add_zero, zero_add, ZMod.natCast_zmod_val, Int.cast_natCast,
        ZMod.natCast_zmod_val, mul_comm, ← ht]
    rw [hy]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (zsmul_mem (Submodule.subset_span (Set.mem_range_self 1)) _)
  rw [rank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  rfl

/-- **The socles of `M`:** the elements of order `p` (with `0`) are generated by `(1, 0)` and
`(0, p²)`; `dim P_0 = 2`, `P_1 = P_2 = ⟨(0, p²)⟩` and `P_3 = 0`. -/
@[paper_claim "ex:kernel/c06"]
theorem socles :
    pSocleAt p (0 : Ordinal.{0}) (G := M p) =
        AddSubgroup.closure {((1, 0) : M p), ((0, (p : ZMod (p ^ 3)) ^ 2) : M p)} ∧
      Module.rank (ZMod p) (pSocleAt p (0 : Ordinal.{0}) (G := M p)) = 2 ∧
      pSocleAt p (1 : Ordinal.{0}) (G := M p) =
        AddSubgroup.zmultiples ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      pSocleAt p (2 : Ordinal.{0}) (G := M p) =
        AddSubgroup.zmultiples ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      pSocleAt p (3 : Ordinal.{0}) (G := M p) = ⊥ := by
  refine ⟨pSocleAt_zero_eq p, rank_pSocleAt_zero p, ?_, ?_, ?_⟩
  · rw [ord_one]; exact pSocleAt_eq_zmultiples_s p 1 le_rfl (by norm_num)
  · rw [show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from Nat.cast_ofNat.symm]
    exact pSocleAt_eq_zmultiples_s p 2 (by norm_num) le_rfl
  · rw [show (3 : Ordinal.{0}) = ((3 : ℕ) : Ordinal.{0}) from Nat.cast_ofNat.symm]
    exact pSocleAt_three_eq_bot p

/-- If `k p² = 0` in `ℤ/p³`, then `(k, k p) = (0, k p)` is a multiple of `(0, p²)`. -/
lemma of_mul_p_sq_eq_zero {k : ℤ} (h : (k : ZMod (p ^ 3)) * p ^ 2 = 0) :
    (k : ZMod p) = 0 ∧ ((0, (k : ZMod (p ^ 3)) * p) : M p) ∈ AddSubgroup.zmultiples (s p) := by
  obtain ⟨m, rfl⟩ := dvd_of_mul_p_sq_eq_zero p h
  refine ⟨by push_cast; rw [ZMod.natCast_self, zero_mul], AddSubgroup.mem_zmultiples_iff.2
    ⟨m, by rw [zsmul_s]; push_cast; ring_nf⟩⟩

lemma s_mem_Bsub : s p ∈ Bsub p := by
  rw [← p_smul_b]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) p

lemma s_mem_Asub : s p ∈ Asub p := by
  rw [← p_smul_a]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) p

lemma Bsub_inf_pSocle : Bsub p ⊓ pSocle p = AddSubgroup.zmultiples (s p) := by
  refine le_antisymm (fun x ⟨hxB, hx⟩ => ?_)
    (AddSubgroup.zmultiples_le.2 ⟨s_mem_Bsub p, p_smul_s p⟩)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hxB
  have h : (k : ZMod (p ^ 3)) * p ^ 2 = 0 := by
    have := congrArg Prod.snd ((mem_pSocle p _).1 hx)
    rw [p_smul_eq, zsmul_b] at this
    change (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) * p) = 0 at this
    rw [← this]; ring
  obtain ⟨h1, h2⟩ := of_mul_p_sq_eq_zero p h
  rw [zsmul_b, h1]
  exact h2

lemma Asub_inf_pSocle : Asub p ⊓ pSocle p = AddSubgroup.zmultiples (s p) := by
  refine le_antisymm (fun x ⟨hxA, hx⟩ => ?_)
    (AddSubgroup.zmultiples_le.2 ⟨s_mem_Asub p, p_smul_s p⟩)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hxA
  have h : (k : ZMod (p ^ 3)) * p ^ 2 = 0 := by
    have := congrArg Prod.snd ((mem_pSocle p _).1 hx)
    rw [p_smul_eq, zsmul_a] at this
    change (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) * p) = 0 at this
    rw [← this]; ring
  rw [zsmul_a]
  exact (of_mul_p_sq_eq_zero p h).2

lemma roomSubmodule_B_eq_A (β : Ordinal.{0}) :
    roomSubmodule p (Bsub p) β = roomSubmodule p (Asub p) β := by
  ext x
  rw [mem_roomSubmodule, mem_roomSubmodule]
  have hx : (x : M p) ∈ pSocle p := x.2.1
  constructor
  · intro h
    have h' : (x : M p) ∈ Bsub p ⊓ pSocle p := ⟨h, hx⟩
    rw [Bsub_inf_pSocle, ← Asub_inf_pSocle] at h'
    exact h'.1
  · intro h
    have h' : (x : M p) ∈ Asub p ⊓ pSocle p := ⟨h, hx⟩
    rw [Asub_inf_pSocle, ← Bsub_inf_pSocle] at h'
    exact h'.1

lemma roomInvariant_B_eq_A (β : Ordinal.{0}) :
    roomInvariant p (Bsub p) β = roomInvariant p (Asub p) β := by
  change Module.rank (ZMod p) (_ ⧸ roomSubmodule p (Bsub p) β) =
    Module.rank (ZMod p) (_ ⧸ roomSubmodule p (Asub p) β)
  rw [roomSubmodule_B_eq_A]

/-- **The rooms agree:** `⟨b⟩ ∩ B[p]` and `⟨a⟩ ∩ A[p]` are both `⟨(0, p²)⟩`, so
`dim R_β(B,⟨b⟩) = dim R_β(A,⟨a⟩)` for every `β`. -/
@[paper_claim "ex:kernel/c07"]
theorem rooms_agree :
    Bsub p ⊓ pSocle p = AddSubgroup.zmultiples ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      Asub p ⊓ pSocle p = AddSubgroup.zmultiples ((0, (p : ZMod (p ^ 3)) ^ 2) : M p) ∧
      ∀ β : Ordinal.{0}, roomInvariant p (Bsub p) β = roomInvariant p (Asub p) β :=
  ⟨Bsub_inf_pSocle p, Asub_inf_pSocle p, roomInvariant_B_eq_A p⟩

lemma roomInvariant_A_zero : roomInvariant p (Asub p) 0 = 1 := by
  have : Module.Finite (ZMod p) (pSocleAt p (0 : Ordinal.{0}) (G := M p)) :=
    Module.Finite.of_finite
  have : Module.Finite (ZMod p) (room p (Asub p) 0) := inferInstance
  set v : room p (Asub p) 0 := Submodule.Quotient.mk ⟨e1 p, e1_mem_pSocleAt p⟩
  have hv : v ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_roomSubmodule]
    intro h
    have h' : e1 p ∈ Asub p ⊓ pSocle p := ⟨h, p_smul_e1 p⟩
    rw [Asub_inf_pSocle] at h'
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
    have := congrArg Prod.fst hk
    rw [zsmul_s] at this
    exact one_ne_zero this.symm
  have hall : ∀ w : room p (Asub p) 0, ∃ c : ZMod p, c • v = w := by
    intro w
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨(y : M p).1, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_roomSubmodule]
    obtain ⟨t, ht⟩ := (mem_pSocle_iff p y).1 y.2.1
    have : (((y : M p).1 • (⟨e1 p, e1_mem_pSocleAt p⟩ : pSocleAt p (0 : Ordinal.{0})) - y :
        pSocleAt p (0 : Ordinal.{0}) (G := M p)) : M p) =
        -((0, (p : ZMod (p ^ 3)) ^ 2 * t) : M p) := by
      rw [AddSubgroup.coe_sub, coe_smul_pSocleAt, nsmul_e1, ZMod.natCast_zmod_val]
      refine Prod.ext ?_ ?_ <;> simp [ht]
    rw [this]
    exact (Asub p).neg_mem ((Asub_inf_pSocle p ▸ mem_zmultiples_s p t :
      ((0, (p : ZMod (p ^ 3)) ^ 2 * t) : M p) ∈ Asub p ⊓ pSocle p).1)
  rw [roomInvariant, ← Module.finrank_eq_rank, (finrank_eq_one_iff_of_nonzero' v hv).2 hall,
    Nat.cast_one]

lemma roomInvariant_A_of_one_le (β : Ordinal.{0}) (hβ : 1 ≤ β) :
    roomInvariant p (Asub p) β = 0 := by
  have : Subsingleton (room p (Asub p) β) := (room_subsingleton_iff p (Asub p) β).2 fun x hx =>
    (Asub_inf_pSocle p ▸ ((pSocleAt_eq_zmultiples_s p 1 le_rfl (by norm_num)).le
      (pSocleAt_antitone p (by rw [Nat.cast_one]; exact hβ) hx)) :
        x ∈ Asub p ⊓ pSocle p).1
  exact rank_subsingleton' _ _

/-- **The common room dimension** is `1` at `β = 0` and `0` for `β ≥ 1`. -/
@[paper_claim "ex:kernel/c08"]
theorem room_dims :
    roomInvariant p (Bsub p) 0 = 1 ∧ roomInvariant p (Asub p) 0 = 1 ∧
      ∀ β : Ordinal.{0}, 1 ≤ β →
        roomInvariant p (Bsub p) β = 0 ∧ roomInvariant p (Asub p) β = 0 :=
  ⟨(roomInvariant_B_eq_A p 0).trans (roomInvariant_A_zero p), roomInvariant_A_zero p,
    fun β hβ => ⟨(roomInvariant_B_eq_A p β).trans (roomInvariant_A_of_one_le p β hβ),
      roomInvariant_A_of_one_le p β hβ⟩⟩

/-! #### The jump spaces at `β = 1` -/

lemma b_mem_Bsub : b p ∈ Bsub p := AddSubgroup.mem_zmultiples _

lemma a_mem_Asub : a p ∈ Asub p := AddSubgroup.mem_zmultiples _

lemma Bsub_inf_ulm_one :
    Bsub p ⊓ ulmSubgroup p (1 : Ordinal.{0}) = AddSubgroup.zmultiples (p • b p) := by
  rw [ord_one]
  refine le_antisymm (fun x ⟨hxB, hx1⟩ => ?_)
    (AddSubgroup.zmultiples_le.2 ⟨AddSubgroup.nsmul_mem _ (b_mem_Bsub p) p,
      by rw [p_smul_b]; exact s_mem_ulm_one p⟩)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hxB
  have hk : (k : ZMod p) = 0 := by
    have := ((mem_ulm_iff p 1 le_rfl _).1 hx1).1
    rwa [zsmul_b] at this
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hk
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
  rw [mul_comm, mul_smul, natCast_zsmul]

/-- **The jump space of `⟨b⟩` at `1`:** since `h(b) = 0`, `⟨b⟩ ∩ B_1 = ⟨p b⟩`, so
`p(⟨b⟩ ∩ B_1) = 0`, while `p⟨b⟩ ∩ B_2 = ⟨p b⟩`. -/
@[paper_claim "ex:kernel/c09"]
theorem source_jump_parts :
    Bsub p ⊓ ulmSubgroup p (1 : Ordinal.{0}) = AddSubgroup.zmultiples (p • b p) ∧
      jumpDen p (Bsub p) 1 = ⊥ ∧ jumpNum p (Bsub p) 1 = AddSubgroup.zmultiples (p • b p) := by
  refine ⟨Bsub_inf_ulm_one p, ?_, ?_⟩
  · rw [jumpDen, Bsub_inf_ulm_one, pImage_zmultiples, p_smul_b, p_smul_s,
      AddSubgroup.zmultiples_zero_eq_bot]
  · rw [jumpNum, pImage_zmultiples, inf_eq_left, AddSubgroup.zmultiples_le, succ_one, p_smul_b]
    exact s_mem_ulm_two p

lemma pb_mem_jumpNum : p • b p ∈ jumpNum p (Bsub p) 1 := by
  rw [(source_jump_parts p).2.2]; exact AddSubgroup.mem_zmultiples _

lemma mk_pb_ne_zero (c : jumpNum p (Bsub p) 1) (hc : (c : M p) = p • b p) :
    (QuotientAddGroup.mk c : jumpSpace p (Bsub p) 1) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  change ¬ (c : M p) ∈ jumpDen p (Bsub p) 1
  rw [(source_jump_parts p).2.1, AddSubgroup.mem_bot, hc, p_smul_b]
  exact s_ne_zero p

/-- **`dim S_1(B,⟨b⟩) = 1`, and the class of `p b` is nonzero.** -/
@[paper_claim "ex:kernel/c10"]
theorem source_jumpInvariant :
    jumpInvariant p (Bsub p) 1 = 1 ∧ p • b p ∈ jumpNum p (Bsub p) 1 ∧
      ∀ c : jumpNum p (Bsub p) 1, (c : M p) = p • b p →
        (QuotientAddGroup.mk c : jumpSpace p (Bsub p) 1) ≠ 0 := by
  refine ⟨?_, pb_mem_jumpNum p, mk_pb_ne_zero p⟩
  have : Module.Finite (ZMod p) (jumpSpace p (Bsub p) 1) := Module.Finite.of_finite
  set c₀ : jumpNum p (Bsub p) 1 := ⟨p • b p, pb_mem_jumpNum p⟩
  have hall : ∀ w : jumpSpace p (Bsub p) 1, ∃ k : ZMod p,
      k • (QuotientAddGroup.mk c₀ : jumpSpace p (Bsub p) 1) = w := by
    intro w
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective w
    have hc : (c : M p) ∈ AddSubgroup.zmultiples (p • b p) := (source_jump_parts p).2.2 ▸ c.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hc
    refine ⟨(k : ZMod p), ?_⟩
    rw [Int.cast_smul_eq_zsmul, ← QuotientAddGroup.mk_zsmul]
    congr 1
    exact Subtype.ext (by rw [AddSubgroup.coe_zsmul]; exact hk)
  rw [jumpInvariant, ← Module.finrank_eq_rank,
    (finrank_eq_one_iff_of_nonzero' _ (mk_pb_ne_zero p c₀ rfl)).2 hall, Nat.cast_one]

/-- **The jump space of `⟨a⟩` at `1` is zero:** since `h(a) = 1`, `⟨a⟩ ∩ A_1 = ⟨a⟩`, so
`p(⟨a⟩ ∩ A_1) = ⟨p a⟩ = p⟨a⟩ ∩ A_2`, and `S_1(A,⟨a⟩) = 0`. -/
@[paper_claim "ex:kernel/c11"]
theorem target_jump_parts :
    Asub p ⊓ ulmSubgroup p (1 : Ordinal.{0}) = Asub p ∧
      jumpDen p (Asub p) 1 = AddSubgroup.zmultiples (p • a p) ∧
      jumpNum p (Asub p) 1 = AddSubgroup.zmultiples (p • a p) ∧
      Subsingleton (jumpSpace p (Asub p) 1) := by
  have hle : Asub p ≤ ulmSubgroup p (1 : Ordinal.{0}) := by
    rw [AddSubgroup.zmultiples_le, ord_one]; exact a_mem_ulm_one p
  refine ⟨inf_eq_left.2 hle, ?_, ?_, jumpSpace_subsingleton_of_le p (Asub p) 1 hle⟩
  · rw [jumpDen, inf_eq_left.2 hle, pImage_zmultiples]
  · rw [jumpNum, pImage_zmultiples, inf_eq_left, AddSubgroup.zmultiples_le, succ_one, p_smul_a]
    exact s_mem_ulm_two p

/-- `g` is height nondecreasing below `1 + 1`, so `ḡ_1` is defined. -/
lemma g_below_two :
    HillInvariants.HeightNondecreasingBelow p (g p) (Order.succ 1) :=
  (g_heights p).1 _

/-- **`ḡ_1 = 0` and `dim ker ḡ_1 = 1`.** -/
@[paper_claim "ex:kernel/c12"]
theorem jumpMap_zero_and_kernel :
    jumpMapOf p (g p) 1 (g_below_two p) = 0 ∧
      ∀ (hs : IsHeightFloorAt p (g p).toAddMonoidHom (Order.succ 1))
        (hβ : IsHeightFloorAt p (g p).toAddMonoidHom 1),
        jumpKernelInvariant p (g p).toAddMonoidHom hs hβ = 1 := by
  have := (target_jump_parts p).2.2.2
  refine ⟨LinearMap.ext fun _ => Subsingleton.elim _ _, fun hs hβ => ?_⟩
  have h0 : jumpLinearMap p (g p).toAddMonoidHom hs hβ = 0 :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [jumpKernelInvariant, h0, LinearMap.ker_zero, rank_top]
  exact (source_jumpInvariant p).1

/-! #### No height nondecreasing extension to `x = (0, p)` -/

/-- `x = (0, p)`, as an element of `B` (it is the same element of `M` as `a`). -/
def xB : M p := (0, (p : ZMod (p ^ 3)))

lemma xB_eq_a : xB p = a p := rfl

/-- **The element `x = (0, p)` of `B`:** `p x = p b`, `h(x) = 1`, and `x ∉ ⟨b⟩`. -/
@[paper_claim "ex:kernel/c13"]
theorem xB_facts :
    p • xB p = p • b p ∧ ulmHeight p (xB p) = ((1 : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
      xB p ∉ Bsub p := by
  refine ⟨by rw [xB_eq_a, p_smul_a, p_smul_b], (heights p).2.1, fun h => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rw [zsmul_b] at hk
  have hk1 : (k : ZMod p) = 0 := congrArg Prod.fst hk
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hk1
  have hk2 : (((p : ℤ) * m : ℤ) : ZMod (p ^ 3)) * p = p := congrArg Prod.snd hk
  exact p_ne_p_sq_mul p m (hk2.symm.trans (by push_cast; ring))

/-- **What an extension would have to do.** An injective, height nondecreasing extension `f` of
`g` to a subgroup `D ⊇ ⟨b⟩` containing `x` would send `x` to some `w = f(x) ∉ ⟨a⟩` with
`p w = p a` and `h(w) ≥ 1`. -/
@[paper_claim "ex:kernel/c14"]
theorem extension_image (D : AddSubgroup (M p)) (hBD : Bsub p ≤ D) (hxD : xB p ∈ D)
    (f : D →+ M p) (hf : Function.Injective f)
    (hfg : ∀ z : Bsub p, f ⟨z, hBD z.2⟩ = (g p z : M p))
    (hfh : ∀ y : D, ulmHeight p (y : M p) ≤ ulmHeight p (f y)) :
    f ⟨xB p, hxD⟩ ∉ Asub p ∧ p • f ⟨xB p, hxD⟩ = p • a p ∧
      f ⟨xB p, hxD⟩ ∈ ulmSubgroup p (1 : Ordinal.{0}) := by
  have hx1 : xB p ∈ ulmSubgroup p (1 : Ordinal.{0}) := by
    rw [xB_eq_a, ord_one]; exact a_mem_ulm_one p
  refine ⟨extension_root_notMem p (g p) 1 ⟨p • b p, pb_mem_jumpNum p⟩
      (mk_pb_ne_zero p _ rfl) D hBD f hf hfg ⟨xB p, hxD⟩ hx1 (xB_facts p).1, ?_, ?_⟩
  · have hpx : (p • (⟨xB p, hxD⟩ : D)) =
        ⟨p • b p, hBD (AddSubgroup.nsmul_mem _ (b_mem_Bsub p) p)⟩ :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact (xB_facts p).1)
    rw [← map_nsmul, hpx, hfg ⟨p • b p, AddSubgroup.nsmul_mem _ (b_mem_Bsub p) p⟩, g_apply]
    change proj p (p • b p) = p • a p
    rw [map_nsmul, show proj p (b p) = a p from rfl]
  · exact (mem_ulmSubgroup_iff_le_ulmHeight p (f ⟨xB p, hxD⟩) 1).2
      (((mem_ulmSubgroup_iff_le_ulmHeight p (xB p) 1).1 hx1).trans (hfh ⟨xB p, hxD⟩))

/-- **Such a `w` gives a fresh direction:** if `w ∉ ⟨a⟩`, `p w = p a` and `h(w) ≥ 1`, then
`w - a ∈ P_1 ∖ ⟨a⟩`. -/
@[paper_claim "ex:kernel/c15"]
theorem sub_a_mem (w : M p) (hw : w ∉ Asub p) (hpw : p • w = p • a p)
    (hw1 : w ∈ ulmSubgroup p (1 : Ordinal.{0})) :
    w - a p ∈ pSocleAt p (1 : Ordinal.{0}) ∧ w - a p ∉ Asub p :=
  sub_mem_pSocleAt_notMem p (Asub p) 1 hw hw1 (a_mem_Asub p)
    (by rw [ord_one]; exact a_mem_ulm_one p) hpw

/-- **No such `w` exists:** `P_1 ⊆ ⟨a⟩` (and `p a ∈ p(⟨a⟩ ∩ A_1)`), so there is no
`w ∉ ⟨a⟩` with `p w = p a` and `h(w) ≥ 1`. -/
@[paper_claim "ex:kernel/c16"]
theorem no_fresh_root :
    pSocleAt p (1 : Ordinal.{0}) (G := M p) ≤ Asub p ∧ p • a p ∈ jumpDen p (Asub p) 1 ∧
      ¬ ∃ w : M p, p • w = p • a p ∧ w ∈ ulmSubgroup p (1 : Ordinal.{0}) ∧ w ∉ Asub p := by
  have hP : pSocleAt p (1 : Ordinal.{0}) (G := M p) ≤ Asub p := by
    rw [ord_one, pSocleAt_eq_zmultiples_s p 1 le_rfl (by norm_num), AddSubgroup.zmultiples_le]
    exact s_mem_Asub p
  refine ⟨hP, by rw [(target_jump_parts p).2.1]; exact AddSubgroup.mem_zmultiples _, ?_⟩
  rintro ⟨w, hpw, hw1, hw⟩
  exact (sub_a_mem p w hw hpw hw1).2 (hP (sub_a_mem p w hw hpw hw1).1)

/-- **`g` has no injective height nondecreasing extension to `x`, although the rooms agree.** -/
@[paper_claim "ex:kernel/c17"]
theorem no_extension :
    (¬ ∃ (D : AddSubgroup (M p)) (hBD : Bsub p ≤ D) (_ : xB p ∈ D) (f : D →+ M p),
        Function.Injective f ∧ (∀ z : Bsub p, f ⟨z, hBD z.2⟩ = (g p z : M p)) ∧
        ∀ y : D, ulmHeight p (y : M p) ≤ ulmHeight p (f y)) ∧
      ∀ β : Ordinal.{0}, roomInvariant p (Bsub p) β = roomInvariant p (Asub p) β := by
  refine ⟨?_, roomInvariant_B_eq_A p⟩
  rintro ⟨D, hBD, hxD, f, hf, hfg, hfh⟩
  obtain ⟨hw, hpw, hw1⟩ := extension_image p D hBD hxD f hf hfg hfh
  exact (no_fresh_root p).2.2 ⟨_, hpw, hw1, hw⟩

/-- **Condition 1(d) of the main theorem fails at `α = 0`, `β = 1`:** `1` lies in the window
`[ω·0, ω·0 + ω)`, and `dim R_1(B,⟨b⟩) + dim ker ḡ_1 = 1 > 0 = dim R_1(A,⟨a⟩)`. -/
@[paper_claim "ex:kernel/c18"]
theorem budget_fails (hs : IsHeightFloorAt p (g p).toAddMonoidHom (Order.succ 1))
    (hβ : IsHeightFloorAt p (g p).toAddMonoidHom 1) :
    KernelRoom.InWindow 0 1 ∧
      roomInvariant p (Bsub p) 1 + jumpKernelInvariant p (g p).toAddMonoidHom hs hβ = 1 ∧
      roomInvariant p (Asub p) 1 = 0 ∧
      ¬ KernelRoom.KernelRoomBudgetAt p (g p).toAddMonoidHom 1 hs hβ := by
  have hB := ((room_dims p).2.2 1 le_rfl).1
  have hA := ((room_dims p).2.2 1 le_rfl).2
  have hK := (jumpMap_zero_and_kernel p).2 hs hβ
  refine ⟨⟨by simp, by simp⟩, by rw [hB, hK, zero_add], hA, ?_⟩
  rw [KernelRoom.KernelRoomBudgetAt, hB, hK, hA, zero_add]
  exact not_le.2 zero_lt_one

/-- **Example `ex:kernel`.** For `A = B = ℤ/p ⊕ ℤ/p³`, `b = (1, p)`, `a = (0, p)` and
`g : ⟨b⟩ → ⟨a⟩`, `b ↦ a`: `g` is height nondecreasing, the rooms of `⟨b⟩` and `⟨a⟩` agree at
every `β`, but `dim ker ḡ_1 = 1`, `g` has no injective height nondecreasing extension to
`x = (0, p)`, and condition 1(d) of the main theorem fails at `β = 1`. -/
@[paper_claim "ex:kernel/c01"]
theorem kernel_example :
    (∀ l : Ordinal.{0},
        HillInvariants.HeightNondecreasingBelow p (g p) l) ∧
      (∀ β : Ordinal.{0}, roomInvariant p (Bsub p) β = roomInvariant p (Asub p) β) ∧
      (∀ (hs : IsHeightFloorAt p (g p).toAddMonoidHom (Order.succ 1))
        (hβ : IsHeightFloorAt p (g p).toAddMonoidHom 1),
        jumpKernelInvariant p (g p).toAddMonoidHom hs hβ = 1 ∧
          ¬ KernelRoom.KernelRoomBudgetAt p (g p).toAddMonoidHom 1 hs hβ) ∧
      ¬ ∃ (D : AddSubgroup (M p)) (hBD : Bsub p ≤ D) (_ : xB p ∈ D) (f : D →+ M p),
        Function.Injective f ∧ (∀ z : Bsub p, f ⟨z, hBD z.2⟩ = (g p z : M p)) ∧
        ∀ y : D, ulmHeight p (y : M p) ≤ ulmHeight p (f y) :=
  ⟨(g_heights p).1, roomInvariant_B_eq_A p,
    fun hs hβ => ⟨(jumpMap_zero_and_kernel p).2 hs hβ, (budget_fails p hs hβ).2.2.2⟩,
    (no_extension p).1⟩

/-- **Without the height nondecreasing hypothesis the rule `[x] ↦ [g(x)]` need not be well
defined.** The inverse `g⁻¹ : ⟨a⟩ → ⟨b⟩` of the example is an isomorphism that is not height
nondecreasing below `1 + 1` (it sends `a`, of height `1`, to `b`, of height `0`). At `β = 1` the
classes of `p a` and of `0` in `S_1(A,⟨a⟩)` are equal (that space is zero), but their images
`p b` and `0` have different classes in `S_1(B,⟨b⟩)`. -/
@[paper_claim "def:inducedmap/c02"]
theorem rule_not_well_defined_without_floor :
    ¬ HillInvariants.HeightNondecreasingBelow p (g p).symm
        (Order.succ 1) ∧
      ∃ (x x' : jumpNum p (Asub p) 1) (y y' : jumpNum p (Bsub p) 1),
        (y : M p) = (g p).symm ⟨x, jumpNum_le_self p (Asub p) 1 x.2⟩ ∧
        (y' : M p) = (g p).symm ⟨x', jumpNum_le_self p (Asub p) 1 x'.2⟩ ∧
        (QuotientAddGroup.mk x : jumpSpace p (Asub p) 1) = QuotientAddGroup.mk x' ∧
        (QuotientAddGroup.mk y : jumpSpace p (Bsub p) 1) ≠ QuotientAddGroup.mk y' := by
  have hgb : (g p).symm ⟨a p, a_mem_Asub p⟩ = ⟨b p, b_mem_Bsub p⟩ :=
    (g p).symm_apply_eq.2 (Subtype.ext (g_b p).symm)
  have hsA : s p ∈ jumpNum p (Asub p) 1 := by
    rw [(target_jump_parts p).2.2.1, p_smul_a]; exact AddSubgroup.mem_zmultiples _
  have hsB : s p ∈ jumpNum p (Bsub p) 1 := by rw [← p_smul_b]; exact pb_mem_jumpNum p
  have hgs : (g p).symm ⟨s p, jumpNum_le_self p (Asub p) 1 hsA⟩ = ⟨s p, s_mem_Bsub p⟩ :=
    (g p).symm_apply_eq.2 (Subtype.ext rfl)
  refine ⟨fun h => ?_, ⟨s p, hsA⟩, 0, ⟨s p, hsB⟩, 0, (by rw [hgs]), ?_, ?_, ?_⟩
  · have ha := h ⟨a p, a_mem_Asub p⟩
    simp only [hgb] at ha
    rw [(heights p).1, (heights p).2.1, min_eq_left (WithTop.coe_le_coe.2 (Order.le_succ 1)),
      min_eq_left (WithTop.coe_le_coe.2 zero_le)] at ha
    exact absurd (WithTop.coe_le_coe.1 ha) (not_le.2 zero_lt_one)
  · change (0 : M p) = (((g p).symm (0 : Asub p) : Bsub p) : M p)
    rw [map_zero]
    rfl
  · have := (target_jump_parts p).2.2.2
    exact Subsingleton.elim _ _
  · rw [QuotientAddGroup.mk_zero]
    exact mk_pb_ne_zero p _ (by rw [p_smul_b])

end KernelExample

end RAPs.Paper.InducedSpaces
