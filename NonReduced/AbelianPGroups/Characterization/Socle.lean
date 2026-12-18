/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Structure.FactS
import AbelianPGroups.Tuples.Iso
import AbelianPGroups.Filtration.Proper
import AbelianPGroups.Targets.NoteResults

/-!
# Socle comparison (Lemma 3.2), Corollary 1.2(iii), and the odd case split (Lemma 6.1)

References: [BF, Lemma 3.2], [BF, Corollary 1.2(iii)], [BF, Lemma 6.1]. Throughout, `F = ⟨b̄⟩ ≤ B`,
`E = ⟨ā⟩ ≤ A`, and under (a) (`QFEquiv a b`) `g = QFEquiv.addEquiv : F ≃+ E` sends
`tupleComb b c ↦ tupleComb a c`.

The one identity behind the socle comparison is `dim P_β = dim R_β(G, E) + dim (P_β ∩ E)`
(`socleDim_eq_roomDim_add`): the room plus the part of the socle inside the finite subgroup `E`.
The height clause decides how `g` moves `F ∩ P^B_β` into `E ∩ P^A_β`.

## Main results
* `socleDim_eq_roomDim_add`; `ReducedChain.roomDim_tupleSpan_eq_aleph0` (a finite tuple leaves
  all the room when `dim P_β = ℵ₀`);
  `HeightClauseOdd.htPresBelow`, `HeightClauseOdd.htNondecBelow`,
  `HeightClauseEven.htPresBelow`, `HeightClauseLimit.htPresBelow` (what each height clause says
  about `g` below `θ` and below `θ + ω`).
* `mem_socle_iff_of_htPresBelow`, `fpDim_socle_inf_eq_of_forall`,
  `fpDim_socle_inf_le_of_forall`; `roomDim_eq_of_socleDim_eq` (rooms agree at one level from
  (b*) and matching membership).
* Targets: `lemmaSocle : Targets.LemmaSocle p` (no classical input),
  `roomBstar : Targets.RoomBstar p` (no classical input),
  `oddCaseSplit : Targets.OddCaseSplit p` (from `ZippinB` and `Ulm`).
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ}

/-! ### Rooms and the socle -/

section Room

variable {G : Type u} [AddCommGroup G]

/-- `dim P_β = dim R_β(G, E) + dim (P_β ∩ E)`. -/
theorem socleDim_eq_roomDim_add [Fact p.Prime] (E : AddSubgroup G) (β : Ordinal.{u}) :
    socleDim p G β = roomDim p E β + fpDim p (socle p G β ⊓ E) ⊥ :=
  (fpDim_add_fpDim_inf bot_le (mulP_socle_le β ⊥)).symm

/-- `dim (P_β ∩ E)` is finite when `E` is. -/
theorem fpDim_socle_inf_lt_aleph0 (E : AddSubgroup G) [Finite E] (β : Ordinal.{u}) :
    fpDim p (socle p G β ⊓ E) ⊥ < ℵ₀ := by
  have : Finite ↥(socle p G β ⊓ E) := finite_addSubgroup_of_le inf_le_right
  exact fpDim_lt_aleph0_of_finite _ _

end Room

namespace ReducedChain

/-- A finite tuple leaves all the room when the socle is infinite. -/
theorem roomDim_tupleSpan_eq_aleph0 [hp : Fact p.Prime] {A : Type u} [AddCommGroup A]
    [IsPPrimary p A] [Countable A] {n : ℕ} (a : Fin n → A) {β : Ordinal.{u}}
    (h : socleDim p A β = ℵ₀) : roomDim p (tupleSpan a) β = ℵ₀ := by
  refine le_antisymm ((roomDim_le_socleDim _ β).trans h.le) (not_lt.1 fun h' => ?_)
  have : Finite (tupleSpan a) := tupleSpan_finite p hp.out.ne_zero a
  have hs := socleDim_eq_roomDim_add (p := p) (tupleSpan a) β
  rw [h] at hs
  exact (Cardinal.add_lt_aleph0 h' (fpDim_socle_inf_lt_aleph0 _ β)).ne hs.symm

end ReducedChain

/-! ### What the height clauses say -/

section HeightClauses

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ} {a : Fin n → A}
  {b : Fin n → B} {α : Ordinal.{u}}

/-- Clause 1(e) preserves heights below `θ`. -/
theorem Targets.HeightClauseOdd.htPresBelow (h : Targets.HeightClauseOdd p α a b) :
    HtPresBelow p a b (ω * α) := by
  intro c
  rcases h c with ⟨hxy, -⟩ | ⟨hx, hy⟩
  · rw [hxy]
  · have hθ : ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
        ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) := WithTop.coe_le_coe.2 le_self_add
    rw [min_eq_right hx, min_eq_right ((le_min hx hθ).trans hy)]

/-- Clause 1(e) does not lower heights below `θ + ω`. -/
theorem Targets.HeightClauseOdd.htNondecBelow (h : Targets.HeightClauseOdd p α a b) :
    HtNondecBelow p a b (ω * α + ω) := by
  intro c
  rcases h c with ⟨hxy, -⟩ | ⟨-, hy⟩
  · rw [hxy]
  · exact le_min hy (min_le_right _ _)

/-- Clause 2(e) preserves heights below `θ + ω`. -/
theorem Targets.HeightClauseEven.htPresBelow (h : Targets.HeightClauseEven p α a b) :
    HtPresBelow p a b (ω * α + ω) :=
  limit_height_iff_htPresBelow.1 h

/-- Clause 3(d) preserves heights below `θ`. -/
theorem Targets.HeightClauseLimit.htPresBelow (h : Targets.HeightClauseLimit p α a b) :
    HtPresBelow p a b (ω * α) :=
  limit_height_iff_htPresBelow.1 h

/-- Each of the three height clauses preserves heights below `θ`. -/
theorem htPresBelow_of_heightClause
    (h : Targets.HeightClauseOdd p α a b ∨ Targets.HeightClauseEven p α a b ∨
      Targets.HeightClauseLimit p α a b) :
    HtPresBelow p a b (ω * α) := by
  rcases h with h | h | h
  · exact h.htPresBelow
  · exact h.htPresBelow.mono le_self_add
  · exact h.htPresBelow

end HeightClauses

/-! ### Moving the socle along `g` -/

section Transport

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ} {a : Fin n → A}
  {b : Fin n → B}

/-- **Lemma 3.2(iii), pointwise.** Under (a) and height preservation below `l`, for `β < l`:
`b' ∈ P^B_β ↔ g b' ∈ P^A_β`. -/
theorem mem_socle_iff_of_htPresBelow (hq : QFEquiv a b) {l β : Ordinal.{u}}
    (hh : HtPresBelow p a b l) (hβ : β < l) (c : Fin n → ℤ) :
    tupleComb b c ∈ socle p B β ↔ tupleComb a c ∈ socle p A β := by
  have hβl : (β : WithTop Ordinal.{u}) ≤ l := WithTop.coe_le_coe.2 hβ.le
  have key : (β : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ↔
      (β : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c) :=
    ⟨fun hb => (le_min_iff.1 (hh c ▸ le_min hb hβl)).1,
      fun ha => (le_min_iff.1 ((hh c).symm ▸ le_min ha hβl)).1⟩
  rw [mem_socle, mem_socle, ← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff, key,
    hq.nsmul_tupleComb_eq_zero_iff p]

/-- Pointwise, under height nondecrease below `l`, for `β < l`: `b' ∈ P^B_β → g b' ∈ P^A_β`. -/
theorem mem_socle_of_htNondecBelow (hq : QFEquiv a b) {l β : Ordinal.{u}}
    (hh : HtNondecBelow p a b l) (hβ : β < l) (c : Fin n → ℤ)
    (hb : tupleComb b c ∈ socle p B β) : tupleComb a c ∈ socle p A β := by
  have hβl : (β : WithTop Ordinal.{u}) ≤ l := WithTop.coe_le_coe.2 hβ.le
  rw [mem_socle, ← coe_le_ulmHeight_iff] at hb ⊢
  refine ⟨(le_min_iff.1 ((le_min hb.1 hβl).trans (hh c))).1, ?_⟩
  exact (hq.nsmul_tupleComb_eq_zero_iff p c).1 hb.2

/-- `g` carries `F ∩ P^B_β` onto `E ∩ P^A_β` (given pointwise), so the dimensions agree. -/
theorem fpDim_socle_inf_eq_of_forall [Fact p.Prime] (hq : QFEquiv a b) {β : Ordinal.{u}}
    (hm : ∀ c : Fin n → ℤ, tupleComb b c ∈ socle p B β ↔ tupleComb a c ∈ socle p A β) :
    fpDim p (socle p B β ⊓ tupleSpan b) ⊥ = fpDim p (socle p A β ⊓ tupleSpan a) ⊥ := by
  refine fpDim_eq_fpDim_of_addEquiv hq.addEquiv inf_le_right inf_le_right
    (((mulP p B).monotone inf_le_left).trans (mulP_socle_le β ⊥))
    (((mulP p A).monotone inf_le_left).trans (mulP_socle_le β ⊥)) (fun y => ?_) (fun y _ => ?_)
  · obtain ⟨c, hc⟩ := mem_tupleSpan.1 y.2
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, hq.addEquiv_coe_of_eq hc, ← hc]
    exact ⟨fun h => ⟨(hm c).1 h.1, tupleComb_mem_tupleSpan a c⟩,
      fun h => ⟨(hm c).2 h.1, tupleComb_mem_tupleSpan b c⟩⟩
  · rw [AddSubgroup.mem_bot, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero,
      ZeroMemClass.coe_eq_zero, AddEquivClass.map_eq_zero_iff]

/-- `g` carries `F ∩ P^B_β` into `E ∩ P^A_β` (given pointwise), so the dimension does not drop. -/
theorem fpDim_socle_inf_le_of_forall [Fact p.Prime] (hq : QFEquiv a b) {β : Ordinal.{u}}
    (hm : ∀ c : Fin n → ℤ, tupleComb b c ∈ socle p B β → tupleComb a c ∈ socle p A β) :
    fpDim p (socle p B β ⊓ tupleSpan b) ⊥ ≤ fpDim p (socle p A β ⊓ tupleSpan a) ⊥ := by
  set X := socle p B β ⊓ tupleSpan b
  set Y := socle p A β ⊓ tupleSpan a
  have hXY : ∀ x : X, ((hq.addEquiv (AddSubgroup.inclusion inf_le_right x) : A)) ∈ Y := by
    intro x
    obtain ⟨c, hc⟩ := mem_tupleSpan.1 (AddSubgroup.inclusion (inf_le_right : X ≤ _) x).2
    rw [hq.addEquiv_coe_of_eq hc]
    refine ⟨hm c ?_, tupleComb_mem_tupleSpan a c⟩
    rw [hc]
    exact (x.2 : (x : B) ∈ X).1
  let φ : X →+ Y := AddMonoidHom.codRestrict
    (((tupleSpan a).subtype.comp hq.addEquiv.toAddMonoidHom).comp
      (AddSubgroup.inclusion inf_le_right)) Y hXY
  have hφ : ∀ x : X, (φ x : A) = hq.addEquiv (AddSubgroup.inclusion inf_le_right x) :=
    fun _ => rfl
  refine fpDim_le_of_injective_hom φ
    (((mulP p B).monotone inf_le_left).trans (mulP_socle_le β ⊥))
    (((mulP p A).monotone inf_le_left).trans (mulP_socle_le β ⊥)) (fun x hx => ?_)
    (fun x hx => ?_)
  · rw [AddSubgroup.mem_bot] at hx ⊢
    rw [hφ, ZeroMemClass.coe_eq_zero, AddEquivClass.map_eq_zero_iff]
    exact Subtype.ext hx
  · rw [AddSubgroup.mem_bot] at hx ⊢
    rw [hφ, ZeroMemClass.coe_eq_zero, AddEquivClass.map_eq_zero_iff] at hx
    exact congrArg Subtype.val hx

/-- **Rooms from (b*)** (Lemma 3.2(iii), Corollary 1.2(iii), at one level): under (a), if `g`
matches membership in `B_β`, `A_β` and `dim P^A_β = dim P^B_β`, the rooms at `β` agree. The finite
part `dim (P_β ∩ ⟨b̄⟩)` is cancelled (`socleDim_eq_roomDim_add`). -/
theorem roomDim_eq_of_socleDim_eq [Fact p.Prime] [IsPPrimary p B] (hq : QFEquiv a b)
    {β : Ordinal.{u}}
    (hmem : ∀ c, tupleComb b c ∈ ulmSubgroup p B β ↔ tupleComb a c ∈ ulmSubgroup p A β)
    (hs : socleDim p A β = socleDim p B β) :
    roomDim p (tupleSpan b) β = roomDim p (tupleSpan a) β := by
  have : Finite (tupleSpan b) := tupleSpan_finite p (Fact.out : p.Prime).ne_zero b
  have hm : ∀ c : Fin n → ℤ, tupleComb b c ∈ socle p B β ↔ tupleComb a c ∈ socle p A β :=
    fun c => by rw [mem_socle, mem_socle, hmem c, hq.nsmul_tupleComb_eq_zero_iff p]
  rw [socleDim_eq_roomDim_add (tupleSpan a), socleDim_eq_roomDim_add (tupleSpan b),
    ← fpDim_socle_inf_eq_of_forall hq hm] at hs
  exact (add_right_cancel_of_lt_aleph0 (fpDim_socle_inf_lt_aleph0 _ β) hs).symm

end Transport

/-! ### Lemma 3.2 and Corollary 1.2(iii) -/

section LemmaSocle

variable [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Lemma 3.2(i)**: under 1(a), 1(d), 1(e), `dim P^B_β ≤ dim P^A_β` in the window. -/
theorem socleDim_le_of_odd {α : Ordinal.{u}} {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (hq : QFEquiv a b) {β : Ordinal.{u}} (hβ : β < ω * α + ω)
    (hd : roomDim p (tupleSpan b) β + tupleJumpKerDim p a b β ≤ roomDim p (tupleSpan a) β)
    (he : Targets.HeightClauseOdd p α a b) : socleDim p B β ≤ socleDim p A β := by
  rw [socleDim_eq_roomDim_add (tupleSpan b), socleDim_eq_roomDim_add (tupleSpan a)]
  exact add_le_add (le_self_add.trans hd)
    (fpDim_socle_inf_le_of_forall hq (mem_socle_of_htNondecBelow hq he.htNondecBelow hβ))

/-- **Target `LemmaSocle`** ([BF, Lemma 3.2]), no classical input. -/
theorem lemmaSocle : Targets.LemmaSocle.{u} p := by
  intro A B _ _ _ _ _ _ α n a b
  refine ⟨fun hq hd he β hθβ hβ => socleDim_le_of_odd hq hβ (hd β hθβ hβ) he,
    fun hq hd he β hθβ hβ => ?_, fun hq hh β hβ c => mem_socle_iff_of_htPresBelow hq hh hβ c⟩
  rw [socleDim_eq_roomDim_add (tupleSpan b), socleDim_eq_roomDim_add (tupleSpan a), hd β hθβ hβ,
    fpDim_socle_inf_eq_of_forall hq (mem_socle_iff_of_htPresBelow hq he.htPresBelow hβ)]

/-- **Target `RoomBstar`** ([BF, Corollary 1.2(iii)]), no classical input: given (a)
and a height clause, (b*) is equivalent to equality of the rooms below `θ`. -/
theorem roomBstar : Targets.RoomBstar.{u} p := by
  intro A B _ _ _ _ _ _ α _ n a b hq hh
  have : Finite (tupleSpan b) := tupleSpan_finite p (Fact.out : p.Prime).ne_zero b
  refine forall₂_congr fun β hβ => ?_
  rw [socleDim_eq_roomDim_add (tupleSpan a), socleDim_eq_roomDim_add (tupleSpan b),
    ← fpDim_socle_inf_eq_of_forall hq
      (mem_socle_iff_of_htPresBelow hq (htPresBelow_of_heightClause hh) hβ)]
  exact ⟨add_right_cancel_of_lt_aleph0 (fpDim_socle_inf_lt_aleph0 _ β), fun h => by rw [h]⟩

end LemmaSocle

/-! ### Lemma 6.1: the odd case split -/

section OddCaseSplit

variable [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- If `Room(G, θ + ω)` fails then `d_G` is finite and `λ_G < θ + ω` (Fact S). -/
theorem divisibleRank_lt_and_reducedLength_lt_of_not_room (hZ : Targets.ZippinB.{u} p)
    {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G] {ζ : Ordinal.{u}}
    (hζ : ∃ α : Ordinal.{u}, ζ = ω * α + ω) (h : ¬ Room p G ζ) :
    ∃ β < ζ, socleDim p G β < ℵ₀ ∧ divisibleRank p G < ℵ₀ ∧ reducedLength p G < ζ := by
  obtain ⟨α, rfl⟩ := hζ
  simp only [Room, not_forall] at h
  obtain ⟨β, hβ, hne⟩ := h
  have hfin : socleDim p G β < ℵ₀ := lt_of_le_of_ne (socleDim_le_aleph0 β) hne
  exact ⟨β, hβ, hfin, divisibleRank_lt_aleph0_of_socleDim_lt hfin,
    (reducedLength_lt_of_socleDim_lt hZ hfin).trans_le
      (Ordinal.add_omega0_le_omega0_mul_add_omega0 hβ)⟩

/-- **(O1), consequences**: if `u_A = u_B` and `dim P^A = dim P^B` below `θ` and `λ_A < θ`, then
`A ≅ B` (Lemma 4.2 for the reduced parts, divisible classification for the divisible parts). -/
theorem nonempty_addEquiv_of_reducedLength_lt (hZ : Targets.ZippinB.{u} p)
    (hU : Targets.Ulm.{u} p) [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]
    {θ : Ordinal.{u}} (hθ : ∃ α : Ordinal.{u}, θ = ω * α)
    (hc : ∀ β < θ, ulmDim p B β = ulmDim p A β) (hs : ∀ β < θ, socleDim p A β = socleDim p B β)
    (hA : reducedLength p A < θ) : Nonempty (A ≃+ B) := by
  obtain ⟨RA, hRA⟩ := exists_isCompl_divisiblePart (p := p) (G := A)
  obtain ⟨RB, hRB⟩ := exists_isCompl_divisiblePart (p := p) (G := B)
  have hB := reducedLength_lt_of_ulmDim_eq hZ hθ hc hA
  obtain ⟨heq, ⟨eR⟩⟩ := reducedLength_eq_and_nonempty_addEquiv hZ hU hθ
    (fun β hβ => (hc β hβ).symm) hB hRA hRB
  have hd : divisibleRank p A = divisibleRank p B := by
    have := hs _ hA
    rwa [socleDim_of_reducedLength_le le_rfl, socleDim_of_reducedLength_le heq.ge] at this
  obtain ⟨eD⟩ := nonempty_addEquiv_of_divisibleRank_eq (p := p) (G := divisiblePart p A)
    (H := divisiblePart p B) divisiblePart_divisiblePart divisiblePart_divisiblePart
    (by rw [divisibleRank_divisiblePart, divisibleRank_divisiblePart, hd])
  obtain ⟨eA⟩ := nonempty_prod_addEquiv_of_isCompl hRA
  obtain ⟨eB⟩ := nonempty_prod_addEquiv_of_isCompl hRB
  exact ⟨eA.symm.trans ((AddEquiv.prodCongr eD eR).trans eB)⟩

omit [Fact p.Prime] in
/-- **(O1), heights**: under 1(e), if `λ_A, λ_B < θ` then `g` preserves all heights (an element
of height `≥ θ` has height `⊤`). -/
theorem ulmHeight_eq_of_heightClauseOdd {α : Ordinal.{u}} {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (he : Targets.HeightClauseOdd p α a b) (hA : reducedLength p A < ω * α)
    (hB : reducedLength p B < ω * α) (c : Fin n → ℤ) :
    ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) := by
  rcases he c with ⟨hxy, -⟩ | ⟨hx, hy⟩
  · exact hxy
  · have hbt : ulmHeight p B (tupleComb b c) = ⊤ :=
      (coe_le_ulmHeight_iff_eq_top_of_le hB.le _).1 hx
    rw [hbt, min_eq_right le_top] at hy
    rw [hbt, eq_comm]
    exact (coe_le_ulmHeight_iff_eq_top_of_le (hA.le.trans le_self_add) _).1 hy

/-- **Target `OddCaseSplit`** ([BF, Lemma 6.1]), from Zippin (b) and Ulm. -/
theorem oddCaseSplit (hZ : Targets.ZippinB.{u} p) (hU : Targets.Ulm.{u} p) :
    Targets.OddCaseSplit.{u} p := by
  intro A B _ _ _ _ _ _ α _ n a b hc hd he hs
  dsimp only
  have hθ : ∃ α' : Ordinal.{u}, ω * α = ω * α' := ⟨α, rfl⟩
  have hζ : ∃ α' : Ordinal.{u}, ω * α + ω = ω * α' + ω := ⟨α, rfl⟩
  have : Finite (tupleSpan b) := tupleSpan_finite p (Fact.out : p.Prime).ne_zero b
  -- (L) and (O1) exclude each other.
  have hLO1 : ¬ (Room p A (ω * α + ω) ∧
      (reducedLength p A < ω * α ∧ divisibleRank p A < ℵ₀)) := by
    rintro ⟨hL, hA, hdA⟩
    have := hL _ (hA.trans_le le_self_add)
    rw [socleDim_of_reducedLength_le le_rfl] at this
    exact hdA.ne this
  refine ⟨⟨?_, hLO1, fun h => h.2.2.2 h.1, fun h => (not_lt.2 h.2.1) h.1.1⟩, ?_, ?_, ?_⟩
  · -- one of the three holds
    by_cases hL : Room p A (ω * α + ω)
    · exact Or.inl hL
    obtain ⟨-, -, -, hdA, hlA⟩ := divisibleRank_lt_and_reducedLength_lt_of_not_room hZ hζ hL
    by_cases hA : reducedLength p A < ω * α
    · exact Or.inr (Or.inl ⟨hA, hdA⟩)
    · exact Or.inr (Or.inr ⟨not_lt.1 hA, hlA, hL⟩)
  · -- (L) gives `Room(B, θ)` by (b*)
    intro hL β hβ
    rw [← hs β hβ]
    exact hL β (hβ.trans_le le_self_add)
  · -- (O1)
    rintro ⟨hA, -⟩
    have hB := reducedLength_lt_of_ulmDim_eq hZ hθ hc hA
    exact ⟨nonempty_addEquiv_of_reducedLength_lt hZ hU hθ hc hs hA,
      ulmHeight_eq_of_heightClauseOdd he hA hB⟩
  · -- (O2)
    rintro ⟨hθA, -, hL⟩
    obtain ⟨β, hβ, hfinA, -, -⟩ := divisibleRank_lt_and_reducedLength_lt_of_not_room hZ hζ hL
    have hfinB : socleDim p B β < ℵ₀ := by
      rcases lt_or_ge β (ω * α) with hβθ | hθβ
      · exact hs β hβθ ▸ hfinA
      · rw [socleDim_eq_roomDim_add (tupleSpan b)]
        refine add_lt_aleph0 ?_ (fpDim_socle_inf_lt_aleph0 _ β)
        exact ((le_self_add.trans (hd β hθβ hβ)).trans (roomDim_le_socleDim _ β)).trans_lt hfinA
    refine ⟨not_lt.1 fun hB => (not_lt.2 hθA) ?_,
      (reducedLength_lt_of_socleDim_lt hZ hfinB).trans_le
        (Ordinal.add_omega0_le_omega0_mul_add_omega0 hβ)⟩
    exact reducedLength_lt_of_ulmDim_eq hZ hθ (fun β hβ => (hc β hβ).symm) hB

end OddCaseSplit

end AbelianPGroups
