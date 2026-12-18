/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main

/-!
# Theorem W and Theorem C for elementary abelian `p`-groups

An abelian group `G` with `p • x = 0` for every `x` (`IsElementary p G`) is a vector space over
`𝔽_p`. For such groups every invariant of Theorem W collapses to one or two numbers:

* `G_0 = G` and `G_β = 0` for `β ≥ 1`; so `P_0 = G`, `P_β = 0` for `β ≥ 1`;
* `dim P_0 = u_G(0) = dim G` (`edim p G := fpDim p ⊤ ⊥`), and `dim P_β = u_G(β) = 0` for `β ≥ 1`;
* for a subgroup `E`: room and Hill invariant at `0` are both `dim G/E` (`codim p E`), and both
  vanish at `β ≥ 1`; the jump spaces are `0` (since `pE = 0`), so the kernel term is `0`;
* heights: `h(0) = ∞`, `h(x) = 0` for `x ≠ 0`, so clause (a) already gives equal heights.

Orientation as in the library: `BFRel γ a b` is `(A, ā) ≤_γ (B, b̄)`, challenges in `B`, answers
in `A`.

## Main results (countable `A`, `B`, both elementary, `p` prime)
* Empty tuples (from Theorem C): `bfRel_one_elim0_iff` (`A ≤_1 B ↔ dim B ≤ dim A`),
  `bfRel_two_elim0_iff` (`A ≤_2 B ↔ dim A = dim B`), and for every `2 ≤ γ < ω₁`,
  `bfRel_elim0_iff_of_two_le` (`A ≤_γ B ↔ dim A = dim B`).
* Tuples (from Theorem W): `bfRel_one_iff` (`(A, ā) ≤_1 (B, b̄)` iff `ā`, `b̄` have the same
  linear relations and `dim B/⟨b̄⟩ ≤ dim A/⟨ā⟩`), `bfRel_two_iff` (same relations and
  `dim B/⟨b̄⟩ = dim A/⟨ā⟩`), `bfRel_iff_of_two_lt` (for `2 < γ < ω₁`: same relations and
  `dim A = dim B`), and `bfRel_iff_of_two_le` (for `2 ≤ γ < ω₁`: same relations and
  `dim B/⟨b̄⟩ = dim A/⟨ā⟩`).
* The clause computations `oddClauses_zero_iff`, `oddClauses_iff_of_ne_zero`,
  `evenClauses_zero_iff`, `evenClauses_iff_of_ne_zero`, `limitClauses_iff_of_ne_zero`.
* `edim_eq_rank`: for a `ZMod p`-module, `edim` is `Module.rank`; `edim_le_aleph0`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Wider.VectorSpaces

/-! ### Small ordinal facts -/

theorem one_le_of_ne_zero {β : Ordinal.{u}} (hβ : β ≠ 0) : 1 ≤ β :=
  Order.one_le_iff_ne_zero.2 hβ

theorem eq_zero_or_one_of_lt_two {x : Ordinal.{u}} (hx : x < 2) : x = 0 ∨ x = 1 :=
  Order.le_one_iff.1 (Order.lt_two_iff.1 hx)

private theorem eq_zero_or_one_le (β : Ordinal.{u}) : β = 0 ∨ 1 ≤ β :=
  (eq_or_ne β 0).imp_right one_le_of_ne_zero

/-! ### One group -/

section OneGroup

variable (p : ℕ) (G : Type u) [AddCommGroup G]

/-- `G` is elementary: `p • x = 0` for every `x` (a vector space over `𝔽_p`). -/
def IsElementary : Prop := ∀ x : G, p • x = 0

/-- `dim G`, as `fpDim p ⊤ ⊥` (a cardinal; `≤ ℵ₀` for countable `G`). -/
noncomputable def edim : Cardinal.{u} := fpDim p (⊤ : AddSubgroup G) ⊥

variable {G}

/-- `dim G/E`, as `fpDim p ⊤ E`. -/
noncomputable def codim (E : AddSubgroup G) : Cardinal.{u} := fpDim p (⊤ : AddSubgroup G) E

variable {p}

theorem codim_bot : codim p (⊥ : AddSubgroup G) = edim p G := rfl

theorem edim_le_aleph0 [Countable G] : edim p G ≤ ℵ₀ := fpDim_le_aleph0 _ _

/-- For a `ZMod p`-module, `edim` is the rank. -/
theorem edim_eq_rank [Module (ZMod p) G] : edim p G = Module.rank (ZMod p) G :=
  fpDim_top_bot_eq_rank

/-- A `ZMod p`-module is elementary. -/
theorem isElementary_of_module [Module (ZMod p) G] : IsElementary p G := by
  intro x
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

namespace IsElementary

variable (h : IsElementary p G)
include h

theorem isPPrimary : IsPPrimary p G := ⟨fun x => ⟨1, by rw [pow_one]; exact h x⟩⟩

theorem mulP_eq_bot (E : AddSubgroup G) : mulP p G E = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_mulP.1 hx
    exact AddSubgroup.mem_bot.2 (h y)

theorem ulmSubgroup_one_eq_bot : ulmSubgroup p G 1 = ⊥ := by
  rw [← zero_add (1 : Ordinal.{u}), ulmSubgroup_add_one, ulmSubgroup_zero, h.mulP_eq_bot]

theorem ulmSubgroup_eq_bot {β : Ordinal.{u}} (hβ : 1 ≤ β) : ulmSubgroup p G β = ⊥ :=
  eq_bot_iff.2 ((ulmSubgroup_le_of_le hβ).trans h.ulmSubgroup_one_eq_bot.le)

theorem socle_zero : socle p G 0 = ⊤ := by
  ext x
  simp only [mem_socle, ulmSubgroup_zero, AddSubgroup.mem_top, true_and, iff_true]
  exact h x

theorem socle_eq_bot {β : Ordinal.{u}} (hβ : 1 ≤ β) : socle p G β = ⊥ :=
  eq_bot_iff.2 ((socle_le_ulmSubgroup β).trans (h.ulmSubgroup_eq_bot hβ).le)

theorem socleDim_zero : socleDim p G 0 = edim p G := by
  rw [socleDim, h.socle_zero]
  rfl

theorem ulmDim_zero : ulmDim p G 0 = edim p G := by
  rw [ulmDim, zero_add, h.socle_zero, h.socle_eq_bot le_rfl]
  rfl

theorem roomDim_zero (E : AddSubgroup G) : roomDim p E 0 = codim p E := by
  rw [roomDim, h.socle_zero]
  rfl

theorem hillDim_zero (E : AddSubgroup G) : hillDim p E 0 = codim p E := by
  rw [hillDim, zero_add, h.ulmSubgroup_one_eq_bot, sup_bot_eq, h.socle_zero]
  rfl

theorem ulmHeight_of_ne_zero {x : G} (hx : x ≠ 0) :
    ulmHeight p G x = ((0 : Ordinal.{u}) : WithTop Ordinal.{u}) := by
  rw [ulmHeight_eq_coe_iff, zero_add, h.ulmSubgroup_one_eq_bot, ulmSubgroup_zero]
  exact ⟨AddSubgroup.mem_top x, by rwa [AddSubgroup.mem_bot]⟩

section Prime

variable [Fact p.Prime]

theorem socleDim_of_one_le {β : Ordinal.{u}} (hβ : 1 ≤ β) : socleDim p G β = 0 := by
  rw [socleDim, h.socle_eq_bot hβ]
  exact fpDim_of_le le_rfl

theorem ulmDim_of_one_le {β : Ordinal.{u}} (hβ : 1 ≤ β) : ulmDim p G β = 0 := by
  rw [ulmDim, h.socle_eq_bot hβ]
  exact fpDim_of_le bot_le

theorem roomDim_of_one_le (E : AddSubgroup G) {β : Ordinal.{u}} (hβ : 1 ≤ β) :
    roomDim p E β = 0 := by
  rw [roomDim, h.socle_eq_bot hβ]
  exact fpDim_of_le bot_le

theorem hillDim_of_one_le (E : AddSubgroup G) {β : Ordinal.{u}} (hβ : 1 ≤ β) :
    hillDim p E β = 0 := by
  rw [hillDim, h.socle_eq_bot hβ]
  exact fpDim_of_le bot_le

/-- `dim G = dim G/E + dim E`. -/
theorem codim_add_fpDim (E : AddSubgroup G) : codim p E + fpDim p E ⊥ = edim p G :=
  fpDim_add_fpDim bot_le le_top (h.mulP_eq_bot ⊤).le

end Prime

end IsElementary

end OneGroup

/-! ### Two groups -/

section TwoGroups

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
  {a : Fin n → A} {b : Fin n → B}

theorem tupleSpan_fg (a : Fin n → A) : (tupleSpan a).FG :=
  (AddSubgroup.fg_iff _).2 ⟨Set.range a, rfl, Set.finite_range a⟩

/-- In elementary groups the height of an element depends only on whether it is `0`. -/
theorem ulmHeight_eq_ulmHeight (hA : IsElementary p A) (hB : IsElementary p B) {x : A} {y : B}
    (hxy : x = 0 ↔ y = 0) : ulmHeight p A x = ulmHeight p B y := by
  by_cases hx : x = 0
  · rw [hx, hxy.1 hx, ulmHeight_zero, ulmHeight_zero]
  · rw [hA.ulmHeight_of_ne_zero hx, hB.ulmHeight_of_ne_zero (mt hxy.2 hx)]

/-- Clause (a) gives equal heights (`h_B(b') = h_A(g b')`). -/
theorem heights_eq (hA : IsElementary p A) (hB : IsElementary p B) (hq : QFEquiv a b)
    (c : Fin n → ℤ) : ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) :=
  ulmHeight_eq_ulmHeight hB hA (hq c).symm

theorem odd_height_of_eq {x y : WithTop Ordinal.{u}} {θ θ' : Ordinal.{u}} (hxy : x = y) :
    (x = y ∧ x < (θ : WithTop Ordinal.{u})) ∨
      ((θ : WithTop Ordinal.{u}) ≤ x ∧ min x (θ' : WithTop Ordinal.{u}) ≤ y) := by
  rcases lt_or_ge x θ with h | h
  · exact Or.inl ⟨hxy, h⟩
  · exact Or.inr ⟨h, (min_le_left _ _).trans hxy.le⟩

theorem even_height_of_eq {x y : WithTop Ordinal.{u}} {θ : Ordinal.{u}} (hxy : x = y) :
    (x = y ∧ x < (θ : WithTop Ordinal.{u})) ∨
      ((θ : WithTop Ordinal.{u}) ≤ x ∧ (θ : WithTop Ordinal.{u}) ≤ y) := by
  rcases lt_or_ge x θ with h | h
  · exact Or.inl ⟨hxy, h⟩
  · exact Or.inr ⟨h, h.trans hxy.le⟩

variable [Fact p.Prime]

/-- The kernel term of clause 1(d) vanishes: the jump spaces of an elementary group are `0`. -/
theorem tupleJumpKerDim_eq_zero (hB : IsElementary p B) (a : Fin n → A) (b : Fin n → B)
    (β : Ordinal.{u}) : tupleJumpKerDim p a b β = 0 := by
  have hle : tupleJumpKer p a b β ≤ jumpDen p (tupleSpan b) β := by
    refine (tupleJumpKer_le_jumpNum a b β).trans ?_
    rw [jumpNum, hB.mulP_eq_bot, bot_inf_eq]
    exact bot_le
  exact fpDim_of_le hle

theorem socleDim_eq_of_edim_eq (hA : IsElementary p A) (hB : IsElementary p B)
    (he : edim p A = edim p B) (β : Ordinal.{u}) : socleDim p A β = socleDim p B β := by
  rcases eq_zero_or_one_le β with rfl | hβ
  · rw [hA.socleDim_zero, hB.socleDim_zero, he]
  · rw [hA.socleDim_of_one_le hβ, hB.socleDim_of_one_le hβ]

theorem ulmDim_eq_of_edim_eq (hA : IsElementary p A) (hB : IsElementary p B)
    (he : edim p A = edim p B) (β : Ordinal.{u}) : ulmDim p B β = ulmDim p A β := by
  rcases eq_zero_or_one_le β with rfl | hβ
  · rw [hA.ulmDim_zero, hB.ulmDim_zero, he]
  · rw [hA.ulmDim_of_one_le hβ, hB.ulmDim_of_one_le hβ]

omit [Fact p.Prime] in
/-- Under clause (a) the spans have the same (finite) dimension. -/
theorem fpDim_tupleSpan_eq (hA : IsElementary p A) (hB : IsElementary p B) (hq : QFEquiv a b) :
    fpDim p (tupleSpan b) ⊥ = fpDim p (tupleSpan a) ⊥ := by
  refine fpDim_eq_of_bijective_hom hq.addEquiv.toAddMonoidHom (hB.mulP_eq_bot _).le
    (hA.mulP_eq_bot _).le (fun x hx => ?_) (fun x hx => ?_) fun y => ⟨hq.addEquiv.symm y, by simp⟩
  · simp [show x = 0 from Subtype.ext (AddSubgroup.mem_bot.1 hx)]
  · simpa using hx

/-- Under clause (a): `dim A = dim B` iff `dim B/⟨b̄⟩ = dim A/⟨ā⟩` (finite cancellation). -/
theorem edim_eq_iff_codim_eq (hA : IsElementary p A) (hB : IsElementary p B) (hq : QFEquiv a b) :
    edim p A = edim p B ↔ codim p (tupleSpan b) = codim p (tupleSpan a) := by
  rw [← hA.codim_add_fpDim (tupleSpan a), ← hB.codim_add_fpDim (tupleSpan b),
    fpDim_tupleSpan_eq hA hB hq]
  have hfin : fpDim p (tupleSpan a) ⊥ < ℵ₀ := fpDim_lt_aleph0_of_fg (tupleSpan_fg a) ⊥
  exact ⟨fun h => (add_right_cancel_of_lt_aleph0 hfin h).symm, fun h => by rw [h]⟩

/-! ### The clauses of Theorem W, computed -/

/-- Part 1 at `α = 0` (level 1). -/
theorem oddClauses_zero_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    OddClauses p 0 a b ↔ QFEquiv a b ∧ codim p (tupleSpan b) ≤ codim p (tupleSpan a) := by
  refine ⟨fun h => ⟨h.a_iso, ?_⟩, fun ⟨hq, hle⟩ => ?_⟩
  · have := h.d_room 0 (by simp) (by simp)
    rwa [hA.roomDim_zero, hB.roomDim_zero, tupleJumpKerDim_eq_zero hB, add_zero] at this
  · exact
      { a_iso := hq
        c_ulm := fun β hβ => by simp at hβ
        d_room := fun β _ _ => by
          rw [tupleJumpKerDim_eq_zero hB, add_zero]
          rcases eq_zero_or_one_le β with rfl | hβ
          · rwa [hA.roomDim_zero, hB.roomDim_zero]
          · rw [hA.roomDim_of_one_le _ hβ, hB.roomDim_of_one_le _ hβ]
        e_height := fun c => odd_height_of_eq (heights_eq hA hB hq c)
        bstar_socle := fun β hβ => by simp at hβ }

theorem omega_mul_pos {α : Ordinal.{u}} (hα : α ≠ 0) : 0 < ω * α :=
  pos_iff_ne_zero.2 (mul_ne_zero omega0_pos.ne' hα)

/-- Part 1 at `α ≠ 0` (level `2α + 1 ≥ 3`). -/
theorem oddClauses_iff_of_ne_zero (hA : IsElementary p A) (hB : IsElementary p B)
    {α : Ordinal.{u}} (hα : α ≠ 0) :
    OddClauses p α a b ↔ QFEquiv a b ∧ edim p A = edim p B := by
  have hθ := omega_mul_pos hα
  have h1 : ∀ β, ω * α ≤ β → 1 ≤ β := fun β hβ => one_le_of_ne_zero (hθ.trans_le hβ).ne'
  refine ⟨fun h => ⟨h.a_iso, ?_⟩, fun ⟨hq, he⟩ => ?_⟩
  · have := h.bstar_socle 0 hθ
    rwa [hA.socleDim_zero, hB.socleDim_zero] at this
  · exact
      { a_iso := hq
        c_ulm := fun β _ => ulmDim_eq_of_edim_eq hA hB he β
        d_room := fun β hβ _ => by
          rw [hA.roomDim_of_one_le _ (h1 β hβ), hB.roomDim_of_one_le _ (h1 β hβ),
            tupleJumpKerDim_eq_zero hB, add_zero]
        e_height := fun c => odd_height_of_eq (heights_eq hA hB hq c)
        bstar_socle := fun β _ => socleDim_eq_of_edim_eq hA hB he β }

/-- Part 2 at `α = 0` (level 2). -/
theorem evenClauses_zero_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    EvenClauses p 0 a b ↔ QFEquiv a b ∧ codim p (tupleSpan b) = codim p (tupleSpan a) := by
  refine ⟨fun h => ⟨h.a_iso, ?_⟩, fun ⟨hq, he⟩ => ?_⟩
  · have := h.d_room 0 (by simp) (by simp)
    rwa [hA.roomDim_zero, hB.roomDim_zero] at this
  · exact
      { a_iso := hq
        c_ulm := fun β hβ => by simp at hβ
        d_hill := fun β _ _ => by
          rcases eq_zero_or_one_le β with rfl | hβ
          · rw [hA.hillDim_zero, hB.hillDim_zero]
            exact he.le
          · rw [hA.hillDim_of_one_le _ hβ, hB.hillDim_of_one_le _ hβ]
        d_room := fun β _ _ => by
          rcases eq_zero_or_one_le β with rfl | hβ
          · rwa [hA.roomDim_zero, hB.roomDim_zero]
          · rw [hA.roomDim_of_one_le _ hβ, hB.roomDim_of_one_le _ hβ]
        e_height := fun c => even_height_of_eq (heights_eq hA hB hq c)
        bstar_socle := fun β hβ => by simp at hβ }

/-- Part 2 at `α ≠ 0` (level `2α + 2 ≥ 4`). -/
theorem evenClauses_iff_of_ne_zero (hA : IsElementary p A) (hB : IsElementary p B)
    {α : Ordinal.{u}} (hα : α ≠ 0) :
    EvenClauses p α a b ↔ QFEquiv a b ∧ edim p A = edim p B := by
  have hθ := omega_mul_pos hα
  have h1 : ∀ β, ω * α ≤ β → 1 ≤ β := fun β hβ => one_le_of_ne_zero (hθ.trans_le hβ).ne'
  refine ⟨fun h => ⟨h.a_iso, ?_⟩, fun ⟨hq, he⟩ => ?_⟩
  · have := h.bstar_socle 0 hθ
    rwa [hA.socleDim_zero, hB.socleDim_zero] at this
  · exact
      { a_iso := hq
        c_ulm := fun β _ => ulmDim_eq_of_edim_eq hA hB he β
        d_hill := fun β hβ _ => by
          rw [hA.hillDim_of_one_le _ (h1 β hβ), hB.hillDim_of_one_le _ (h1 β hβ)]
        d_room := fun β hβ _ => by
          rw [hA.roomDim_of_one_le _ (h1 β hβ), hB.roomDim_of_one_le _ (h1 β hβ)]
        e_height := fun c => even_height_of_eq (heights_eq hA hB hq c)
        bstar_socle := fun β _ => socleDim_eq_of_edim_eq hA hB he β }

/-- Part 3 at `α ≠ 0`. -/
theorem limitClauses_iff_of_ne_zero (hA : IsElementary p A) (hB : IsElementary p B)
    {α : Ordinal.{u}} (hα : α ≠ 0) :
    LimitClauses p α a b ↔ QFEquiv a b ∧ edim p A = edim p B := by
  have hθ := omega_mul_pos hα
  refine ⟨fun h => ⟨h.a_iso, ?_⟩, fun ⟨hq, he⟩ => ?_⟩
  · have := h.bstar_socle 0 hθ
    rwa [hA.socleDim_zero, hB.socleDim_zero] at this
  · exact
      { a_iso := hq
        c_ulm := fun β _ => ulmDim_eq_of_edim_eq hA hB he β
        d_height := fun c => even_height_of_eq (heights_eq hA hB hq c)
        bstar_socle := fun β _ => socleDim_eq_of_edim_eq hA hB he β }

/-! ### The back-and-forth relations, with tuples -/

variable [Countable A] [Countable B]

/-- **Level 1, tuples.** `(A, ā) ≤_1 (B, b̄)` iff `ā`, `b̄` satisfy the same linear relations
and `dim B/⟨b̄⟩ ≤ dim A/⟨ā⟩`. -/
theorem bfRel_one_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    BFRel 1 a b ↔ QFEquiv a b ∧ codim p (tupleSpan b) ≤ codim p (tupleSpan a) := by
  have := hA.isPPrimary
  have := hB.isPPrimary
  rw [show (1 : Ordinal.{u}) = 2 * 0 + 1 by simp, TheoremW.oddPart p 0 (omega_pos 1) a b]
  exact oddClauses_zero_iff hA hB

/-- **Level 2, tuples.** `(A, ā) ≤_2 (B, b̄)` iff `ā`, `b̄` satisfy the same linear relations
and `dim B/⟨b̄⟩ = dim A/⟨ā⟩`. -/
theorem bfRel_two_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    BFRel 2 a b ↔ QFEquiv a b ∧ codim p (tupleSpan b) = codim p (tupleSpan a) := by
  have := hA.isPPrimary
  have := hB.isPPrimary
  rw [show (2 : Ordinal.{u}) = 2 * 0 + 2 by simp, TheoremW.evenPart p 0 (omega_pos 1) a b]
  exact evenClauses_zero_iff hA hB

/-- **Every level above 2, tuples.** For `2 < γ < ω₁`: `(A, ā) ≤_γ (B, b̄)` iff `ā`, `b̄`
satisfy the same linear relations and `dim A = dim B`. -/
theorem bfRel_iff_of_two_lt (hA : IsElementary p A) (hB : IsElementary p B) {γ : Ordinal.{u}}
    (h2 : 2 < γ) (hγ : γ < ω₁) : BFRel γ a b ↔ QFEquiv a b ∧ edim p A = edim p B := by
  have := hA.isPPrimary
  have := hB.isPPrimary
  have hα : ∀ {α k : Ordinal.{u}}, 2 * α + k < ω₁ → α < ω₁ := fun h =>
    ((Ordinal.le_mul_right _ zero_lt_two).trans le_self_add).trans_lt h
  rcases cases_two_mul_add γ with ⟨α, rfl⟩ | ⟨α, rfl⟩ | hl | rfl
  · have hα0 : α ≠ 0 := by rintro rfl; simp at h2
    rw [TheoremW.oddPart p α (hα hγ) a b]
    exact oddClauses_iff_of_ne_zero hA hB hα0
  · have hα0 : α ≠ 0 := by rintro rfl; simp at h2
    rw [TheoremW.evenPart p α (hα hγ) a b]
    exact evenClauses_iff_of_ne_zero hA hB hα0
  · rw [TheoremW.limitPart p γ hγ (Or.inl hl) a b]
    exact limitClauses_iff_of_ne_zero hA hB hl.ne_bot
  · exact absurd h2 (not_lt.2 zero_le)

/-- **Every level from 2 on, tuples, in quotient form.** For `2 ≤ γ < ω₁`:
`(A, ā) ≤_γ (B, b̄)` iff `ā`, `b̄` satisfy the same linear relations and
`dim B/⟨b̄⟩ = dim A/⟨ā⟩`. So the hierarchy stabilises at level 2. -/
theorem bfRel_iff_of_two_le (hA : IsElementary p A) (hB : IsElementary p B) {γ : Ordinal.{u}}
    (h2 : 2 ≤ γ) (hγ : γ < ω₁) :
    BFRel γ a b ↔ QFEquiv a b ∧ codim p (tupleSpan b) = codim p (tupleSpan a) := by
  rcases h2.lt_or_eq with h | rfl
  · rw [bfRel_iff_of_two_lt hA hB h hγ]
    exact and_congr_right fun hq => edim_eq_iff_codim_eq hA hB hq
  · exact bfRel_two_iff hA hB

/-! ### Empty tuples -/

/-- **Level 1, empty tuples** (from Theorem C): `A ≤_1 B` iff `dim B ≤ dim A`. -/
theorem bfRel_one_elim0_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    BFRel 1 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ edim p B ≤ edim p A := by
  have := hA.isPPrimary
  have := hB.isPPrimary
  rw [show (1 : Ordinal.{u}) = 2 * 0 + 1 by simp, TheoremC.oddPart p 0 (omega_pos 1)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.b1_socle 0 (by simp) (by simp)
    rwa [hA.socleDim_zero, hB.socleDim_zero] at this
  · exact
      { a_ulm := fun β hβ => by simp at hβ
        c_socle := fun β hβ => by simp at hβ
        b1_socle := fun β _ _ => by
          rcases eq_zero_or_one_le β with rfl | hβ
          · rwa [hA.socleDim_zero, hB.socleDim_zero]
          · rw [hA.socleDim_of_one_le hβ, hB.socleDim_of_one_le hβ] }

/-- **Level 2, empty tuples** (from Theorem C): `A ≤_2 B` iff `dim A = dim B`. -/
theorem bfRel_two_elim0_iff (hA : IsElementary p A) (hB : IsElementary p B) :
    BFRel 2 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ edim p A = edim p B := by
  have := hA.isPPrimary
  have := hB.isPPrimary
  rw [show (2 : Ordinal.{u}) = 2 * 0 + 2 by simp, TheoremC.evenPart p 0 (omega_pos 1)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.b2_socle 0 (by simp) (by simp)
    rw [hA.socleDim_zero, hB.socleDim_zero] at this
    exact this.symm
  · exact
      { a_ulm := fun β hβ => by simp at hβ
        c_socle := fun β hβ => by simp at hβ
        b2_ulm := fun β _ _ => (ulmDim_eq_of_edim_eq hA hB h β).le
        b2_socle := fun β _ _ => (socleDim_eq_of_edim_eq hA hB h β).symm }

/-- **Every level from 2 on, empty tuples.** For `2 ≤ γ < ω₁`: `A ≤_γ B` iff `dim A = dim B`
(dimensions are cardinals `≤ ℵ₀`). -/
theorem bfRel_elim0_iff_of_two_le (hA : IsElementary p A) (hB : IsElementary p B)
    {γ : Ordinal.{u}} (h2 : 2 ≤ γ) (hγ : γ < ω₁) :
    BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔ edim p A = edim p B := by
  rw [bfRel_iff_of_two_le hA hB h2 hγ, tupleSpan_elim0, tupleSpan_elim0, codim_bot, codim_bot]
  exact ⟨fun h => h.2.symm, fun h => ⟨qfEquiv_elim0 _ _, h.symm⟩⟩

/-- **The whole hierarchy, empty tuples.** For `γ < ω₁`: `A ≤_γ B` iff `γ = 0`, or `γ = 1` and
`dim B ≤ dim A`, or `dim A = dim B`. -/
theorem bfRel_elim0_iff (hA : IsElementary p A) (hB : IsElementary p B) {γ : Ordinal.{u}}
    (hγ : γ < ω₁) :
    BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      γ = 0 ∨ (γ = 1 ∧ edim p B ≤ edim p A) ∨ edim p A = edim p B := by
  rcases lt_or_ge γ 2 with h | h
  · rcases eq_zero_or_one_of_lt_two h with rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => bfRel_zero_iff.2 (qfEquiv_elim0 _ _)⟩
    · rw [bfRel_one_elim0_iff hA hB]
      refine ⟨fun h => Or.inr (Or.inl ⟨rfl, h⟩), ?_⟩
      rintro (h0 | ⟨-, h1⟩ | he)
      exacts [absurd h0 one_ne_zero, h1, he.ge]
  · rw [bfRel_elim0_iff_of_two_le hA hB h hγ]
    refine ⟨fun he => Or.inr (Or.inr he), ?_⟩
    rintro (rfl | ⟨rfl, -⟩ | he)
    exacts [absurd h (not_le.2 zero_lt_two), absurd h (not_le.2 one_lt_two), he]

end TwoGroups

/-! ### Vector spaces over `ZMod p` -/

section Modules

variable {p : ℕ} [Fact p.Prime] {V W : Type u} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod p) V] [Module (ZMod p) W] [Countable V] [Countable W]

/-- For countable `𝔽_p`-vector spaces: `V ≤_1 W` iff `rank W ≤ rank V`. -/
theorem module_bfRel_one_iff :
    BFRel 1 (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → W) ↔
      Module.rank (ZMod p) W ≤ Module.rank (ZMod p) V := by
  rw [bfRel_one_elim0_iff (isElementary_of_module (p := p)) (isElementary_of_module (p := p)),
    edim_eq_rank, edim_eq_rank]

/-- For countable `𝔽_p`-vector spaces and `2 ≤ γ < ω₁`: `V ≤_γ W` iff `rank V = rank W`. -/
theorem module_bfRel_iff_of_two_le {γ : Ordinal.{u}} (h2 : 2 ≤ γ) (hγ : γ < ω₁) :
    BFRel γ (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → W) ↔
      Module.rank (ZMod p) V = Module.rank (ZMod p) W := by
  rw [bfRel_elim0_iff_of_two_le (isElementary_of_module (p := p))
    (isElementary_of_module (p := p)) h2 hγ, edim_eq_rank, edim_eq_rank]

end Modules

end AbelianPGroups.Wider.VectorSpaces
