/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.TheoremW
import AbelianPGroups.BackForth.Transfer
import AbelianPGroups.Filtration.Proper
import AbelianPGroups.Invariants.InducedMapLemmas
import AbelianPGroups.Invariants.Lemmas
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.Targets.NoteResults

/-!
# Necessity at limit levels (Theorem W, part 3)

[BF, Theorem 3.1], part 3: if `α` is a limit or `0` and
`(A, ā) ≤_α (B, b̄)`, then (a), (b*), (c) and the height clause 3(d) hold. [BF] proves it with
Barker's formulas and the transfer facts (T1), (T2); here everything is proved by direct game
arguments, with no formulas.

**Orientation.** `BFRel γ a b` is `(A, ā) ≤_γ (B, b̄)`: challenges in the right-hand group `B`,
answers in the left-hand group `A` (`BackForth/Defs.lean`, pinned by `trapOrientation`). So a
`Σ`-type property (membership in `G_{ω·δ+k}` with `k ≥ 1`, "`dim ≥ m`") passes from right (`B`) to
left (`A`), and a `Π`-type property (membership in `G_{ω·δ}`) from left to right.

## The game argument
Write `β = ω·δ + k`. Membership `x ∈ G_{ω·δ}` is `Π_{2δ}` and `x ∈ G_{ω·δ+k}` (`k ≥ 1`) is
`Σ_{2δ+1}` ([Sc, Lemma 2.4]). The game forms of these facts and of the dimension transfers are in
`BackForth/Transfer.lean` (`BFRel.tupleComb_mem_ulmSubgroup`, `socleDim_eq_of_bfRel`,
`ulmDim_eq_of_bfRel`). At a limit `α`, `2δ + 2 < α` for every `δ < α`, and `≤_α` is symmetric.

## Main results
* `limitClauses_of_bfRel` : `(A, ā) ≤_α (B, b̄)` with `α` a limit or `0` gives the clauses of
  part 3 (countable groups; no `p`-primary or `α < ω₁` hypothesis is needed).
* **`TheoremW.limitNecessity : TheoremW.LimitNecessity p`** (target).
* Remark 3.3: `AgreeBelow` ((a), (b*), (c) below `L`, heights preserved below `L`);
  `roomDim_eq_of_socleDim_eq` (Lemma 3.2(iii), in `Characterization/Socle.lean`),
  `hillDim_le_of_ulmDim_eq` (Hill transfer),
  `EvenClauses.oddClauses` (`2α + 2` to `2α + 1`, both orientations), `AgreeBelow.wClauses`, and
  **`clauseMonotonicity : Targets.ClauseMonotonicity p`** (target).
* Under the even clauses: `EvenClauses.socleDim_eq_of_lt`
  (`dim P^A_β = dim P^B_β` for `β < θ + ω`: (b*) below `θ`, Lemma 3.2(ii) on the window),
  `EvenClauses.room_iff` (`Room(A, θ + ω) ↔ Room(B, θ + ω)`), `EvenClauses.ulmDim_le_of_window`
  (`u_B(β) ≤ u_A(β)` on the window, from 2(d) and [M, Lemma 2.9]).
-/

universe u

open Ordinal Order Cardinal

namespace AbelianPGroups

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-! ### Part 3 of Theorem W: necessity -/

section Limit

variable {p : ℕ}

/-- At a limit (or `0`) level `α`, `≤_α` makes `g` height preserving below `θ = ω·α`. -/
theorem BFRel.htPresBelow_of_isSuccLimit {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (hl : IsSuccLimit α ∨ α = 0) (h : BFRel α a b) : HtPresBelow p a b (ω * α) := by
  rcases hl with hl | rfl
  · have h' := h.symm_of_isSuccLimit hl
    have key : ∀ β < ω * α, ∀ c : Fin n → ℤ,
        (tupleComb b c ∈ ulmSubgroup p B β ↔ tupleComb a c ∈ ulmSubgroup p A β) := by
      intro β hβ c
      have hδ : β / ω < α := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ
      have hlev : 2 * (β / ω) + 1 ≤ α := by
        simpa using (two_mul_add_natCast_lt hl hδ 1).le
      exact ⟨h.tupleComb_mem_ulmSubgroup hlev (lt_omega0_mul_div_add β) c,
        h'.tupleComb_mem_ulmSubgroup hlev (lt_omega0_mul_div_add β) c⟩
    rw [htPresBelow_iff_forall_mem]
    intro β hβ c
    rcases hβ.lt_or_eq with hβ | rfl
    · exact key β hβ c
    · rw [mem_ulmSubgroup_of_isSuccLimit (isSuccLimit_omega0_mul hl.ne_bot),
        mem_ulmSubgroup_of_isSuccLimit (isSuccLimit_omega0_mul hl.ne_bot)]
      exact forall₂_congr fun β hβ => key β hβ c
  · rw [htPresBelow_iff_forall_mem]
    intro β hβ c
    rw [mul_zero, nonpos_iff_eq_zero] at hβ
    subst hβ
    simp

variable [Fact p.Prime] [Countable A] [Countable B]

/-- **Necessity at a limit level** ([BF, Theorem 3.1], part 3): if `α` is a limit
or `0` and `(A, ā) ≤_α (B, b̄)`, then (a), (b*), (c) and 3(d) hold. Countable groups; neither
`p`-primary nor `α < ω₁` is used. -/
theorem limitClauses_of_bfRel {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (hl : IsSuccLimit α ∨ α = 0) (h : BFRel α a b) : LimitClauses p α a b := by
  have hlev : ∀ β < ω * α, IsSuccLimit α ∧ 2 * (β / ω) + 1 < α := by
    intro β hβ
    rcases hl with hl | rfl
    · refine ⟨hl, ?_⟩
      simpa using two_mul_add_natCast_lt hl ((lt_mul_iff_div_lt omega0_ne_zero).1 hβ) 1
    · simp at hβ
  refine ⟨⟨⟨h.qfEquiv, fun β hβ => ?_⟩,
    (limit_height_iff_htPresBelow).2 (h.htPresBelow_of_isSuccLimit hl)⟩, fun β hβ => ?_⟩
  · obtain ⟨hl, hγ⟩ := hlev β hβ
    exact ulmDim_eq_of_bfRel h (h.symm_of_isSuccLimit hl) hγ (lt_omega0_mul_div_add β)
  · obtain ⟨hl, hγ⟩ := hlev β hβ
    exact socleDim_eq_of_bfRel h (h.symm_of_isSuccLimit hl)
      ((Order.lt_add_one_iff.2 le_rfl).trans hγ) (lt_omega0_mul_div_add β)

end Limit

/-- **Theorem W, part 3, necessity** ([BF, Theorem 3.1]; target
`TheoremW.LimitNecessity`), proved by game arguments (`limitClauses_of_bfRel`). -/
theorem TheoremW.limitNecessity (p : ℕ) [Fact p.Prime] : TheoremW.LimitNecessity.{u} p :=
  fun _ _ _ _ _ _ _ _ _ _ hl _ _ _ h => limitClauses_of_bfRel hl h

/-! ### Remark 3.3: monotonicity of the clauses

[BF, Remark 3.3]: `C_γ(A, ā; B, b̄)` gives `C_{γ'}(A, ā; B, b̄)` for
`γ' ≤ γ` and `C_{γ'}(B, b̄; A, ā)` for `γ' < γ`. Every clause structure below the top one is
derived from one symmetric package, `AgreeBelow p L a b`: (a), (b*) and (c) below `L`, and `g`
height preserving below `L`. From it: rooms agree below `L` (Lemma 3.2(iii) with (b*)), Hill
invariants agree below `L` (the Ulm-Hill transfer lemma of [M], with (c)), and the kernel term
vanishes (the injectivity lemma for `ḡ_β` of [M]). Odd and limit clauses at `α` give
`AgreeBelow (ω·α)`; even clauses at `α` give `AgreeBelow (ω·α)` and, with their window, the odd
clauses at `α` in both orientations. -/

section Monotonicity

variable (p) in
/-- (a), (b*) and (c) below `L`, and `g : ⟨b̄⟩ → ⟨ā⟩` height preserving below `L`. Symmetric
(`AgreeBelow.symm`). An auxiliary notion for Remark 3.3, not a clause of [BF]. -/
structure AgreeBelow (p : ℕ) (L : Ordinal.{u}) (a : Fin n → A) (b : Fin n → B) : Prop where
  iso : QFEquiv a b
  ulm : ∀ β < L, ulmDim p B β = ulmDim p A β
  socle : ∀ β < L, socleDim p A β = socleDim p B β
  ht : HtPresBelow p a b L

variable {p : ℕ} {a : Fin n → A} {b : Fin n → B}

theorem AgreeBelow.symm {L : Ordinal.{u}} (h : AgreeBelow p L a b) : AgreeBelow p L b a :=
  ⟨h.iso.symm, fun β hβ => (h.ulm β hβ).symm, fun β hβ => (h.socle β hβ).symm,
    fun c => (h.ht c).symm⟩

theorem AgreeBelow.mono {L L' : Ordinal.{u}} (h : AgreeBelow p L a b) (hL : L' ≤ L) :
    AgreeBelow p L' a b :=
  ⟨h.iso, fun β hβ => h.ulm β (hβ.trans_le hL), fun β hβ => h.socle β (hβ.trans_le hL),
    h.ht.mono hL⟩

theorem AgreeBelow.mem_iff {L γ : Ordinal.{u}} (h : AgreeBelow p L a b) (hγ : γ ≤ L)
    (c : Fin n → ℤ) :
    tupleComb b c ∈ ulmSubgroup p B γ ↔ tupleComb a c ∈ ulmSubgroup p A γ :=
  (htPresBelow_iff_forall_mem.1 h.ht) γ hγ c

variable [Fact p.Prime]

/-- **Hill invariants from (c)** (the Ulm-Hill transfer lemma): under (a), if `g` matches
membership at every level `≤ β + 2` and `u_B(β) = u_A(β)`, then
`dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)`. -/
theorem hillDim_le_of_ulmDim_eq [IsPPrimary p A] (hq : QFEquiv a b) {β : Ordinal.{u}}
    (hmem : ∀ γ ≤ β + 2, ∀ c,
      tupleComb b c ∈ ulmSubgroup p B γ ↔ tupleComb a c ∈ ulmSubgroup p A γ)
    (hu : ulmDim p B β = ulmDim p A β) :
    hillDim p (tupleSpan b) β ≤ hillDim p (tupleSpan a) β := by
  have := tupleSpan_finite p (Fact.out : p.Prime).ne_zero a
  exact (hillDim_le_hillDim_iff_ulmDim_le_ulmDim hq.addEquiv
    (fun γ hγ y => hq.mem_iff_addEquiv (hmem γ hγ) y)).2 hu.le

/-- The odd clauses at `α` from (a), (b*), (c) below `θ`, height preservation below `θ + ω` and
room equality on the window (the kernel term vanishes by the injectivity lemma for `ḡ_β`). -/
theorem oddClauses_of_htPresBelow {α : Ordinal.{u}} (hq : QFEquiv a b)
    (hu : ∀ β < ω * α, ulmDim p B β = ulmDim p A β)
    (hs : ∀ β < ω * α, socleDim p A β = socleDim p B β)
    (ht : HtPresBelow p a b (ω * α + ω))
    (hroom : ∀ β, ω * α ≤ β → β < ω * α + ω →
      roomDim p (tupleSpan b) β = roomDim p (tupleSpan a) β) :
    OddClauses p α a b := by
  refine ⟨⟨⟨hq, hu⟩, fun β h1 h2 => ?_, fun c => ?_⟩, hs⟩
  · rw [hroom β h1 h2, tupleJumpKerDim_eq_zero_of_reflect hq
      (fun c => ((htPresBelow_iff_forall_mem.1 ht) β h2.le c).2), add_zero]
  · have hc := ht c
    rcases lt_or_ge (ulmHeight p B (tupleComb b c)) ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u})
      with h1 | h1
    · -- `h(b') < θ + ω`, so `min` with `θ + ω` is the identity on both sides
      have hbL : ulmHeight p B (tupleComb b c) <
          ((ω * α + ω : Ordinal.{u}) : WithTop Ordinal.{u}) :=
        h1.trans_le (WithTop.coe_le_coe.2 le_self_add)
      rw [min_eq_left hbL.le] at hc
      exact Or.inl ⟨hc.trans (min_eq_left (le_of_not_gt fun h2 =>
        hbL.ne (hc.trans (min_eq_right h2.le)))), h1⟩
    · exact Or.inr ⟨h1, hc.trans_le (min_le_left _ _)⟩

/-- `AgreeBelow (θ + ω)` gives the odd clauses at `α`. -/
theorem AgreeBelow.oddClauses [IsPPrimary p B] {α : Ordinal.{u}}
    (h : AgreeBelow p (ω * α + ω) a b) : OddClauses p α a b :=
  oddClauses_of_htPresBelow h.iso (fun β hβ => h.ulm β (hβ.trans_le le_self_add))
    (fun β hβ => h.socle β (hβ.trans_le le_self_add)) h.ht
    (fun β _ h2 => roomDim_eq_of_socleDim_eq h.iso (h.mem_iff h2.le) (h.socle β h2))

/-- `AgreeBelow (θ + ω)` gives the even clauses at `α`. -/
theorem AgreeBelow.evenClauses [IsPPrimary p A] [IsPPrimary p B] {α : Ordinal.{u}}
    (h : AgreeBelow p (ω * α + ω) a b) : EvenClauses p α a b where
  a_iso := h.iso
  c_ulm := fun β hβ => h.ulm β (hβ.trans_le le_self_add)
  d_hill := fun β _ h2 => hillDim_le_of_ulmDim_eq h.iso
    (fun _ hγ => h.mem_iff (hγ.trans (add_two_lt_omega0_mul_add_omega0 h2).le)) (h.ulm β h2)
  d_room := fun β _ h2 => roomDim_eq_of_socleDim_eq h.iso (h.mem_iff h2.le) (h.socle β h2)
  e_height := (limit_height_iff_htPresBelow).2 h.ht
  bstar_socle := fun β hβ => h.socle β (hβ.trans_le le_self_add)

omit [Fact p.Prime] in
/-- `AgreeBelow L` gives the limit clauses at every `λ` with `ω·λ ≤ L`. -/
theorem AgreeBelow.limitClauses {L l : Ordinal.{u}} (h : AgreeBelow p L a b) (hl : ω * l ≤ L) :
    LimitClauses p l a b :=
  ⟨⟨⟨h.iso, fun β hβ => h.ulm β (hβ.trans_le hl)⟩,
    (limit_height_iff_htPresBelow).2 (h.ht.mono hl)⟩, fun β hβ => h.socle β (hβ.trans_le hl)⟩

omit [Fact p.Prime] in
/-- The odd clauses at `α` give `AgreeBelow (ω·α)`. -/
theorem OddClauses.agreeBelow {α : Ordinal.{u}} (h : OddClauses p α a b) :
    AgreeBelow p (ω * α) a b := by
  refine ⟨h.a_iso, h.c_ulm, h.bstar_socle, (limit_height_iff_htPresBelow).1 fun c => ?_⟩
  rcases h.e_height c with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_trans (le_min h1 (WithTop.coe_le_coe.2 le_self_add)) h2⟩

omit [Fact p.Prime] in
/-- The even clauses at `α` make `g` height preserving below `θ + ω`. -/
theorem EvenClauses.htPresBelow {α : Ordinal.{u}} (h : EvenClauses p α a b) :
    HtPresBelow p a b (ω * α + ω) :=
  (limit_height_iff_htPresBelow).1 h.e_height

omit [Fact p.Prime] in
/-- The even clauses at `α` give `AgreeBelow (ω·α)`. -/
theorem EvenClauses.agreeBelow {α : Ordinal.{u}} (h : EvenClauses p α a b) :
    AgreeBelow p (ω * α) a b :=
  ⟨h.a_iso, h.c_ulm, h.bstar_socle, h.htPresBelow.mono le_self_add⟩

omit [Fact p.Prime] in
/-- The limit clauses at `λ` give `AgreeBelow (ω·λ)`. -/
theorem LimitClauses.agreeBelow {l : Ordinal.{u}} (h : LimitClauses p l a b) :
    AgreeBelow p (ω * l) a b :=
  ⟨h.a_iso, h.c_ulm, h.bstar_socle, (limit_height_iff_htPresBelow).1 h.d_height⟩

/-- From `2α + 2` to `2α + 1`, in both orientations (Remark 3.3: 2(e) gives 1(e) both ways, both
kernels vanish, room equality gives both room inequalities). -/
theorem EvenClauses.oddClauses {α : Ordinal.{u}} (h : EvenClauses p α a b) :
    OddClauses p α a b ∧ OddClauses p α b a :=
  ⟨oddClauses_of_htPresBelow h.a_iso h.c_ulm h.bstar_socle h.htPresBelow h.d_room,
    oddClauses_of_htPresBelow h.a_iso.symm (fun β hβ => (h.c_ulm β hβ).symm)
      (fun β hβ => (h.bstar_socle β hβ).symm) (fun c => (h.htPresBelow c).symm)
      (fun β h1 h2 => (h.d_room β h1 h2).symm)⟩

/-- `AgreeBelow (ω·α)` gives the clauses at every level `γ' ≤ 2α`. -/
theorem AgreeBelow.wClauses [IsPPrimary p A] [IsPPrimary p B] {α γ' : Ordinal.{u}}
    (h : AgreeBelow p (ω * α) a b) (hγ' : γ' ≤ 2 * α) : Targets.WClauses p γ' a b := by
  have key : ∀ {α'}, 2 * α' < 2 * α → AgreeBelow p (ω * α' + ω) a b := fun hlt =>
    h.mono (by
      rw [← mul_add_one]
      exact mul_le_mul_of_nonneg_left
        (Order.add_one_le_iff.2 (lt_of_mul_lt_mul_left' hlt)) zero_le)
  rcases cases_two_mul_add γ' with ⟨α', rfl⟩ | ⟨α', rfl⟩ | hl
  · exact Or.inl ⟨α', rfl, (key (lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) hγ')).oddClauses⟩
  · exact Or.inr (Or.inl ⟨α', rfl, (key (((Order.lt_add_one_iff.2 le_rfl).trans
      (two_mul_add_one_lt_two_mul_add_two α')).trans_le hγ')).evenClauses⟩)
  · refine Or.inr (Or.inr ⟨hl, h.limitClauses (mul_le_mul_of_nonneg_left ?_ zero_le)⟩)
    rcases hl with hl | rfl
    · rw [← two_mul_of_isSuccLimit hl] at hγ'
      exact le_of_mul_le_mul_left hγ' zero_lt_two
    · exact zero_le

/-- **Remark 3.3** ([BF]; target `Targets.ClauseMonotonicity`):
`C_γ(A, ā; B, b̄)` gives `C_{γ'}(A, ā; B, b̄)` for `γ' ≤ γ` and `C_{γ'}(B, b̄; A, ā)` for
`γ' < γ`. -/
theorem clauseMonotonicity (p : ℕ) [Fact p.Prime] : Targets.ClauseMonotonicity.{u} p := by
  intro A B _ _ _ _ _ _ γ _ n a b h
  -- `γ' = γ` is `h` itself; it remains to treat `γ' < γ`, in both orientations
  suffices hlt : ∀ γ' < γ, Targets.WClauses p γ' a b ∧ Targets.WClauses p γ' b a from
    ⟨fun γ' hγ' => hγ'.lt_or_eq.elim (fun h' => (hlt γ' h').1) fun e => e ▸ h,
      fun γ' h' => (hlt γ' h').2⟩
  rcases h with ⟨α, rfl, ho⟩ | ⟨α, rfl, he⟩ | ⟨hl, hlim⟩
  · intro γ' hγ'
    have hle := Order.lt_add_one_iff.1 hγ'
    exact ⟨ho.agreeBelow.wClauses hle, ho.agreeBelow.symm.wClauses hle⟩
  · intro γ' hγ'
    by_cases hne : γ' = 2 * α + 1
    · exact ⟨Or.inl ⟨α, hne, he.oddClauses.1⟩, Or.inl ⟨α, hne, he.oddClauses.2⟩⟩
    rw [add_two_eq, Order.lt_add_one_iff] at hγ'
    have hle := Order.lt_add_one_iff.1 (lt_of_le_of_ne hγ' hne)
    exact ⟨he.agreeBelow.wClauses hle, he.agreeBelow.symm.wClauses hle⟩
  · intro γ' hγ'
    have hle : γ' ≤ 2 * γ := by
      rcases hl with hl | rfl
      · rw [two_mul_of_isSuccLimit hl]
        exact hγ'.le
      · exact absurd hγ' not_lt_zero
    exact ⟨hlim.agreeBelow.wClauses hle, hlim.agreeBelow.symm.wClauses hle⟩

end Monotonicity

/-! ### The window under the even clauses

From the proof of [BF, Theorem 6.4], before case (E). -/

section EvenWindow

variable {p : ℕ} [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] {a : Fin n → A}
  {b : Fin n → B} {α : Ordinal.{u}}

/-- Under the even clauses, the socle dimensions agree below `θ + ω`: (b*) below `θ`, Lemma
3.2(ii) on the window. -/
theorem EvenClauses.socleDim_eq_of_lt (h : EvenClauses p α a b) {β : Ordinal.{u}}
    (hβ : β < ω * α + ω) : socleDim p A β = socleDim p B β := by
  rcases lt_or_ge β (ω * α) with h1 | h1
  · exact h.bstar_socle β h1
  · have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    -- Lemma 3.2(ii): socle via room plus the finite part inside the tuple span.
    have hmem : ∀ c : Fin n → ℤ,
        tupleComb b c ∈ socle p B β ↔ tupleComb a c ∈ socle p A β := fun c => by
      rw [mem_socle, mem_socle, (htPresBelow_iff_forall_mem.1 h.htPresBelow) β hβ.le c,
        h.a_iso.nsmul_tupleComb_eq_zero_iff p]
    have : Finite (tupleSpan a) := tupleSpan_finite p hp a
    have : Finite (tupleSpan b) := tupleSpan_finite p hp b
    rw [socleDim_eq_roomDim_add (tupleSpan a), socleDim_eq_roomDim_add (tupleSpan b),
      h.d_room β h1 hβ, fpDim_socle_inf_eq_of_forall h.a_iso hmem]

/-- Under the even clauses, `Room(A, θ + ω) ↔ Room(B, θ + ω)`. -/
theorem EvenClauses.room_iff (h : EvenClauses p α a b) :
    Room p A (ω * α + ω) ↔ Room p B (ω * α + ω) :=
  ⟨fun hA β hβ => (h.socleDim_eq_of_lt hβ).symm.trans (hA β hβ),
    fun hB β hβ => (h.socleDim_eq_of_lt hβ).trans (hB β hβ)⟩

omit [IsPPrimary p B] in
/-- Ulm domination on the window from the Hill part of 2(d) ([M, Lemma 2.9]). -/
theorem EvenClauses.ulmDim_le_of_window (h : EvenClauses p α a b) {β : Ordinal.{u}}
    (h2 : β < ω * α + ω) (h1 : ω * α ≤ β) : ulmDim p B β ≤ ulmDim p A β := by
  have : Finite (tupleSpan a) := tupleSpan_finite p (Fact.out : p.Prime).ne_zero a
  have hmem := htPresBelow_iff_forall_mem.1 h.htPresBelow
  exact (hillDim_le_hillDim_iff_ulmDim_le_ulmDim h.a_iso.addEquiv
    (fun γ hγ y => h.a_iso.mem_iff_addEquiv
      (hmem γ (hγ.trans (Ordinal.add_two_lt_omega0_mul_add_omega0 h2).le)) y)).1
    (h.d_hill β h1 h2)

end EvenWindow

end AbelianPGroups
