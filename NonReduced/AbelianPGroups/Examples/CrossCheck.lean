/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Examples.Example23
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Invariants.DirectSum
import AbelianPGroups.Classical.ZippinA.DirectSum

/-!
# A cross-check of Theorem W at levels `≥ 1` by a second route

This file derives relations from clauses **computed by hand in the concrete groups** and confirms
each by a second route that does not go through Theorem W. For each pair:

1. the clause set of Theorem W (`OddClauses`/`EvenClauses`) is computed directly from the groups
   (orders, heights, socle dimensions, Hill invariants, rooms, kernel dimension), never by applying
   necessity to a known relation;
2. Theorem W (`TheoremW.oddPart`/`evenPart`, proved with no hypotheses in `Assembly/Main.lean`)
   turns the clauses into the relation: the `mpr` direction (sufficiency) when the clauses hold,
   the `mp` direction (necessity) when they fail;
3. a separate theorem `crossCheck_*` puts side by side the clauses, Theorem W's answer, and the
   answer of an independent route (Lemma M or an explicit strategy), citing the existing theorem.

## The checks
* **Ex. 2.2, level 2** (`crossCheck_ex22_two`): `EvenClauses p 0` by hand (Hill invariants are Ulm
  invariants because `⟨ā⟩, ⟨b̄⟩ ≤ G_ω`; rooms are `ℵ₀` on both sides; heights `ω ≤ h`); Theorem W
  gives `≤_2`; independent route: Lemma M (M2), `bfRel_two_ex22`.
* **Ex. 2.2, level 1** (`crossCheck_hOmega_prufer_one`): `(H_{ω+1}, a)` against `(ℤ(p^∞), c_1)`,
  `OddClauses p 0` by hand (room of `⟨c_1⟩` is `0`, kernel `0` since `p c_1 = 0`, `h(a) = ω`);
  independent route: the explicit strategy `bfRel_one_hOmega_prufer`.
* **Ex. 2.3, level 2** (`crossCheck_ex23_two`): `Room(B, ω)` fails, so Lemma M does not apply.
  `EvenClauses p 0` by hand: Hill invariants are Ulm invariants (`c_1` is divisible) and
  `u_A = u_C + u_P + u_Q ≥ u_C + u_Q = u_B`; rooms: `room_A(n) = room_C(n) + dim P_n(ℤ_p^{(ℵ₀)}) +
  dim P_n(ℤ_{p²}^{(ℵ₀)})`, `room_B(n) = room_C(n) + dim P_n(ℤ_{p²}^{(ℵ₀)})`, and the middle term is
  absorbed (`ℵ₀` absorbs it at `n = 0`, it is `0` for `n ≥ 1`); all heights are `∞`. Independent
  route: the explicit strategy `bfRel_two_ex23`.
* **Negative, level 3** (`crossCheck_trap`): `ℤ(p^∞)² ≤_3 ℤ(p^∞)`; (b*) at `β = 0` reads
  `1 + 1 = 1`; independent route: the direct game `trap`.
* **Negative, level 2** (`crossCheck_ex23_swap`): `(B, c_1) ≤_2 (A, c_1)` with Ex. 2.3's groups
  swapped. By hand: `f_0(B, ⟨c_1⟩) = 0` (`B[p] ≤ pB`) but `f_0(A, ⟨c_1⟩) ≠ 0` (`(0, e_0, 0)`), so
  the Hill clause of 2(d) fails and Theorem W says no. Independent route, written here
  (`not_bfRel_two_ex23_swap`): challenge `e = (0, e_0, 0)` in `A`, answered by some `c ∈ B` with
  `p c = 0`; then challenge `w ∈ B` with `p w = c`; its answer `v` would satisfy `p v = e`, but `e`
  is not divisible by `p` in `A`.
* **Positive, level 3, non-isomorphic** (`crossCheck_ccA_three`): `S ⊕ ℤ(p^∞)^{(ℵ₀)} ≤_3 S`
  (empty tuples). By hand: `u_S(n)` and `dim P_n(S)` are `≥ ℵ₀` and absorb the countable
  contribution of the divisible part below `ω`; in the window `dim P_β(S) = 0`. Second route:
  Lemma M (M1) at `γ = 1` (`Room(A, ω·2)` holds since the divisible part has socle dimension `ℵ₀`).
  The two groups are not isomorphic (`isEmpty_addEquiv_ccA`).

The positive checks (1a, 1b, 2, 4) get Theorem W's answer from sufficiency (the `mpr` direction
of `TheoremW.oddPart`/`evenPart`), the negative checks (3a, 3b) from necessity (the `mp`
direction, used contrapositively). No clause set is read off a known relation: every clause value
is computed from the groups.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

open Targets

/-! ### Generic tools -/

section Tools

variable {p : ℕ} {G K : Type u} [AddCommGroup G] [AddCommGroup K]

/-- The span of a one-element tuple is the cyclic subgroup. -/
theorem tupleSpan_fin_one (x : G) : tupleSpan ![x] = AddSubgroup.zmultiples x := by
  rw [tupleSpan, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    AddSubgroup.zmultiples_eq_closure]

theorem zmultiples_mk_zero (x : G) :
    AddSubgroup.zmultiples ((x, 0) : G × K) = (AddSubgroup.zmultiples x).prod ⊥ := by
  ext ⟨y, z⟩
  simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    Prod.smul_mk, smul_zero, Prod.mk.injEq]
  exact ⟨fun ⟨k, h1, h2⟩ => ⟨⟨k, h1⟩, h2.symm⟩, fun ⟨⟨k, h1⟩, h2⟩ => ⟨k, h1, h2.symm⟩⟩

theorem zmultiples_zero_mk (y : K) :
    AddSubgroup.zmultiples ((0, y) : G × K) =
      (⊥ : AddSubgroup G).prod (AddSubgroup.zmultiples y) := by
  ext ⟨x, z⟩
  simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    Prod.smul_mk, smul_zero, Prod.mk.injEq]
  exact ⟨fun ⟨k, h1, h2⟩ => ⟨h1.symm, k, h2⟩, fun ⟨h1, k, h2⟩ => ⟨k, h1.symm, h2⟩⟩

/-- The room of a product subgroup in a product: `R_β(G × K, E × E') = R_β(G, E) ⊕ R_β(K, E')`. -/
theorem roomDim_prod [Fact p.Prime] (E : AddSubgroup G) (E' : AddSubgroup K) (β : Ordinal.{u}) :
    roomDim p (E.prod E') β = roomDim p E β + roomDim p E' β := by
  rw [roomDim, socle_prod, fpDim_prod]
  rfl

/-- If `E ≤ G_{β+1}` the Hill invariant `f_β(G, E)` is the Ulm invariant `u_G(β)`. -/
theorem hillDim_eq_ulmDim_of_le {E : AddSubgroup G} {β : Ordinal.{u}}
    (h : E ≤ ulmSubgroup p G (β + 1)) : hillDim p E β = ulmDim p G β := by
  rw [← hillDim_bot, hillDim, hillDim, sup_eq_right.2 h, bot_sup_eq]

/-- If `p b = 0` the kernel term `dim ker ḡ_β` of clause 1(d) vanishes (the jump numerator
`p⟨b⟩ ∩ B_{β+1}` is `0`). -/
theorem tupleJumpKerDim_fin_one_of_nsmul [Fact p.Prime] (a : Fin 1 → G) (b : Fin 1 → K)
    (hb : p • b 0 = 0) (β : Ordinal.{u}) : tupleJumpKerDim p a b β = 0 := by
  refine fpDim_of_le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_mulP.1 (tupleJumpKer_le_jumpNum _ _ β hx).1
  obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hy
  rw [tupleComb_fin_one, smul_comm, hb, smul_zero]
  exact AddSubgroup.zero_mem _

end Tools

section Prufer

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(z, 0)` lies in every `G_β` of `ℤ(p^∞) × K`. -/
theorem prufer_mk_zero_mem_ulmSubgroup {K : Type} [AddCommGroup K] (z : Prufer p)
    (β : Ordinal.{0}) : ((z, 0) : Prufer p × K) ∈ ulmSubgroup p (Prufer p × K) β := by
  rw [ulmSubgroup_prod, ulmSubgroup_prufer]
  exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_top _, AddSubgroup.zero_mem _⟩

/-- `h((z, 0)) = ∞` in `ℤ(p^∞) × K`. -/
theorem ulmHeight_prufer_mk_zero {K : Type} [AddCommGroup K] (z : Prufer p) :
    ulmHeight p (Prufer p × K) ((z, 0) : Prufer p × K) = ⊤ := by
  rw [ulmHeight_prod, ulmHeight_prufer, ulmHeight_zero]
  simp

/-- The room of `⟨c_1⟩` in `ℤ(p^∞)` is `0` at every level (`P_β = ⟨c_1⟩`). -/
theorem roomDim_prufer_pruferGen_one (β : Ordinal.{0}) :
    roomDim p (tupleSpan ![pruferGen p 1]) β = 0 := by
  rw [roomDim_eq_zero_iff, tupleSpan_fin_one]
  intro x hx
  obtain ⟨m, hm⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (mem_socle.1 hx).2
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, hm⟩

theorem crossCheck_zero_lt_omega_one : (0 : Ordinal.{0}) < ω₁ := omega_pos 1

theorem crossCheck_one_lt_omega_one : (1 : Ordinal.{0}) < ω₁ :=
  one_lt_omega0.trans omega0_lt_omega_one

end Prufer

/-! ### Check 1a: Example 2.2 at level 2 -/

section Ex22Two

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(0, a, 0) ∈ A_{n+1}` for `n < ω` (`a ∈ H_ω`). -/
theorem ex22A_root_mem_ulmSubgroup {β : Ordinal.{0}} (hβ : β < ω) :
    ((0, hOmegaRoot p, 0) : Ex22A p) ∈ ulmSubgroup p (Ex22A p) (β + 1) := by
  rw [ulmSubgroup_ex22A]
  exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_top _, AddSubgroup.mem_prod.2
    ⟨ulmSubgroup_antitone (Order.add_one_le_of_lt hβ) (hOmegaRoot_mem_omega0 p),
      AddSubgroup.zero_mem _⟩⟩

/-- **Hill clause by hand.** Both spans lie in `G_{β+1}`, so the Hill invariants are the Ulm
invariants: `u_C + u_S ≤ u_C + (u_H + u_S)`. -/
theorem hillDim_ex22_le {β : Ordinal.{0}} (hβ : β < ω) :
    hillDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p)) β ≤
      hillDim p (tupleSpan (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)) β := by
  rw [hillDim_eq_ulmDim_of_le (tupleSpan_le_iff.2 fun i => by
      rw [Fin.fin_one_eq_zero i]; exact prufer_mk_zero_mem_ulmSubgroup p _ _),
    hillDim_eq_ulmDim_of_le (tupleSpan_le_iff.2 fun i => by
      rw [Fin.fin_one_eq_zero i]; exact ex22A_root_mem_ulmSubgroup p hβ),
    ulmDim_prod_eq, ulmDim_prod_eq, ulmDim_prod_eq]
  gcongr
  exact le_add_self

/-- **Room by hand**, `B`: `R_n(B, ⟨c_1⟩) = R_n(C, ⟨c_1⟩) + dim P_n(S) = ℵ₀`. -/
theorem roomDim_ex22B_natCast (n : ℕ) :
    roomDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p)) n = ℵ₀ := by
  refine le_antisymm (fpDim_le_aleph0 _ _) ?_
  rw [tupleSpan_fin_one, zmultiples_mk_zero, roomDim_prod, roomDim_bot]
  exact (aleph0_le_socleDim_sumCyclic p n).trans le_add_self

/-- **Room by hand**, `A`: `R_n(A, ⟨a⟩) = dim P_n(C) + R_n(H, ⟨a⟩) + dim P_n(S) = ℵ₀`. -/
theorem roomDim_ex22A_natCast (n : ℕ) :
    roomDim p (tupleSpan (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)) n = ℵ₀ := by
  refine le_antisymm (fpDim_le_aleph0 _ _) ?_
  rw [tupleSpan_fin_one, zmultiples_zero_mk, zmultiples_mk_zero, roomDim_prod, roomDim_prod,
    roomDim_bot, roomDim_bot]
  exact (aleph0_le_socleDim_sumCyclic p n).trans (le_add_self.trans le_add_self)

/-- **The clauses of Theorem W part 2 at `α = 0` for Example 2.2, computed by hand.** -/
theorem evenClauses_ex22_byHand :
    EvenClauses p 0 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) where
  a_iso := qfEquiv_ex22 p
  c_ulm := fun β hβ => absurd hβ (by simp)
  d_hill := fun β _ hβ => hillDim_ex22_le p (by simpa using hβ)
  d_room := fun β _ hβ => by
    obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
    rw [roomDim_ex22A_natCast, roomDim_ex22B_natCast]
  e_height := fun c => Or.inr ⟨by
      rw [tupleComb_ex22B, ulmHeight_ex22B]
      exact le_top, by
      rw [tupleComb_ex22A]
      simp only [mul_zero, zero_add]
      exact (ulmHeight_ex22A_root p).symm.le.trans (ulmHeight_le_ulmHeight_zsmul _ _)⟩
  bstar_socle := fun β hβ => absurd hβ (by simp)

/-- **Theorem W's answer**: `(A, a) ≤_2 (B, c_1)`, from sufficiency and the hand clauses. -/
theorem bfRel_two_ex22_of_theoremW :
    BFRel 2 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) := by
  simpa using ((TheoremW.evenPart p) 0 crossCheck_zero_lt_omega_one _ _).2
    (evenClauses_ex22_byHand p)

/-- **Cross-check 1a**: hand clauses, Theorem W's answer, and Lemma M (M2) (`bfRel_two_ex22`)
agree: `(A, a) ≤_2 (B, c_1)`. -/
theorem crossCheck_ex22_two :
    EvenClauses p 0 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) ∧
      BFRel 2 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) ∧
      BFRel 2 (![(0, hOmegaRoot p, 0)] : Fin 1 → Ex22A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex22B p) :=
  ⟨evenClauses_ex22_byHand p, bfRel_two_ex22_of_theoremW p, bfRel_two_ex22 p⟩

end Ex22Two

/-! ### Check 1b: `(H_{ω+1}, a) ≤_1 (ℤ(p^∞), c_1)` (Example 2.2, sharpness of 1(e)) -/

section HOmegaOne

variable (p : ℕ) [hp : Fact p.Prime]

/-- (a) by hand: `a` and `c_1` both have order `p`. -/
theorem qfEquiv_hOmega_prufer : QFEquiv ![hOmegaRoot p] ![pruferGen p 1] := fun k => by
  rw [tupleComb_fin_one, tupleComb_fin_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
    zsmul_hOmegaRoot_eq_zero_iff, zsmul_pruferGen_eq_zero_iff, pow_one]

/-- **The clauses of Theorem W part 1 at `α = 0` for `(H_{ω+1}, a)`, `(ℤ(p^∞), c_1)`, computed by
hand.** (d): `R_β(C, ⟨c_1⟩) = 0`, kernel `0` (`p c_1 = 0`); (e): `h(c_1) = ∞`, `h(k a) ≥ ω`. -/
theorem oddClauses_hOmega_prufer_byHand :
    OddClauses p 0 ![hOmegaRoot p] ![pruferGen p 1] where
  a_iso := qfEquiv_hOmega_prufer p
  c_ulm := fun β hβ => absurd hβ (by simp)
  d_room := fun β _ _ => by
    rw [roomDim_prufer_pruferGen_one,
      tupleJumpKerDim_fin_one_of_nsmul _ _ (nsmul_pruferGen_one p), add_zero]
    exact zero_le
  e_height := fun c => Or.inr ⟨by
      rw [ulmHeight_prufer]
      exact le_top, by
      rw [ulmHeight_prufer, min_eq_right le_top, tupleComb_fin_one]
      simp only [mul_zero, zero_add, Matrix.cons_val_zero]
      exact (ulmHeight_hOmegaRoot p).symm.le.trans (ulmHeight_le_ulmHeight_zsmul _ _)⟩
  bstar_socle := fun β hβ => absurd hβ (by simp)

/-- **Theorem W's answer**: `(H_{ω+1}, a) ≤_1 (ℤ(p^∞), c_1)`. -/
theorem bfRel_one_hOmega_prufer_of_theoremW : BFRel 1 ![hOmegaRoot p] ![pruferGen p 1] := by
  simpa using ((TheoremW.oddPart p) 0 crossCheck_zero_lt_omega_one _ _).2
    (oddClauses_hOmega_prufer_byHand p)

/-- **Cross-check 1b**: hand clauses, Theorem W, and the explicit strategy
`bfRel_one_hOmega_prufer` agree. -/
theorem crossCheck_hOmega_prufer_one :
    OddClauses p 0 ![hOmegaRoot p] ![pruferGen p 1] ∧
      BFRel 1 ![hOmegaRoot p] ![pruferGen p 1] ∧ BFRel 1 ![hOmegaRoot p] ![pruferGen p 1] :=
  ⟨oddClauses_hOmega_prufer_byHand p, bfRel_one_hOmega_prufer_of_theoremW p,
    bfRel_one_hOmega_prufer p⟩

end HOmegaOne

/-! ### Check 2: Example 2.3 at level 2 (Room fails, explicit strategy) -/

section Ex23Two

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p P = 0` for `P = ℤ_p^{(ℵ₀)}`. -/
theorem nsmul_ex23P (y : Ex23P p) : p • y = 0 :=
  DFinsupp.ext fun i => by rw [DFinsupp.nsmul_apply, nsmul_eq_zero_zmod]; rfl

/-- `dim P_{n+1}(P) = 0` (`P_1 = pP = 0`). -/
theorem socleDim_ex23P_succ (n : ℕ) : socleDim p (Ex23P p) ((n + 1 : ℕ) : Ordinal.{0}) = 0 := by
  rw [socleDim_eq_zero_iff, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := mem_ulmSubgroup_natCast.1 (mem_socle.1 hx).1
  rw [AddSubgroup.mem_bot, pow_succ, ← smul_smul, nsmul_ex23P, smul_zero]

/-- `u_Q(1) = ℵ₀` for `Q = ℤ_{p²}^{(ℵ₀)}` (`CyclicSum.ulmDim_natCast`, all exponents `1`). -/
theorem ulmDim_ex23Q_one : ulmDim p (Ex23Q p) 1 = ℵ₀ := by
  have h := CyclicSum.ulmDim_natCast (p := p) (fun _ : ℕ => 1) 1
  rw [Nat.cast_one] at h
  rw [h, Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun _ => rfl)), Cardinal.mk_nat]

/-- `dim P_0(Q) ≥ ℵ₀`. -/
theorem aleph0_le_socleDim_ex23Q_zero : ℵ₀ ≤ socleDim p (Ex23Q p) 0 := by
  rw [socleDim_eq_ulmDim_add_socleDim_add_one, zero_add, socleDim_eq_ulmDim_add_socleDim_add_one,
    ulmDim_ex23Q_one]
  exact le_self_add.trans le_add_self

/-- `dim P_n(P) + dim P_n(Q) = dim P_n(Q)` for every `n`. -/
theorem socleDim_ex23_absorb (n : ℕ) :
    socleDim p (Ex23P p) n + socleDim p (Ex23Q p) n = socleDim p (Ex23Q p) n := by
  rcases n with _ | n
  · rw [Nat.cast_zero]
    exact Cardinal.add_eq_right (aleph0_le_socleDim_ex23Q_zero p)
      ((fpDim_le_aleph0 _ _).trans (aleph0_le_socleDim_ex23Q_zero p))
  · rw [socleDim_ex23P_succ, zero_add]

/-- **Room by hand**: `R_n(B, ⟨c_1⟩) = R_n(A, ⟨c_1⟩)`. -/
theorem roomDim_ex23_natCast (n : ℕ) :
    roomDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)) n =
      roomDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)) n := by
  rw [tupleSpan_fin_one, tupleSpan_fin_one, zmultiples_mk_zero, zmultiples_mk_zero, roomDim_prod,
    roomDim_prod, roomDim_bot, roomDim_bot, socleDim_prod_eq, socleDim_ex23_absorb]

/-- **Hill clause by hand**: `c_1` is divisible, so both Hill invariants are Ulm invariants, and
`u_C + u_Q ≤ u_C + (u_P + u_Q)`. -/
theorem hillDim_ex23_le (β : Ordinal.{0}) :
    hillDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)) β ≤
      hillDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)) β := by
  rw [hillDim_eq_ulmDim_of_le (tupleSpan_le_iff.2 fun i => by
      rw [Fin.fin_one_eq_zero i]; exact prufer_mk_zero_mem_ulmSubgroup p _ _),
    hillDim_eq_ulmDim_of_le (tupleSpan_le_iff.2 fun i => by
      rw [Fin.fin_one_eq_zero i]; exact prufer_mk_zero_mem_ulmSubgroup p _ _),
    ulmDim_prod_eq, ulmDim_prod_eq, ulmDim_prod_eq]
  gcongr
  exact le_add_self

/-- (a) by hand: both sides are `c_1`, of order `p`. -/
theorem qfEquiv_ex23 :
    QFEquiv (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) := by
  intro k
  rw [tupleComb_fin_one, tupleComb_fin_one]
  simp only [Matrix.cons_val_zero, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, and_true]

/-- **The clauses of Theorem W part 2 at `α = 0` for Example 2.3, computed by hand** (not from
`bfRel_two_ex23`; compare `evenClauses_ex23`, which uses necessity). -/
theorem evenClauses_ex23_byHand :
    EvenClauses p 0 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) where
  a_iso := qfEquiv_ex23 p
  c_ulm := fun β hβ => absurd hβ (by simp)
  d_hill := fun β _ _ => hillDim_ex23_le p β
  d_room := fun β _ hβ => by
    obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
    exact roomDim_ex23_natCast p n
  e_height := fun c => Or.inr <| by
    simp only [tupleComb_fin_one, Matrix.cons_val_zero, Prod.smul_mk, smul_zero,
      ulmHeight_prufer_mk_zero, le_top, and_self]
  bstar_socle := fun β hβ => absurd hβ (by simp)

/-- **Theorem W's answer**: `(A, c_1) ≤_2 (B, c_1)`. -/
theorem bfRel_two_ex23_of_theoremW :
    BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) := by
  simpa using ((TheoremW.evenPart p) 0 crossCheck_zero_lt_omega_one _ _).2
    (evenClauses_ex23_byHand p)

/-- **Cross-check 2**: hand clauses, Theorem W, and the explicit strategy `bfRel_two_ex23`
agree; `Room(B, ω)` fails, so Lemma M is not available here. -/
theorem crossCheck_ex23_two :
    EvenClauses p 0 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) ∧
      BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) ∧
      BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) :=
  ⟨evenClauses_ex23_byHand p, bfRel_two_ex23_of_theoremW p, bfRel_two_ex23 p⟩

end Ex23Two

/-! ### Check 3a: the trap, level 3 (negative) -/

section Trap

variable (p : ℕ) [hp : Fact p.Prime]

/-- **(b*) fails by hand** at `α = 1`, `β = 0`: `dim P_0(C²) = 2`, `dim P_0(C) = 1`. -/
theorem not_oddClauses_trap :
    ¬ OddClauses p 1 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) := by
  intro h
  have h0 := h.bstar_socle 0 (by simp)
  rw [socleDim_prod_eq, socleDim_prufer, one_add_one_eq_two] at h0
  exact absurd h0 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 1))

/-- **Theorem W's answer**: `ℤ(p^∞)² ≤_3 ℤ(p^∞)` is false. -/
theorem not_bfRel_three_trap_of_theoremW :
    ¬ BFRel 3 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) := by
  intro h
  refine not_oddClauses_trap p (((TheoremW.oddPart p) 1 crossCheck_one_lt_omega_one _ _).1 ?_)
  rwa [show (2 : Ordinal.{0}) * 1 + 1 = 3 by norm_num]

/-- **Cross-check 3a**: the failing clause, Theorem W, and the direct game `trap` agree. -/
theorem crossCheck_trap :
    ¬ OddClauses p 1 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) ∧
      ¬ BFRel 3 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) ∧
      Targets.Trap p :=
  ⟨not_oddClauses_trap p, not_bfRel_three_trap_of_theoremW p, trap p⟩

end Trap

/-! ### Check 3b: Example 2.3 swapped, level 2 (negative, explicit refutation) -/

section Ex23Swap

variable (p : ℕ) [hp : Fact p.Prime]

/-- `e = (0, e_0, 0) ∈ A`: order `p`, not divisible by `p`. -/
noncomputable def ex23E : Ex23A p := (0, DirectSum.of (fun _ => ZMod p) 0 1, 0)

theorem nsmul_ex23E : p • ex23E p = 0 := by
  rw [ex23E, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, nsmul_ex23P]
  rfl

theorem nsmul_ne_ex23E (v : Ex23A p) : p • v ≠ ex23E p := by
  intro h
  have h0 := congrArg (fun y : Ex23A p => y.2.1 0) h
  simp only [ex23E, Prod.smul_snd, Prod.smul_fst, DirectSum.of_eq_same, nsmul_ex23P] at h0
  exact zero_ne_one h0

/-- **The explicit refutation** (independent of Theorem W): `(B, c_1) ≤_2 (A, c_1)` is false. -/
theorem not_bfRel_two_ex23_swap :
    ¬ BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) := by
  intro h
  rw [← one_add_one_eq_two, bfRel_add_one_iff] at h
  -- challenge `e` in `A`
  obtain ⟨c, hc⟩ := h 1 ![ex23E p]
  have hq := bfRel_zero_iff.1 (hc.mono zero_le_one)
  have hpc : p • c 0 = 0 := by
    have h1 := (hq (Fin.append 0 ![(p : ℤ)])).1 (by
      rw [tupleComb_append_zero_left, tupleComb_fin_one]
      simp only [Matrix.cons_val_zero, natCast_zsmul, nsmul_ex23E])
    rwa [tupleComb_append_zero_left, tupleComb_fin_one, Matrix.cons_val_zero, natCast_zsmul] at h1
  -- challenge `w ∈ B` with `p w = c`
  obtain ⟨w, hw⟩ := exists_nsmul_eq_ex23B p hpc
  rw [← zero_add (1 : Ordinal.{0}), bfRel_add_one_iff] at hc
  obtain ⟨v, hv⟩ := hc 1 ![w]
  have h2 := (bfRel_zero_iff.1 hv (Fin.append (Fin.append 0 ![-1]) ![(p : ℤ)])).1 (by
    rw [tupleComb_append, tupleComb_append_zero_left, tupleComb_fin_one, tupleComb_fin_one]
    simp only [Matrix.cons_val_zero, natCast_zsmul, hw, neg_one_smul, neg_add_cancel])
  rw [tupleComb_append, tupleComb_append_zero_left, tupleComb_fin_one, tupleComb_fin_one] at h2
  simp only [Matrix.cons_val_zero, natCast_zsmul, neg_one_smul] at h2
  exact nsmul_ne_ex23E p (v 0) (neg_add_eq_zero.1 h2).symm

/-- `f_0(B, ⟨c_1⟩) = 0`: `B[p] ≤ pB`. -/
theorem hillDim_ex23B_zero :
    hillDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)) 0 = 0 := by
  rw [hillDim_eq_zero_iff]
  intro x hx
  obtain ⟨w, rfl⟩ := exists_nsmul_eq_ex23B p (mem_socle.1 hx).2
  exact AddSubgroup.mem_sup_right (mem_ulmSubgroup_natCast (n := 1).2 ⟨w, by rw [pow_one]⟩)

/-- `f_0(A, ⟨c_1⟩) ≠ 0`: `e ∈ P_0` and its `P`-coordinate is not in `⟨c_1⟩ + pA`. -/
theorem hillDim_ex23A_zero_ne :
    hillDim p (tupleSpan (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)) 0 ≠ 0 := by
  rw [Ne, hillDim_eq_zero_iff]
  intro hle
  have he : ex23E p ∈ socle p (Ex23A p) 0 :=
    mem_socle.2 ⟨by rw [ulmSubgroup_zero]; exact AddSubgroup.mem_top _, nsmul_ex23E p⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 (hle he)
  obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hy
  rw [zero_add, ← Nat.cast_one, mem_ulmSubgroup_natCast] at hz
  obtain ⟨z', rfl⟩ := hz
  have h0 := congrArg (fun y : Ex23A p => y.2.1 0) hyz
  rw [tupleComb_fin_one] at h0
  simp only [ex23E, Matrix.cons_val_zero, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
    Prod.smul_fst, pow_one, nsmul_ex23P, smul_zero, Prod.fst_zero, add_zero,
    DirectSum.of_eq_same] at h0
  exact zero_ne_one h0

/-- **Theorem W part 2 fails by hand** for the swapped pair: the Hill clause of 2(d) at `β = 0`
asks `f_0(A, ⟨c_1⟩) ≤ f_0(B, ⟨c_1⟩) = 0`. -/
theorem not_evenClauses_ex23_swap :
    ¬ EvenClauses p 0 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) := by
  intro h
  have h0 := h.d_hill 0 (by simp) (by simp)
  rw [hillDim_ex23B_zero] at h0
  exact hillDim_ex23A_zero_ne p (le_antisymm h0 zero_le)

/-- **Theorem W's answer**: `(B, c_1) ≤_2 (A, c_1)` is false. -/
theorem not_bfRel_two_ex23_swap_of_theoremW :
    ¬ BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) := by
  intro h
  refine not_evenClauses_ex23_swap p
    (((TheoremW.evenPart p) 0 crossCheck_zero_lt_omega_one _ _).1 ?_)
  simpa using h

/-- **Cross-check 3b**: the failing Hill clause, Theorem W, and the explicit refutation agree. -/
theorem crossCheck_ex23_swap :
    ¬ EvenClauses p 0 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) ∧
      ¬ BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) ∧
      ¬ BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p)
        (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) :=
  ⟨not_evenClauses_ex23_swap p, not_bfRel_two_ex23_swap_of_theoremW p, not_bfRel_two_ex23_swap p⟩

end Ex23Swap

/-! ### Check 4: a positive at level 3 between non-isomorphic groups (Lemma M (M1)) -/

section LevelThree

variable (p : ℕ) [hp : Fact p.Prime]

/-- `D = ℤ(p^∞)^{(ℵ₀)}`, divisible of rank `ℵ₀`. -/
abbrev CCDiv (p : ℕ) : Type := DirectSum ℕ fun _ => Prufer p

/-- `A = S ⊕ D`, `B = S`: `A` is not reduced, `B` is. -/
abbrev CCA (p : ℕ) : Type := SumCyclic p × CCDiv p

/-- `D_β = D` for every `β` (each summand is divisible). -/
theorem ulmSubgroup_ccDiv (β : Ordinal.{0}) : ulmSubgroup p (CCDiv p) β = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [ZippinA.mem_ulmSubgroup_directSum]
  intro i
  rw [ulmSubgroup_prufer]
  exact AddSubgroup.mem_top _

/-- `dim P_β(D) ≥ ℵ₀`: the elements `c_1` in the coordinates `0, …, N-1` are independent. -/
theorem aleph0_le_socleDim_ccDiv (β : Ordinal.{0}) : ℵ₀ ≤ socleDim p (CCDiv p) β := by
  rw [socleDim, aleph0_le_fpDim_iff_of_mulP_le (mulP_socle_le _ _)]
  intro N
  refine ⟨fun j => DirectSum.of (fun _ : ℕ => Prufer p) (j : ℕ) (pruferGen p 1), fun j => ?_,
    fun c hc j => ?_⟩
  · rw [mem_socle, ulmSubgroup_ccDiv]
    exact ⟨AddSubgroup.mem_top _, by rw [← map_nsmul, nsmul_pruferGen_one, map_zero]⟩
  · rw [AddSubgroup.mem_bot] at hc
    have h := congrArg (DFinsupp.evalAddMonoidHom (β := fun _ : ℕ => Prufer p) (j : ℕ)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at h
    · rw [map_zsmul] at h
      change c j • (DirectSum.of (fun _ : ℕ => Prufer p) (j : ℕ) (pruferGen p 1)) (j : ℕ) = 0 at h
      rwa [DirectSum.of_eq_same, zsmul_pruferGen_eq_zero_iff, pow_one] at h
    · intro i _ hij
      rw [map_zsmul]
      change c i • (DirectSum.of (fun _ : ℕ => Prufer p) (i : ℕ) (pruferGen p 1)) (j : ℕ) = 0
      rw [DirectSum.of_eq_of_ne _ _ _ (fun h => hij (Fin.ext h.symm)), smul_zero]

/-- `u_A(n) = u_S(n) + u_D(n) = u_S(n)` (`u_S(n) ≥ ℵ₀` absorbs the countable `u_D(n)`). -/
theorem ulmDim_ccA_natCast (n : ℕ) : ulmDim p (CCA p) n = ulmDim p (SumCyclic p) n := by
  rw [ulmDim_prod_eq]
  exact Cardinal.add_eq_left (aleph0_le_ulmDim_sumCyclic p n)
    ((fpDim_le_aleph0 _ _).trans (aleph0_le_ulmDim_sumCyclic p n))

/-- `dim P_n(A) = dim P_n(S)` for `n < ω` (both `ℵ₀`). -/
theorem socleDim_ccA_natCast (n : ℕ) : socleDim p (CCA p) n = socleDim p (SumCyclic p) n := by
  rw [socleDim_prod_eq]
  exact Cardinal.add_eq_left (aleph0_le_socleDim_sumCyclic p n)
    ((fpDim_le_aleph0 _ _).trans (aleph0_le_socleDim_sumCyclic p n))

/-- **The clauses of Theorem W part 1 at `α = 1` for `(S ⊕ D, ∅)`, `(S, ∅)`, by hand.**
(c), (b*): absorption by `u_S(n), dim P_n(S) ≥ ℵ₀`; (d): `R_β(S, 0) = dim P_β(S) = 0` for `β ≥ ω`
and the kernel of the empty tuple is `0`; (e): only `0`, of height `∞`. -/
theorem oddClauses_ccA_byHand :
    OddClauses p 1 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) where
  a_iso := qfEquiv_elim0 _ _
  c_ulm := fun β hβ => by
    obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
    exact (ulmDim_ccA_natCast p n).symm
  d_room := fun β hβ _ => by
    have hk : tupleJumpKerDim p (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) β =
        0 := fpDim_of_le ((tupleJumpKer_le_jumpNum _ _ β).trans
          (by rw [tupleSpan_elim0, jumpNum_bot]; exact bot_le))
    rw [hk, tupleSpan_elim0, roomDim_bot, socleDim_sumCyclic_of_le p (by simpa using hβ), zero_add]
    exact zero_le
  e_height := fun c => Or.inr <| by simp only [tupleComb_elim0, ulmHeight_zero, le_top, and_self]
  bstar_socle := fun β hβ => by
    obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
    exact socleDim_ccA_natCast p n

/-- **Theorem W's answer**: `S ⊕ D ≤_3 S`. -/
theorem bfRel_three_ccA_of_theoremW :
    BFRel 3 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) := by
  have h := ((TheoremW.oddPart p) 1 crossCheck_one_lt_omega_one _ _).2 (oddClauses_ccA_byHand p)
  rwa [show (2 : Ordinal.{0}) * 1 + 1 = 3 by norm_num] at h

/-- **The second route**: Lemma M (M1) at `γ = 1`. `Room(A, ω·2)` holds because `D` has socle
dimension `ℵ₀` at every level; `Room(B, ω)` because `dim P_n(S) = ℵ₀`. -/
theorem bfRel_three_ccA_of_lemmaM :
    BFRel 3 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) := by
  have h := (LemmaM.m1At_and_m2At_and_m3At (p := p) (1 : Ordinal.{0})).1
    (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) (qfEquiv_elim0 _ _)
    (fun β hβ => by
      obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
      exact ulmDim_ccA_natCast p n)
    (fun β _ => le_antisymm (fpDim_le_aleph0 _ _)
      (by rw [socleDim_prod_eq]; exact (aleph0_le_socleDim_ccDiv p β).trans le_add_self))
    (fun β hβ => by
      obtain ⟨n, rfl⟩ := lt_omega0.1 (by simpa using hβ)
      exact le_antisymm (fpDim_le_aleph0 _ _) (aleph0_le_socleDim_sumCyclic p n))
    (fun c => Or.inr <| by simp only [tupleComb_elim0, ulmHeight_zero, le_top, and_self])
  rwa [show (2 : Ordinal.{0}) * 1 + 1 = 3 by norm_num] at h

/-- `S ⊕ D ≇ S`: `(0, c_1 e_0)` is a nonzero element of `A_ω`, and `S_ω = 0`. -/
theorem isEmpty_addEquiv_ccA : IsEmpty (CCA p ≃+ SumCyclic p) := by
  refine ⟨fun e => ?_⟩
  set x : CCA p := (0, DirectSum.of (fun _ : ℕ => Prufer p) 0 (pruferGen p 1)) with hx
  have hmem : x ∈ ulmSubgroup p (CCA p) ω := by
    rw [ulmSubgroup_prod, ulmSubgroup_ccDiv]
    exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top _⟩
  have h := map_ulmSubgroup_le (p := p) e.toAddMonoidHom ω ⟨x, hmem, rfl⟩
  rw [ulmSubgroup_omega0_sumCyclic, AddSubgroup.mem_bot] at h
  have h1 := congrArg (fun y : CCA p => y.2 0) (e.map_eq_zero_iff.1 h)
  simp only [hx, DirectSum.of_eq_same, Prod.snd_zero, DirectSum.zero_apply] at h1
  exact pruferGen_one_ne_zero p h1

/-- **Cross-check 4**: hand clauses, Theorem W, and Lemma M (M1) agree on `S ⊕ D ≤_3 S`, a pair
of non-isomorphic groups. -/
theorem crossCheck_ccA_three :
    OddClauses p 1 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) ∧
      BFRel 3 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) ∧
      BFRel 3 (Fin.elim0 : Fin 0 → CCA p) (Fin.elim0 : Fin 0 → SumCyclic p) ∧
      IsEmpty (CCA p ≃+ SumCyclic p) :=
  ⟨oddClauses_ccA_byHand p, bfRel_three_ccA_of_theoremW p, bfRel_three_ccA_of_lemmaM p,
    isEmpty_addEquiv_ccA p⟩

end LevelThree

end AbelianPGroups
