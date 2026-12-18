/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Examples.Example22
import AbelianPGroups.Necessity.Even

/-!
# Example 2.3 of [BF] (a non-isomorphic pair at an even level)

`A = C ⊕ ℤ_p^{(ℵ₀)} ⊕ ℤ_{p²}^{(ℵ₀)}`, `B = C ⊕ ℤ_{p²}^{(ℵ₀)}`, `ā = b̄ = c_1`,
level `2`. Notation: `C = Prufer p`, `c_k = pruferGen p k`, `P = ℤ_p^{(ℵ₀)}` (`Ex23P p`),
`Q = ℤ_{p²}^{(ℵ₀)}` (`Ex23Q p`).

Lemma M does not apply here: `Room(B, ω)` fails, since `dim P^B_2 = 1` (`P^B_2 = ⟨c_1⟩`). [BF]
uses [M, Corollary 5.3] and [Sc, Lemma 2.7] (direct sums); here the relation is
proved by an explicit strategy:
* the challenge `d̄` in `B` is answered by `ι d̄` in `A`, where `ι (z, q) = (z, 0, q)`;
* then `(B, b̄ d̄) ≤_1 (A, ā ι d̄)` (`bfRel_one_ex23`): a challenge `f̄` in `A` is answered by
  `ψ_M f̄`, where `ψ_M (z, u, v) = (z, v + T_M u)` and `T_M` sends the `j`-th copy of `ℤ/p` to
  `p (ℤ/p²)` in the coordinate `M + j`. `ψ_M ∘ ι = id`, and `ψ_M` is injective on the elements
  whose `Q`-coordinates vanish from `M` on (`ψ_injOn`), which contain everything the game has
  produced once `M` bounds their supports (`exists_bound`).

## Main results
* `bfRel_two_ex23`: `(A, c_1) ≤_2 (B, c_1)`.
* `evenClauses_ex23`: the clauses of part 2 of Theorem W at `α = 0` (by necessity).
* `isEmpty_addEquiv_ex23`: `A ≇ B` (`A` has an element of order `p` and height `0`, `B` has none).
* **`example23 : Targets.Example23 p`**.
-/

open Ordinal Cardinal

namespace AbelianPGroups

open Targets

/-- `P = ℤ_p^{(ℵ₀)}`. -/
abbrev Ex23P (p : ℕ) : Type := DirectSum ℕ fun _ => ZMod p

/-- `Q = ℤ_{p²}^{(ℵ₀)}`. -/
abbrev Ex23Q (p : ℕ) : Type := DirectSum ℕ fun _ => ZMod (p ^ 2)

section Strategy

variable (p : ℕ)

/-- `ι : B → A`, `(z, q) ↦ (z, 0, q)`. -/
def ex23Inl : Ex23B p →+ Ex23A p :=
  (AddMonoidHom.id (Prufer p)).prodMap (AddMonoidHom.inr (Ex23P p) (Ex23Q p))

theorem ex23Inl_apply (z : Prufer p) (q : Ex23Q p) : ex23Inl p (z, q) = (z, 0, q) := rfl

/-- `ℤ/p → ℤ/p²`, `1 ↦ p`. -/
noncomputable def zmodPEmb : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨zmultiplesHom (ZMod (p ^ 2)) (p : ZMod (p ^ 2)), by
    rw [zmultiplesHom_apply, natCast_zsmul, _root_.nsmul_eq_mul, ← Nat.cast_mul, ← pow_two,
      ZMod.natCast_self]⟩

theorem zmodPEmb_eq_zero [hp : Fact p.Prime] {y : ZMod p} (hy : zmodPEmb p y = 0) : y = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  rw [zmodPEmb, ZMod.lift_coe] at hy
  simp only [zmultiplesHom_apply, zsmul_eq_mul] at hy
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hy
  rw [pow_two] at hy
  exact (mul_dvd_mul_iff_right (by exact_mod_cast hp.out.ne_zero)).1 hy

/-- `T_M : P → Q`, the `j`-th copy of `ℤ/p` to `p (ℤ/p²)` in coordinate `M + j`. -/
noncomputable def ex23Shift (M : ℕ) : Ex23P p →+ Ex23Q p :=
  DirectSum.toAddMonoid fun j => (DirectSum.of (fun _ => ZMod (p ^ 2)) (M + j)).comp (zmodPEmb p)

theorem ex23Shift_apply_lt (M : ℕ) (u : Ex23P p) {i : ℕ} (hi : i < M) :
    ex23Shift p M u i = 0 := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [ex23Shift, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
      DirectSum.of_eq_of_ne _ _ _ (by omega)]
  | add x y hx hy => rw [(ex23Shift p M).map_add x y, DirectSum.add_apply, hx, hy, add_zero]

theorem ex23Shift_apply_add (M : ℕ) (u : Ex23P p) (j : ℕ) :
    ex23Shift p M u (M + j) = zmodPEmb p (u j) := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [ex23Shift, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    by_cases h : i = j
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add x y hx hy =>
    rw [(ex23Shift p M).map_add x y, DirectSum.add_apply, hx, hy, DirectSum.add_apply,
      (zmodPEmb p).map_add]

/-- `ψ_M : A → B`, `(z, u, v) ↦ (z, v + T_M u)`. -/
noncomputable def ex23Retract (M : ℕ) : Ex23A p →+ Ex23B p :=
  (AddMonoidHom.id (Prufer p)).prodMap ((ex23Shift p M).coprod (AddMonoidHom.id (Ex23Q p)))

theorem ex23Retract_apply (M : ℕ) (z : Prufer p) (u : Ex23P p) (v : Ex23Q p) :
    ex23Retract p M (z, u, v) = (z, ex23Shift p M u + v) := rfl

theorem ex23Retract_inl (M : ℕ) (y : Ex23B p) : ex23Retract p M (ex23Inl p y) = y := by
  obtain ⟨z, q⟩ := y
  rw [ex23Inl_apply, ex23Retract_apply, map_zero, zero_add]

/-- The elements of `A` whose `Q`-coordinates vanish from `M` on. -/
def ex23Low (M : ℕ) : AddSubgroup (Ex23A p) where
  carrier := {x | ∀ i, M ≤ i → x.2.2 i = 0}
  zero_mem' := fun i _ => rfl
  add_mem' := fun {x y} hx hy i hi => by
    rw [Prod.snd_add, Prod.snd_add, DFinsupp.add_apply, hx i hi, hy i hi, add_zero]
  neg_mem' := fun {x} hx i hi => by
    rw [Prod.snd_neg, Prod.snd_neg, DFinsupp.neg_apply, hx i hi, neg_zero]

theorem ex23Low_mono {M M' : ℕ} (h : M ≤ M') : ex23Low p M ≤ ex23Low p M' :=
  fun _ hx i hi => hx i (h.trans hi)

/-- Every finite tuple of `A` lies in some `ex23Low p M`. -/
theorem exists_bound {k : ℕ} (w : Fin k → Ex23A p) : ∃ M, ∀ i, w i ∈ ex23Low p M := by
  classical
  have h1 : ∀ x : Ex23A p, ∃ M, x ∈ ex23Low p M := fun x =>
    ⟨(x.2.2.support.sup id) + 1, fun i hi => by
      by_contra hne
      have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hne)
      simp only [id] at this
      omega⟩
  choose N hN using fun i => h1 (w i)
  exact ⟨∑ i, N i, fun i => ex23Low_mono p
    (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)) (hN i)⟩

/-- `ψ_M` is injective on `ex23Low p M`. -/
theorem ex23Retract_injOn [Fact p.Prime] {M : ℕ} {x : Ex23A p} (hx : x ∈ ex23Low p M)
    (h0 : ex23Retract p M x = 0) : x = 0 := by
  obtain ⟨z, u, v⟩ := x
  rw [ex23Retract_apply, Prod.mk_eq_zero] at h0
  have hv : v = 0 := by
    refine DFinsupp.ext fun i => ?_
    rcases lt_or_ge i M with hi | hi
    · simpa only [DirectSum.add_apply, ex23Shift_apply_lt p M u hi, zero_add] using
        congrArg (fun w : Ex23Q p => w i) h0.2
    · exact hx i hi
  have hu : u = 0 := by
    refine DFinsupp.ext fun j => zmodPEmb_eq_zero p ?_
    simpa only [hv, add_zero, ex23Shift_apply_add, DirectSum.zero_apply] using
      congrArg (fun w : Ex23Q p => w (M + j)) h0.2
  rw [h0.1, hu, hv]
  rfl

/-- **Level 1**: `(B, x̄) ≤_1 (A, ι x̄)`. A challenge `f̄` in `A` is answered by `ψ_M f̄`, with `M`
bounding the `Q`-supports of `ι x̄` and `f̄`. -/
theorem bfRel_one_ex23 [Fact p.Prime] {k : ℕ} (x : Fin k → Ex23B p) :
    BFRel 1 x (fun i => ex23Inl p (x i)) := by
  rw [← zero_add (1 : Ordinal), bfRel_add_one_iff]
  intro m f
  obtain ⟨M, hM⟩ := exists_bound p (Fin.append (fun i => ex23Inl p (x i)) f)
  refine ⟨fun i => ex23Retract p M (f i), ?_⟩
  rw [bfRel_zero_iff]
  have e : Fin.append x (fun i => ex23Retract p M (f i)) =
      fun i => ex23Retract p M (Fin.append (fun i => ex23Inl p (x i)) f i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, ex23Retract_inl]
    · rw [Fin.append_right, Fin.append_right]
  rw [e]
  intro c
  rw [tupleComb_map]
  refine ⟨fun h => by rw [h, map_zero], fun h => ex23Retract_injOn p ?_ h⟩
  exact tupleSpan_le_iff.2 hM ((mem_tupleSpan).2 ⟨c, rfl⟩)

end Strategy

section Example23

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
theorem ex23Q_nsmul_apply (n : ℕ) (w : Ex23Q p) (i : ℕ) : (n • w) i = n • w i :=
  map_nsmul (DFinsupp.evalAddMonoidHom (β := fun _ : ℕ => ZMod (p ^ 2)) i) n w

/-- **`(A, c_1) ≤_2 (B, c_1)`**: the challenge `d̄` in `B` is answered by `ι d̄`. -/
theorem bfRel_two_ex23 :
    BFRel 2 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) := by
  rw [← one_add_one_eq_two, bfRel_add_one_iff]
  intro m d
  refine ⟨fun i => ex23Inl p (d i), ?_⟩
  have e : Fin.append (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p) (fun i => ex23Inl p (d i)) =
      fun i => ex23Inl p (Fin.append (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) d i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.fin_one_eq_zero i]
      rfl
    · rw [Fin.append_right, Fin.append_right]
  rw [e]
  exact bfRel_one_ex23 p _

/-- **The clauses of part 2 of Theorem W at `α = 0`** hold (necessity applied to
`bfRel_two_ex23`). -/
theorem evenClauses_ex23 :
    EvenClauses p 0 (![(pruferGen p 1, 0)] : Fin 1 → Ex23A p)
      (![(pruferGen p 1, 0)] : Fin 1 → Ex23B p) := by
  refine EvenNec.evenClauses_of_bfRel ?_
  rw [mul_zero, zero_add]
  exact bfRel_two_ex23 p

/-- In `B` every element of order `p` is divisible by `p` (`B[p] ≤ pB`). -/
theorem exists_nsmul_eq_ex23B {y : Ex23B p} (hy : p • y = 0) : ∃ w : Ex23B p, p • w = y := by
  classical
  obtain ⟨z, v⟩ := y
  rw [Prod.smul_mk, Prod.mk_eq_zero] at hy
  obtain ⟨z', -, hz'⟩ := (mem_divisiblePart_iff_exists_nsmul (p := p)).1
    ((divisiblePart_prufer p).symm ▸ AddSubgroup.mem_top z)
  have hdvd : ∀ i, p ∣ (v i).val := fun i => by
    have h := DFunLike.congr_fun hy.2 i
    rw [ex23Q_nsmul_apply, DFinsupp.zero_apply, ← ZMod.natCast_zmod_val (v i),
      _root_.nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos (by rwa [← pow_two])
  refine ⟨(z', (DFinsupp.mapRange (fun _ t => (((t.val / p : ℕ)) : ZMod (p ^ 2)))
    (fun _ => by simp) v : Ex23Q p)), ?_⟩
  rw [Prod.smul_mk, hz']
  congr 1
  refine DFinsupp.ext fun i => ?_
  rw [ex23Q_nsmul_apply, DFinsupp.mapRange_apply, _root_.nsmul_eq_mul, ← Nat.cast_mul,
    Nat.mul_div_cancel' (hdvd i), ZMod.natCast_zmod_val]

/-- **`A ≇ B`**: `(0, e_0, 0) ∈ A` has order `p` and is not divisible by `p`, while in `B` every
element of order `p` is. -/
theorem isEmpty_addEquiv_ex23 : IsEmpty (Ex23A p ≃+ Ex23B p) := by
  refine ⟨fun e => ?_⟩
  set x : Ex23A p := (0, DirectSum.of (fun _ => ZMod p) 0 1, 0) with hx
  have hpx : p • x = 0 := by
    rw [hx, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← map_nsmul, nsmul_one,
      ZMod.natCast_self, map_zero]
    rfl
  obtain ⟨w, hw⟩ := exists_nsmul_eq_ex23B p (y := e x) (by rw [← map_nsmul, hpx, map_zero])
  have hx' : x = p • e.symm w := by rw [← map_nsmul, hw, AddEquiv.symm_apply_apply]
  have h0 := congrArg (fun y : Ex23A p => y.2.1 0) hx'
  simp only [hx, Prod.smul_snd, Prod.smul_fst, DirectSum.of_eq_same] at h0
  rw [DFinsupp.nsmul_apply, _root_.nsmul_eq_mul, ZMod.natCast_self, zero_mul] at h0
  exact one_ne_zero h0

/-- **Target `Example23`** ([BF, Example 2.3]). -/
theorem example23 : Targets.Example23 p :=
  ⟨bfRel_two_ex23 p, evenClauses_ex23 p, isEmpty_addEquiv_ex23 p⟩

end Example23

end AbelianPGroups
