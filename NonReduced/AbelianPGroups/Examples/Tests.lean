/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Examples.Prufer
import AbelianPGroups.BackForth.Defs
import AbelianPGroups.Tuples.Iso
import AbelianPGroups.Targets.Trap
import AbelianPGroups.Filtration.Proper

/-!
# Regression tests: the trap, the orientation test and the kernel example

Concrete computations that pin the orientation of `BFRel`
(`trapOrientation`) and the meaning of `tupleJumpKerDim` (`kernelExample`), and (section
`ProperTests`) three computations of `IsProper`.
Notation: `C = Prufer p`, `c_k = pruferGen p k`.

## Main results
* **`trapOrientation : Targets.TrapOrientation p`**: `ℤ(p^∞)² ≤_1 ℤ(p^∞)` holds
  (`bfRel_one_prufer_sq_prufer`) and `ℤ(p^∞) ≤_1 ℤ(p^∞)²` fails
  (`not_bfRel_one_prufer_prufer_sq`). This is the test that pins the orientation of `BFRel`;
  `trap` does not, since it is false in both orientations.
* **`trap : Targets.Trap p`**: `ℤ(p^∞)² ≤_3 ℤ(p^∞)` is false ([Sc, Section 8]).
  Route: the empty challenge in `ℤ(p^∞)` gives `ℤ(p^∞) ≤_2 ℤ(p^∞)²`; the challenge
  `(c_1, 0), (0, c_1)` in `ℤ(p^∞)²` must be answered by `u, v ∈ ℤ(p^∞)` with the same
  quantifier-free type, but `u, v` lie in the socle `⟨c_1⟩`, so `m₂ u - m₁ v = 0` for some
  `m₁, m₂` with `u = m₁ c_1`, which forces `u = 0`.
* **`kernelExample : Targets.KernelExample p`** ([BF, Example 2.1]):
  `A = B = ℤ(p^∞) ⊕ ℤ/p`, `ā = (c_2, 0)`, `b̄ = (c_2, 1)`, level `1`.
  - `not_bfRel_one_kernelExample`: the relation is false. The challenge is `x = (c_2, 0)`,
    `y = (c_3, 0)` in `B` (the witnesses of the `Σ_1` formula of [BF, Example 2.1]
    `∃ x ∃ y (py = x ∧ px = pv ∧ ⋀_n x ≠ nv)`); any answer `x', y'` in `A` has `x' = p y'`, so
    `x'` has second coordinate `0`, and `p x' = p a`, so `x' = (1 + mp) a` for some `m`.
  - `qfEquiv_kernelExample`: both generate cyclic groups of order `p²`.
  - `roomDim_kernelExample_of_one_le`: both rooms at every `β ≥ 1` are `0` (`P_1 = ⟨(c_1, 0)⟩`
    lies in both spans); `roomDim_zero_kernelExample`: at `β = 0` both rooms are `1`.
  - `tupleJumpKerDim_kernelExample_of_one_le`: `dim ker ḡ_β = 1` for every `β ≥ 1`, the kernel
    being `⟨(c_1, 0)⟩`; `tupleJumpKerDim_zero_kernelExample`: it is `0` at `β = 0`.
-/

namespace AbelianPGroups

variable (p : ℕ) [hp : Fact p.Prime]

theorem nsmul_eq_zero_zmod (t : ZMod p) : p • t = 0 := by
  rw [_root_.nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-! ### The trap -/

/-- The socle element `(c_1, 0)` is nonzero. -/
theorem pruferGen_one_ne_zero : pruferGen p 1 ≠ 0 := pruferGen_ne_zero p one_ne_zero

theorem nsmul_pruferGen_one : p • pruferGen p 1 = 0 :=
  (nsmul_pruferGen_add_one p 0).trans (pruferGen_zero p)

/-- `ℤ(p^∞) ≤_1 ℤ(p^∞)²` is false: the challenge `(c_1, 0), (0, c_1)` in `ℤ(p^∞)²` must be
answered by `u, v ∈ ℤ(p^∞)` with the same quantifier-free type, but `u, v` lie in the socle
`⟨c_1⟩`, so `m₂ u - m₁ v = 0` for some `m₁, m₂` with `u = m₁ c_1`, which forces `u = 0`. -/
theorem not_bfRel_one_prufer_prufer_sq :
    ¬ BFRel 1 (Fin.elim0 : Fin 0 → Prufer p) (Fin.elim0 : Fin 0 → Prufer p × Prufer p) := by
  intro hd
  rw [← zero_add (1 : Ordinal.{0}), bfRel_elim0_add_one_iff] at hd
  -- challenge `(c_1, 0), (0, c_1)` in `ℤ(p^∞)²`
  set c1 := pruferGen p 1
  obtain ⟨e, he⟩ := hd 2 ![(c1, 0), (0, c1)]
  have hq := bfRel_zero_iff.1 he
  -- the answers lie in the socle
  have hsoc : ∀ i, p • e i = 0 := by
    intro i
    have := (hq (Pi.single i (p : ℤ))).1 (by
      fin_cases i <;> simp [tupleComb_fin_two, natCast_zsmul, nsmul_pruferGen_one, c1])
    fin_cases i <;> simpa [tupleComb_fin_two, natCast_zsmul] using this
  obtain ⟨m₁, hm₁⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (hsoc 0)
  obtain ⟨m₂, hm₂⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (hsoc 1)
  -- `m₂ u - m₁ v = 0` in `ℤ(p^∞)`, so `m₁ c_1 = 0` and `u = 0`
  have h1 := (hq ![m₂, -m₁]).2 (by
    rw [tupleComb_fin_two, ← hm₁, ← hm₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul,
      mul_comm m₂ m₁]
    rw [← add_smul, neg_mul, add_neg_cancel, zero_smul])
  have hu : e 0 = 0 := by
    rw [← hm₁]
    simpa [tupleComb_fin_two] using congrArg Prod.snd h1
  -- then `(c_1, 0) = 0`, which is false
  have h0 := (hq ![1, 0]).2 (by simp [tupleComb_fin_two, hu])
  have : c1 = 0 := by
    simpa [tupleComb_fin_two] using congrArg Prod.fst h0
  exact pruferGen_one_ne_zero p this

/-- **Target `Trap`.** `ℤ(p^∞)² ≤_3 ℤ(p^∞)` is false. The empty challenge in `ℤ(p^∞)` gives
`ℤ(p^∞) ≤_2 ℤ(p^∞)²`, hence `≤_1`, which `not_bfRel_one_prufer_prufer_sq` refutes. -/
theorem trap : Targets.Trap p := by
  intro h
  have h3 : (3 : Ordinal.{0}) = 2 + 1 := two_add_one_eq_three.symm
  rw [h3, bfRel_elim0_add_one_iff] at h
  -- empty challenge in `ℤ(p^∞)`
  obtain ⟨c, hc⟩ := h 0 Fin.elim0
  rw [Subsingleton.elim c Fin.elim0] at hc
  exact not_bfRel_one_prufer_prufer_sq p (hc.mono one_le_two)

omit hp in
/-- `ℤ(p^∞)² ≤_1 ℤ(p^∞)` holds: a challenge `d̄` in `ℤ(p^∞)` is answered by `(dᵢ, 0)`. -/
theorem bfRel_one_prufer_sq_prufer :
    BFRel 1 (Fin.elim0 : Fin 0 → Prufer p × Prufer p) (Fin.elim0 : Fin 0 → Prufer p) := by
  rw [← zero_add (1 : Ordinal.{0}), bfRel_elim0_add_one_iff]
  intro m d
  refine ⟨fun i => (d i, 0), bfRel_zero_iff.2 fun k => ?_⟩
  have : tupleComb (fun i => ((d i, 0) : Prufer p × Prufer p)) k = (tupleComb d k, 0) := by
    simp [tupleComb_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [this, Prod.mk_eq_zero, and_iff_left rfl]

/-- **Target `TrapOrientation`**: the test that pins the orientation of `BFRel`
(challenges on the right, answers on the left). `ℤ(p^∞)² ≤_1 ℤ(p^∞)` holds and
`ℤ(p^∞) ≤_1 ℤ(p^∞)²` fails, so a `BFRel` with swapped sides would fail both conjuncts. -/
theorem trapOrientation : Targets.TrapOrientation p :=
  ⟨bfRel_one_prufer_sq_prufer p, not_bfRel_one_prufer_prufer_sq p⟩

/-! ### The kernel example ([BF, Example 2.1]) -/

section Kernel

/-- `p (c_2, t) = (c_1, 0)`. -/
theorem nsmul_pruferGen_two_pair (t : ZMod p) :
    p • ((pruferGen p 2, t) : Prufer p × ZMod p) = (pruferGen p 1, 0) := by
  rw [Prod.smul_mk, nsmul_pruferGen_add_one p 1, nsmul_eq_zero_zmod]

theorem nsmul_pruferGen_one_pair :
    p • ((pruferGen p 1, 0) : Prufer p × ZMod p) = 0 := by
  rw [Prod.smul_mk, nsmul_pruferGen_one, smul_zero, Prod.mk_zero_zero]

/-- `p² (c_2, t) = 0`, hence `p²` kills `⟨(c_2, t)⟩`. -/
theorem nsmul_nsmul_mem_tupleSpan (t : ZMod p) {y : Prufer p × ZMod p}
    (hy : y ∈ tupleSpan ![((pruferGen p 2, t) : Prufer p × ZMod p)]) : p • p • y = 0 := by
  obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hy
  rw [tupleComb_fin_one, smul_comm p (k 0), smul_comm p (k 0), Matrix.cons_val_fin_one,
    nsmul_pruferGen_two_pair, nsmul_pruferGen_one_pair, smul_zero]

/-- Pairs `(z, 0)` lie in the divisible part of `ℤ(p^∞) ⊕ ℤ/p`, hence in every `G_β`. -/
theorem mk_zero_mem_ulmSubgroup (z : Prufer p) (β : Ordinal.{0}) :
    ((z, 0) : Prufer p × ZMod p) ∈ ulmSubgroup p (Prufer p × ZMod p) β := by
  refine divisiblePart_le_ulmSubgroup β ?_
  simpa using map_mem_divisiblePart (p := p) (AddMonoidHom.inl (Prufer p) (ZMod p))
    (x := z) (by rw [divisiblePart_prufer]; exact AddSubgroup.mem_top z)

/-- `P_1(ℤ(p^∞) ⊕ ℤ/p) = ⟨(c_1, 0)⟩`: every element is an integer multiple of `(c_1, 0)`. -/
theorem exists_eq_zsmul_of_mem_socle_one {x : Prufer p × ZMod p}
    (hx : x ∈ socle p (Prufer p × ZMod p) 1) :
    ∃ m : ℤ, x = m • ((pruferGen p 1, 0) : Prufer p × ZMod p) := by
  rw [mem_socle, ulmSubgroup_one] at hx
  obtain ⟨⟨y, rfl⟩, hpx⟩ := hx
  obtain ⟨m, hm⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (x := (p • y).1)
    (by simpa using congrArg Prod.fst hpx)
  refine ⟨m, Prod.ext ?_ ?_⟩
  · simpa using hm.symm
  · simp

/-- The rooms at every `β ≥ 1`: `P_β ≤ P_1 ≤ ⟨(c_2, t)⟩`, so the room is `0`. -/
theorem roomDim_kernelExample_of_one_le (t : ZMod p) {β : Ordinal.{0}} (hβ : 1 ≤ β) :
    roomDim p (tupleSpan ![((pruferGen p 2, t) : Prufer p × ZMod p)]) β = 0 := by
  rw [roomDim, fpDim_eq_zero_iff (mulP_socle_le β _)]
  intro x hx
  obtain ⟨m, rfl⟩ := exists_eq_zsmul_of_mem_socle_one p (socle_antitone hβ hx)
  rw [← nsmul_pruferGen_two_pair p t]
  exact AddSubgroup.zsmul_mem _
    (AddSubgroup.nsmul_mem _ (mem_tupleSpan_self _ 0) p) m

/-- The rooms at `β = 1` are `0`. -/
theorem roomDim_kernelExample (t : ZMod p) :
    roomDim p (tupleSpan ![((pruferGen p 2, t) : Prufer p × ZMod p)]) 1 = 0 :=
  roomDim_kernelExample_of_one_le p t le_rfl

/-- The rooms at `β = 0` are `1`: `P_0 = ⟨(c_1, 0), (0, 1)⟩` and
`P_0 ∩ ⟨(c_2, t)⟩ = ⟨(c_1, 0)⟩`, so `(0, 1)` spans the quotient. This would fail for a `roomDim`
that is always `0`. -/
theorem roomDim_zero_kernelExample (t : ZMod p) :
    roomDim p (tupleSpan ![((pruferGen p 2, t) : Prufer p × ZMod p)]) 0 = 1 := by
  set e : Prufer p × ZMod p := (0, 1) with he
  have hpe : p • e = 0 := by rw [he, Prod.smul_mk, smul_zero, nsmul_eq_zero_zmod]; rfl
  refine fpDim_eq_one_of_generator (v := e) (mulP_socle_le 0 _)
    (mem_socle.2 ⟨by rw [ulmSubgroup_zero]; exact AddSubgroup.mem_top _, hpe⟩) ?_ ?_
  · -- `(0, 1) ∉ ⟨(c_2, t)⟩`
    intro h
    obtain ⟨k, hk⟩ := mem_tupleSpan.1 h
    rw [tupleComb_fin_one, Matrix.cons_val_fin_one, Prod.smul_mk, he, Prod.mk.injEq] at hk
    obtain ⟨j, hj⟩ := (dvd_pow_self (p : ℤ) two_ne_zero).trans
      ((zsmul_pruferGen_eq_zero_iff p (k 0) 2).1 hk.1)
    simpa [hj, zsmul_eq_mul] using hk.2
  · -- every `(z, s) ∈ P_0` is `s • (0, 1)` modulo `⟨(c_2, t)⟩`
    rintro ⟨z, s⟩ hw
    obtain ⟨m, hm⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p (x := z)
      (by simpa using congrArg Prod.fst (mem_socle.1 hw).2)
    refine ⟨(s.val : ℤ), ?_⟩
    have : ((z, s) : Prufer p × ZMod p) - (s.val : ℤ) • e =
        (m * p) • ((pruferGen p 2, t) : Prufer p × ZMod p) := by
      rw [mul_smul, natCast_zsmul _ p, nsmul_pruferGen_two_pair, he]
      ext
      · simp [← hm]
      · simp
    rw [this]
    exact AddSubgroup.zsmul_mem _ (mem_tupleSpan_self _ 0) _

/-- Both tuples generate cyclic groups of order `p²`. -/
theorem qfEquiv_kernelExample :
    QFEquiv ![((pruferGen p 2, 0) : Prufer p × ZMod p)]
      ![((pruferGen p 2, 1) : Prufer p × ZMod p)] := by
  intro k
  rw [tupleComb_fin_one, tupleComb_fin_one]
  simp only [Matrix.cons_val_fin_one, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, and_true,
    zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => ⟨h, (dvd_pow_self (p : ℤ) two_ne_zero).trans
    ((zsmul_pruferGen_eq_zero_iff p (k 0) 2).1 h)⟩, fun h => h.1⟩

/-- The relation `(A, (c_2, 0)) ≤_1 (B, (c_2, 1))` is false. -/
theorem not_bfRel_one_kernelExample :
    ¬ BFRel 1 ![((pruferGen p 2, 0) : Prufer p × ZMod p)]
      ![((pruferGen p 2, 1) : Prufer p × ZMod p)] := by
  intro h
  set a : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 0)] with ha
  set b : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 1)] with hb
  -- the challenge `x = (c_2, 0)`, `y = (c_3, 0)` in `B`
  obtain ⟨c, hc⟩ := (bfRel_iff_of_ne_zero one_ne_zero).1 h 0 zero_lt_one 2
    ![(pruferGen p 2, 0), (pruferGen p 3, 0)]
  have hq := bfRel_zero_iff.1 hc
  have rel : ∀ k0 k1 k2 : ℤ,
      k0 • b 0 + (k1 • ((pruferGen p 2, 0) : Prufer p × ZMod p) + k2 • (pruferGen p 3, 0)) = 0 ↔
        k0 • a 0 + (k1 • c 0 + k2 • c 1) = 0 := by
    intro k0 k1 k2
    have := hq (Fin.append ![k0] ![k1, k2])
    rw [tupleComb_append, tupleComb_append, tupleComb_fin_one, tupleComb_fin_one,
      tupleComb_fin_two, tupleComb_fin_two] at this
    simpa using this
  -- `x' = p y'`
  have R1 := (rel 0 (-1) p).1 (by
    simp [Prod.smul_mk, natCast_zsmul, nsmul_pruferGen_add_one p 2])
  -- `p x' = p a`
  have R2 := (rel (-p) p 0).1 (by
    simp [hb, Prod.smul_mk, natCast_zsmul])
  simp only [zero_smul, zero_add, neg_smul, one_smul, add_zero, natCast_zsmul] at R1 R2
  have hx' : c 0 = p • c 1 := by rw [← neg_add_eq_zero.1 R1]
  have hx2 : (c 0).2 = 0 := by rw [hx', Prod.smul_snd, nsmul_eq_zero_zmod]
  have hpx : p • ((c 0).1 - pruferGen p 2) = 0 := by
    have := congrArg Prod.fst R2
    simp only [ha, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
      Matrix.cons_val_fin_one] at this
    rw [nsmul_sub, sub_eq_zero]
    exact (neg_add_eq_zero.1 this).symm
  obtain ⟨m, hm⟩ := exists_zsmul_pruferGen_one_of_nsmul_eq_zero p hpx
  -- so `x' = (1 + m p) a`, and the matching relation fails in `B` (second coordinate `-1`)
  have hc0 : c 0 = (1 + m * p) • a 0 := by
    refine Prod.ext ?_ ?_
    · rw [ha, Matrix.cons_val_fin_one, Prod.smul_fst, add_smul, one_smul, mul_smul,
        natCast_zsmul, nsmul_pruferGen_add_one p 1, hm, add_sub_cancel]
    · rw [hx2, ha, Matrix.cons_val_fin_one, Prod.smul_snd, smul_zero]
  have R3 := (rel (-(1 + m * p)) 1 0).2 (by
    rw [hc0, one_smul, zero_smul, add_zero, ← add_smul, neg_add_cancel, zero_smul])
  simpa [hb] using congrArg Prod.snd R3

/-- The kernel term at every `β ≥ 1` is `1`: `ker ḡ_β = ⟨(c_1, 0)⟩` ([BF, Example 2.1]: "every
`β ≥ 1`", including limits beyond the reduced length). -/
theorem tupleJumpKerDim_kernelExample_of_one_le {β : Ordinal.{0}} (hβ : 1 ≤ β) :
    tupleJumpKerDim p ![((pruferGen p 2, 0) : Prufer p × ZMod p)]
      ![((pruferGen p 2, 1) : Prufer p × ZMod p)] β = 1 := by
  set a : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 0)] with ha
  set b : Fin 1 → Prufer p × ZMod p := ![(pruferGen p 2, 1)] with hb
  set v : Prufer p × ZMod p := (pruferGen p 1, 0) with hv
  have hpb : p • b 0 = v := nsmul_pruferGen_two_pair p 1
  have hpa : p • a 0 = v := nsmul_pruferGen_two_pair p 0
  -- every element of the kernel subgroup is a multiple of `v`
  have hK : ∀ w ∈ tupleJumpKer p a b β, ∃ n : ℤ, w = n • v := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_mulP.1 (tupleJumpKer_le_jumpNum a b β hw).1
    obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hy
    exact ⟨k 0, by rw [tupleComb_fin_one, smul_comm, hpb]⟩
  refine fpDim_eq_one_of_generator (v := v) ?_ ?_ ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨n, rfl⟩ := hK w hw
    rw [nsmulAddMonoidHom_apply, smul_comm, hv, nsmul_pruferGen_one_pair, smul_zero]
    exact AddSubgroup.zero_mem _
  · refine mem_tupleJumpKer.2 ⟨![(p : ℤ)], ?_, ?_, ?_⟩ <;>
      rw [tupleComb_fin_one, Matrix.cons_val_fin_one, natCast_zsmul]
    · rw [hpb]
      exact ⟨mem_mulP.2 ⟨b 0, mem_tupleSpan_self b 0, hpb⟩, mk_zero_mem_ulmSubgroup p _ _⟩
    · rw [hpa]
      exact mem_mulP.2 ⟨a 0, ⟨mem_tupleSpan_self a 0, mk_zero_mem_ulmSubgroup p _ _⟩, hpa⟩
    · rw [hpb]
  · -- `v ∉ p(⟨b̄⟩ ∩ B_β)`, since `B_β ≤ B_1`
    rintro ⟨y, ⟨hyb, hy1⟩, hyv⟩
    obtain ⟨k, rfl⟩ := mem_tupleSpan.1 hyb
    replace hy1 := ulmSubgroup_antitone hβ hy1
    rw [ulmSubgroup_one] at hy1
    obtain ⟨z, hz⟩ := hy1
    have h2 : ((k 0 : ℤ) : ZMod p) = 0 := by
      simpa [hb, tupleComb_fin_one, nsmul_eq_zero_zmod, zsmul_eq_mul] using
        (congrArg Prod.snd hz).symm
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
    rw [nsmulAddMonoidHom_apply, tupleComb_fin_one, hj, mul_comm, mul_zsmul, natCast_zsmul, hpb,
      smul_comm, hv, nsmul_pruferGen_one_pair, smul_zero] at hyv
    exact pruferGen_one_ne_zero p (congrArg Prod.fst hyv).symm
  · intro w hw
    obtain ⟨n, rfl⟩ := hK w hw
    exact ⟨n, by simp⟩

/-- The kernel term at `β = 1` is `1`. -/
theorem tupleJumpKerDim_kernelExample :
    tupleJumpKerDim p ![((pruferGen p 2, 0) : Prufer p × ZMod p)]
      ![((pruferGen p 2, 1) : Prufer p × ZMod p)] 1 = 1 :=
  tupleJumpKerDim_kernelExample_of_one_le p le_rfl

/-- The kernel term at `β = 0` is `0`: `pF ∩ B_1 ≤ pF = p(F ∩ B_0)`. -/
theorem tupleJumpKerDim_zero_kernelExample :
    tupleJumpKerDim p ![((pruferGen p 2, 0) : Prufer p × ZMod p)]
      ![((pruferGen p 2, 1) : Prufer p × ZMod p)] 0 = 0 := by
  rw [tupleJumpKerDim]
  refine fpDim_of_le ((tupleJumpKer_le_jumpNum _ _ 0).trans ?_)
  rw [jumpNum, jumpDen, ulmSubgroup_zero, inf_top_eq]
  exact inf_le_left

/-- **Target `KernelExample`** ([BF, Example 2.1]). -/
theorem kernelExample : Targets.KernelExample p :=
  ⟨not_bfRel_one_kernelExample p, qfEquiv_kernelExample p, roomDim_kernelExample p 1,
    roomDim_kernelExample p 0, tupleJumpKerDim_kernelExample p⟩

end Kernel

/-! ### Proper elements

`p = 2`. In `ℤ/2 × ℤ/4` with `E = ⟨(1, 2)⟩`: `(1, 0)` is not proper (this fails if the inequality
in `IsProper` is reversed) and `(0, 2)` is (through `isProper_iff_not_mem_sup` at `β = 1`). In the
non-reduced `ℤ(2^∞) × ℤ/2` with `E' = ⟨(c_1, 1)⟩`: `(0, 1)` is not proper, and `(c_1, 0)` is
proper, outside `E'`, and of height `⊤`, the kind of output `exists_isProper_of_not_le` may give
in a non-reduced group. -/

namespace ProperTests

abbrev G := ZMod (2 ^ 1) × ZMod (2 ^ 2)

theorem h1_two : ulmHeight 2 (ZMod (2 ^ 1)) 1 = (0 : Ordinal.{0}) :=
  ulmHeight_zmod_pow_one 2 (k := 1) one_ne_zero

theorem h1_four : ulmHeight 2 (ZMod (2 ^ 2)) 1 = (0 : Ordinal.{0}) :=
  ulmHeight_zmod_pow_one 2 (k := 2) two_ne_zero

theorem h2_four : ulmHeight 2 (ZMod (2 ^ 2)) 2 = (1 : Ordinal.{0}) := by
  have := ulmHeight_zmod_pow_natCast_pow 2 (j := 1) (k := 2) (by norm_num)
  simpa using this

/-- `E = ⟨(1,2)⟩ = {0, (1,2)}` in `ℤ/2 × ℤ/4`. -/
abbrev E : AddSubgroup G := AddSubgroup.zmultiples ((1, 2) : G)

/-- `x = (1,0)` has height `0`, but `x + (1,2) = (0,2)` has height `1`: `x` is NOT proper. -/
theorem not_isProper_one_zero : ¬ IsProper 2 E ((1, 0) : G) := by
  intro h
  have := h (1, 2) (AddSubgroup.mem_zmultiples _)
  have e1 : ((1, 0) : G) + (1, 2) = (0, 2) := by decide
  rw [e1, ulmHeight_prod, ulmHeight_prod, ulmHeight_zero, ulmHeight_zero, h1_two, h2_four] at this
  simp at this

/-- `(0,2) ∉ E`. -/
theorem not_mem_E : ((0, 2) : G) ∉ E := by
  intro h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  -- `(1, 2)` has order `2`, so `n • (1, 2)` is `0` or `(1, 2)`
  rw [← mod_addOrderOf_zsmul, addOrderOf_eq_prime (p := 2) (by decide) (by decide)] at hn
  rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp only [Nat.cast_ofNat, h] at hn <;>
    revert hn <;> decide

/-- `(0,2)`, the other element of the coset, is proper (through `isProper_iff_not_mem_sup` at
`β = 1`). -/
theorem isProper_zero_two : IsProper 2 E ((0, 2) : G) := by
  have hx : ulmHeight 2 G ((0, 2) : G) = (1 : Ordinal.{0}) := by
    rw [ulmHeight_prod, ulmHeight_zero, h2_four]; simp
  rw [isProper_iff_not_mem_sup hx]
  have hG2 : ulmSubgroup 2 G (1 + 1 : Ordinal.{0}) = ⊥ := by
    rw [ulmSubgroup_prod]
    have a : ulmSubgroup 2 (ZMod (2 ^ 1)) (1 + 1 : Ordinal.{0}) = ⊥ :=
      eq_bot_iff.2 ((ulmSubgroup_le_of_le (by simp)).trans
        (ulmSubgroup_zmod_pow_eq_bot 2 1).le)
    have b : ulmSubgroup 2 (ZMod (2 ^ 2)) (1 + 1 : Ordinal.{0}) = ⊥ := by
      simpa [one_add_one_eq_two] using ulmSubgroup_zmod_pow_eq_bot 2 2
    rw [a, b, AddSubgroup.bot_prod_bot]
  rw [hG2, sup_bot_eq]
  exact not_mem_E

/-! Non-reduced: `ℤ(2^∞) × ℤ/2`. -/

abbrev H := Prufer 2 × ZMod (2 ^ 1)

noncomputable abbrev E' : AddSubgroup H := AddSubgroup.zmultiples ((pruferGen 2 1, 1) : H)

/-- `(0,1)` has height `0`; adding `(c₁,1) ∈ E'` gives `(c₁,0)` of height `⊤`: not proper. -/
theorem not_isProper_zero_one' : ¬ IsProper 2 E' ((0, 1) : H) := by
  intro h
  have := h (pruferGen 2 1, 1) (AddSubgroup.mem_zmultiples _)
  have e1 : ((0, 1) : H) + (pruferGen 2 1, 1) = (pruferGen 2 1, 0) :=
    Prod.ext (by simp) (by decide)
  rw [e1, ulmHeight_prod, ulmHeight_prod, ulmHeight_prufer, ulmHeight_prufer, ulmHeight_zero,
    h1_two] at this
  simp at this

/-- `(c₁, 0)`: height `⊤`, proper, and not in `E'`. An output the normalizing lemma may give in a
non-reduced group (proper, outside the subgroup, height `⊤`). -/
theorem isProper_top_not_mem :
    IsProper 2 E' ((pruferGen 2 1, 0) : H) ∧ ((pruferGen 2 1, 0) : H) ∉ E' ∧
    ulmHeight 2 H ((pruferGen 2 1, 0) : H) = ⊤ := by
  have ht : ulmHeight 2 H ((pruferGen 2 1, 0) : H) = ⊤ := by
    rw [ulmHeight_prod, ulmHeight_prufer, ulmHeight_zero]; simp
  refine ⟨isProper_of_ulmHeight_eq_top ht, ?_, ht⟩
  intro hm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  simp only [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, mul_one] at h1 h2
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n (2 ^ 1)).1 h2
  have : ((2 ^ 1 * k : ℤ)) • pruferGen 2 1 = 0 :=
    (zsmul_pruferGen_eq_zero_iff 2 _ 1).2 (Dvd.intro k rfl)
  exact pruferGen_ne_zero 2 one_ne_zero (h1.symm.trans this)

end ProperTests

end AbelianPGroups
