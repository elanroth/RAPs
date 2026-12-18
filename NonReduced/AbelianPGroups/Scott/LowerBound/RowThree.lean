/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.WindowComparison
import AbelianPGroups.Assembly.Main

/-!
# Row 3 of the classification at every level, through Theorem C

[Sc, Theorem 1.2], case 3 (`Classification`, third row): `d ≥ 1`, reduced length
`ω·γ + n`, exactly one window entry `a_k` infinite and some `a_j ≠ 0` with `j < k`. Then `G` has
Scott complexity d-`Σ_{2γ+2}`.

* **Infinite entry last** (`k = n`, so `d = ℵ₀`): `classification_case3_last` (Lemma M).
* **Infinite entry not last** (`k < n`, any `d`, any `γ`, including `γ = 0`): apply Theorem C,
  part 2 (`TheoremC.evenPart`, unconditional) to `G` and `D × R^∓`, where `R^∓` is given by
  Zippin's existence theorem (`Targets.ZippinA p`) with the invariants of `G`, except that
  `u(ω·γ + j)` (finite, nonzero) is lowered (`R⁻`) or raised (`R⁺`) by one; its length is `λ_G`.
  - (a) Ulm invariants below `ω·γ` agree (`j` is in the window).
  - (c) and (b2, socles) hold at **every** level `β` (`socleDim_eq_of_ulmDim_eq_off`, in
    `Structure/FactS.lean`): for `β ≤ ω·γ + k` both socles are `ℵ₀` (`u(ω·γ + k) = ℵ₀` on
    both sides, as `k ≠ j`); for `β > ω·γ + k > ω·γ + j`,
    `dim P_β = ∑_{t<n} u(β + t) + dim P_{β+n}` and every term avoids `ω·γ + j`, while
    `dim P_{β+n} = d` on both sides (`β + n ≥ λ`).
  - (b2, Ulm) is the one-step change, in the right direction for each orientation.
  - Zippin's condition (4) (top invariant nonzero) holds because `j + 1 ≤ k < n`, so the lowered
    invariant is not the top one; condition (3) loses at most one index.
  Then `G ≤_{2γ+2} D × R⁻` (no `Π_{2γ+2}` for `G`) and `D × R⁺ ≤_{2γ+2} G` (no `Σ_{2γ+2}` for
  `G`); neither partner is isomorphic to `G` (the invariant at `ω·γ + j` differs). The upper
  bound is `upperBound` (Ulm's theorem, proved).

Checked cases: `d` finite or `ℵ₀` (only `D[p]`'s dimension `d` enters, equal on
both sides; with `d` finite `Room` fails, which is why Lemma M is not used); `k = 0` is impossible
(`j < k`); `a_j ≠ 0` is a hypothesis of row 3, and `a_j` is finite because `j ≠ k`; `γ = 0` needs
no special treatment (clauses (a), (c) are vacuous only below `0`, and (c) is proved at every
level anyway).

## Main results
* `classification_case3_of_lt`: row 3, infinite entry not last, every `γ`, every `d`.
* `classification_case3`: **row 3 of `Classification` in full**, from `Targets.ZippinA p`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

/-- **Comparison group** (`R^∓` of [Sc]): from Zippin's existence theorem, a countable reduced
`p`-group of length `λ_G` with the Ulm invariants of `G` except `c` at `ω·γ + j`, provided
`c ≤ ℵ₀`, `ω·γ + j + 1 < λ_G` (so the top invariant is not changed) and `j < n`. -/
theorem exists_comparison (hZA : Targets.ZippinA.{u} p) {γ : Ordinal.{u}} {n j : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hjn : j + 1 < n) (c : Cardinal.{u})
    (hc : c ≤ ℵ₀) :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : IsPPrimary p R) (_ : Countable R),
      IsReduced p R ∧ reducedLength p R = reducedLength p G ∧
        ∀ β, ulmDim p R β = if β = ω * γ + (j : ℕ) then c else ulmDim p G β := by
  have hjl : ω * γ + (j : ℕ) < reducedLength p G := by
    rw [hl]; exact (add_lt_add_iff_left (ω * γ)).2 (Nat.cast_lt.2 (by omega))
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  have hRlen := reducedLength_eq_of_isCompl hR
  have hinfG : ∀ β, β + ω ≤ reducedLength p G →
      Set.Infinite {i : ℕ | ulmDim p G (β + i) ≠ 0} := by
    intro β hβ
    simpa only [← ulmDim_eq_of_isCompl hR] using Classical.zippinB (p := p) hRred β (hRlen ▸ hβ)
  refine hZA (reducedLength p G) _ reducedLength_lt_omega_one
    (fun β => by
      split_ifs
      · exact hc
      · exact (ulmDim_le_socleDim β).trans (socleDim_le_aleph0 β))
    (fun β hβ => by
      have hne : β ≠ ω * γ + (j : ℕ) := fun h => by rw [h] at hβ; exact hjl.not_ge hβ
      simp [hne, ulmDim_of_reducedLength_le hβ])
    (fun β hβ => by
      have hfin : {i : ℕ | β + i = ω * γ + (j : ℕ)}.Finite := by
        refine Set.Subsingleton.finite fun a ha b hb => ?_
        have h := (show β + (a : Ordinal.{u}) = β + b from ha.trans hb.symm)
        exact Nat.cast_inj.1 (add_left_cancel h)
      refine ((hinfG β hβ).sdiff hfin).mono fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := hi
      simp only [Set.mem_ofPred_eq] at hi1 hi2 ⊢
      simpa only [hi2, ↓reduceIte] using hi1)
    (fun δ hδ => by
      have hne : δ ≠ ω * γ + (j : ℕ) := by
        rintro rfl
        rw [hl, add_assoc, ← Nat.cast_add_one] at hδ
        have := Nat.cast_inj.1 (add_left_cancel hδ)
        omega
      simp only [hne, ↓reduceIte]
      exact ulmDim_ne_zero_of_reducedLength_eq_add_one hδ)

/-- **Row 3 of `Classification`, infinite entry not last, every `γ`, every `d`** (case 3 of
[Sc, Theorem 1.2], by Theorem C part 2; not the route of [Sc], which is Prop. 4.1(3) for `d`
finite and Cor. 6.8(2) for `d = ℵ₀`): Scott complexity d-`Σ_{2γ+2}`. Hypothesis:
Zippin's existence theorem (`Targets.ZippinA p`). -/
theorem classification_case3_of_lt (hZA : Targets.ZippinA.{u} p) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0) (k : Fin (n + 1))
    (hkn : (k : ℕ) < n) (hk : ℵ₀ ≤ windowSeq p G γ n k)
    (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) (hj : ∃ j < k, windowSeq p G γ n j ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2)) := by
  have hub := (upperBound ulm_all p G γ n hl hd).2.2.1 k hk hi hj
  obtain ⟨j, hjk, hj0⟩ := hj
  have hjk' : (j : ℕ) < k := hjk
  have hjn : (j : ℕ) < n := hjk'.trans hkn
  have hjfin := hi j (ne_of_lt hjk)
  rw [windowSeq_of_lt _ _ _ _ hjn] at hj0 hjfin
  rw [windowSeq_of_lt _ _ _ _ hkn] at hk
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hjfin
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) fun h0 => hj0 (by simp [hm, h0])
  have hγ1 : γ < ω₁ := (Ordinal.le_mul_right γ Ordinal.omega0_pos).trans_lt
    ((hl ▸ le_self_add : ω * γ ≤ reducedLength p G).trans_lt reducedLength_lt_omega_one)
  have hj1n : (j : ℕ) + 1 < n := by omega
  have hkj : ω * γ + ((k : ℕ) : Ordinal.{u}) ≠ ω * γ + (j : ℕ) := fun h =>
    (Nat.cast_lt.2 hjk').ne' (add_left_cancel h)
  let D := divisiblePart p G
  -- the comparison `D × R` with `u_R = u_G` except `c` at `ω·γ + j`; its clauses against `G`
  have key : ∀ (c : Cardinal.{u}), c ≤ ℵ₀ → ∃ (R : Type u) (_ : AddCommGroup R)
      (_ : IsPPrimary p R) (_ : Countable R),
      ulmDim p (D × R) (ω * γ + (j : ℕ)) = c ∧
      (∀ β, β ≠ ω * γ + (j : ℕ) → ulmDim p (D × R) β = ulmDim p G β) ∧
      ∀ β, socleDim p (D × R) β = socleDim p G β := by
    intro c hc
    obtain ⟨R, _, _, _, hRred, hRl, hRu⟩ := exists_comparison hZA hl hj1n c hc
    have hBu : ∀ β, ulmDim p (D × R) β = if β = ω * γ + (j : ℕ) then c else ulmDim p G β :=
      fun β => by rw [ulmDim_prod_eq, ulmDim_divisiblePart, zero_add, hRu]
    have hoff : ∀ β, β ≠ ω * γ + (j : ℕ) → ulmDim p (D × R) β = ulmDim p G β := fun β hβ => by
      simp only [hBu, hβ, ↓reduceIte]
    refine ⟨R, inferInstance, inferInstance, inferInstance, by simp only [hBu, ↓reduceIte], hoff,
      ?_⟩
    refine socleDim_eq_of_ulmDim_eq_off (n := n) hjk' hoff (by rw [hoff _ hkj]; exact hk) hk
      (fun β hβ => ?_)
    rw [← hl] at hβ
    rw [socleDim_prod_eq, socleDim_divisiblePart, socleDim_of_reducedLength_le (hRl ▸ hβ),
      divisibleRank_eq_zero_of_isReduced hRred, add_zero, socleDim_of_reducedLength_le hβ]
  have hθj : ω * γ ≤ ω * γ + (j : ℕ) := le_self_add
  -- no `Π_{2γ+2}`: `G ≤_{2γ+2} D × R⁻`
  have hpi : ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G := by
    obtain ⟨R, _, _, _, hRj, hRoff, hRs⟩ := key (m : Cardinal.{u}) Cardinal.natCast_lt_aleph0.le
    have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → D × R) :=
      (TheoremC.evenPart p (A := G) (B := D × R) γ hγ1).2
        { a_ulm := fun β hβ => (hRoff β (fun h => (h ▸ hβ).not_ge hθj)).symm
          c_socle := fun β _ => (hRs β).symm
          b2_ulm := fun β _ _ => by
            by_cases h : β = ω * γ + (j : ℕ) <;> simp [h, hRj, hm, hRoff]
          b2_socle := fun β _ _ => hRs β }
    refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
    have h1 := ulmDim_map_equiv (p := p) e.toAddEquiv ((ω * γ) + (j : ℕ))
    rw [hRj, hm] at h1
    exact absurd (Nat.cast_inj.1 h1) (Nat.succ_ne_self m)
  -- no `Σ_{2γ+2}`: `D × R⁺ ≤_{2γ+2} G`
  have hsig : ¬Language.addGroup.HasScottSentenceIn (sigma (2 * γ + 2)) G := by
    obtain ⟨R, _, _, _, hRj, hRoff, hRs⟩ :=
      key ((m + 2 : ℕ) : Cardinal.{u}) Cardinal.natCast_lt_aleph0.le
    have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → D × R) (Fin.elim0 : Fin 0 → G) :=
      (TheoremC.evenPart p (A := D × R) (B := G) γ hγ1).2
        { a_ulm := fun β hβ => hRoff β (fun h => (h ▸ hβ).not_ge hθj)
          c_socle := fun β _ => hRs β
          b2_ulm := fun β _ _ => by
            by_cases h : β = ω * γ + (j : ℕ)
            · rw [h, hRj, hm]; exact_mod_cast Nat.le_succ (m + 1)
            · rw [hRoff β h]
          b2_socle := fun β _ _ => (hRs β).symm }
    refine no_sigma_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
    have h1 := ulmDim_map_equiv (p := p) e.toAddEquiv ((ω * γ) + (j : ℕ))
    rw [hRj, hm] at h1
    exact absurd (Nat.cast_inj.1 h1) (by omega)
  have h22 : (2 * γ + 2 : Ordinal.{u}) ≠ 0 := (zero_lt_two.trans_le le_add_self).ne'
  exact (isScottComplexity_dSigma_iff h22).2 ⟨hub, hpi, hsig⟩

/-- **Row 3 of `Classification` in full** (every `γ`, every position `k` of the infinite entry,
every `d`): Scott complexity d-`Σ_{2γ+2}`. Hypothesis: Zippin's existence theorem at every
prime (`Targets.ZippinA p`). The infinite entry last is `classification_case3_last` (Lemma M);
not last is `classification_case3_of_lt` (Theorem C). -/
theorem classification_case3 (hZA : ∀ (q : ℕ) [Fact q.Prime], Targets.ZippinA.{u} q)
    (γ : Ordinal.{u}) (n : ℕ) (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (k : Fin (n + 1)) (hk : ℵ₀ ≤ windowSeq p G γ n k)
    (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) (hj : ∃ j < k, windowSeq p G γ n j ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2)) := by
  by_cases hkl : k = Fin.last n
  · subst hkl
    exact classification_case3_last (hZA p) γ n hl hd hk hi hj
  · have hkn : (k : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) fun h => hkl (Fin.ext h)
    exact classification_case3_of_lt (hZA p) γ n hl hd k hkn hk hi hj

end AbelianPGroups
