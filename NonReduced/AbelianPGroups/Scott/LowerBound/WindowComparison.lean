/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.GammaZeroRows
import AbelianPGroups.Classical.Zippin
import AbelianPGroups.Structure.FactS

/-!
# Row 3 with `d = ℵ₀`, every `γ`: window comparison ([Sc, Corollary 6.8(2)])

[Sc, Theorem 6.5] (window comparison; Lemma M, (M2), with empty tuples) and
Corollary 6.8(2) (lower bounds for `d = ℵ₀`). Let `G = D ⊕ R` with `d = ℵ₀`, reduced length
`ω·γ + n`, and some window invariant `u_G(ω·γ + j)`, `j < n`, finite and nonzero (row 3 of
`Classification` with the infinite entry last). Then `G` has Scott complexity d-`Σ_{2γ+2}`.

* no `Π_{2γ+2}`: `G ≤_{2γ+2} D × R'`, where `R'` (Zippin's existence theorem) has the Ulm
  invariants of `G` below `ω·γ` and length `ω·γ`; `u_{D × R'}(ω·γ + j) = 0 ≠ u_G(ω·γ + j)`.
  ([Sc] uses `R⁻`, one invariant lowered; the truncation `R'` is simpler and enough.)
* no `Σ_{2γ+2}`: `D × R⁺ ≤_{2γ+2} G`, where `R⁺` has the invariants of `G` with `u(ω·γ + j)`
  raised by one (the `R⁺` of [Sc]).

Both relations are (M2) at `γ` (`LemmaM.m2`): equal invariants below `ω·γ`, domination in the
window, and `Room` on both sides from `D[p] ⊆ P_β` with `d = ℵ₀`.

## Main results
* `classification_case3_last`: **row 3 of `Classification`, infinite entry last, every `γ`**,
  from `Targets.ZippinA p`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G] [IsPPrimary p G]
  [Countable G]

/-- **Row 3 of `Classification`, infinite entry last (`d = ℵ₀`), every `γ`** ([Sc, Corollary
6.8(2)] with Theorem 6.5): Scott complexity d-`Σ_{2γ+2}`. Hypothesis: Zippin's
existence theorem (`Targets.ZippinA p`). No Miller, no `TheoremW`. A special case of
`classification_case3` (`Scott/LowerBound/RowThree.lean`), which uses it for `k = n`. -/
theorem classification_case3_last (hZA : Targets.ZippinA.{u} p) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hd : divisibleRank p G ≠ 0)
    (hk : ℵ₀ ≤ windowSeq p G γ n (Fin.last n))
    (hi : ∀ i, i ≠ Fin.last n → windowSeq p G γ n i < ℵ₀)
    (hj : ∃ j < Fin.last n, windowSeq p G γ n j ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2)) := by
  have hub := (upperBound ulm_all p G γ n hl hd).2.2.1 (Fin.last n) hk hi hj
  rw [windowSeq_last] at hk
  obtain ⟨j, hjlt, hj0⟩ := hj
  have hjn : (j : ℕ) < n := hjlt
  have hjfin := hi j (ne_of_lt hjlt)
  rw [windowSeq_of_lt _ _ _ _ hjn] at hj0 hjfin
  have hω1 : reducedLength p G < ω₁ := reducedLength_lt_omega_one
  have hθl : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  have hθ1 : ω * γ < ω₁ := hθl.trans_lt hω1
  have hγ1 : γ < ω₁ := (Ordinal.le_mul_right γ Ordinal.omega0_pos).trans_lt hθ1
  have hjl : (ω * γ) + (j : ℕ) < reducedLength p G := by
    rw [hl]; exact (add_lt_add_iff_left (ω * γ)).2 (Nat.cast_lt.2 hjn)
  -- the reduced complement and Zippin (b)
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  have hRlen := reducedLength_eq_of_isCompl hR
  have hinfG : ∀ β, β + ω ≤ reducedLength p G → Set.Infinite {i : ℕ | ulmDim p G (β + i) ≠ 0} := by
    intro β hβ
    simpa only [← ulmDim_eq_of_isCompl hR] using Classical.zippinB (p := p) hRred β (hRlen ▸ hβ)
  have hbound : ∀ β, ulmDim p G β ≤ ℵ₀ := fun β =>
    (ulmDim_le_socleDim β).trans (socleDim_le_aleph0 β)
  let D := divisiblePart p G
  have hRoomG : ∀ ζ, Room p G ζ := room_of_divisibleRank hk
  have hRoomB : ∀ (R' : Type u) [AddCommGroup R'] [Countable R'] (ζ : Ordinal.{u}),
      Room p (D × R') ζ := by
    intro R' _ _ ζ β _
    refine le_antisymm (socleDim_le_aleph0 _) ?_
    rw [socleDim_prod_eq, socleDim_divisiblePart]
    exact hk.trans le_self_add
  have hpres : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B],
      HtPresBelow p (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ((ω * γ) + ω) :=
    fun A B _ _ c => by simp [tupleComb_elim0, ulmHeight_zero]
  -- no `Π_{2γ+2}`: `G ≤_{2γ+2} D × R'`
  have hpi : ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G := by
    let f : Ordinal.{u} → Cardinal.{u} := fun β => if β < (ω * γ) then ulmDim p G β else 0
    obtain ⟨R', _, _, _, -, -, hR'u⟩ := hZA (ω * γ) f hθ1
      (fun β => by simp only [f]; split_ifs; exacts [hbound β, zero_le])
      (fun β hβ => by simp [f, not_lt.2 hβ])
      (fun β hβ => by
        have hset : {i : ℕ | f (β + i) ≠ 0} = {i : ℕ | ulmDim p G (β + i) ≠ 0} := by
          ext i
          have : β + (i : Ordinal.{u}) < (ω * γ) :=
            ((add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 i)).trans_le hβ
          simp [f, this]
        rw [hset]
        exact hinfG β (hβ.trans hθl))
      (fun δ hδ => absurd hδ (omega0_mul_ne_add_one γ δ))
    have hBu : ∀ β, ulmDim p (D × R') β = f β := fun β => by
      rw [ulmDim_prod_eq, ulmDim_divisiblePart, zero_add, hR'u]
    have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → D × R') :=
      LemmaM.m2 (p := p) (A := G) (B := D × R') γ hγ1 Fin.elim0 Fin.elim0 (qfEquiv_elim0 _ _)
        (fun β hβ => by rw [hBu]; simp [f, hβ])
        (fun β hβ _ => by rw [hBu]; simp [f, not_lt.2 hβ])
        (hRoomG _) (hRoomB R' _) (hpres G (D × R'))
    refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => hj0 ?_⟩
    rw [ulmDim_map_equiv e.toAddEquiv, hBu]
    simp [f]
  -- no `Σ_{2γ+2}`: `D × R⁺ ≤_{2γ+2} G`
  have hsig : ¬Language.addGroup.HasScottSentenceIn (sigma (2 * γ + 2)) G := by
    let f : Ordinal.{u} → Cardinal.{u} := fun β =>
      ulmDim p G β + if β = (ω * γ) + (j : ℕ) then 1 else 0
    obtain ⟨R', _, _, _, -, -, hR'u⟩ := hZA (reducedLength p G) f hω1
      (fun β => by
        simp only [f]
        split_ifs with h
        · exact h ▸ (Cardinal.add_lt_aleph0 hjfin Cardinal.one_lt_aleph0).le
        · rw [add_zero]; exact hbound β)
      (fun β hβ => by
        have hne : β ≠ ω * γ + (j : ℕ) := fun h => by rw [h] at hβ; exact hjl.not_ge hβ
        simp [f, ulmDim_of_reducedLength_le hβ, hne])
      (fun β hβ => Set.Infinite.mono
        (fun i hi h0 => (show ulmDim p G (β + i) ≠ 0 from hi) (add_eq_zero.1 h0).1)
        (hinfG β hβ))
      (fun δ hδ h0 => ulmDim_ne_zero_of_reducedLength_eq_add_one hδ (add_eq_zero.1 h0).1)
    have hBu : ∀ β, ulmDim p (D × R') β = f β := fun β => by
      rw [ulmDim_prod_eq, ulmDim_divisiblePart, zero_add, hR'u]
    have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → D × R') (Fin.elim0 : Fin 0 → G) :=
      LemmaM.m2 (p := p) (A := D × R') (B := G) γ hγ1 Fin.elim0 Fin.elim0 (qfEquiv_elim0 _ _)
        (fun β hβ => by
          have hne : β ≠ ω * γ + (j : ℕ) := fun h => (h ▸ hβ).not_ge le_self_add
          rw [hBu]
          simp [f, hne])
        (fun β _ _ => by rw [hBu]; exact le_self_add)
        (hRoomB R' _) (hRoomG _) (hpres (D × R') G)
    refine no_sigma_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
    have h1 := ulmDim_map_equiv (p := p) e.toAddEquiv (ω * γ + (j : ℕ))
    rw [hBu] at h1
    simp only [f, ↓reduceIte] at h1
    exact one_ne_zero (add_left_cancel_of_lt_aleph0 hjfin (h1.trans (add_zero _).symm))
  have h22 : (2 * γ + 2 : Ordinal.{u}) ≠ 0 := (zero_lt_two.trans_le le_add_self).ne'
  exact (isScottComplexity_dSigma_iff h22).2 ⟨hub, hpi, hsig⟩

end AbelianPGroups
