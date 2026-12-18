/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.TheoremA.Theta
import AbelianPGroups.Scott.TheoremA.Chain
import AbelianPGroups.Scott.TheoremA.Split
import AbelianPGroups.Scott.LowerBound.GammaZeroChain
import AbelianPGroups.LemmaM.Main
import AbelianPGroups.Characterization.Reduced

/-!
# Theorem A ([Sc, Theorem 5.1])

For `γ ≥ 1`, a countable abelian `p`-group `G` with `d ≥ 1` whose reduced part has length at
least `σ = ω·γ` has no d-`Σ_{2γ+1}` Scott sentence (`Targets.TheoremA`).

## Proof ([Sc, Section 5], with the changes listed in the three step files)
1. `G ≅ D × R` with `D` the divisible part and `R` reduced of length `≥ σ`;
   `R ≅ ⨁_{o : ℕ} X_o` (`Scott/TheoremA/Split.lean`, from `ZippinA` and Ulm).
2. Maps `θ_o : X_o → D` onto `D[p]` from every level below `σ`, `θ_0 = 0`
   (`Scott/TheoremA/Theta.lean`).
3. The chain `H_k ≤ D × R*`, union everything, each `H_k` reduced, heights and Ulm invariants
   below `σ` as in `R*`, room below `σ` (`Scott/TheoremA/Chain.lean`).
4. **Prop. 5.7 (D2-elem) by Lemma M** instead of [M] Theorem 5.2: for `γ = δ + 1`, (M2) at `δ`
   (window `[ω·δ, σ)`, Ulm invariants equal), and for `γ` a limit, (M3) at `γ`; in both cases
   the hypotheses are data below `σ`, which step 3 supplies. So `H_k ⪯_{Σ_{2γ}} H_{k+1}`.
5. `H_k` is reduced and `G` is not (`d ≥ 1`), so `H_k ≇ G`; Alvir's chain theorem (B3) at level
   `2γ` gives no d-`Σ_{2γ+1}` Scott sentence.

Hypotheses: Zippin's existence theorem (`Targets.ZippinA p`, for every prime), and nothing else
(Ulm's theorem, Zippin (b), Lemma M and Alvir's theorem are proved in the library). Zippin's
existence theorem is proved too (`Classical.zippinA`), so
`theoremA fun _ _ => Classical.zippinA` proves `TheoremA` with no hypothesis.

## Main results
* `TheoremAChain.bfRel_H` (Prop. 5.7)
* `theoremA : (∀ p [Fact p.Prime], Targets.ZippinA p) → TheoremA`
-/

universe u

open Cardinal Order
open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal

namespace AbelianPGroups

namespace TheoremAChain

variable {p : ℕ} [hp : Fact p.Prime]

variable {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] [IsPPrimary p D] [Countable D]
  {X : ULift.{u} ℕ → Type u} [∀ o, AddCommGroup (X o)] [∀ o, IsPPrimary p (X o)]
  [∀ o, Countable (X o)] {θ : ∀ o, X o →+ D}

/-- **Prop. 5.7 (D2-elem), by Lemma M**: `(H_k, ā) ≤_{2γ} (H_{k+1}, ā)` for every tuple `ā` of
`H_k`. For `γ = δ + 1` this is (M2) at `δ` (window `[ω·δ, ω·γ)`); for `γ` a limit, (M3) at `γ`. -/
theorem bfRel_H {γ : Ordinal.{u}} (hγ : γ ≠ 0) (hθ : ThetaHyp p θ (ω * γ))
    (hroom : ∀ β < ω * γ, socleDim p (X ⟨0⟩) β = ℵ₀) (k : ℕ) {n : ℕ} (a : Fin n → chainH p θ k) :
    BFRel (2 * γ) a (AddSubgroup.inclusion (H_mono_succ θ k) ∘ a) := by
  set σ := ω * γ with hσ
  have hσlim : IsSuccLimit σ :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (pos_iff_ne_zero.2 hγ)
  have hqf : QFEquiv a (AddSubgroup.inclusion (H_mono_succ θ k) ∘ a) :=
    qfEquiv_map_of_injective a _ (AddSubgroup.inclusion_injective _)
  have hulm : ∀ β < σ, ulmDim p (chainH p θ k) β = ulmDim p (chainH p θ (k + 1)) β := fun β hβ =>
    (ulmDim_H hθ hσlim k hβ).trans (ulmDim_H hθ hσlim (k + 1) hβ).symm
  have hroomH : ∀ j : ℕ, Room p (chainH p θ j) σ := fun j β hβ =>
    le_antisymm (socleDim_le_aleph0 β)
      ((hroom β hβ).symm.le.trans (socleDim_le_socleDim_H hθ j hβ.le))
  have hpres : HtPresBelow p a (AddSubgroup.inclusion (H_mono_succ θ k) ∘ a) σ := by
    intro c
    rw [show tupleComb (AddSubgroup.inclusion (H_mono_succ θ k) ∘ a) c = _ from
      tupleComb_map (AddSubgroup.inclusion (H_mono_succ θ k)) a c]
    exact min_ulmHeight_eq_of_forall fun β hβ =>
      (mem_ulmSubgroup_H_succ_iff hθ k hβ _).symm
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨δ, hδ⟩ | hlim
  · exact absurd h0 hγ
  · rw [succ_eq_add_one] at hδ
    have hσδ : ω * δ + ω = σ := by rw [hσ, ← hδ, mul_add_one]
    rw [← hδ, mul_add_one]
    refine (LemmaM.m1At_and_m2At_and_m3At (p := p) δ).2.1 a _ hqf
      (fun β hβ => hulm β (hβ.trans_le (hσδ ▸ le_self_add)))
      (fun β _ hβ => (hulm β (hσδ ▸ hβ)).symm.le) (hσδ ▸ hroomH k) (hσδ ▸ hroomH (k + 1))
      (hσδ ▸ hpres)
  · rw [Ordinal.two_mul_of_isSuccLimit hlim]
    exact (LemmaM.m1At_and_m2At_and_m3At (p := p) γ).2.2 hlim a _ hqf hulm (hroomH k)
      (hroomH (k + 1)) hpres

end TheoremAChain

open TheoremAChain

/-- **Theorem A** ([Sc, Theorem 5.1]): for `γ ≥ 1`, a countable abelian
`p`-group with `d ≥ 1` whose reduced part has length at least `ω·γ` has no d-`Σ_{2γ+1}` Scott
sentence. Hypothesis: Zippin's existence theorem `Targets.ZippinA p` (used once, in Lemma
5.5, `exists_split`). -/
theorem theoremA (hZA : ∀ (p : ℕ) [Fact p.Prime], Targets.ZippinA.{u} p) : TheoremA.{u} := by
  classical
  intro p _ G _ _ _ γ hγ hd hlen
  -- step 1: `G ≅ D × ⨁ X_o`
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  have hRlen : ω * γ ≤ reducedLength p R := (reducedLength_eq_of_isCompl hR).symm ▸ hlen
  obtain ⟨X, instX, hpp, hc, hred, hroom, ⟨eR⟩⟩ := exists_split_addEquiv (hZA p) hRred hγ hRlen
  let D := divisiblePart p G
  let _ : DivisibleBy D ℤ := divisibleByInt_divisiblePart
  have hS : (Set.Iio (ω * γ : Ordinal.{u})).Countable :=
    Ordinal.countable_Iio_of_le (Ordinal.countable_Iio_iff.2 card_reducedLength_le_aleph0) hlen
  -- step 2: the maps `θ_o`
  choose θ' hθ' using fun o : ULift.{u} ℕ => exists_hom_socle_surj (p := p) (X := X o) (D := D)
    hS fun β hβ => infinite_socle_of_aleph0_le (hroom o β hβ).symm.le
  let θ : ∀ o, X o →+ D := fun o => if o.down = 0 then 0 else θ' o
  have hθ : ThetaHyp p θ (ω * γ) :=
    ⟨by simp [θ], fun o ho β hβ => by simpa only [θ, ite_eq_right ho] using hθ' o β hβ⟩
  -- step 3: the chain on `U = D × R*`
  let U := D × DirectSum (ULift.{u} ℕ) X
  let eU : U ≃+ G := (AddEquiv.prodCongr (AddEquiv.refl D) eR).trans
    (nonempty_prod_addEquiv_of_isCompl hR).some
  have hRs : IsReduced p (DirectSum (ULift.{u} ℕ) X) := ZippinA.isReduced_directSum hred
  let S : ℕ → Language.addGroup.Substructure U := fun k =>
    (chainH p θ k).toAddGroupSubstructure
  have hSm : Monotone S := fun k k' h =>
    AddSubgroup.toAddGroupSubstructure_mono (H_monotone θ h)
  have hU : ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) U := by
    refine AlvirChain.statement U (2 * γ) S hSm ?_ (fun k => ?_) (fun k => ⟨fun g => ?_⟩)
    · rw [AddSubgroup.toAddGroupSubstructure_iSup_eq_top_iff]
      exact iSup_H θ
    · exact sigmaElementary_of_bfRel (H_mono_succ θ k)
        (fun n a => bfRel_H hγ hθ (hroom ⟨0⟩) k a) _
    · -- `H_k` is reduced, `G` is not
      have g' : G ≃+ chainH p θ k := eU.symm.trans
        (Language.Equiv.comp (AddSubgroup.toAddGroupSubstructureEquiv (chainH p θ k)) g).toAddEquiv
      exact hd ((divisibleRank_map_equiv g').trans
        (divisibleRank_eq_zero_of_isReduced (isReduced_H θ hRs k)))
  -- step 4: transfer along `G ≅ U`
  rintro ⟨φ, hφc, hsc⟩
  exact hU ⟨φ, hφc, hsc.of_equiv eU.symm.toAddGroupLEquiv⟩

end AbelianPGroups
