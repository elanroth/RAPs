/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.RowThree
import AbelianPGroups.Scott.LowerBound.GammaZeroChain
import AbelianPGroups.Scott.LowerBound.GammaZero
import AbelianPGroups.Scott.LowerBound.CyclicSummand
import AbelianPGroups.Examples.Prufer
import AbelianPGroups.Classical.PruferBounded
import AbelianPGroups.ForMathlib.Ordinal
import AbelianPGroups.Classical.ZippinAProof
import InfinitaryLogic.MontalbanProof
import InfinitaryLogic.LowLevels

/-!
# The reduced classification of [M], case by case

The target `ReducedClassification` (`Targets/Scott.lean`): a countable reduced abelian `p`-group
`G` of length `ω·γ + n` has Scott complexity
1. `Π_{2γ+1}` if `n = 0`;
2. (a) d-`Σ_{2γ+1}` if `n ≥ 1` and `dim P_{ω·γ}` is finite;
   (b) `Π_{2γ+2}` if exactly one window invariant `u(ω·γ+k)`, `k < n`, is infinite and the ones
       below it are `0`;
   (c) d-`Σ_{2γ+2}` if exactly one is infinite and one below it is not `0`;
   (d) `Π_{2γ+3}` if two are infinite.

## What is proved here

| case | upper bound | lower bound | hypotheses |
|---|---|---|---|
| 1, every `γ` | `redSentence` (`γ ≠ 0`), `allZero` (`γ = 0`) | `G × ℤ(p^∞) ≤_{2γ+1} G` | none |
| 2(a), `γ = 0` | `finiteScott` (`G` finite) | `G ≤₁ 0`; `G × ℤ(p^∞) ≤₁ G` | none |
| 2(a), `γ ≠ 0` | `redSentence` | `G ≤_{2γ+1} T` (truncation); `G × ℤ(p^∞) ≤_{2γ+1} G` | none |
| 2(b), `γ = 0` | `Φ_k` (`UpperBound`) | no `Σ₂` (`NoSigmaTwoTorsion`) | none |
| 2(b), `k ≥ 1` | `Φ_k` | `R⁺ ≤_{2γ+2} G` (Theorem C) | none |
| 2(b), `k = 0`, `γ ≠ 0` | `Φ_0` | chain, `RedCase2bZero` (proved in `ChainCase2b.lean`) | none |
| 2(c), every `γ` | `Φ_k` | `G ≤ R⁻`, `R⁺ ≤ G` (Theorem C) | none |
| 2(d), `γ = 0` | `Φ_n` | chain ([Div, Thm 4.1], case 5) + Miller | none |
| 2(d), `γ ≠ 0` | `Φ_n` | chain, `RedCase2d` (proved in `ChainCase2d.lean`) | none |

The lower bounds by pairs use Theorem C (`TheoremC.oddPart`, `TheoremC.evenPart`, unconditional),
Zippin's existence theorem (`Classical.zippinA`, proved; it builds `T`, `R^∓`) and the
lower-bound lemmas `no_pi_scottSentence_of_bf'`, `no_sigma_scottSentence_of_bf'`. A
`Π_{η+1}` complexity needs only "no `Σ_{η+1}`" besides the upper bound, since d-`Σ_η ≤ Σ_{η+1}`.

* **Odd levels, no `Σ_{2γ+1}`** (`not_hasScottSentenceIn_sigma_odd`): every countable reduced
  `p`-group of length `≥ ω·γ` has none, because `G × ℤ(p^∞) ≤_{2γ+1} G` (Theorem C (b1); the
  socles below `ω·γ` are infinite by `InfiniteRoom`) and the two are not isomorphic (`d` differs).
* **Odd levels, no `Π_{2γ+1}`** (`not_hasScottSentenceIn_pi_odd`): if the length is `ω·γ + n`,
  `n ≥ 1`, then `G ≤_{2γ+1} T` for any reduced `T` of length `ω·γ` with the Ulm invariants of `G`
  below `ω·γ`. `T` is the trivial group at `γ = 0` and comes from `Classical.zippinA` otherwise.
* **Upper bound at odd levels** (`redSentence`): the sentence `Φ_0` of [Sc] without its conjunct
  `Div` (which is `Π_{2γ+2}`): `Ax ∧ Ulm_{<ω·γ} ∧ ⋀_{j ≤ n} Γ^{s_j}_{ω·γ+j}`. In a `p`-group the
  last conjunct `Γ^0_{ω·γ+n}` already gives `G_{ω·γ+n} = 0`, hence `Div`, so the sentence has the
  same countable models as `Φ_0` (`isScottSentence_redSentence`). It is `Π_{2γ+1}` when `n = 0` and
  d-`Σ_{2γ+1}` when the socles in the window are finite, for `γ ≥ 1` (`Ax` is `Π₂`).

## The two chain cases
`RedCase2bZero` (2(b) with `k = 0`, `γ ≠ 0`) and `RedCase2d` (2(d), `γ ≠ 0`) are stated below as
`Prop`s: the lower bound this file does not prove (no d-`Σ_{2γ+1}`, resp. no d-`Σ_{2γ+2}`), with
Miller's theorem supplying the rest; `reducedClassification_of` proves the target from these two
alone. Both are proved (`redCase2bZero`, `Scott/Remaining/ChainCase2b.lean`;
`redCase2d`, `Scott/Remaining/ChainCase2d.lean`) with the row-4 chain of `Scott/RowFour/`, so
`reducedClassification` (`Scott/Remaining/ReducedFinal.lean`) has no hypothesis. Why a pair cannot
do it: in 2(b) with `k = 0`, if `X ≤_{2γ+2} G`
then Theorem C (b2) forces `u_X ≥ u_G` on the window and equal socles there, and with
`u_G(ω·γ) = ℵ₀` and the finite socles above, `X ≅ G` (Ulm); similarly for 2(d) at `2γ+3`.
Both need a chain of subgroups with Alvir's theorem, as [M] does.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass
open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace ReducedScott

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Generalities

`eq_bot_of_inf_torsionBy_eq_bot`, `isReduced_of_divisibleRank_eq_zero` and
`ulmSubgroup_eq_bot_of_socleDim_eq_zero` are in `Characterization/Reduced.lean`. -/

section General

variable {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

omit hp [IsPPrimary p G] in
/-- `ω·γ ≤ λ_G` with `G` countable gives `γ < ω₁`. -/
theorem lt_omega_one_of_le {γ : Ordinal.{u}} (h : ω * γ ≤ reducedLength p G) :
    γ < Ordinal.omega 1 :=
  (Ordinal.le_mul_right γ Ordinal.omega0_pos).trans_lt (h.trans_lt reducedLength_lt_omega_one)

/-- Below `ω·γ ≤ λ_G` the socles of a countable reduced group are infinite (`InfiniteRoom`). -/
theorem socleDim_eq_aleph0_of_lt (hR : IsReduced p G) {γ : Ordinal.{u}}
    (hθ : ω * γ ≤ reducedLength p G) {β : Ordinal.{u}} (hβ : β < ω * γ) :
    socleDim p G β = ℵ₀ :=
  Unconditional.infiniteRoom p hR β ((Ordinal.add_omega0_le_omega0_mul hβ).trans hθ)

end General

/-! ### `ℤ(p^∞)` in the universe `u`

(The trivial group: the instance `IsPPrimary p PUnit` is in `Basic/PPrimary.lean`,
`isReduced_punit` and `reducedLength_punit` in `Filtration/Divisible.lean`.) -/

section Partners

variable (p) in
/-- The Prüfer group `ℤ(p^∞)` lifted to the universe `u`. -/
abbrev Dv : Type u := ULift.{u} (Prufer p)

instance : Countable (Dv.{u} p) :=
  inferInstanceAs (Countable (ULift (Prufer p)))

/-- `ULift` as an additive isomorphism `ℤ(p^∞) ≃+ Dv p`. -/
def dvEquiv : Prufer p ≃+ Dv.{u} p := AddEquiv.ulift.symm

theorem divisiblePart_dv : divisiblePart p (Dv.{u} p) = ⊤ := by
  rw [← divisiblePart_map_equiv (p := p) (dvEquiv (p := p)), divisiblePart_prufer]
  exact AddSubgroup.map_top_of_surjective _ (AddEquiv.surjective _)

theorem ulmSubgroup_dv (β : Ordinal.{u}) : ulmSubgroup p (Dv.{u} p) β = ⊤ :=
  top_le_iff.1 (divisiblePart_dv (p := p) ▸ divisiblePart_le_ulmSubgroup β)

/-- `ℤ(p^∞)` has no Ulm invariants. -/
theorem ulmDim_dv (β : Ordinal.{u}) : ulmDim p (Dv.{u} p) β = 0 := by
  rw [ulmDim_eq_zero_iff, socle, socle, ulmSubgroup_dv, ulmSubgroup_dv]

/-- `ℤ(p^∞)` has a nonzero socle at every level. -/
theorem socleDim_dv_ne_zero (β : Ordinal.{u}) : socleDim p (Dv.{u} p) β ≠ 0 := by
  rw [Ne, socleDim_eq_zero_iff, socle, ulmSubgroup_dv, top_inf_eq]
  intro h
  let y : Dv.{u} p := dvEquiv (pruferGen p 1)
  have hy : y ∈ AddSubgroup.torsionBy (Dv.{u} p) (p : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    simp only [y]
    rw [← map_nsmul, show (1 : ℕ) = 0 + 1 from rfl, nsmul_pruferGen_add_one, pruferGen_zero,
      map_zero]
  rw [h, AddSubgroup.mem_bot] at hy
  exact pruferGen_ne_zero p one_ne_zero ((map_eq_zero_iff _ (dvEquiv (p := p)).injective).1 hy)

end Partners

/-! ### Lower bounds at odd levels -/

section Odd

variable {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

/-- **No `Σ_{2γ+1}` Scott sentence** for a countable reduced `p`-group of length `≥ ω·γ`:
`G × ℤ(p^∞) ≤_{2γ+1} G` (Theorem C, part 1) and `G × ℤ(p^∞) ≇ G`. -/
theorem not_hasScottSentenceIn_sigma_odd (hR : IsReduced p G) {γ : Ordinal.{u}}
    (hθ : ω * γ ≤ reducedLength p G) :
    ¬Language.addGroup.HasScottSentenceIn (sigma (2 * γ + 1)) G := by
  have hbf : BFRel (2 * γ + 1) (Fin.elim0 : Fin 0 → G × Dv.{u} p) (Fin.elim0 : Fin 0 → G) :=
    (TheoremC.oddPart p (A := G × Dv.{u} p) (B := G) γ (lt_omega_one_of_le hθ)).2
      { a_ulm := fun β _ => by rw [ulmDim_prod_eq, ulmDim_dv, add_zero]
        c_socle := fun β hβ => by
          rw [socleDim_prod_eq, socleDim_eq_aleph0_of_lt hR hθ hβ]
          exact Cardinal.add_eq_left le_rfl (socleDim_le_aleph0 _)
        b1_socle := fun β _ _ => by rw [socleDim_prod_eq]; exact le_self_add }
  refine no_sigma_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
  have h1 := socleDim_map_equiv (p := p) e.toAddEquiv (reducedLength p G)
  rw [socleDim_prod_eq, socleDim_of_reducedLength_le (le_refl _),
    divisibleRank_eq_zero_of_isReduced hR, zero_add] at h1
  exact socleDim_dv_ne_zero _ h1

/-- **No `Π_{2γ+1}` Scott sentence** for a countable reduced `p`-group of length `ω·γ + n`,
`n ≥ 1`, given a reduced `T` of length `ω·γ` with the Ulm invariants of `G` below `ω·γ`:
`G ≤_{2γ+1} T` (Theorem C, part 1) and `T ≇ G`. -/
theorem not_hasScottSentenceIn_pi_odd (hR : IsReduced p G) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hn : n ≠ 0) (T : Type u) [AddCommGroup T]
    [IsPPrimary p T] [Countable T] (hTR : IsReduced p T) (hTl : reducedLength p T = ω * γ)
    (hTu : ∀ β < ω * γ, ulmDim p T β = ulmDim p G β) :
    ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 1)) G := by
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  have hbf : BFRel (2 * γ + 1) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → T) :=
    (TheoremC.oddPart p (A := G) (B := T) γ (lt_omega_one_of_le hθ)).2
      { a_ulm := fun β hβ => (hTu β hβ).symm
        c_socle := fun β hβ => by
          rw [socleDim_eq_aleph0_of_lt hR hθ hβ, socleDim_eq_aleph0_of_lt hTR hTl.ge hβ]
        b1_socle := fun β hβ _ => by
          rw [socleDim_of_reducedLength_le (hTl ▸ hβ : reducedLength p T ≤ β),
            divisibleRank_eq_zero_of_isReduced hTR]
          exact zero_le }
  refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
  have h1 := socleDim_map_equiv (p := p) e.toAddEquiv (ω * γ)
  rw [socleDim_of_reducedLength_le hTl.le, divisibleRank_eq_zero_of_isReduced hTR,
    socleDim_eq_zero_iff_of_isReduced hR, hl] at h1
  exact (lt_add_of_pos_right (ω * γ) (Nat.cast_pos'.2 (Nat.pos_of_ne_zero hn))).not_ge h1

/-- **The truncation** (from Zippin's existence theorem): a countable reduced `p`-group of length
`ω·γ` with the Ulm invariants of `G` below `ω·γ`, when `ω·γ ≤ λ_G`. -/
theorem exists_truncation (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p G) {γ : Ordinal.{u}}
    (hθ : ω * γ ≤ reducedLength p G) :
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : IsPPrimary p T) (_ : Countable T),
      IsReduced p T ∧ reducedLength p T = ω * γ ∧ ∀ β < ω * γ, ulmDim p T β = ulmDim p G β := by
  let f : Ordinal.{u} → Cardinal.{u} := fun β => if β < ω * γ then ulmDim p G β else 0
  obtain ⟨T, _, _, _, hTR, hTl, hTu⟩ := hZA (ω * γ) f
    (hθ.trans_lt reducedLength_lt_omega_one)
    (fun β => by
      simp only [f]; split_ifs
      exacts [(ulmDim_le_socleDim β).trans (socleDim_le_aleph0 β), zero_le])
    (fun β hβ => by simp [f, not_lt.2 hβ])
    (fun β hβ => by
      have hset : {i : ℕ | f (β + i) ≠ 0} = {i : ℕ | ulmDim p G (β + i) ≠ 0} := by
        ext i
        have : β + (i : Ordinal.{u}) < ω * γ :=
          ((add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 i)).trans_le hβ
        simp [f, this]
      rw [hset]
      exact Classical.zippinB (p := p) hR β (hβ.trans hθ))
    (fun δ hδ => absurd hδ (omega0_mul_ne_add_one γ δ))
  exact ⟨T, inferInstance, inferInstance, inferInstance, hTR, hTl, fun β hβ => by
    rw [hTu]; simp [f, hβ]⟩

end Odd

/-! ### Lower bounds at even levels (Theorem C, part 2, against `R^∓`) -/

section Even

variable {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

/-- A comparison group for a reduced `G` (RowThree's `R^∓`): the Ulm invariants of `G` except `c`
at `ω·γ + j`, and the socles of `G` at every level, when `u(ω·γ+k) = ℵ₀` for some `k > j`. -/
theorem exists_partner (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p G) {γ : Ordinal.{u}}
    {n j k : ℕ} (hl : reducedLength p G = ω * γ + n) (hjk : j < k) (hkn : k < n)
    (hk : ℵ₀ ≤ ulmDim p G (ω * γ + (k : ℕ))) (c : Cardinal.{u}) (hc : c ≤ ℵ₀) :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : IsPPrimary p R) (_ : Countable R),
      ulmDim p R (ω * γ + (j : ℕ)) = c ∧
      (∀ β, β ≠ ω * γ + (j : ℕ) → ulmDim p R β = ulmDim p G β) ∧
      ∀ β, socleDim p R β = socleDim p G β := by
  obtain ⟨R, _, _, _, hRR, hRl, hRu⟩ := exists_comparison hZA hl (j := j) (by omega) c hc
  have hoff : ∀ β, β ≠ ω * γ + (j : ℕ) → ulmDim p R β = ulmDim p G β := fun β hβ => by
    simp only [hRu, hβ, ↓reduceIte]
  have hkj : ω * γ + ((k : ℕ) : Ordinal.{u}) ≠ ω * γ + (j : ℕ) := fun h =>
    (Nat.cast_lt.2 hjk).ne' (add_left_cancel h)
  refine ⟨R, inferInstance, inferInstance, inferInstance, by simp only [hRu, ↓reduceIte], hoff,
    socleDim_eq_of_ulmDim_eq_off (n := n) hjk hoff (by rw [hoff _ hkj]; exact hk) hk
      (fun β hβ => ?_)⟩
  rw [← hl] at hβ
  rw [socleDim_of_reducedLength_le (hRl ▸ hβ), divisibleRank_eq_zero_of_isReduced hRR,
    socleDim_of_reducedLength_le hβ, divisibleRank_eq_zero_of_isReduced hR]

/-- **No `Σ_{2γ+2}`** (raise `u(ω·γ+j)` by one, `j < k`, `u(ω·γ+k) = ℵ₀`): `R⁺ ≤_{2γ+2} G`. -/
theorem not_hasScottSentenceIn_sigma_even (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p G)
    {γ : Ordinal.{u}} {n j k : ℕ} (hl : reducedLength p G = ω * γ + n) (hjk : j < k)
    (hkn : k < n) (hk : ℵ₀ ≤ ulmDim p G (ω * γ + (k : ℕ)))
    (hjfin : ulmDim p G (ω * γ + (j : ℕ)) < ℵ₀) :
    ¬Language.addGroup.HasScottSentenceIn (sigma (2 * γ + 2)) G := by
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hjfin
  obtain ⟨R, _, _, _, hRj, hRoff, hRs⟩ :=
    exists_partner hZA hR hl hjk hkn hk ((m + 1 : ℕ) : Cardinal.{u}) Cardinal.natCast_lt_aleph0.le
  have hθj : ω * γ ≤ ω * γ + (j : ℕ) := le_self_add
  have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → R) (Fin.elim0 : Fin 0 → G) :=
    (TheoremC.evenPart p (A := R) (B := G) γ (lt_omega_one_of_le hθ)).2
      { a_ulm := fun β hβ => hRoff β (fun h => (h ▸ hβ).not_ge hθj)
        c_socle := fun β _ => hRs β
        b2_ulm := fun β _ _ => by
          by_cases h : β = ω * γ + (j : ℕ)
          · rw [h, hRj, hm]; exact_mod_cast Nat.le_succ m
          · rw [hRoff β h]
        b2_socle := fun β _ _ => (hRs β).symm }
  refine no_sigma_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
  have h1 := ulmDim_map_equiv (p := p) e.toAddEquiv (ω * γ + (j : ℕ))
  rw [hRj, hm] at h1
  exact absurd (Nat.cast_inj.1 h1) (Nat.succ_ne_self m)

/-- **No `Π_{2γ+2}`** (lower `u(ω·γ+j) ≠ 0` by one, `j < k`, `u(ω·γ+k) = ℵ₀`): `G ≤_{2γ+2} R⁻`. -/
theorem not_hasScottSentenceIn_pi_even (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p G)
    {γ : Ordinal.{u}} {n j k : ℕ} (hl : reducedLength p G = ω * γ + n) (hjk : j < k)
    (hkn : k < n) (hk : ℵ₀ ≤ ulmDim p G (ω * γ + (k : ℕ)))
    (hjfin : ulmDim p G (ω * γ + (j : ℕ)) < ℵ₀) (hj0 : ulmDim p G (ω * γ + (j : ℕ)) ≠ 0) :
    ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G := by
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hjfin
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) fun h0 =>
    hj0 (by simpa [h0] using hm)
  obtain ⟨R, _, _, _, hRj, hRoff, hRs⟩ :=
    exists_partner hZA hR hl hjk hkn hk (m : Cardinal.{u}) Cardinal.natCast_lt_aleph0.le
  have hθj : ω * γ ≤ ω * γ + (j : ℕ) := le_self_add
  have hbf : BFRel (2 * γ + 2) (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → R) :=
    (TheoremC.evenPart p (A := G) (B := R) γ (lt_omega_one_of_le hθ)).2
      { a_ulm := fun β hβ => (hRoff β (fun h => (h ▸ hβ).not_ge hθj)).symm
        c_socle := fun β _ => (hRs β).symm
        b2_ulm := fun β _ _ => by
          by_cases h : β = ω * γ + (j : ℕ)
          · rw [h, hRj, hm]; exact_mod_cast Nat.le_succ m
          · rw [hRoff β h]
        b2_socle := fun β _ _ => hRs β }
  refine no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 hbf) ⟨fun e => ?_⟩
  have h1 := ulmDim_map_equiv (p := p) e.toAddEquiv (ω * γ + (j : ℕ))
  rw [hRj, hm] at h1
  exact absurd (Nat.cast_inj.1 h1) (Nat.succ_ne_self m)

end Even

/-! ### Upper bounds at odd levels -/

section Upper

open Definability ScottUpper

variable (p) (G : Type u) [AddCommGroup G]

/-- `Ax ∧ Ulm_{<ω·γ} ∧ ⋀_{j ≤ n} Γ^{s_j}_{ω·γ+j}` with `s_j = dim P^G_{ω·γ+j}`: the sentence `Φ_0`
of `Scott/UpperBound.lean` without its conjunct `Div` (which is `Π_{2γ+2}`). -/
noncomputable def redSentence (γ : Ordinal.{u}) (n : ℕ) : GSentence :=
  ax p ⊓ ulmBelow p γ (ulmDim p G) ⊓
    BoundedFormulaω.finInf ((List.range (n + 1)).map (windowConj p G γ 0))

variable {p G}

omit hp in
/-- `Φ_0` implies `redSentence` (drop `Div`), in every structure. -/
theorem realize_redSentence_of_upper {N : Type u} [Language.addGroup.Structure N]
    {γ : Ordinal.{u}} {n : ℕ} (h : N ⊨ω upperSentence p G γ n 0) :
    N ⊨ω redSentence p G γ n := by
  rw [upperSentence, Sentenceω.realize_inf, Sentenceω.realize_inf, Sentenceω.realize_inf] at h
  rw [redSentence, Sentenceω.realize_inf, Sentenceω.realize_inf]
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.2⟩

variable [Countable G]

/-- In a countable `p`-group, `redSentence` implies `Φ_0`: the conjunct `Γ^0_{ω·γ+n}` gives
`H_{ω·γ+n} = 0`, hence `Div`. -/
theorem realize_upper_of_redSentence (hR : IsReduced p G) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) {H : Type u} [AddCommGroup H] [Countable H]
    [IsPPrimary p H] (hH : H ⊨ω redSentence p G γ n) : H ⊨ω upperSentence p G γ n 0 := by
  have hγ := card_le_aleph0_of_reducedLength_eq hl
  rw [redSentence, Sentenceω.realize_inf, Sentenceω.realize_inf] at hH
  obtain ⟨⟨hax, hU⟩, hW⟩ := hH
  rw [upperSentence, Sentenceω.realize_inf, Sentenceω.realize_inf, Sentenceω.realize_inf]
  refine ⟨⟨⟨hax, hU⟩, ?_⟩, hW⟩
  rw [realize_div p (countable_Iio_omega0_mul_add hγ n)]
  have hWn : H ⊨ω windowConj p G γ 0 n := by
    rw [Sentenceω.realize_iff, BoundedFormulaω.realize_finInf] at hW
    rw [Sentenceω.realize_iff]
    exact hW _ (List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩)
  rw [realize_windowConj hγ] at hWn
  simp only [Nat.not_lt_zero, ↓reduceIte] at hWn
  rw [socleDim_of_reducedLength_le (p := p) (G := G) hl.le,
    divisibleRank_eq_zero_of_isReduced hR] at hWn
  have h0 := ulmSubgroup_eq_bot_of_socleDim_eq_zero hWn
  rw [h0]
  exact le_bot_iff.1 ((ulmSubgroup_le_of_le le_self_add).trans h0.le)

variable [IsPPrimary p G]

/-- **`redSentence` is a Scott sentence** for a countable reduced `p`-group of length `ω·γ + n`
whose socles `dim P_{ω·γ+j}`, `0 < j ≤ n`, are finite (from Ulm's theorem, proved). -/
theorem isScottSentence_redSentence (hR : IsReduced p G) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n)
    (hfin : ∀ j, 0 < j → j ≤ n → socleDim p G (ω * γ + j) < ℵ₀) :
    IsScottSentence (redSentence p G γ n) G := by
  have hup := isScottSentence_upperSentence (ulm_all p) hl (Nat.zero_le n) hfin
  intro N _ _
  constructor
  · intro hN
    have hax : N ⊨ω ax p := by
      rw [redSentence, Sentenceω.realize_inf, Sentenceω.realize_inf] at hN
      exact hN.1.1
    let _ := AsGroup.addCommGroupOfAx p hax
    have := AsGroup.isPPrimary_of_ax p hax
    have : Countable (AsGroup N) := inferInstanceAs (Countable N)
    let e := AsGroup.equivOfAx p hax
    have hH : AsGroup N ⊨ω redSentence p G γ n := (Sentenceω.realize_iff_of_equiv e _).1 hN
    obtain ⟨f⟩ := (hup (AsGroup N)).1 (realize_upper_of_redSentence hR hl hH)
    exact ⟨e.symm.comp f⟩
  · rintro ⟨g⟩
    exact (Sentenceω.realize_iff_of_equiv g _).1
      (realize_redSentence_of_upper (realize_upperSentence_self hl 0))

omit [Countable G] [IsPPrimary p G] in
private theorem two_le_of_ne_zero {γ : Ordinal.{u}} (hγ : γ ≠ 0) : (2 : Ordinal.{u}) ≤ 2 * γ + 1 :=
  (Ordinal.le_mul_left 2 (pos_iff_ne_zero.2 hγ)).trans le_self_add

omit hp [Countable G] [IsPPrimary p G] in
/-- `redSentence` is `Π_{2γ+1}` when `γ ≠ 0` and every window socle `dim P_{ω·γ+j}`, `j ≤ n`, is
`0` (case 1, where `n = 0`). -/
theorem redSentence_isPi {γ : Ordinal.{u}} (hγ : γ ≠ 0) (n : ℕ)
    (h : ∀ j ≤ n, socleDim p G (ω * γ + j) = 0) : (redSentence p G γ n).IsPi (2 * γ + 1) :=
  InClass.inf (InClass.inf ((ax_isPi p).mono (two_le_of_ne_zero hγ)) (ulmBelow_isPi p γ _))
    (InClass.finInf fun φ hφ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      rw [windowConj]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [h j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))]
      simp only [gammaOf, Cardinal.aleph0_pos, ↓reduceIte, map_zero]
      exact gammaEq_zero_isPi p γ j)

omit hp [Countable G] [IsPPrimary p G] in
/-- `redSentence` is d-`Σ_{2γ+1}` when `γ ≠ 0` and every window socle is finite (case 2(a)). -/
theorem redSentence_isDSigma {γ : Ordinal.{u}} (hγ : γ ≠ 0) (n : ℕ)
    (h : ∀ j ≤ n, socleDim p G (ω * γ + j) < ℵ₀) :
    IsDSigma (2 * γ + 1) (redSentence p G γ n) :=
  IsDSigma.inf
    (.pi (InClass.inf ((ax_isPi p).mono (two_le_of_ne_zero hγ)) (ulmBelow_isPi p γ _)))
    (IsDSigma.finInf fun φ hφ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      rw [windowConj]
      simp only [Nat.not_lt_zero, ↓reduceIte, gammaOf,
        h j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))]
      exact gammaEq_isDSigma p γ j _)

end Upper

/-! ### The trivial group and finite groups -/

section Small

/-- The sentence `∀x, x = 0`, `Π₁`: a Scott sentence of the trivial group. -/
def allZero : GSentence :=
  (BoundedFormulaω.equal (Term.var (Sum.inr 0)) (0 : Language.addGroup.Term (Empty ⊕ Fin 1))).all

theorem allZero_isPi : allZero.IsPi (1 : Ordinal.{u}) :=
  InClass.all one_ne_zero (InClass.qf (BoundedFormulaω.IsQF.equal _ _))

theorem isScottSentence_allZero (G : Type u) [AddCommGroup G] [Subsingleton G] :
    IsScottSentence allZero G := by
  intro N _ _
  have key : ∀ v w : Empty ⊕ Fin 1 → N,
      (0 : Language.addGroup.Term (Empty ⊕ Fin 1)).realize v =
        (0 : Language.addGroup.Term (Empty ⊕ Fin 1)).realize w := fun v w =>
    congrArg (Structure.funMap _) (Subsingleton.elim _ _)
  constructor
  · intro hN
    rw [allZero, Sentenceω.realize_all] at hN
    have hall : ∀ x : N,
        x = (0 : Language.addGroup.Term (Empty ⊕ Fin 1)).realize (Sum.elim default ![x]) :=
      fun x => by simpa using hN x
    have : Subsingleton N := ⟨fun x y => (hall x).trans ((key _ _).trans (hall y).symm)⟩
    let z : N := (0 : Language.addGroup.Term Empty).realize (fun e => e.elim)
    exact ⟨{ toFun := fun _ => z
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_fun' := fun _ _ => Subsingleton.elim _ _
             map_rel' := fun r => isEmptyElim r }⟩
  · rintro ⟨g⟩
    rw [← Sentenceω.realize_iff_of_equiv g, allZero, Sentenceω.realize_all]
    exact fun _ => Subsingleton.elim _ _

variable {G : Type u} [AddCommGroup G] [IsPPrimary p G] [Countable G]

omit hp [IsPPrimary p G] [Countable G] in
/-- A reduced group of length `0` is trivial. -/
theorem subsingleton_of_reducedLength_eq_zero (hR : IsReduced p G)
    (hl : reducedLength p G = 0) : Subsingleton G := by
  have h : ulmSubgroup p G 0 = ⊥ := by rw [← hl, ulmSubgroup_reducedLength]; exact hR
  rw [ulmSubgroup_zero] at h
  exact AddSubgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top h.symm)

omit [IsPPrimary p G] in
/-- A reduced group of finite length with a finite socle `P_0 = G[p]` is finite (Prüfer's theorem
for bounded groups: finitely many cyclic summands). -/
theorem finite_of_socleDim_zero_lt (hR : IsReduced p G) {n : ℕ}
    (hl : reducedLength p G = n) (hs : socleDim p G 0 < ℵ₀) : Finite G := by
  classical
  have hG : ∀ x : G, p ^ n • x = 0 := fun x => by
    have h1 : p ^ n • x ∈ ulmSubgroup p G n := mem_ulmSubgroup_natCast.2 ⟨x, rfl⟩
    rwa [← hl, ulmSubgroup_reducedLength, hR, AddSubgroup.mem_bot] at h1
  obtain ⟨ι, _, k, e, hk, hcount, -⟩ := Classical.pruferBounded_ulmDim (p := p) (G := G) n hG
  have hfib : ∀ j : ℕ, Finite {i // k i = j} := fun j => by
    rw [← Cardinal.lt_aleph0_iff_finite, ← hcount]
    exact (ulmDim_le_socleDim _).trans_lt
      ((socleDim_antitone (zero_le : (0 : Ordinal.{u}) ≤ j)).trans_lt hs)
  have : Finite ι := by
    have : ∀ j : Fin n, Finite {i // k i = (j : ℕ)} := fun j => hfib j
    refine Finite.of_injective
      (fun i => (⟨⟨k i, by have := hk i; omega⟩, ⟨i, rfl⟩⟩ :
        Σ j : Fin n, {i' // k i' = (j : ℕ)}))
      fun i i' h => by simpa using congrArg (fun s => (s.2 : ι)) h
  have : ∀ i, NeZero (p ^ (k i + 1)) := fun i => ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p ^ (k i + 1))) :=
    Finite.of_injective (fun x : DirectSum ι fun i => ZMod (p ^ (k i + 1)) =>
      (x : ∀ i, ZMod (p ^ (k i + 1)))) DFunLike.coe_injective
  exact Finite.of_equiv _ e.symm.toEquiv

omit [Countable G] in
/-- A finite group has a d-`Σ₁` Scott sentence (`finiteScott`). -/
theorem hasScottSentenceIn_dSigma_one_of_finite [Finite G] :
    Language.addGroup.HasScottSentenceIn (dSigma (1 : Ordinal.{u})) G := by
  have : Countable (Σ l, Language.addGroup.Relations l) :=
    Function.Injective.countable (f := (Sum.inr : _ → Language.addGroup.Symbols))
      Sum.inr_injective
  exact ⟨finiteScott (L := Language.addGroup) G, isDSigma_finiteScott G,
    isScottSentence_finiteScott G⟩

end Small

/-! ### The five cases -/

section Cases

variable {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

omit [Countable G] in
/-- `Π_{η+1}` complexity from the upper bound and "no `Σ_{η+1}`" (d-`Σ_η ≤ Σ_{η+1}`). -/
theorem isScottComplexity_pi_succ_of_not_sigma {η : Ordinal.{u}}
    (h : Language.addGroup.HasScottSentenceIn (pi (η + 1)) G)
    (hs : ¬Language.addGroup.HasScottSentenceIn (sigma (η + 1)) G) :
    Language.addGroup.IsScottComplexity G (pi (η + 1)) :=
  (isScottComplexity_pi_succ_iff η).2 ⟨h, fun hd => hs (hd.mono (dSigma_le_sigma_succ η)), hs⟩

private theorem two_mul_add_three_eq (γ : Ordinal.{u}) : 2 * γ + 3 = 2 * γ + 2 + 1 := by
  rw [add_assoc]; norm_num

omit [Countable G] [IsPPrimary p G] in
private theorem windowSeq_red (hd : divisibleRank p G = 0) {γ : Ordinal.{u}} {n : ℕ}
    (i : Fin (n + 1)) (hi : ¬(i : ℕ) < n) : windowSeq p G γ n i = 0 := by
  simp [windowSeq, hi, hd]

/-- **Case 1** (`n = 0`): Scott complexity `Π_{2γ+1}`. No hypothesis. -/
theorem reduced_case1 (hd : divisibleRank p G = 0) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hn : n = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 1)) := by
  subst hn
  have hR := isReduced_of_divisibleRank_eq_zero hd
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  refine isScottComplexity_pi_succ_of_not_sigma ?_ (not_hasScottSentenceIn_sigma_odd hR hθ)
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [Nat.cast_zero, add_zero, mul_zero] at hl
    have := subsingleton_of_reducedLength_eq_zero hR hl
    rw [mul_zero, zero_add]
    exact ⟨allZero, allZero_isPi, isScottSentence_allZero G⟩
  · refine ⟨ReducedScott.redSentence p G γ 0, redSentence_isPi hγ 0 fun j hj => ?_,
      isScottSentence_redSentence hR hl fun j h1 h2 => by omega⟩
    obtain rfl : j = 0 := by omega
    rw [socleDim_of_reducedLength_le hl.le, divisibleRank_eq_zero_of_isReduced hR]

/-- **Case 2(a)** (`n ≥ 1`, `dim P_{ω·γ}` finite): Scott complexity d-`Σ_{2γ+1}`. Zippin's
existence theorem (`Classical.zippinA`, proved) gives the truncation for `γ ≠ 0`. -/
theorem reduced_case2a (hd : divisibleRank p G = 0) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (hn : n ≠ 0) (hs : socleDim p G (ω * γ) < ℵ₀) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 1)) := by
  have hR := isReduced_of_divisibleRank_eq_zero hd
  have hθ : ω * γ ≤ reducedLength p G := hl ▸ le_self_add
  have hfin : ∀ j : ℕ, socleDim p G (ω * γ + j) < ℵ₀ := fun j =>
    (socleDim_antitone le_self_add).trans_lt hs
  have hpi : ¬Language.addGroup.HasScottSentenceIn (pi (2 * γ + 1)) G := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact not_hasScottSentenceIn_pi_odd hR hl hn PUnit.{u + 1} isReduced_punit
        (by rw [reducedLength_punit, mul_zero]) (fun β hβ => by simp at hβ)
    · obtain ⟨T, _, _, _, hTR, hTl, hTu⟩ := exists_truncation Classical.zippinA hR hθ
      exact not_hasScottSentenceIn_pi_odd hR hl hn T hTR hTl hTu
  have hub : Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp only [mul_zero, zero_add] at hl hs ⊢
      have := finite_of_socleDim_zero_lt hR hl hs
      exact hasScottSentenceIn_dSigma_one_of_finite
    · exact ⟨redSentence p G γ n, redSentence_isDSigma hγ n fun j _ => hfin j,
        isScottSentence_redSentence hR hl fun j _ _ => hfin j⟩
  exact (isScottComplexity_dSigma_iff (InClass.add_one_ne_zero _)).2
    ⟨hub, hpi, not_hasScottSentenceIn_sigma_odd hR hθ⟩

omit [Countable G] [IsPPrimary p G] in
/-- The window hypotheses of case 2 in the form of `windowSeq`. -/
private theorem windowSeq_hyps (hd : divisibleRank p G = 0) {γ : Ordinal.{u}} {n k : ℕ}
    (hkn : k < n) (hi : ∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀) :
    ∀ i : Fin (n + 1), i ≠ ⟨k, by omega⟩ → windowSeq p G γ n i < ℵ₀ := by
  intro i hik
  by_cases h : (i : ℕ) < n
  · rw [windowSeq_of_lt _ _ _ _ h]
    exact hi i h fun h' => hik (Fin.ext h')
  · rw [windowSeq_red hd i h]; exact Cardinal.aleph0_pos

/-- Upper bound of case 2(b), and of 2(c) with `Π` replaced by d-`Σ`. -/
private theorem hasScottSentenceIn_case2_red (hd : divisibleRank p G = 0) {γ : Ordinal.{u}}
    {n k : ℕ} (hl : reducedLength p G = ω * γ + n) (hkn : k < n)
    (hi : ∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀)
    (hz : ∀ j < k, ulmDim p G (ω * γ + j) = 0) :
    Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G :=
  hasScottSentenceIn_case2 (ulm_all p) hl ⟨k, by omega⟩ (windowSeq_hyps hd hkn hi)
    fun j hj => by
      have hjn : (j : ℕ) < n := lt_of_lt_of_le (Fin.lt_def.1 hj) hkn.le
      rw [windowSeq_of_lt _ _ _ _ hjn]
      exact hz j (Fin.lt_def.1 hj)

/-- **Case 2(b), `k ≥ 1` or `γ = 0`**: Scott complexity `Π_{2γ+2}`. No hypothesis. -/
theorem reduced_case2b (hd : divisibleRank p G = 0) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (k : ℕ) (hkn : k < n)
    (hk : ℵ₀ ≤ ulmDim p G (ω * γ + k)) (hi : ∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀)
    (hz : ∀ j < k, ulmDim p G (ω * γ + j) = 0) (hk0 : k ≠ 0 ∨ γ = 0) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) := by
  have hR := isReduced_of_divisibleRank_eq_zero hd
  have hub := hasScottSentenceIn_case2_red hd hl hkn hi hz
  rcases hk0 with hk0 | rfl
  · have hs := not_hasScottSentenceIn_sigma_even Classical.zippinA hR hl (j := 0)
      (Nat.pos_of_ne_zero hk0) hkn hk (by rw [hz 0 (Nat.pos_of_ne_zero hk0)]; exact
        Cardinal.aleph0_pos)
    rw [two_mul_add_two_eq] at hub hs ⊢
    exact isScottComplexity_pi_succ_of_not_sigma hub hs
  · have : Infinite G := by
      have : Infinite (socle p G (ω * 0 + (k : ℕ))) :=
        infinite_socle_of_aleph0_le (hk.trans (ulmDim_le_socleDim _))
      exact Infinite.of_injective (fun x : socle p G (ω * 0 + (k : ℕ)) => (x : G))
        Subtype.val_injective
    simp only [mul_zero, zero_add] at hub ⊢
    exact isScottComplexity_pi_two_of_torsion (isAddTorsion_of_isPPrimary (p := p)) hub

/-- **Case 2(c)**: Scott complexity d-`Σ_{2γ+2}`. No hypothesis (Theorem C and Zippin's
existence theorem, both proved). -/
theorem reduced_case2c (hd : divisibleRank p G = 0) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (k : ℕ) (hkn : k < n)
    (hk : ℵ₀ ≤ ulmDim p G (ω * γ + k)) (hi : ∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀)
    (hj : ∃ j < k, ulmDim p G (ω * γ + j) ≠ 0) :
    Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2)) := by
  have hR := isReduced_of_divisibleRank_eq_zero hd
  have hub := hasScottSentenceIn_case3 (ulm_all p) hl ⟨k, by omega⟩ (windowSeq_hyps hd hkn hi)
  obtain ⟨j, hjk, hj0⟩ := hj
  have hjfin := hi j (hjk.trans hkn) hjk.ne
  have h22 : (2 * γ + 2 : Ordinal.{u}) ≠ 0 := (zero_lt_two.trans_le le_add_self).ne'
  exact (isScottComplexity_dSigma_iff h22).2 ⟨hub,
    not_hasScottSentenceIn_pi_even Classical.zippinA hR hl hjk hkn hk hjfin hj0,
    not_hasScottSentenceIn_sigma_even Classical.zippinA hR hl hjk hkn hk hjfin⟩

/-- **Case 2(d) at `γ = 0`**: Scott complexity `Π₃` (for any `d`). No hypothesis (the chain of
[Div, Theorem 4.1], case 5, `not_hasScottSentenceIn_dSigma_two_of_ulmDim`, and Miller's theorem,
proved). -/
theorem reduced_case2d_zero (n : ℕ)
    (hl : reducedLength p G = ω * 0 + n) (k₁ k₂ : ℕ) (h12 : k₁ < k₂)
    (h1 : ℵ₀ ≤ ulmDim p G (ω * 0 + k₁)) (h2 : ℵ₀ ≤ ulmDim p G (ω * 0 + k₂)) :
    Language.addGroup.IsScottComplexity G (pi (2 * 0 + 3 : Ordinal.{u})) := by
  have hub := hasScottSentenceIn_case4 (ulm_all p) hl
  simp only [mul_zero, zero_add] at hl h1 h2
  have hs : ℵ₀ ≤ socleDim p G ((k₁ + 1 : ℕ) : Ordinal.{u}) :=
    h2.trans ((ulmDim_le_socleDim _).trans (socleDim_antitone (Nat.cast_le.2 h12)))
  have hds := not_hasScottSentenceIn_dSigma_two_of_ulmDim hl h1 hs
  rw [show (2 * 0 + 3 : Ordinal.{u}) = 2 + 1 by norm_num] at hub ⊢
  exact isScottComplexity_pi_succ_of_miller Miller.statement inferInstance hub hds

/-- **Case 2(d), from "no d-`Σ_{2γ+2}`"**: with that lower bound, Scott complexity `Π_{2γ+3}`
(upper bound `Φ_n`, Miller's theorem). -/
theorem reduced_case2d_of (γ : Ordinal.{u}) (n : ℕ) (hl : reducedLength p G = ω * γ + n)
    (hds : ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 2)) G) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 3)) := by
  have hub := hasScottSentenceIn_case4 (ulm_all p) hl
  rw [two_mul_add_three_eq] at hub ⊢
  exact isScottComplexity_pi_succ_of_miller Miller.statement inferInstance hub hds

/-- **Case 2(b), from "no d-`Σ_{2γ+1}`"** (used for `k = 0`, `γ ≠ 0`). -/
theorem reduced_case2b_of (hd : divisibleRank p G = 0) (γ : Ordinal.{u}) (n : ℕ)
    (hl : reducedLength p G = ω * γ + n) (k : ℕ) (hkn : k < n)
    (hi : ∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀)
    (hz : ∀ j < k, ulmDim p G (ω * γ + j) = 0)
    (hds : ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G) :
    Language.addGroup.IsScottComplexity G (pi (2 * γ + 2)) := by
  have hub := hasScottSentenceIn_case2_red hd hl hkn hi hz
  rw [two_mul_add_two_eq] at hub ⊢
  exact isScottComplexity_pi_succ_of_miller Miller.statement inferInstance hub hds

end Cases

end ReducedScott

open ReducedScott

/-- **Chain lower bound for case 2(b) with `k = 0`, `γ ≠ 0`** ([M] Theorem 6.1, 2(b); needs a
chain of subgroups and Alvir's theorem): a countable reduced `p`-group of length `ω·γ + n`,
`γ ≠ 0`, with `u(ω·γ) = ℵ₀` and the other window invariants finite, has no d-`Σ_{2γ+1}` Scott
sentence. Proved as `redCase2bZero` in `Scott/Remaining/ChainCase2b.lean`. -/
def RedCase2bZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    divisibleRank p G = 0 → ∀ (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 →
      reducedLength p G = ω * γ + n → 0 < n → ℵ₀ ≤ ulmDim p G (ω * γ + (0 : ℕ)) →
      (∀ i < n, i ≠ 0 → ulmDim p G (ω * γ + i) < ℵ₀) →
      ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G

/-- **Chain lower bound for case 2(d), `γ ≠ 0`** ([M] Theorem 6.1, 2(d); needs a chain, as row 4
of `Classification`): a countable reduced `p`-group of length `ω·γ + n`, `γ ≠ 0`, with two
infinite window invariants has no d-`Σ_{2γ+2}` Scott sentence. Proved as `redCase2d` in
`Scott/Remaining/ChainCase2d.lean`. -/
def RedCase2d : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    divisibleRank p G = 0 → ∀ (γ : Ordinal.{u}) (n : ℕ), γ ≠ 0 →
      reducedLength p G = ω * γ + n → ∀ k₁ k₂, k₁ < k₂ → k₂ < n →
      ℵ₀ ≤ ulmDim p G (ω * γ + k₁) → ℵ₀ ≤ ulmDim p G (ω * γ + k₂) →
      ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 2)) G

/-- **`ReducedClassification` from the two chain lower bounds** (both proved; the closed form
is `reducedClassification`, `Scott/Remaining/ReducedFinal.lean`). Everything else (cases 1,
2(a), 2(c) at every `γ`; 2(b) with `k ≥ 1` or `γ = 0`; 2(d) at `γ = 0`) is proved here with no
hypothesis. -/
theorem reducedClassification_of (h2b : RedCase2bZero.{u}) (h2d : RedCase2d.{u}) :
    ReducedClassification.{u} := by
  intro p _ G _ _ _ hd γ n hl
  refine ⟨reduced_case1 hd γ n hl, reduced_case2a hd γ n hl, fun k hkn hk hi hz => ?_,
    fun k hkn hk hi hj => reduced_case2c hd γ n hl k hkn hk hi hj,
    fun k₁ k₂ h12 h2n h1 h2 => ?_⟩
  · by_cases hcase : k ≠ 0 ∨ γ = 0
    · exact reduced_case2b hd γ n hl k hkn hk hi hz hcase
    · push Not at hcase
      obtain ⟨rfl, hγ⟩ := hcase
      exact reduced_case2b_of hd γ n hl 0 hkn hi hz
        (h2b p G hd γ n hγ hl hkn (by simpa using hk) hi)
  · rcases eq_or_ne γ 0 with rfl | hγ
    · exact reduced_case2d_zero n hl k₁ k₂ h12 h1 h2
    · exact reduced_case2d_of γ n hl (h2d p G hd γ n hγ hl k₁ k₂ h12 h2n h1 h2)

/-- **The slice `γ = 0` of `ReducedClassification`**, with no hypothesis: reduced groups of finite
length (bounded groups). -/
theorem reducedClassification_zero (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G]
    [Countable G] [IsPPrimary p G] (hd : divisibleRank p G = 0) (n : ℕ)
    (hl : reducedLength p G = ω * 0 + n) :
    (n = 0 → Language.addGroup.IsScottComplexity G (pi (2 * 0 + 1 : Ordinal.{u}))) ∧
      (n ≠ 0 → socleDim p G (ω * 0) < ℵ₀ →
        Language.addGroup.IsScottComplexity G (dSigma (2 * 0 + 1 : Ordinal.{u}))) ∧
      (∀ k < n, ℵ₀ ≤ ulmDim p G (ω * 0 + k) →
        (∀ i < n, i ≠ k → ulmDim p G (ω * 0 + i) < ℵ₀) →
        (∀ j < k, ulmDim p G (ω * 0 + j) = 0) →
        Language.addGroup.IsScottComplexity G (pi (2 * 0 + 2 : Ordinal.{u}))) ∧
      (∀ k < n, ℵ₀ ≤ ulmDim p G (ω * 0 + k) →
        (∀ i < n, i ≠ k → ulmDim p G (ω * 0 + i) < ℵ₀) →
        (∃ j < k, ulmDim p G (ω * 0 + j) ≠ 0) →
        Language.addGroup.IsScottComplexity G (dSigma (2 * 0 + 2 : Ordinal.{u}))) ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < n → ℵ₀ ≤ ulmDim p G (ω * 0 + k₁) →
        ℵ₀ ≤ ulmDim p G (ω * 0 + k₂) →
        Language.addGroup.IsScottComplexity G (pi (2 * 0 + 3 : Ordinal.{u}))) :=
  ⟨reduced_case1 hd 0 n hl, reduced_case2a hd 0 n hl,
    fun k hkn hk hi hz => reduced_case2b hd 0 n hl k hkn hk hi hz (Or.inr rfl),
    fun k hkn hk hi hj => reduced_case2c hd 0 n hl k hkn hk hi hj,
    fun k₁ k₂ h12 _ h1 h2 => reduced_case2d_zero n hl k₁ k₂ h12 h1 h2⟩

end AbelianPGroups
