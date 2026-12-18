/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Definability.Meaning
import AbelianPGroups.Structure.FactS
import AbelianPGroups.Targets.Classical

/-!
# Upper bounds: an explicit Scott sentence for every countable abelian `p`-group

[Sc, Section 3] (Lemma 3.2, "The conjuncts", Theorem 3.3, Corollary 3.4).
For a countable abelian `p`-group `G` whose reduced part has length `λ = ω·γ + n`, the sentence

`Φ_k ≡ Ax ∧ Ulm_{<ω·γ} ∧ Div_{γ,n} ∧ ⋀_{j<k} Θ^{u_G(ω·γ+j)}_{ω·γ+j} ∧ ⋀_{k≤j≤n} Γ^{s_j}_{ω·γ+j}`

(`upperSentence p G γ n k`, with `s_j = dim P^G_{ω·γ+j}`) is a Scott sentence for `G` whenever
`k ≤ n` and `s_j` is finite for `k < j ≤ n` (`isScottSentence_upperSentence`). The four sentences
of [Sc] are the instances `k = 0` (case (A)), `k` = the infinite place (cases (B), (C)) and
`k = n` (case (D)); [Sc] writes `s_j` as the sum `∑_{j ≤ i ≤ n} a_i`, here it is read off `G`
directly, and Step 3 of the proof becomes one cancellation `a + c = b + c → a = b` for finite `c`.

Ulm's theorem enters as the hypothesis `hU : Targets.Ulm p` (reduced form). Its non-reduced form
(`nonempty_addEquiv_of_ulmDim_eq`: same Ulm invariants and same divisible rank give an
isomorphism) is derived from the splitting `G = D ⊕ R`, Fact (F) and the classification of
divisible groups. The hypothesis `d ≥ 1` of the target is not used: the same sentence works for
`d = 0` ([Sc, Remark 3.5 (iv)]).

## Main results
* `card_le_aleph0_of_reducedLength_eq`: `λ_G = ω·γ + n` with `G` countable gives `γ.card ≤ ℵ₀`
  (a corollary of `countableStabilization`). `card_reducedLength_le_aleph0` and
  `reducedLength_le_of_ulmSubgroup_add_one_eq` are in `Structure/FactF.lean`, and
  `nonempty_addEquiv_of_ulmDim_eq` (Ulm's theorem without "reduced") in `Structure/FactS.lean`.
* `isScottSentence_upperSentence`: `Φ_k` is a Scott sentence for `G`.
* the four cases, each its own theorem: `hasScottSentenceIn_case1`, `hasScottSentenceIn_case2`,
  `hasScottSentenceIn_case3`, `hasScottSentenceIn_case4`.
* `upperBound`: the target `AbelianPGroups.UpperBound`, from Ulm's theorem.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaω Ordinal

open scoped Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ}

/-! ### Countable groups have countable reduced length -/

section Countable

variable {G : Type u} [AddCommGroup G]

/-- If `λ_G = ω·γ + n` with `G` countable, then `γ` is countable: this discharges the
`γ.card ≤ ℵ₀` hypotheses of the definability table. -/
theorem card_le_aleph0_of_reducedLength_eq [Countable G] {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) : γ.card ≤ ℵ₀ := by
  refine (card_le_card ?_).trans (hl ▸ card_reducedLength_le_aleph0 (p := p) (G := G))
  exact (le_mul_right γ omega0_pos).trans le_self_add

end Countable

/-! ### The window ([Sc, Lemma 3.2]) -/

section Window

variable [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- `dim P_{ω·γ+j} = u(ω·γ+j) + dim P_{ω·γ+j+1}`. -/
theorem socleDim_window_succ (γ : Ordinal.{u}) (j : ℕ) :
    socleDim p G (ω * γ + j) = ulmDim p G (ω * γ + j) + socleDim p G (ω * γ + (j + 1 : ℕ)) := by
  rw [Nat.cast_succ, ← add_assoc]
  exact socleDim_eq_ulmDim_add_socleDim_add_one _

/-- Downward from `λ = ω·γ + n`: if `d` and the window invariants `u(ω·γ+i)`, `j ≤ i < n`, are
finite, so is `dim P_{ω·γ+j}` (it is their sum; [Sc, Lemma 3.2 (ii)]). -/
theorem socleDim_window_lt_aleph0 {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G ≤ ω * γ + n) (hd : divisibleRank p G < ℵ₀) {j : ℕ} (hj : j ≤ n)
    (hu : ∀ i, j ≤ i → i < n → ulmDim p G (ω * γ + i) < ℵ₀) :
    socleDim p G (ω * γ + j) < ℵ₀ := by
  induction hj using Nat.decreasingInduction with
  | self => rwa [socleDim_of_reducedLength_le hl]
  | of_succ j hj ih =>
    rw [socleDim_window_succ]
    exact Cardinal.add_lt_aleph0 (hu j le_rfl hj) (ih fun i hi hi' => hu i (by omega) hi')

end Window

/-! ### The sentence -/

namespace ScottUpper

open Definability

variable (p : ℕ) (G : Type u) [AddCommGroup G]

/-- The `j`-th window conjunct of `Φ_k`: `Θ^{u_G(ω·γ+j)}_{ω·γ+j}` ("`u(ω·γ+j)` is that of `G`")
for `j < k`, and `Γ^{s_j}_{ω·γ+j}` with `s_j = dim P^G_{ω·γ+j}` for `j ≥ k`. -/
noncomputable def windowConj (γ : Ordinal.{u}) (k j : ℕ) : GSentence :=
  if j < k then thetaOf p (ω * γ + j) (ulmDim p G (ω * γ + j))
  else gammaOf p (ω * γ + j) (socleDim p G (ω * γ + j))

/-- **The Scott sentence `Φ_k`** of [Sc, Section 3]: the trunk
`Ax ∧ Ulm_{<ω·γ} ∧ Div_{γ,n}` and the window conjuncts `windowConj` for `j ≤ n`. -/
noncomputable def upperSentence (γ : Ordinal.{u}) (n k : ℕ) : GSentence :=
  ax p ⊓ ulmBelow p γ (ulmDim p G) ⊓ div p (ω * γ + n) ⊓
    finInf ((List.range (n + 1)).map (windowConj p G γ k))

variable {p G}

/-! #### Meaning -/

section Meaning

variable [Fact p.Prime] {H : Type u} [AddCommGroup H] [Countable H] [Countable G]

theorem realize_windowConj {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀) (k j : ℕ) :
    H ⊨ω windowConj p G γ k j ↔
      if j < k then ulmDim p H (ω * γ + j) = ulmDim p G (ω * γ + j)
      else socleDim p H (ω * γ + j) = socleDim p G (ω * γ + j) := by
  unfold windowConj
  split_ifs
  · exact realize_thetaOf p (countable_Iio_omega0_mul_add hγ j) (fpDim_le_aleph0 _ _)
  · exact realize_gammaOf p (countable_Iio_omega0_mul_add hγ j) (fpDim_le_aleph0 _ _)

/-- What `Φ_k` says in a countable abelian group `H`. -/
theorem realize_upperSentence {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀) (n k : ℕ) :
    H ⊨ω upperSentence p G γ n k ↔
      H ⊨ω ax p ∧ (∀ β < ω * γ, ulmDim p H β = ulmDim p G β) ∧
        ulmSubgroup p H (ω * γ + n + 1) = ulmSubgroup p H (ω * γ + n) ∧
        ∀ j ≤ n, if j < k then ulmDim p H (ω * γ + j) = ulmDim p G (ω * γ + j)
          else socleDim p H (ω * γ + j) = socleDim p G (ω * γ + j) := by
  rw [upperSentence, Sentenceω.realize_inf, Sentenceω.realize_inf, Sentenceω.realize_inf,
    realize_ulmBelow p hγ (f := ulmDim p G) fun β => fpDim_le_aleph0 _ _,
    realize_div p (countable_Iio_omega0_mul_add hγ n), Sentenceω.realize_iff (φ := finInf _),
    realize_finInf]
  simp only [List.forall_mem_map, List.mem_range, ← Sentenceω.realize_iff,
    realize_windowConj hγ, Nat.lt_succ_iff, and_assoc]

end Meaning

/-! #### `G` satisfies `Φ_k`; every countable model is isomorphic to `G` -/

section Scott

variable [Fact p.Prime] [Countable G] [IsPPrimary p G]

theorem realize_upperSentence_self {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (k : ℕ) : G ⊨ω upperSentence p G γ n k := by
  rw [realize_upperSentence (card_le_aleph0_of_reducedLength_eq hl)]
  refine ⟨realize_ax p, fun _ _ => rfl, ?_, fun j _ => ?_⟩
  · rw [← hl]
    exact ulmSubgroup_reducedLength_add_one
  · split_ifs <;> rfl

/-- **Every countable abelian `p`-group satisfying `Φ_k` is isomorphic to `G`** ([Sc, Theorem
3.3], Steps 1-5), when `k ≤ n` and `dim P^G_{ω·γ+j}` is finite for `k < j ≤ n`. -/
theorem nonempty_addEquiv_of_realize (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n k : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hk : k ≤ n)
    (hfin : ∀ j, k < j → j ≤ n → socleDim p G (ω * γ + j) < ℵ₀)
    {H : Type u} [AddCommGroup H] [Countable H] [IsPPrimary p H]
    (hH : H ⊨ω upperSentence p G γ n k) : Nonempty (H ≃+ G) := by
  have hγ := card_le_aleph0_of_reducedLength_eq hl
  obtain ⟨-, hbelow, hdiv, hwin⟩ := (realize_upperSentence hγ n k).1 hH
  -- Step 1: `Div` gives `λ_H ≤ λ`.
  have hlH : reducedLength p H ≤ ω * γ + n := reducedLength_le_of_ulmSubgroup_add_one_eq hdiv
  have hlG : reducedLength p G ≤ ω * γ + n := hl.le
  -- Step 2: the window conjuncts.
  have hS : ∀ j, k ≤ j → j ≤ n → socleDim p H (ω * γ + j) = socleDim p G (ω * γ + j) :=
    fun j h1 h2 => by simpa [not_lt.2 h1] using hwin j h2
  have hθ : ∀ j < k, ulmDim p H (ω * γ + j) = ulmDim p G (ω * γ + j) :=
    fun j h1 => by simpa [h1] using hwin j (h1.le.trans hk)
  -- Step 3: the divisible ranks and the window invariants agree.
  have hd : divisibleRank p H = divisibleRank p G := by
    have := hS n hk le_rfl
    rwa [socleDim_of_reducedLength_le hlH, socleDim_of_reducedLength_le hlG] at this
  have hwinU : ∀ j < n, ulmDim p H (ω * γ + j) = ulmDim p G (ω * γ + j) := by
    intro j hj
    rcases lt_or_ge j k with hjk | hjk
    · exact hθ j hjk
    · have h1 := hS j hjk hj.le
      rw [socleDim_window_succ (G := H) γ j, socleDim_window_succ (G := G) γ j,
        hS (j + 1) (by omega) hj] at h1
      exact (Cardinal.add_right_inj_of_lt_aleph0 (hfin (j + 1) (by omega) hj)).1 h1
  -- Steps 4-5: all Ulm invariants agree; Ulm's theorem.
  refine nonempty_addEquiv_of_ulmDim_eq hU (fun β => ?_) hd
  rcases lt_or_ge β (ω * γ) with h1 | h1
  · exact hbelow β h1
  rcases lt_or_ge β (ω * γ + n) with h2 | h2
  · obtain ⟨j, rfl⟩ := exists_natCast_of_le_of_lt h1
      (h2.trans_le ((add_le_add_iff_left _).2 (natCast_lt_omega0 n).le))
    exact hwinU j (by exact_mod_cast (add_lt_add_iff_left _).1 h2)
  · rw [ulmDim_of_reducedLength_le (hlH.trans h2), ulmDim_of_reducedLength_le (hlG.trans h2)]

/-- **`Φ_k` is a Scott sentence for `G`** ([Sc, Theorem 3.3]), from Ulm's theorem, when
`k ≤ n` and `dim P^G_{ω·γ+j}` is finite for `k < j ≤ n`. -/
theorem isScottSentence_upperSentence (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n k : ℕ}
    (hl : reducedLength p G = ω * γ + n) (hk : k ≤ n)
    (hfin : ∀ j, k < j → j ≤ n → socleDim p G (ω * γ + j) < ℵ₀) :
    IsScottSentence (upperSentence p G γ n k) G := by
  intro N _ _
  constructor
  · intro hN
    have hax : N ⊨ω ax p := by
      rw [upperSentence, Sentenceω.realize_inf, Sentenceω.realize_inf, Sentenceω.realize_inf]
        at hN
      exact hN.1.1.1
    let _ := AsGroup.addCommGroupOfAx p hax
    have := AsGroup.isPPrimary_of_ax p hax
    have : Countable (AsGroup N) := inferInstanceAs (Countable N)
    let e := AsGroup.equivOfAx p hax
    have hH : AsGroup N ⊨ω upperSentence p G γ n k :=
      (Sentenceω.realize_iff_of_equiv e _).1 hN
    obtain ⟨f⟩ := nonempty_addEquiv_of_realize hU hl hk hfin hH
    exact ⟨e.symm.comp (addGroup.addEquivEquivLEquiv f.symm)⟩
  · rintro ⟨g⟩
    exact (Sentenceω.realize_iff_of_equiv g _).1 (realize_upperSentence_self hl k)

end Scott

/-! #### Classes ([Sc], "The conjuncts" and Theorem 3.3, "The class") -/

section Class

variable (p) (G)

private theorem two_le_two_mul_add_two (γ : Ordinal.{u}) : (2 : Ordinal.{u}) ≤ 2 * γ + 2 :=
  le_add_self

private theorem two_mul_add_one_le_add_two (γ : Ordinal.{u}) : 2 * γ + 1 ≤ 2 * γ + 2 :=
  (add_le_add_iff_left _).2 one_le_two

private theorem two_mul_add_two_le_add_three (γ : Ordinal.{u}) : 2 * γ + 2 ≤ 2 * γ + 3 :=
  (add_le_add_iff_left _).2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by omega))

/-- The trunk `Ax ∧ Ulm_{<ω·γ} ∧ Div_{γ,n}` is `Π_{2γ+2}`. -/
theorem trunk_isPi (γ : Ordinal.{u}) (n : ℕ) :
    (ax p ⊓ ulmBelow p γ (ulmDim p G) ⊓ div p (ω * γ + n)).IsPi (2 * γ + 2) :=
  InClass.inf (InClass.inf ((ax_isPi p).mono (two_le_two_mul_add_two γ))
    ((ulmBelow_isPi p γ _).mono (two_mul_add_one_le_add_two γ))) (div_isPi p γ n)

theorem windowConj_isPi_of_le (γ : Ordinal.{u}) {k j : ℕ} (h : k ≤ j) :
    (windowConj p G γ k j).IsPi (2 * γ + 2) := by
  rw [windowConj, ite_eq_right (not_lt.2 h)]
  exact gammaOf_isPi p γ j _

theorem windowConj_isPi_add_three (γ : Ordinal.{u}) (k j : ℕ) :
    (windowConj p G γ k j).IsPi (2 * γ + 3) := by
  unfold windowConj
  split_ifs
  · exact thetaOf_isPi p γ j _
  · exact (gammaOf_isPi p γ j _).mono (two_mul_add_two_le_add_three γ)

/-- Below `k`, a conjunct `Θ^c` with `c` finite is d-`Σ_{2γ+2}`. -/
theorem windowConj_isDSigma (γ : Ordinal.{u}) (k j : ℕ)
    (h : j < k → ulmDim p G (ω * γ + j) < ℵ₀) :
    IsDSigma (2 * γ + 2) (windowConj p G γ k j) := by
  unfold windowConj
  split_ifs with hj
  · unfold thetaOf
    rw [ite_eq_left (h hj)]
    exact thetaEq_isDSigma p γ j _
  · exact .pi (gammaOf_isPi p γ j _)

/-- Below `k`, a conjunct `Θ^0` is `Π_{2γ+2}`. -/
theorem windowConj_isPi_of_zero (γ : Ordinal.{u}) (k j : ℕ)
    (h : j < k → ulmDim p G (ω * γ + j) = 0) :
    (windowConj p G γ k j).IsPi (2 * γ + 2) := by
  unfold windowConj
  split_ifs with hj
  · unfold thetaOf
    rw [h hj, ite_eq_left Cardinal.aleph0_pos, map_zero]
    exact thetaEq_zero_isPi p γ j
  · exact gammaOf_isPi p γ j _

/-- `Φ_k` is `Π_{2γ+2}` when every `u_G(ω·γ+j)`, `j < k`, is `0` (cases (A), `k = 0`, and
(B)). -/
theorem upperSentence_isPi_of_zero (γ : Ordinal.{u}) (n k : ℕ)
    (h : ∀ j < k, ulmDim p G (ω * γ + j) = 0) :
    (upperSentence p G γ n k).IsPi (2 * γ + 2) :=
  InClass.inf (trunk_isPi p G γ n) (InClass.finInf fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact windowConj_isPi_of_zero p G γ k j (h j))

/-- `Φ_k` is d-`Σ_{2γ+2}` when every `u_G(ω·γ+j)`, `j < k`, is finite (case (C)). -/
theorem upperSentence_isDSigma (γ : Ordinal.{u}) (n k : ℕ)
    (h : ∀ j < k, ulmDim p G (ω * γ + j) < ℵ₀) :
    IsDSigma (2 * γ + 2) (upperSentence p G γ n k) :=
  IsDSigma.inf (.pi (trunk_isPi p G γ n)) (IsDSigma.finInf fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact windowConj_isDSigma p G γ k j (h j))

/-- `Φ_k` is always `Π_{2γ+3}` (case (D)). -/
theorem upperSentence_isPi_add_three (γ : Ordinal.{u}) (n k : ℕ) :
    (upperSentence p G γ n k).IsPi (2 * γ + 3) :=
  InClass.inf ((trunk_isPi p G γ n).mono (two_mul_add_two_le_add_three γ))
    (InClass.finInf fun φ hφ => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact windowConj_isPi_add_three p G γ k j)

end Class

end ScottUpper

/-! ### The four cases ([Sc, Corollary 3.4]) -/

section Cases

open ScottUpper ComplexityClass

variable [Fact p.Prime] {G : Type u} [AddCommGroup G] [Countable G] [IsPPrimary p G]

omit [Countable G] [IsPPrimary p G] in
/-- Reading the window sequence: `a_j = u(ω·γ+j)` for `j < n`. -/
theorem windowSeq_mk_of_lt (γ : Ordinal.{u}) {n j : ℕ} (hj : j < n) :
    windowSeq p G γ n ⟨j, by omega⟩ = ulmDim p G (ω * γ + j) :=
  windowSeq_of_lt p G γ ⟨j, by omega⟩ hj

omit [Countable G] [IsPPrimary p G] in
/-- If the window entries `a_i`, `k < i ≤ n`, are finite, so is `dim P_{ω·γ+j}` for `k < j ≤ n`. -/
theorem socleDim_window_lt_aleph0_of_windowSeq {γ : Ordinal.{u}} {n k : ℕ}
    (hl : reducedLength p G = ω * γ + n)
    (h : ∀ i : Fin (n + 1), k < (i : ℕ) → windowSeq p G γ n i < ℵ₀) :
    ∀ j, k < j → j ≤ n → socleDim p G (ω * γ + j) < ℵ₀ := by
  intro j hkj hjn
  refine socleDim_window_lt_aleph0 hl.le ?_ hjn fun i hi hin => ?_
  · rw [← windowSeq_last p G γ n]
    exact h _ (by simp; omega)
  · rw [← windowSeq_mk_of_lt γ hin]
    exact h _ (by simp; omega)

/-- **Case 1** (no `a_i` infinite; case (A) of [Sc]): a `Π_{2γ+2}` Scott sentence, `Φ_0`. -/
theorem hasScottSentenceIn_case1 (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (h : ∀ i, windowSeq p G γ n i < ℵ₀) :
    Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G :=
  ⟨upperSentence p G γ n 0, upperSentence_isPi_of_zero p G γ n 0 fun _ h => absurd h (by omega),
    isScottSentence_upperSentence hU hl (Nat.zero_le n)
      (socleDim_window_lt_aleph0_of_windowSeq hl fun i _ => h i)⟩

/-- **Case 2** (exactly one `a_k` infinite, `a_j = 0` for `j < k`; case (B) of [Sc]): a `Π_{2γ+2}`
Scott sentence, `Φ_k`. -/
theorem hasScottSentenceIn_case2 (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (k : Fin (n + 1))
    (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) (hz : ∀ j < k, windowSeq p G γ n j = 0) :
    Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G := by
  refine ⟨upperSentence p G γ n k, upperSentence_isPi_of_zero p G γ n k fun j hj => ?_,
    isScottSentence_upperSentence hU hl (by omega)
      (socleDim_window_lt_aleph0_of_windowSeq hl fun i hki => hi i (by rintro rfl; omega))⟩
  rw [← windowSeq_mk_of_lt γ (by omega : j < n)]
  exact hz _ (Fin.mk_lt_of_lt_val hj)

/-- **Case 3** (exactly one `a_k` infinite, some `a_j ≠ 0` with `j < k`; case (C) of [Sc]): a
d-`Σ_{2γ+2}` Scott sentence, `Φ_k`. The hypothesis `a_j ≠ 0` is not needed for the upper
bound. -/
theorem hasScottSentenceIn_case3 (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) (k : Fin (n + 1))
    (hi : ∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) :
    Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 2)) G := by
  refine ⟨upperSentence p G γ n k, upperSentence_isDSigma p G γ n k fun j hj => ?_,
    isScottSentence_upperSentence hU hl (by omega)
      (socleDim_window_lt_aleph0_of_windowSeq hl fun i hki => hi i (by rintro rfl; omega))⟩
  rw [← windowSeq_mk_of_lt γ (by omega : j < n)]
  exact hi _ (Fin.ne_of_lt (Fin.mk_lt_of_lt_val hj))

/-- **Case 4** (two or more `a_i` infinite; case (D) of [Sc]): a `Π_{2γ+3}` Scott sentence, `Φ_n`.
It needs no hypothesis on the window. -/
theorem hasScottSentenceIn_case4 (hU : Targets.Ulm.{u} p) {γ : Ordinal.{u}} {n : ℕ}
    (hl : reducedLength p G = ω * γ + n) :
    Language.addGroup.HasScottSentenceIn (pi (2 * γ + 3)) G :=
  ⟨upperSentence p G γ n n, upperSentence_isPi_add_three p G γ n n,
    isScottSentence_upperSentence hU hl le_rfl fun _ h1 h2 => absurd h2 (by omega)⟩

end Cases

/-- **Target `UpperBound`** ([Sc, Theorem 3.3 and Corollary 3.4]), with Ulm's
theorem as a hypothesis (classical theorems enter as explicit hypotheses). -/
theorem upperBound (hU : ∀ (p : ℕ) [Fact p.Prime], Targets.Ulm.{u} p) : UpperBound.{u} := by
  intro p _ G _ _ _ γ n hl _
  exact ⟨fun h => hasScottSentenceIn_case1 (hU p) hl h,
    fun k _ hi hz => hasScottSentenceIn_case2 (hU p) hl k hi hz,
    fun k _ hi _ => hasScottSentenceIn_case3 (hU p) hl k hi,
    fun _ _ _ _ _ => hasScottSentenceIn_case4 (hU p) hl⟩

end AbelianPGroups
