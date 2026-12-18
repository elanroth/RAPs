/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.Bridge
import AbelianPGroups.ForMathlib.Ordinal
import InfinitaryLogic.Transfer

/-!
# The converse for countable abelian `p`-groups

Lemma C1 and Theorem C2 of this file. For a countable abelian `p`-group `A` and
`1 ≤ γ < ω₁` there is a `Π_γ` sentence `χ` ("the cone sentence of `A` at level `γ`") whose
countable abelian `p`-group models are exactly the `B` with `A ≤_γ B` (`BFRel γ` on the empty
tuples: challenges in `B`, answers in `A`). Hence `A` has a `Π_γ` Scott sentence iff every
countable abelian `p`-group `B` with `A ≤_γ B` is isomorphic to `A`, iff every countable
`{0, -, +}`-structure `B` with `A ≤_γ B` is isomorphic to `A`.

The cone sentences, with `θ = ω·α` and the window `[θ, θ + ω)`:

* level `2α + 1` (`coneOdd`): `Ulm_{<θ}(u_A) ∧ ⋀_{β<θ} Γ^{s_A(β)}_β ∧ ⋀_k ¬Γ̂^{s_A(θ+k)+1}_{θ+k}`,
  the last conjunct only where `s_A(θ+k)` is finite (`⊤` otherwise);
* level `2α + 2` (`coneEven`): `Ulm_{<θ}(u_A) ∧ ⋀_{β<θ} Γ^{s_A(β)}_β ∧
  ⋀_k (Γ^{s_A(θ+k)}_{θ+k} ∧ ¬Θ̂^{u_A(θ+k)+1}_{θ+k})`, the negated conjunct only where
  `u_A(θ+k)` is finite;
* a limit level `λ` (`coneLimit`): `Ulm_{<ω·λ}(u_A) ∧ ⋀_{β<ω·λ} Γ^{s_A(β)}_β`. This is Theorem C
  part 3 read directly; one may define it instead as `⋀_{1≤δ<λ} χ^δ_A`, which has the same models.

Here `u_A = ulmDim p A`, `s_A = socleDim p A`, `Γ̂ = gammaHat`, `Θ̂ = thetaHat`, `Γ^c = gammaOf`,
`Ulm_{<θ} = ulmBelow`. The meaning of each cone sentence is Theorem C (`TheoremC.oddPart`,
`evenPart`, `limitPart`, `Assembly/Main.lean`) applied clause by clause.

C2 uses `Ax ∧ χ` for `γ ≥ 2` (as the upper bound `isScottSentence_upperSentence` does) and, at
`γ = 1`, the sentence `∀x (x = 0)`: the hypothesis forces `A ≅ 0` there, since `A ≤_1 0`.
The other direction is the lower-bound lemma `no_pi_scottSentence_of_bf'`
(`InfinitaryLogic/Transfer.lean`).

## Main results
* `realize_coneOdd`, `realize_coneEven`, `realize_coneLimit` and the classes `coneOdd_isPi`,
  `coneEven_isPi`, `coneLimit_isPi`.
* `exists_cone` (C1): for `γ ≠ 0`, `γ < ω₁`, a `Π_γ` sentence `χ` with `B ⊨ χ ↔ A ≤_γ B` for
  every countable abelian `p`-group `B`.
* `hasScottSentenceIn_pi_iff` (C2, (i) ⇔ (ii)) and `hasScottSentenceIn_pi_iff_structures`
  (C2, (i) ⇔ (iii)).
* `exists_bfRel_not_addEquiv` (C3): no `Π_γ` Scott sentence gives a countable `p`-group
  `B ≇ A` with `A ≤_γ B`.
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaω Ordinal

open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace Converse

open Definability ComplexityClass

/-! ### Sentences -/

section Sentences

variable (p : ℕ)

/-- `⋀_{β < ω·α} Γ^{f(β)}_β`, "the socle dimensions below `ω·α` are given by `f`"; `⊤` when
`α = 0`. Same enumeration of `Iio (ω·α)` as `ulmBelow`. -/
noncomputable def socleBelow (α : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}) : GSentence :=
  haveI := Classical.propDecidable
  if α = 0 then ⊤ else
    BoundedFormulaω.iInf fun i => gammaOf p (enumIio (ω * α) i) (f (enumIio (ω * α) i))

/-- "`dim P_β ≤ c`": `¬Γ̂^{c+1}_β` when `c` is finite, `⊤` otherwise. -/
noncomputable def socleAtMost (β : Ordinal.{u}) (c : Cardinal.{u}) : GSentence :=
  haveI := Classical.propDecidable
  if c < ℵ₀ then (gammaHat p β (c.toNat + 1)).not else ⊤

/-- "`u(β) ≤ c`": `¬Θ̂^{c+1}_β` when `c` is finite, `⊤` otherwise. -/
noncomputable def ulmAtMost (β : Ordinal.{u}) (c : Cardinal.{u}) : GSentence :=
  haveI := Classical.propDecidable
  if c < ℵ₀ then (thetaHat p β (c.toNat + 1)).not else ⊤

variable (A : Type u) [AddCommGroup A]

/-- The odd window: `⋀_k "dim P_{θ+k} ≤ s_A(θ+k)"`, `θ = ω·α` (Theorem C clause (b1)). -/
noncomputable def oddWindow (α : Ordinal.{u}) : GSentence :=
  BoundedFormulaω.iInf fun k : ℕ => socleAtMost p (ω * α + k) (socleDim p A (ω * α + k))

/-- The even window: `⋀_k ("dim P_{θ+k} = s_A(θ+k)" ∧ "u(θ+k) ≤ u_A(θ+k)")` (clause (b2)). -/
noncomputable def evenWindow (α : Ordinal.{u}) : GSentence :=
  BoundedFormulaω.iInf fun k : ℕ =>
    gammaOf p (ω * α + k) (socleDim p A (ω * α + k)) ⊓
      ulmAtMost p (ω * α + k) (ulmDim p A (ω * α + k))

/-- The base `Ulm_{<ω·α}(u_A) ∧ ⋀_{β<ω·α} Γ^{s_A(β)}_β` (Theorem C clauses (a), (c)). -/
noncomputable def coneBase (α : Ordinal.{u}) : GSentence :=
  ulmBelow p α (ulmDim p A) ⊓ socleBelow p α (socleDim p A)

/-- **Cone sentence at level `2α + 1`** (Lemma C1, odd case). -/
noncomputable def coneOdd (α : Ordinal.{u}) : GSentence :=
  coneBase p A α ⊓ oddWindow p A α

/-- **Cone sentence at level `2α + 2`** (Lemma C1, even case). -/
noncomputable def coneEven (α : Ordinal.{u}) : GSentence :=
  coneBase p A α ⊓ evenWindow p A α

/-- **Cone sentence at a limit level `λ`**: the base at `λ` (`θ = ω·λ`). -/
noncomputable def coneLimit (l : Ordinal.{u}) : GSentence :=
  coneBase p A l

end Sentences

/-! ### Meaning -/

section Meaning

variable (p : ℕ) [Fact p.Prime] {H : Type u} [AddCommGroup H] [Countable H]

omit [Countable H] in
private theorem realize_top' : H ⊨ω (⊤ : GSentence) := by
  simp [Sentenceω.realize_iff]

theorem realize_socleBelow {α : Ordinal.{u}} (hα : α.card ≤ ℵ₀)
    {f : Ordinal.{u} → Cardinal.{u}} (hf : ∀ β, f β ≤ ℵ₀) :
    H ⊨ω socleBelow p α f ↔ ∀ β < ω * α, socleDim p H β = f β := by
  unfold socleBelow
  split_ifs with h0
  · subst h0
    simp [Sentenceω.realize_iff]
  · have hc : (Set.Iio (ω * α)).Countable := by
      simpa using countable_Iio_omega0_mul_add hα 0
    rw [Sentenceω.realize_iInf]
    constructor
    · intro h β hβ
      obtain ⟨i, rfl⟩ := exists_enumIio_eq hc hβ
      exact (realize_gammaOf p (countable_Iio_of_le hc hβ.le) (hf _)).1 (h i)
    · intro h i
      have hi := enumIio_lt (mul_ne_zero omega0_ne_zero h0) i
      exact (realize_gammaOf p (countable_Iio_of_le hc hi.le) (hf _)).2 (h _ hi)

theorem realize_socleAtMost {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (c : Cardinal.{u}) :
    H ⊨ω socleAtMost p β c ↔ socleDim p H β ≤ c := by
  unfold socleAtMost
  split_ifs with h
  · rw [Sentenceω.realize_not, realize_gammaHat p hβ, not_le, Nat.cast_succ,
      Cardinal.lt_natCast_add_one_iff,
      Cardinal.cast_toNat_of_lt_aleph0 h]
  · exact iff_of_true realize_top' ((fpDim_le_aleph0 _ _).trans (not_lt.1 h))

theorem realize_ulmAtMost {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (c : Cardinal.{u}) :
    H ⊨ω ulmAtMost p β c ↔ ulmDim p H β ≤ c := by
  unfold ulmAtMost
  split_ifs with h
  · rw [Sentenceω.realize_not, realize_thetaHat p hβ, not_le, Nat.cast_succ,
      Cardinal.lt_natCast_add_one_iff,
      Cardinal.cast_toNat_of_lt_aleph0 h]
  · exact iff_of_true realize_top' ((fpDim_le_aleph0 _ _).trans (not_lt.1 h))

variable {A : Type u} [AddCommGroup A] [Countable A]

omit [Countable A] in
theorem realize_oddWindow {α : Ordinal.{u}} (hα : α.card ≤ ℵ₀) :
    H ⊨ω oddWindow p A α ↔
      ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p H β ≤ socleDim p A β := by
  rw [oddWindow, Sentenceω.realize_iInf]
  refine (forall_congr' fun k =>
    realize_socleAtMost p (countable_Iio_omega0_mul_add hα k) _).trans ?_
  refine ⟨fun h β h1 h2 => ?_, fun h k => h _ le_self_add (omega0_mul_add_natCast_lt α k)⟩
  obtain ⟨k, rfl⟩ := exists_natCast_of_le_of_lt h1 h2
  exact h k

theorem realize_evenWindow {α : Ordinal.{u}} (hα : α.card ≤ ℵ₀) :
    H ⊨ω evenWindow p A α ↔
      (∀ β, ω * α ≤ β → β < ω * α + ω → ulmDim p H β ≤ ulmDim p A β) ∧
        ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p H β = socleDim p A β := by
  have key : ∀ k : ℕ, H ⊨ω (gammaOf p (ω * α + k) (socleDim p A (ω * α + k)) ⊓
      ulmAtMost p (ω * α + k) (ulmDim p A (ω * α + k))) ↔
        socleDim p H (ω * α + k) = socleDim p A (ω * α + k) ∧
          ulmDim p H (ω * α + k) ≤ ulmDim p A (ω * α + k) := fun k => by
    rw [Sentenceω.realize_inf,
      realize_gammaOf p (countable_Iio_omega0_mul_add hα k) (socleDim_le_aleph0 (G := A) _),
      realize_ulmAtMost p (countable_Iio_omega0_mul_add hα k)]
  rw [evenWindow, Sentenceω.realize_iInf]
  refine (forall_congr' key).trans ?_
  refine ⟨fun h => ⟨fun β h1 h2 => ?_, fun β h1 h2 => ?_⟩, fun ⟨hu, hs⟩ k => ?_⟩
  · obtain ⟨k, rfl⟩ := exists_natCast_of_le_of_lt h1 h2
    exact (h k).2
  · obtain ⟨k, rfl⟩ := exists_natCast_of_le_of_lt h1 h2
    exact (h k).1
  · have hk := omega0_mul_add_natCast_lt α k
    exact ⟨hs _ le_self_add hk, hu _ le_self_add hk⟩

theorem realize_coneBase {α : Ordinal.{u}} (hα : α.card ≤ ℵ₀) :
    H ⊨ω coneBase p A α ↔ CBase p A H α := by
  rw [coneBase, Sentenceω.realize_inf,
    realize_ulmBelow p hα (f := ulmDim p A) fun _ => fpDim_le_aleph0 _ _,
    realize_socleBelow p hα (f := socleDim p A) fun _ => fpDim_le_aleph0 _ _]
  exact ⟨fun ⟨hu, hs⟩ => ⟨fun β hβ => (hu β hβ).symm, fun β hβ => (hs β hβ).symm⟩,
    fun ⟨hu, hs⟩ => ⟨fun β hβ => (hu β hβ).symm, fun β hβ => (hs β hβ).symm⟩⟩

private theorem card_le_aleph0_of_lt {α : Ordinal.{u}} (hα : α < ω₁) : α.card ≤ ℵ₀ :=
  Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 hα)

variable [IsPPrimary p A] [IsPPrimary p H]

/-- **The odd cone sentence says `A ≤_{2α+1} H`** (Lemma C1, odd case), for countable
abelian `p`-groups `A`, `H` and `α < ω₁`. -/
theorem realize_coneOdd {α : Ordinal.{u}} (hα : α < ω₁) :
    H ⊨ω coneOdd p A α ↔
      BFRel (2 * α + 1) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → H) := by
  have hc := card_le_aleph0_of_lt hα
  rw [TheoremC.oddPart p (A := A) (B := H) α hα, coneOdd, Sentenceω.realize_inf,
    realize_coneBase p hc, realize_oddWindow p hc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.toCBase, h.b1_socle⟩⟩

/-- **The even cone sentence says `A ≤_{2α+2} H`** (Lemma C1, even case). -/
theorem realize_coneEven {α : Ordinal.{u}} (hα : α < ω₁) :
    H ⊨ω coneEven p A α ↔
      BFRel (2 * α + 2) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → H) := by
  have hc := card_le_aleph0_of_lt hα
  rw [TheoremC.evenPart p (A := A) (B := H) α hα, coneEven, Sentenceω.realize_inf,
    realize_coneBase p hc, realize_evenWindow p hc]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun h => ⟨h.toCBase, h.b2_ulm, h.b2_socle⟩⟩

/-- **The limit cone sentence says `A ≤_λ H`** (Lemma C1, limit case, read off Theorem C
part 3). -/
theorem realize_coneLimit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (hlω : l < ω₁) :
    H ⊨ω coneLimit p A l ↔ BFRel l (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → H) := by
  rw [TheoremC.limitPart p (A := A) (B := H) l hlω hl, coneLimit,
    realize_coneBase p (card_le_aleph0_of_lt hlω)]

end Meaning

/-! ### Classes -/

section Class

variable (p : ℕ)

/-- `⋀_{β<ω·α} Θ^{f(β)}_β` is `Π_η` as soon as `η ≠ 0` and `2δ + 3 ≤ η` for every `δ < α`. -/
theorem ulmBelow_isPi_of_le {α η : Ordinal.{u}} (hη : η ≠ 0) (h : ∀ δ < α, 2 * δ + 3 ≤ η)
    (f : Ordinal.{u} → Cardinal.{u}) : (ulmBelow p α f).IsPi η := by
  unfold ulmBelow
  split_ifs with h0
  · exact InClass.top
  · refine InClass.iInf hη fun i => ?_
    obtain ⟨δ, hδ, k, hk⟩ :=
      exists_of_lt_omega0_mul (enumIio_lt (mul_ne_zero omega0_ne_zero h0) i)
    rw [hk]
    exact (thetaOf_isPi p δ k _).mono (h δ hδ)

/-- `⋀_{β<ω·α} Γ^{f(β)}_β` is `Π_η` as soon as `η ≠ 0` and `2δ + 2 ≤ η` for every `δ < α`. -/
theorem socleBelow_isPi_of_le {α η : Ordinal.{u}} (hη : η ≠ 0) (h : ∀ δ < α, 2 * δ + 2 ≤ η)
    (f : Ordinal.{u} → Cardinal.{u}) : (socleBelow p α f).IsPi η := by
  unfold socleBelow
  split_ifs with h0
  · exact InClass.top
  · refine InClass.iInf hη fun i => ?_
    obtain ⟨δ, hδ, k, hk⟩ :=
      exists_of_lt_omega0_mul (enumIio_lt (mul_ne_zero omega0_ne_zero h0) i)
    rw [hk]
    exact (gammaOf_isPi p δ k _).mono (h δ hδ)

variable (A : Type u) [AddCommGroup A]

theorem coneBase_isPi (α : Ordinal.{u}) : (coneBase p A α).IsPi (2 * α + 1) :=
  InClass.inf (ulmBelow_isPi p α _)
    (socleBelow_isPi_of_le p (InClass.add_one_ne_zero _)
      (fun _ hδ => (two_mul_add_two_le hδ).trans le_self_add) _)

theorem oddWindow_isPi (α : Ordinal.{u}) : (oddWindow p A α).IsPi (2 * α + 1) := by
  refine InClass.iInf (InClass.add_one_ne_zero _) fun k => ?_
  unfold socleAtMost
  split_ifs
  exacts [InClass.not (s := .pi) (gammaHat_isSigma p α k _), InClass.top]

theorem evenWindow_isPi (α : Ordinal.{u}) : (evenWindow p A α).IsPi (2 * α + 2) := by
  refine InClass.iInf (ne_bot_of_gt (two_mul_add_one_lt_two_mul_add_two α)) fun k => ?_
  refine InClass.inf (gammaOf_isPi p α k _) ?_
  unfold ulmAtMost
  split_ifs
  exacts [InClass.not (s := .pi) (thetaHat_isSigma p α k _), InClass.top]

/-- The odd cone sentence is `Π_{2α+1}`. -/
theorem coneOdd_isPi (α : Ordinal.{u}) : (coneOdd p A α).IsPi (2 * α + 1) :=
  InClass.inf (coneBase_isPi p A α) (oddWindow_isPi p A α)

/-- The even cone sentence is `Π_{2α+2}`. -/
theorem coneEven_isPi (α : Ordinal.{u}) : (coneEven p A α).IsPi (2 * α + 2) :=
  InClass.inf ((coneBase_isPi p A α).mono (two_mul_add_one_lt_two_mul_add_two α).le)
    (evenWindow_isPi p A α)

/-- The limit cone sentence is `Π_λ`: each conjunct sits at a level `2δ + 3 < λ`. -/
theorem coneLimit_isPi {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    (coneLimit p A l).IsPi l := by
  have h3 : ∀ δ < l, 2 * δ + 3 ≤ l := fun δ hδ => by
    simpa using (two_mul_add_natCast_lt hl hδ 3).le
  have h2 : ∀ δ < l, 2 * δ + 2 ≤ l := fun δ hδ => by
    simpa using (two_mul_add_natCast_lt hl hδ 2).le
  exact InClass.inf (ulmBelow_isPi_of_le p hl.ne_bot h3 _)
    (socleBelow_isPi_of_le p hl.ne_bot h2 _)

end Class

/-! ### C1: the cone sentence at every level -/

section C1

variable (p : ℕ) [Fact p.Prime] (A : Type u) [AddCommGroup A] [IsPPrimary p A] [Countable A]

/-- **Lemma C1.** For a countable abelian `p`-group `A` and `0 < γ < ω₁` there is a `Π_γ`
sentence `χ` such that, for every countable abelian `p`-group `B` (in the universe of `A`),
`B ⊨ χ` iff `A ≤_γ B` (empty tuples; challenges in `B`, answers in `A`). -/
theorem exists_cone {γ : Ordinal.{u}} (hγ0 : γ ≠ 0) (hγ : γ < ω₁) :
    ∃ χ : GSentence, χ.IsPi γ ∧
      ∀ (B : Type u) [AddCommGroup B] [IsPPrimary p B] [Countable B],
        (B ⊨ω χ ↔ BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) := by
  rcases cases_two_mul_add γ with ⟨α, rfl⟩ | ⟨α, rfl⟩ | hl | rfl
  · have hα : α < ω₁ := ((Ordinal.le_mul_right α zero_lt_two).trans le_self_add).trans_lt hγ
    exact ⟨coneOdd p A α, coneOdd_isPi p A α, fun B _ _ _ => realize_coneOdd p hα⟩
  · have hα : α < ω₁ := ((Ordinal.le_mul_right α zero_lt_two).trans le_self_add).trans_lt hγ
    exact ⟨coneEven p A α, coneEven_isPi p A α, fun B _ _ _ => realize_coneEven p hα⟩
  · exact ⟨coneLimit p A γ, coneLimit_isPi p A hl, fun B _ _ _ => realize_coneLimit p hl hγ⟩
  · exact absurd rfl hγ0

end C1

/-! ### C2 at level 1: the trivial group -/

section Trivial

/-- `∀x (x = 0)`, a `Π₁` sentence. -/
def trivialSentence : GSentence :=
  (equal (Term.var (Sum.inr 0) : GTerm 1) 0).all

theorem trivialSentence_isPi : trivialSentence.IsPi (1 : Ordinal.{u}) :=
  InClass.all one_ne_zero (InClass.qf (IsQF.equal _ _))

/-- `∀x (x = 0)` is a Scott sentence for every one-element group. -/
theorem isScottSentence_trivialSentence {A : Type u} [AddCommGroup A] [Subsingleton A] :
    IsScottSentence trivialSentence A := by
  intro N _ _
  unfold trivialSentence
  constructor
  · intro hN
    have h0 : ∀ x : N, x = AsGroup.zero := fun x => by
      have := (Sentenceω.realize_all _).1 hN x
      rw [realize_equal] at this
      simpa only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_fin_one,
        AsGroup.realize_zero] using this
    have : Subsingleton N := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    exact ⟨{ toFun := fun _ => AsGroup.zero
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_fun' := fun {_} _ _ => Subsingleton.elim _ _
             map_rel' := fun r => isEmptyElim r }⟩
  · rintro ⟨g⟩
    refine (Sentenceω.realize_iff_of_equiv g _).1 ?_
    exact (Sentenceω.realize_all _).2 fun _ => (realize_equal _ _).2 (Subsingleton.elim _ _)

variable (p : ℕ) [Fact p.Prime]

instance isPPrimary_punit : IsPPrimary p PUnit.{u + 1} :=
  isPPrimary_iff.2 fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- Every countable abelian `p`-group satisfies `A ≤_1 0` (each challenge in `0` is a tuple of
zeros; the case `γ = 1` of Theorem C2). Read off Theorem C part 1 at `α = 0`. -/
theorem bfRel_one_punit {A : Type u} [AddCommGroup A] [IsPPrimary p A] [Countable A] :
    BFRel 1 (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → PUnit.{u + 1}) := by
  have hc : COddClauses p A PUnit.{u + 1} 0 :=
    ⟨⟨fun β hβ => by simp at hβ, fun β hβ => by simp at hβ⟩, fun β _ _ => by
      rw [(socleDim_eq_zero_iff (p := p)).2
        (eq_bot_iff.2 fun x _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _))]
      exact zero_le⟩
  have h := (TheoremC.oddPart p (A := A) (B := PUnit.{u + 1}) 0 (omega_pos 1)).2 hc
  rwa [mul_zero, zero_add] at h

end Trivial

/-! ### C2: the converse -/

section C2

variable (p : ℕ) [Fact p.Prime] {A : Type u} [AddCommGroup A] [IsPPrimary p A] [Countable A]

omit [Fact p.Prime] in
/-- If `χ` defines the cone `{B : A ≤_γ B}` among countable abelian `p`-groups and that cone is
the isomorphism class of `A`, then `Ax ∧ χ` is a Scott sentence for `A` (Theorem C2,
(ii) ⇒ (i), `γ ≥ 2`). -/
theorem isScottSentence_ax_inf {γ : Ordinal.{u}} {χ : GSentence}
    (hχ : ∀ (B : Type u) [AddCommGroup B] [IsPPrimary p B] [Countable B],
      (B ⊨ω χ ↔ BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)))
    (hiso : ∀ (B : Type u) [AddCommGroup B] [IsPPrimary p B] [Countable B],
      BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) → Nonempty (A ≃+ B)) :
    IsScottSentence (ax p ⊓ χ) A := by
  intro N _ _
  constructor
  · intro hN
    obtain ⟨hax, hχN⟩ := Sentenceω.realize_inf.1 hN
    let _ := AsGroup.addCommGroupOfAx p hax
    have := AsGroup.isPPrimary_of_ax p hax
    have : Countable (AsGroup N) := inferInstanceAs (Countable N)
    let e := AsGroup.equivOfAx p hax
    have h' : AsGroup N ⊨ω χ := (Sentenceω.realize_iff_of_equiv e _).1 hχN
    obtain ⟨f⟩ := hiso (AsGroup N) ((hχ (AsGroup N)).1 h')
    exact ⟨e.symm.comp (addGroup.addEquivEquivLEquiv f)⟩
  · rintro ⟨g⟩
    exact (Sentenceω.realize_iff_of_equiv g _).1
      (Sentenceω.realize_inf.2 ⟨realize_ax p, (hχ A).2 (BFRel.refl _ _)⟩)

/-- **Theorem C2, (i) ⇔ (ii).** A countable abelian `p`-group `A` has a `Π_γ` Scott sentence
(`0 < γ < ω₁`; Scott sentence in the sense of `IsScottSentence`: its countable models among
**all** `{0, -, +}`-structures (in the universe of `A`) are the copies of `A`) iff every countable
abelian `p`-group `B` (in the universe of `A`) with `A ≤_γ B` is isomorphic to `A`. -/
theorem hasScottSentenceIn_pi_iff {γ : Ordinal.{u}} (hγ0 : γ ≠ 0) (hγ : γ < ω₁) :
    Language.addGroup.HasScottSentenceIn (pi γ) A ↔
      ∀ (B : Type u) [AddCommGroup B] [IsPPrimary p B] [Countable B],
        BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) → Nonempty (A ≃+ B) := by
  constructor
  · intro hs B _ _ _ h
    by_contra hne
    exact no_pi_scottSentence_of_bf' ((bf_iff_bfRel _ _ _).2 h)
      ⟨fun e => hne ⟨addGroup.addEquivEquivLEquiv.symm e⟩⟩ hs
  · intro hiso
    rcases eq_or_ne γ 1 with rfl | hγ1
    · obtain ⟨e⟩ := hiso PUnit.{u + 1} (bfRel_one_punit p)
      have : Subsingleton A := e.toEquiv.subsingleton
      exact ⟨trivialSentence, trivialSentence_isPi, isScottSentence_trivialSentence⟩
    · have h2 : (2 : Ordinal.{u}) ≤ γ :=
        not_lt.1 fun h => (Order.le_one_iff.1 (Order.lt_two_iff.1 h)).elim hγ0 hγ1
      obtain ⟨χ, hχπ, hχ⟩ := exists_cone p A hγ0 hγ
      exact ⟨ax p ⊓ χ, InClass.inf ((ax_isPi p).mono h2) hχπ, isScottSentence_ax_inf p hχ hiso⟩

include p in
/-- **Theorem C2, (i) ⇔ (iii).** The same with the competitors `B` ranging over all countable
`{0, -, +}`-structures and `A ≤_γ B` the generic back-and-forth relation `Language.addGroup.BF`. -/
theorem hasScottSentenceIn_pi_iff_structures {γ : Ordinal.{u}} (hγ0 : γ ≠ 0) (hγ : γ < ω₁) :
    Language.addGroup.HasScottSentenceIn (pi γ) A ↔
      ∀ (N : Type u) [Language.addGroup.Structure N] [Countable N],
        Language.addGroup.BF γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → N) →
          Nonempty (A ≃[Language.addGroup] N) := by
  constructor
  · intro hs N _ _ h
    by_contra hne
    exact no_pi_scottSentence_of_bf' h ⟨fun e => hne ⟨e⟩⟩ hs
  · intro h
    refine (hasScottSentenceIn_pi_iff p hγ0 hγ).2 fun B _ _ _ hB => ?_
    obtain ⟨e⟩ := h B ((bf_iff_bfRel _ _ _).2 hB)
    exact ⟨addGroup.addEquivEquivLEquiv.symm e⟩

/-- **Corollary C3.** If a countable abelian `p`-group `A` has no `Π_γ` Scott sentence
(`0 < γ < ω₁`), some countable abelian `p`-group `B ≇ A` has `A ≤_γ B`. -/
theorem exists_bfRel_not_addEquiv {γ : Ordinal.{u}} (hγ0 : γ ≠ 0) (hγ : γ < ω₁)
    (hs : ¬Language.addGroup.HasScottSentenceIn (pi γ) A) :
    ∃ (B : Type u) (_ : AddCommGroup B) (_ : IsPPrimary p B) (_ : Countable B),
      BFRel γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧ IsEmpty (A ≃+ B) := by
  by_contra hne
  refine hs ((hasScottSentenceIn_pi_iff p hγ0 hγ).2 fun B i1 i2 i3 h => ?_)
  by_contra hB
  exact hne ⟨B, i1, i2, i3, h, not_nonempty_iff.1 hB⟩

end C2

end Converse

end AbelianPGroups
