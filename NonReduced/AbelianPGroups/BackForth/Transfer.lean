/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.BackForth.Lemmas
import AbelianPGroups.Filtration.Lemmas
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.ForMathlib.Ordinal
import AbelianPGroups.ForMathlib.Cardinal

/-!
# Heights and dimensions along the back-and-forth game

The game forms of the transfer facts (T1), (T2) ([BF, Section 1], used in the table of
[BF, Section 3]) for Barker's formulas ([M] Section 4, after Barker's Proposition 5.1;
[Sc, Lemma 2.4]): membership in `G_{ω·δ}` is
`Π_{2δ}`, membership in `G_{ω·δ+k}` (`k ≥ 1`) is `Σ_{2δ+1}`, and "`dim P_β / X ≥ N`" is `Σ` one
level higher. Everything is proved by direct game arguments, with no formulas.

**Orientation.** `BFRel γ a b` is `(A, ā) ≤_γ (B, b̄)`: challenges in the right-hand group `B`,
answers in the left-hand group `A`, and the recursive call has `B` on the left
(`BackForth/Defs.lean`, pinned by `trapOrientation`). So `Σ` facts pass from right (`B`) to left
(`A`), and `Π` facts from left to right.

Each fact is stated once, in the strongest form (any level `γ`, any `β` below the block
`ω·δ + ω`), and `Necessity/Odd.lean`, `Even.lean` and `Limit.lean` use it.

## Main results
* Heights: `BFRel.tupleComb_mem_ulmSubgroup` (Σ, right to left, `2δ + 1 ≤ γ`, `β < ω·δ + ω`),
  `BFRel.tupleComb_mem_ulmSubgroup_omega0_mul` (Π, left to right at `ω·δ`, `2δ ≤ γ`),
  `BFRel.tupleComb_mem_ulmSubgroup_iff` (both ways, `2δ + 1 < γ`), `BFRel.mem_ulmSubgroup` (one
  entry), `BFRel.coe_le_ulmHeight` (heights as `WithTop Ordinal`).
* Answers kept inside a level: `BFRel.exists_answer_mem` (a challenge of elements of
  `B_{ω·δ+k}` is answered by elements of `A_{ω·δ+k}`), `BFRel.append_pow_nsmul`.
* Dimensions, right to left: `BFRel.natCast_le_fpDim_socle` (the common form, any denominator
  `X`), `BFRel.natCast_le_socleDim`, `BFRel.natCast_le_roomDim` (`2δ < γ`),
  `BFRel.natCast_le_ulmDim`, `BFRel.natCast_le_hillDim` (`2δ + 1 < γ`), all for `β < ω·δ + ω`.
* Equalities for countable groups: `socleDim_eq_of_bfRel`, `ulmDim_eq_of_bfRel`.
-/

universe u

open Ordinal Order Cardinal

namespace AbelianPGroups

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-! ### Heights -/

section Heights

/-- Membership in `G_{ω·δ}` passes from `x ∈ X` to `y ∈ Y` when it passes at every level below
`ω·δ` (`ω·δ` is `0` or a limit). -/
private theorem mem_ulmSubgroup_omega0_mul_of_forall_lt {X Y : Type u} [AddCommGroup X]
    [AddCommGroup Y] {δ : Ordinal.{u}} {x : X} {y : Y}
    (h : ∀ β' < ω * δ, x ∈ ulmSubgroup p X β' → y ∈ ulmSubgroup p Y β')
    (hx : x ∈ ulmSubgroup p X (ω * δ)) : y ∈ ulmSubgroup p Y (ω * δ) := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · rw [mul_zero, ulmSubgroup_zero]
    exact AddSubgroup.mem_top _
  · rw [mem_ulmSubgroup_of_isSuccLimit (isSuccLimit_omega0_mul hδ0)] at hx ⊢
    exact fun β' hβ' => h β' hβ' (hx β' hβ')

/-- The inductive core of `BFRel.tupleComb_mem_ulmSubgroup`, by induction on `δ`. -/
private theorem tupleComb_mem_ulmSubgroup_aux (δ : Ordinal.{u}) :
    ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ} {γ : Ordinal.{u}}
      {a : Fin n → A} {b : Fin n → B}, 2 * δ + 1 ≤ γ → BFRel γ a b →
      ∀ (c : Fin n → ℤ) {β : Ordinal.{u}}, β < ω * δ + ω →
        tupleComb b c ∈ ulmSubgroup p B β → tupleComb a c ∈ ulmSubgroup p A β := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
  intro A B _ _ n γ a b hγ h c β hβ hb
  -- left to right at `ω·δ`, for any pair at level `2δ`, from the induction hypothesis
  have low : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {m : ℕ} {x : Fin m → X}
      {y : Fin m → Y}, BFRel (2 * δ) x y → ∀ d : Fin m → ℤ,
      tupleComb x d ∈ ulmSubgroup p X (ω * δ) → tupleComb y d ∈ ulmSubgroup p Y (ω * δ) := by
    intro X Y _ _ m x y hxy d
    refine mem_ulmSubgroup_omega0_mul_of_forall_lt fun β' hβ' => ?_
    have hd : β' / ω < δ := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ'
    exact ih (β' / ω) hd le_rfl (hxy.swap_of_lt (two_mul_add_one_lt_two_mul hd)) d
      (lt_omega0_mul_div_add β')
  -- right to left below `ω·δ`, from the induction hypothesis
  have below : ∀ β' < ω * δ, tupleComb b c ∈ ulmSubgroup p B β' →
      tupleComb a c ∈ ulmSubgroup p A β' := by
    intro β' hβ' hb'
    have hd : β' / ω < δ := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ'
    have hle : 2 * (β' / ω) + 1 ≤ 2 * δ + 1 := by gcongr
    exact ih (β' / ω) hd (hle.trans hγ) h c (lt_omega0_mul_div_add β') hb'
  rcases lt_or_ge β (ω * δ) with hlt | hge
  · exact below β hlt hb
  obtain ⟨k, rfl⟩ := exists_natCast_of_le_of_lt hge hβ
  rcases k with _ | j
  · -- `β = ω·δ`
    rw [Nat.cast_zero, add_zero] at hb ⊢
    exact mem_ulmSubgroup_omega0_mul_of_forall_lt below hb
  · -- `β = ω·δ + (j+1)`: challenge a root `y ∈ B_{ω·δ}`
    obtain ⟨y, hy, hyb⟩ := mem_ulmSubgroup_add_natCast.1 hb
    have h2δ : 2 * δ < γ := (Order.lt_add_one_iff.2 le_rfl).trans_le hγ
    obtain ⟨z, hz⟩ := (bfRel_iff_of_ne_zero h2δ.ne_bot).1 h (2 * δ) h2δ 1 (fun _ => y)
    have hq := hz.qfEquiv
    -- the answer is a root of `∑ cᵢ aᵢ`
    have heq : tupleComb a c = p ^ (j + 1) • z 0 := by
      have h1 := (hq (Fin.append (-c) (fun _ => ((p : ℤ) ^ (j + 1))))).1 (by
        rw [tupleComb_append, tupleComb_fin_one, map_neg, ← hyb]
        simp [← natCast_zsmul])
      rw [tupleComb_append, tupleComb_fin_one, map_neg] at h1
      rw [← natCast_zsmul, Nat.cast_pow]
      exact (neg_add_eq_zero.1 h1)
    -- the answer has height `≥ ω·δ`
    have hz0 : z 0 ∈ ulmSubgroup p A (ω * δ) := by
      have := low hz (Fin.append 0 (fun _ => 1)) (by
        rw [tupleComb_append_zero_left, tupleComb_fin_one, one_zsmul]
        exact hy)
      rwa [tupleComb_append_zero_left, tupleComb_fin_one, one_zsmul] at this
    rw [heq]
    exact pow_nsmul_mem_ulmSubgroup_add_natCast hz0 _

/-- **(Σ), right to left.** If `(A, ā) ≤_γ (B, b̄)` with `2δ + 1 ≤ γ` and `β < ω·δ + ω`, then
`∑ cᵢ bᵢ ∈ B_β` implies `∑ cᵢ aᵢ ∈ A_β` (the game form of "`φ_{ω·δ+k}` is `Σ_{2δ+1}`"). -/
theorem BFRel.tupleComb_mem_ulmSubgroup {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ + 1 ≤ γ) (hβ : β < ω * δ + ω) (c : Fin n → ℤ)
    (hb : tupleComb b c ∈ ulmSubgroup p B β) : tupleComb a c ∈ ulmSubgroup p A β :=
  tupleComb_mem_ulmSubgroup_aux δ hγ h c hβ hb

/-- **(Π), left to right.** If `(A, ā) ≤_γ (B, b̄)` with `2δ ≤ γ`, then `∑ cᵢ aᵢ ∈ A_{ω·δ}`
implies `∑ cᵢ bᵢ ∈ B_{ω·δ}` (the game form of "`φ_{ω·δ}` is `Π_{2δ}`"). -/
theorem BFRel.tupleComb_mem_ulmSubgroup_omega0_mul {γ δ : Ordinal.{u}} {a : Fin n → A}
    {b : Fin n → B} (h : BFRel γ a b) (hγ : 2 * δ ≤ γ) (c : Fin n → ℤ)
    (ha : tupleComb a c ∈ ulmSubgroup p A (ω * δ)) : tupleComb b c ∈ ulmSubgroup p B (ω * δ) := by
  refine mem_ulmSubgroup_omega0_mul_of_forall_lt (fun β' hβ' => ?_) ha
  have hd : β' / ω < δ := (lt_mul_iff_div_lt omega0_ne_zero).1 hβ'
  exact (h.swap_of_lt ((two_mul_add_one_lt_two_mul hd).trans_le hγ)).tupleComb_mem_ulmSubgroup
    le_rfl (lt_omega0_mul_div_add β') c

/-- Both ways below `ω·δ + ω` at a level `> 2δ + 1`. -/
theorem BFRel.tupleComb_mem_ulmSubgroup_iff {γ δ β : Ordinal.{u}} {a : Fin n → A}
    {b : Fin n → B} (h : BFRel γ a b) (hγ : 2 * δ + 1 < γ) (hβ : β < ω * δ + ω) (c : Fin n → ℤ) :
    tupleComb b c ∈ ulmSubgroup p B β ↔ tupleComb a c ∈ ulmSubgroup p A β :=
  ⟨h.tupleComb_mem_ulmSubgroup hγ.le hβ c,
    (h.swap_of_lt hγ).tupleComb_mem_ulmSubgroup le_rfl hβ c⟩

/-- (Σ) at a single entry. -/
theorem BFRel.mem_ulmSubgroup {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ + 1 ≤ γ) (hβ : β < ω * δ + ω) (i : Fin n)
    (hb : b i ∈ ulmSubgroup p B β) : a i ∈ ulmSubgroup p A β := by
  have := h.tupleComb_mem_ulmSubgroup (p := p) hγ hβ (Pi.single i 1)
  rw [tupleComb_single, tupleComb_single] at this
  exact this hb

/-- (Σ) for heights: `β ≤ h_B(∑ cᵢ bᵢ)` gives `β ≤ h_A(∑ cᵢ aᵢ)` for `β < ω·δ + ω`, at a level
`≥ 2δ + 1`. -/
theorem BFRel.coe_le_ulmHeight {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ + 1 ≤ γ) (hβ : β < ω * δ + ω) (c : Fin n → ℤ)
    (hb : (β : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c)) :
    (β : WithTop Ordinal.{u}) ≤ ulmHeight p A (tupleComb a c) := by
  rw [coe_le_ulmHeight_iff] at hb ⊢
  exact h.tupleComb_mem_ulmSubgroup hγ hβ c hb

end Heights

/-! ### Answers inside a level -/

section Answers

/-- Multiplying the appended entries by `p ^ k` on both sides keeps `≤_γ` (terms lemma). -/
theorem BFRel.append_pow_nsmul {γ : Ordinal.{u}} {m : ℕ} {a : Fin n → A} {b : Fin n → B}
    {z : Fin m → A} {w : Fin m → B} (k : ℕ) (h : BFRel γ (Fin.append a z) (Fin.append b w)) :
    BFRel γ (Fin.append a (fun i => p ^ k • z i)) (Fin.append b (fun i => p ^ k • w i)) := by
  have := h.terms (Fin.append (fun j => Pi.single (Fin.castAdd m j) 1)
    (fun i => ((p ^ k : ℕ) : ℤ) • Pi.single (Fin.natAdd n i) 1))
  convert this using 1 <;> funext j <;> refine Fin.addCases (fun j => ?_) (fun i => ?_) j <;>
    simp only [Fin.append_left, Fin.append_right, natCast_zsmul, map_nsmul, tupleComb_single]

/-- **Answering a challenge inside `G_{ωδ+k}`.** If `(A, ā) ≤_{γ+1} (B, b̄)` with `2δ ≤ γ`, every
tuple `d̄` of elements of `B_{ωδ+k}` is answered by a tuple `c̄` of elements of `A_{ωδ+k}` with
`(B, b̄d̄) ≤_γ (A, āc̄)`. The challenge is the tuple of `p^k`-th roots of `d̄` in `B_{ωδ}`. -/
theorem BFRel.exists_answer_mem {δ γ : Ordinal.{u}} (hγ : 2 * δ ≤ γ) {a : Fin n → A}
    {b : Fin n → B} (h : BFRel (γ + 1) a b) (k : ℕ) {m : ℕ} (d : Fin m → B)
    (hd : ∀ i, d i ∈ ulmSubgroup p B (ω * δ + k)) :
    ∃ c : Fin m → A, (∀ i, c i ∈ ulmSubgroup p A (ω * δ + k)) ∧
      BFRel γ (Fin.append b d) (Fin.append a c) := by
  choose z hz hzd using fun i => mem_ulmSubgroup_add_natCast.1 (hd i)
  obtain ⟨z', hz'⟩ := bfRel_add_one_iff.1 h m z
  refine ⟨fun i => p ^ k • z' i, fun i => pow_nsmul_mem_ulmSubgroup_add_natCast ?_ k, ?_⟩
  · have := hz'.tupleComb_mem_ulmSubgroup_omega0_mul (p := p) hγ (Pi.single (Fin.natAdd n i) 1)
    rw [tupleComb_append_single_natAdd, tupleComb_append_single_natAdd] at this
    exact this (hz i)
  · simpa only [hzd] using hz'.append_pow_nsmul (p := p) k

end Answers

/-! ### Dimensions, from `B` to `A` -/

section Dimensions

variable [Fact p.Prime]

private theorem pow_succ_smul_eq {G : Type u} [AddCommGroup G] (p k : ℕ) (y : G) :
    p • p ^ k • y = ((p : ℤ) ^ (k + 1)) • y := by
  rw [smul_smul, ← pow_succ', ← natCast_zsmul, Nat.cast_pow]

/-- **The common transfer of "`dim P_β / X ≥ N`".** Let `(A, ā) ≤_γ (B, b̄)`, `γ' < γ` with
`2δ ≤ γ'`, and `β = ω·δ + k`. Suppose that for every challenge `w̄` in `B` answered by `v̄` in
`A` at level `γ'`, a combination `∑ cᵢ vᵢ ∈ X_A` forces `∑ cᵢ wᵢ ∈ X_B` (when
`∑ cᵢ wᵢ ∈ P^B_β`). Then `N ≤ dim P^B_β / X_B` implies `N ≤ dim P^A_β / X_A`. The denominators
`X_A`, `X_B` are arbitrary subgroups.

The proof challenges roots `wᵢ ∈ B_{ω·δ}` of a witnessing family `xᵢ = p^k wᵢ` (so that only the
`Π_{2δ}` fact "`wᵢ ∈ B_{ω·δ}`" has to travel left to right), and answers with `p^k vᵢ`. -/
theorem BFRel.natCast_le_fpDim_socle {γ γ' δ : Ordinal.{u}} {k : ℕ}
    {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b) (hγ' : γ' < γ) (hδ : 2 * δ ≤ γ')
    {XA : AddSubgroup A} {XB : AddSubgroup B}
    (hX : ∀ {m : ℕ} (w : Fin m → B) (v : Fin m → A),
      BFRel γ' (Fin.append b w) (Fin.append a v) → ∀ c : Fin m → ℤ,
      tupleComb w c ∈ socle p B (ω * δ + k) → tupleComb v c ∈ XA → tupleComb w c ∈ XB)
    {N : ℕ} (hN : (N : Cardinal) ≤ fpDim p (socle p B (ω * δ + k)) XB) :
    (N : Cardinal) ≤ fpDim p (socle p A (ω * δ + k)) XA := by
  rw [natCast_le_fpDim_iff_of_mulP_le (mulP_socle_le _ _)] at hN ⊢
  obtain ⟨x, hxS, hind⟩ := hN
  choose w hw hwx using fun i => mem_ulmSubgroup_add_natCast.1 (socle_le_ulmSubgroup _ (hxS i))
  obtain ⟨v, hv⟩ := (bfRel_iff_of_ne_zero hγ'.ne_bot).1 h γ' hγ' N w
  refine ⟨fun i => p ^ k • v i, fun i => mem_socle.2 ⟨?_, ?_⟩, fun c hc => hind c ?_⟩
  · refine pow_nsmul_mem_ulmSubgroup_add_natCast ?_ k
    have := hv.tupleComb_mem_ulmSubgroup_omega0_mul (p := p) hδ (Fin.append 0 (Pi.single i 1))
      (by rw [tupleComb_append_zero_left, tupleComb_single_zsmul, one_zsmul]; exact hw i)
    rwa [tupleComb_append_zero_left, tupleComb_single_zsmul, one_zsmul] at this
  · have := (hv.qfEquiv (Fin.append 0 (Pi.single i ((p : ℤ) ^ (k + 1))))).1 (by
      rw [tupleComb_append_zero_left, tupleComb_single_zsmul, ← pow_succ_smul_eq, hwx]
      exact (mem_socle.1 (hxS i)).2)
    rwa [tupleComb_append_zero_left, tupleComb_single_zsmul, ← pow_succ_smul_eq] at this
  · have hsum : ∑ i, c i • x i = tupleComb w (fun i => (p : ℤ) ^ k * c i) := by
      simp_rw [← hwx]
      exact sum_zsmul_pow_nsmul p k w c
    rw [sum_zsmul_pow_nsmul] at hc
    rw [hsum]
    exact hX w v hv _ (hsum ▸ AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hxS i) _) hc

/-- `β < ω·δ + ω` written as `ω·δ' + k` with `δ' = β / ω ≤ δ`. -/
private theorem two_mul_div_omega0_le {β δ : Ordinal.{u}} (hβ : β < ω * δ + ω) :
    2 * (β / ω) ≤ 2 * δ :=
  mul_le_mul_of_nonneg_left (div_omega0_le_of_lt hβ) zero_le

/-- **Socles**: `N ≤ dim P^B_β` gives `N ≤ dim P^A_β` for `β < ω·δ + ω` at a level `> 2δ`. -/
theorem BFRel.natCast_le_socleDim {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ < γ) (hβ : β < ω * δ + ω) {N : ℕ}
    (hN : (N : Cardinal) ≤ socleDim p B β) : (N : Cardinal) ≤ socleDim p A β := by
  obtain ⟨k, hk⟩ := exists_natCast_eq_omega0_mul_div_add β
  rw [socleDim, hk] at hN ⊢
  refine h.natCast_le_fpDim_socle ((two_mul_div_omega0_le hβ).trans_lt hγ) le_rfl
    (fun w v hv c _ hc => ?_) hN
  rw [AddSubgroup.mem_bot] at hc ⊢
  have := (hv.qfEquiv (Fin.append 0 c)).2 (by rwa [tupleComb_append_zero_left])
  rwa [tupleComb_append_zero_left] at this

/-- **Rooms**: `N ≤ dim R_β(B, ⟨b̄⟩)` gives `N ≤ dim R_β(A, ⟨ā⟩)` for `β < ω·δ + ω` at a level
`> 2δ`. -/
theorem BFRel.natCast_le_roomDim {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ < γ) (hβ : β < ω * δ + ω) {N : ℕ}
    (hN : (N : Cardinal) ≤ roomDim p (tupleSpan b) β) :
    (N : Cardinal) ≤ roomDim p (tupleSpan a) β := by
  obtain ⟨k, hk⟩ := exists_natCast_eq_omega0_mul_div_add β
  rw [roomDim, hk] at hN ⊢
  refine h.natCast_le_fpDim_socle ((two_mul_div_omega0_le hβ).trans_lt hγ) le_rfl
    (fun w v hv c _ hc => ?_) hN
  obtain ⟨d, hd⟩ := mem_tupleSpan.1 hc
  have := (hv.qfEquiv (Fin.append (-d) c)).2 (by
    rw [tupleComb_append, map_neg, hd, neg_add_cancel])
  rw [tupleComb_append, map_neg, neg_add_eq_zero] at this
  rw [← this]
  exact tupleComb_mem_tupleSpan b d

/-- **Ulm invariants**: `N ≤ u_B(β)` gives `N ≤ u_A(β)` for `β < ω·δ + ω` at a level
`> 2δ + 1`. -/
theorem BFRel.natCast_le_ulmDim {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ + 1 < γ) (hβ : β < ω * δ + ω) {N : ℕ}
    (hN : (N : Cardinal) ≤ ulmDim p B β) : (N : Cardinal) ≤ ulmDim p A β := by
  obtain ⟨k, hk⟩ := exists_natCast_eq_omega0_mul_div_add β
  rw [ulmDim, hk] at hN ⊢
  have hle : 2 * (β / ω) + 1 ≤ 2 * δ + 1 := add_le_add_left (two_mul_div_omega0_le hβ) 1
  refine h.natCast_le_fpDim_socle (hle.trans_lt hγ) le_self_add (fun w v hv c hwS hc => ?_) hN
  rw [mem_socle] at hc ⊢
  refine ⟨?_, (mem_socle.1 hwS).2⟩
  rw [omega0_mul_add_natCast_add_one] at hc ⊢
  have := hv.tupleComb_mem_ulmSubgroup (p := p) le_rfl (omega0_mul_add_natCast_lt _ (k + 1))
    (Fin.append 0 c) (by rw [tupleComb_append_zero_left]; exact hc.1)
  rwa [tupleComb_append_zero_left] at this

/-- **Hill invariants**: `N ≤ dim f_β(B, ⟨b̄⟩)` gives `N ≤ dim f_β(A, ⟨ā⟩)` for `β < ω·δ + ω` at a
level `> 2δ + 1`. -/
theorem BFRel.natCast_le_hillDim {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (hγ : 2 * δ + 1 < γ) (hβ : β < ω * δ + ω) {N : ℕ}
    (hN : (N : Cardinal) ≤ hillDim p (tupleSpan b) β) :
    (N : Cardinal) ≤ hillDim p (tupleSpan a) β := by
  obtain ⟨k, hk⟩ := exists_natCast_eq_omega0_mul_div_add β
  rw [hillDim, hk] at hN ⊢
  have hle : 2 * (β / ω) + 1 ≤ 2 * δ + 1 := add_le_add_left (two_mul_div_omega0_le hβ) 1
  refine h.natCast_le_fpDim_socle (hle.trans_lt hγ) le_self_add (fun w v hv c _ hc => ?_) hN
  obtain ⟨e, he, r, hr, her⟩ := AddSubgroup.mem_sup.1 hc
  obtain ⟨d, rfl⟩ := mem_tupleSpan.1 he
  have hr' : tupleComb (Fin.append a v) (Fin.append (-d) c) = r := by
    rw [tupleComb_append, map_neg, ← her]
    abel
  rw [omega0_mul_add_natCast_add_one] at hr ⊢
  have := hv.tupleComb_mem_ulmSubgroup (p := p) le_rfl (omega0_mul_add_natCast_lt _ (k + 1))
    (Fin.append (-d) c) (by rw [hr']; exact hr)
  rw [tupleComb_append, map_neg] at this
  have hsplit : tupleComb w c = tupleComb b d + (-tupleComb b d + tupleComb w c) := by abel
  rw [hsplit]
  exact AddSubgroup.add_mem_sup (tupleComb_mem_tupleSpan b d) this

variable [Countable A] [Countable B]

/-- Socle dimensions agree when the game holds both ways at a level `> 2δ` (`β < ω·δ + ω`). -/
theorem socleDim_eq_of_bfRel {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (h' : BFRel γ b a) (hγ : 2 * δ < γ) (hβ : β < ω * δ + ω) :
    socleDim p A β = socleDim p B β :=
  Cardinal.eq_of_forall_natCast_le_iff (fpDim_le_aleph0 _ _) (fpDim_le_aleph0 _ _) fun _ =>
    ⟨h'.natCast_le_socleDim hγ hβ, h.natCast_le_socleDim hγ hβ⟩

/-- Ulm invariants agree when the game holds both ways at a level `> 2δ + 1` (`β < ω·δ + ω`). -/
theorem ulmDim_eq_of_bfRel {γ δ β : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel γ a b) (h' : BFRel γ b a) (hγ : 2 * δ + 1 < γ) (hβ : β < ω * δ + ω) :
    ulmDim p B β = ulmDim p A β :=
  Cardinal.eq_of_forall_natCast_le_iff (fpDim_le_aleph0 _ _) (fpDim_le_aleph0 _ _) fun _ =>
    ⟨h.natCast_le_ulmDim hγ hβ, h'.natCast_le_ulmDim hγ hβ⟩

end Dimensions

end AbelianPGroups
