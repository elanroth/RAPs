/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.LowerBound.WindowComparison
import AbelianPGroups.Classical.ZippinA.DirectSum
import AbelianPGroups.Targets.Existence
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing

/-!
# Theorem A, step 0: splitting `R` ([Sc, Lemma 5.5])

[Sc, Lemma 5.5] ("splitting `R`", D2-split). Let `R` be countable and reduced
of length `λ ≥ σ = ω·γ`, `γ ≠ 0`. Then `R ≅ ⨁_{o : ℕ} X_o` with `X_0` of length `λ` and every `X_o`,
`o ≥ 1`, of length `σ`; every `X_o` is countable and reduced, hence (Zippin (b), [M] Prop. 3.4)
has `dim P_β = ℵ₀` for every `β < σ`.

**Deviation from [Sc].** [Sc] splits `R` into `C` and pieces `A_i` of small length with
tops `ρ_i`, and then groups the `A_i` into the summands `R_k`. Only the `R_k` and `C'` are used
later, and what is used of an `R_k` is a map onto `D[p]` from every `P_β`, `β < σ`; that map is
built from room alone (`Scott/TheoremA/Theta.lean`). So here the slots are dealt directly to the
summands `X_o`: the nonzero slots of each `ω`-block below `σ` are split into infinitely many
infinite pieces, one per `o` (the `b`-th slot of `o` in block `η` is the `pair o b`-th nonzero
slot), and every slot at or above `σ` goes to `X_0`. No Ulm invariant is split.

Hypothesis: Zippin's existence theorem `Targets.ZippinA p`; isomorphism with `R` is Ulm's theorem
(`Classical/Ulm.lean`).

## Main results
* `exists_split` : the family `X`, with `Σ_o u_{X_o}(β) = u_R(β)`.
* `exists_split_addEquiv` : the same with `⨁ o, X o ≃+ R`.

The ordinal helpers `natPart`, `natPart_spec`, `div_omega0_mul_add`, `natPart_omega0_mul_add`
(namespace `TheoremAChain`) are in `ForMathlib/Ordinal.lean`.
-/

universe u

open Cardinal Ordinal

namespace AbelianPGroups.TheoremAChain

variable {p : ℕ} [hp : Fact p.Prime]

section Split

variable {R : Type u} [AddCommGroup R] [IsPPrimary p R] [Countable R]

/-- The slots of block `η` with a nonzero invariant. -/
def slotPred (R : Type u) [AddCommGroup R] (p : ℕ) (η : Ordinal.{u}) (n : ℕ) : Prop :=
  ulmDim p R (ω * η + n) ≠ 0

open scoped _root_.Classical in
/-- The owner of a slot `β`: below `σ`, slot `n` of block `η` is the `count n`-th nonzero slot
of its block, and goes to `(unpair (count n)).1`; at and above `σ`, the owner is `0`. -/
noncomputable def owner (R : Type u) [AddCommGroup R] (p : ℕ) (σ β : Ordinal.{u}) : ℕ :=
  if β < σ then (Nat.unpair (Nat.count (slotPred R p (β / ω)) (natPart β))).1 else 0

/-- The invariants given to `X_o`. -/
noncomputable def pieceInv (R : Type u) [AddCommGroup R] (p : ℕ) (σ : Ordinal.{u})
    (o : ULift.{u} ℕ) (β : Ordinal.{u}) : Cardinal.{u} :=
  if o = ⟨owner R p σ β⟩ then ulmDim p R β else 0

omit [IsPPrimary p R] [Countable R] hp in
theorem sum_pieceInv (σ β : Ordinal.{u}) :
    (Cardinal.sum fun o => pieceInv R p σ o β) = ulmDim p R β :=
  Cardinal.sum_ite_eq_self _ _

open scoped _root_.Classical in
/-- Every `o` owns infinitely many nonzero slots in every block `η < γ`. -/
theorem infinite_owned (hR : IsReduced p R) {γ : Ordinal.{u}}
    (hlen : ω * γ ≤ reducedLength p R) {η : Ordinal.{u}} (hη : η < γ) (o : ℕ) :
    Set.Infinite {m : ℕ | slotPred R p η m ∧
      (Nat.unpair (Nat.count (slotPred R p η) m)).1 = o} := by
  have hinf : (Set.ofPred (slotPred R p η)).Infinite := by
    have h1 : ω * η + ω ≤ reducedLength p R := by
      rw [← mul_add_one]
      exact (mul_le_mul_right (Order.add_one_le_of_lt hη) ω).trans hlen
    exact Classical.zippinB hR (ω * η) h1
  let m : ℕ → ℕ := fun b => Nat.nth (slotPred R p η) (Nat.pair o b)
  have hm : Function.Injective m := fun _ _ h => (Nat.pair_eq_pair.1 (Nat.nth_injective hinf h)).2
  refine Set.infinite_of_injective_forall_mem hm fun b => ⟨Nat.nth_mem_of_infinite hinf _, ?_⟩
  simp only [m, Nat.count_nth_of_infinite hinf, Nat.unpair_pair]

/-- Shifting an infinite set of naturals: `{j | n + j ∈ A}` is infinite. -/
theorem infinite_shift {A : Set ℕ} (hA : A.Infinite) (n : ℕ) : {j : ℕ | n + j ∈ A}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
  obtain ⟨a, ha, hlt⟩ := hA.exists_gt (n + M)
  have := hM (show n + (a - n) ∈ A by rwa [Nat.add_sub_cancel' (by omega)])
  omega

/-- **Lemma 5.5** (D2-split; with the deviation in the module docstring). -/
theorem exists_split (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p R) {γ : Ordinal.{u}}
    (hγ : γ ≠ 0) (hlen : ω * γ ≤ reducedLength p R) :
    ∃ (X : ULift.{u} ℕ → Type u) (_ : ∀ o, AddCommGroup (X o)),
      (∀ o, IsPPrimary p (X o)) ∧ (∀ o, Countable (X o)) ∧ (∀ o, IsReduced p (X o)) ∧
      (∀ o, ∀ β < ω * γ, socleDim p (X o) β = ℵ₀) ∧
      ∀ β, (Cardinal.sum fun o => ulmDim p (X o) β) = ulmDim p R β := by
  classical
  set σ := ω * γ with hσdef
  set l := reducedLength p R with hldef
  have hσlim : Order.IsSuccLimit σ :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (pos_iff_ne_zero.2 hγ)
  have hl1 : l < ω₁ := reducedLength_lt_omega_one
  -- the length of `X_o`
  let len : ULift.{u} ℕ → Ordinal.{u} := fun o => if o.down = 0 then l else σ
  have hlen_ge : ∀ o, σ ≤ len o := fun o => by simp only [len]; split_ifs; exacts [hlen, le_rfl]
  have hbound : ∀ β, ulmDim p R β ≤ ℵ₀ := fun β =>
    (ulmDim_le_socleDim β).trans (socleDim_le_aleph0 β)
  -- owners at levels `ω·η + n` below `σ`
  have hown : ∀ (η : Ordinal.{u}) (n : ℕ), ω * η + n < σ →
      owner R p σ (ω * η + n) = (Nat.unpair (Nat.count (slotPred R p η) n)).1 := by
    intro η n h
    rw [owner, ite_eq_left h, div_omega0_mul_add, natPart_omega0_mul_add]
  have hown_ge : ∀ β, σ ≤ β → owner R p σ β = 0 := fun β h => by
    rw [owner, ite_eq_right (not_lt.2 h)]
  have hadm : ∀ o : ULift.{u} ℕ, ∀ β, β + ω ≤ len o →
      Set.Infinite {j : ℕ | pieceInv R p σ o (β + j) ≠ 0} := by
    intro o β hβ
    by_cases hβσ : β < σ
    · -- `β = ω·η + n` in a block `η < γ`
      set η := β / ω
      set n := natPart β
      have hβeq : β = ω * η + n := natPart_spec β
      have hηγ : η < γ := (lt_mul_iff_div_lt omega0_ne_zero).1 hβσ
      have hblock : ω * η + ω ≤ σ := by
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt hηγ) ω
      refine (infinite_shift (infinite_owned hR hlen hηγ o.down) n).mono fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := hj
      have hlev : β + (j : Ordinal.{u}) = ω * η + ((n + j : ℕ) : Ordinal.{u}) := by
        rw [hβeq, add_assoc, Nat.cast_add]
      have hlt : ω * η + ((n + j : ℕ) : Ordinal.{u}) < σ :=
        ((add_lt_add_iff_left _).2 (natCast_lt_omega0 _)).trans_le hblock
      change pieceInv R p σ o (β + j) ≠ 0
      rw [pieceInv, hlev, hown η (n + j) hlt, hj2, ite_eq_left rfl]
      exact hj1
    · -- only `X_0` has length above `σ`; there `pieceInv = u_R`
      have hσβ : σ ≤ β := not_lt.1 hβσ
      have ho : o.down = 0 := by
        by_contra ho
        simp only [len, ite_eq_right ho] at hβ
        exact hβσ (lt_of_lt_of_le (lt_add_of_pos_right β omega0_pos) hβ)
      have hβl : β + ω ≤ l := by simpa only [len, ite_eq_left ho] using hβ
      refine (Classical.zippinB hR β hβl).mono fun j hj => ?_
      change pieceInv R p σ o (β + j) ≠ 0
      have ho' : o = ⟨0⟩ := ULift.ext ho
      rw [pieceInv, hown_ge _ (hσβ.trans le_self_add), ho', ite_eq_left rfl]
      exact hj
  have hex := fun o : ULift.{u} ℕ => hZA (len o) (pieceInv R p σ o)
    (lt_of_le_of_lt (by simp only [len]; split_ifs <;> [exact le_rfl; exact hlen]) hl1)
    (fun β => by simp only [pieceInv]; split_ifs; exacts [hbound β, zero_le])
    (fun β hβ => by
      simp only [pieceInv]
      split_ifs with h
      · by_cases ho : o.down = 0
        · simp only [len, ite_eq_left ho] at hβ
          exact ulmDim_of_reducedLength_le hβ
        · simp only [len, ite_eq_right ho] at hβ
          exact absurd (congrArg ULift.down h) (by rw [hown_ge β hβ]; exact ho)
      · rfl)
    (hadm o)
    (fun δ hδ => by
      by_cases ho : o.down = 0
      · simp only [len, ite_eq_left ho] at hδ
        have hσδ : σ ≤ δ := Order.lt_add_one_iff.1
          (lt_of_le_of_ne (hδ ▸ hlen) (fun e => omega0_mul_ne_add_one γ δ e))
        obtain rfl : o = ⟨0⟩ := ULift.ext ho
        rw [pieceInv, hown_ge δ hσδ, ite_eq_left rfl]
        exact ulmDim_ne_zero_of_reducedLength_eq_add_one hδ
      · simp only [len, ite_eq_right ho] at hδ
        exact absurd hδ (omega0_mul_ne_add_one γ δ))
  choose X instX hpp hc hred hlenX hu using hex
  refine ⟨X, instX, hpp, hc, hred, fun o β hβ => ?_, fun β => ?_⟩
  · exact socleDim_eq_aleph0_of_isReduced (Classical.zippinB (p := p)) (hred o)
      ((add_omega0_le_omega0_mul hβ).trans ((hlen_ge o).trans (hlenX o).ge))
  · simpa only [hu] using sum_pieceInv σ β

/-- **Lemma 5.5, isomorphism form**: `⨁ o, X o ≃+ R`. -/
theorem exists_split_addEquiv (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p R)
    {γ : Ordinal.{u}} (hγ : γ ≠ 0) (hlen : ω * γ ≤ reducedLength p R) :
    ∃ (X : ULift.{u} ℕ → Type u) (_ : ∀ o, AddCommGroup (X o)),
      (∀ o, IsPPrimary p (X o)) ∧ (∀ o, Countable (X o)) ∧ (∀ o, IsReduced p (X o)) ∧
      (∀ o, ∀ β < ω * γ, socleDim p (X o) β = ℵ₀) ∧
      Nonempty (DirectSum (ULift.{u} ℕ) X ≃+ R) := by
  obtain ⟨X, instX, hpp, hc, hred, hroom, hsum⟩ := exists_split hZA hR hγ hlen
  exact ⟨X, instX, hpp, hc, hred, hroom,
    nonempty_addEquiv_of_ulmDim_eq_of_isReduced (ZippinA.isReduced_directSum hred) hR
      fun β => (ZippinA.ulmDim_directSum β).trans (hsum β)⟩

end Split

end AbelianPGroups.TheoremAChain
