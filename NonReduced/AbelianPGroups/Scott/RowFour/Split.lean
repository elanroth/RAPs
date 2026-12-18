/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.TheoremA.Split
import AbelianPGroups.Classical.Fuchs

/-!
# Row 4 at `γ ≥ 1`, step 1: splitting `R` for the chain of [M] Theorem 6.1

[Sc, Theorem 6.6] and [Sc, Proposition 4.1]; [M], proof of the lower
bounds of Theorem 6.1, "Chain construction". Let `R` be countable and reduced of length
`σ + n` (`σ = ω·γ`, `γ ≠ 0`), and `k < n` with `u_R(σ + k) = ℵ₀`. [M] builds groups `R_m` with the
invariants of `R` except `u(σ + k) = m`, embeds each in the next preserving heights, and takes the
union. Here the chain is built inside one group instead, as sub-sums **with a smaller piece in the
tail**:

* `R ≅ ⨁_{o : ℕ} Y_o` (Zippin + Ulm), where the slots below `σ` are dealt to the `Y_o` as in
  [Sc, Lemma 5.5] (`Scott/TheoremA/Split.lean`, `pieceInv`), every `Y_o` gets
  `u(σ + k) = 1`, and `Y_0` also gets the rest of the window. So `Y_0` has length `σ + n` and
  `Y_o` (`o ≥ 1`) has length `σ + k + 1`.
* Inside each `Y_o` a subgroup `W_o` with the same heights (`ulmHeight` read in `W_o` equals the
  height in `Y_o`) and the invariants of `Y_o` below `σ`, but `u_{W_o}(σ + k) = 0`: the image of a
  Zippin group of length `σ` under Fuchs' height-preserving embedding (`Classical.fuchsLemma39`).

The chain `T_m = D × {x | x_o ∈ W_o for o > m}` (`Scott/RowFour/Chain.lean`) then has the
invariants of `R` below `σ` at every `m` (each coordinate contributes the same below `σ`), which a
chain of plain sub-sums cannot have: a summand carrying `u(σ + k)` has length `> σ`, so by
Zippin (b) it carries infinitely many invariants below `σ` too.

## Main results
* `RowFour.exists_split` : the family `Y`, the subgroups `W`, and `⨁ Y ≃+ R`.
-/

universe u

open Cardinal Ordinal

namespace AbelianPGroups.RowFour

open TheoremAChain

variable {p : ℕ} [hp : Fact p.Prime]

section Owner

variable {R : Type u} [AddCommGroup R]

omit hp in
open scoped _root_.Classical in
theorem owner_of_ge {σ β : Ordinal.{u}} (h : σ ≤ β) : owner R p σ β = 0 := by
  rw [owner, ite_eq_right (not_lt.2 h)]

omit hp in
open scoped _root_.Classical in
theorem owner_omega0_mul_add {σ η : Ordinal.{u}} {n : ℕ} (h : ω * η + n < σ) :
    owner R p σ (ω * η + n) = (Nat.unpair (Nat.count (slotPred R p η) n)).1 := by
  classical
  rw [owner, ite_eq_left h, div_omega0_mul_add, natPart_omega0_mul_add]

omit hp in
theorem pieceInv_of_ge {σ β : Ordinal.{u}} (h : σ ≤ β) (o : ULift.{u} ℕ) :
    pieceInv R p σ o β = if o.down = 0 then ulmDim p R β else 0 := by
  rw [pieceInv, owner_of_ge h]
  split_ifs <;> simp_all [ULift.ext_iff]

omit hp in
theorem pieceInv_le (σ β : Ordinal.{u}) (o : ULift.{u} ℕ) :
    pieceInv R p σ o β ≤ ulmDim p R β := by
  rw [pieceInv]; split_ifs
  exacts [le_rfl, zero_le]

variable [IsPPrimary p R] [Countable R]

/-- Below `σ`, every `o` owns infinitely many nonzero slots after any `β` with `β + ω ≤ σ`
(the first branch of `hadm` in `TheoremAChain.exists_split`). -/
theorem infinite_pieceInv (hR : IsReduced p R) {γ : Ordinal.{u}}
    (hlen : ω * γ ≤ reducedLength p R) (o : ULift.{u} ℕ) {β : Ordinal.{u}} (hβσ : β < ω * γ) :
    Set.Infinite {j : ℕ | pieceInv R p (ω * γ) o (β + j) ≠ 0 ∧ β + j < ω * γ} := by
  classical
  set σ := ω * γ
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
  refine ⟨?_, hlev ▸ hlt⟩
  rw [pieceInv, hlev, owner_omega0_mul_add hlt, hj2, ite_eq_left rfl]
  exact hj1

/-- `infinite_pieceInv` for any `f` that agrees with `pieceInv` below `σ = ω·γ`. -/
private theorem infinite_of_eq_pieceInv (hR : IsReduced p R) {γ : Ordinal.{u}}
    (hlen : ω * γ ≤ reducedLength p R) (o : ULift.{u} ℕ) {f : Ordinal.{u} → Cardinal.{u}}
    (hf : ∀ β < ω * γ, f β = pieceInv R p (ω * γ) o β) {β : Ordinal.{u}} (hβσ : β < ω * γ) :
    Set.Infinite {j : ℕ | f (β + j) ≠ 0} :=
  (infinite_pieceInv hR hlen o hβσ).mono fun j hj => by
    rw [Set.mem_ofPred_eq, hf _ hj.2]
    exact hj.1

end Owner

/-- `β + ω ≤ σ + n` (`n` finite) forces `β < σ`. -/
theorem lt_of_add_omega0_le {σ β : Ordinal.{u}} {n : ℕ} (h : β + ω ≤ σ + n) : β < σ := by
  by_contra! hβ
  exact (natCast_lt_omega0 n).not_ge
    ((add_le_add_iff_left σ).1 ((by gcongr : σ + ω ≤ β + ω).trans h))

variable {R : Type u} [AddCommGroup R] [IsPPrimary p R] [Countable R]

/-- **The split for the row-4 chain.** See the module docstring. The hypothesis `γ ≠ 0` is not
used by the proof (at `γ = 0` the slots below `σ` are empty). -/
theorem exists_split (hZA : Targets.ZippinA.{u} p) (hR : IsReduced p R) {γ : Ordinal.{u}}
    (_hγ : γ ≠ 0) {n k : ℕ} (hl : reducedLength p R = ω * γ + n) (hk : k < n)
    (hu : ulmDim p R (ω * γ + k) = ℵ₀) :
    ∃ (Y : ULift.{u} ℕ → Type u) (_ : ∀ o, AddCommGroup (Y o)) (W : ∀ o, AddSubgroup (Y o)),
      (∀ o, IsPPrimary p (Y o)) ∧ (∀ o, Countable (Y o)) ∧
      (∀ o (y : W o), ulmHeight p (W o) y = ulmHeight p (Y o) (y : Y o)) ∧
      (∀ o, ∀ β < ω * γ, ulmDim p (W o) β = ulmDim p (Y o) β) ∧
      (∀ o, ulmDim p (W o) (ω * γ + k) = 0) ∧
      (∀ o, ulmDim p (Y o) (ω * γ + k) = 1) ∧
      (∀ o, o.down ≠ 0 → ulmSubgroup p (Y o) (ω * γ + k + 1) = ⊥) ∧
      Nonempty (DirectSum (ULift.{u} ℕ) Y ≃+ R) := by
  classical
  set σ := ω * γ with hσdef
  set l := reducedLength p R with hldef
  have hl1 : l < ω₁ := reducedLength_lt_omega_one
  have hσl : σ ≤ l := hl ▸ le_self_add
  have hσk : σ ≤ σ + k := le_self_add
  have hkl : σ + k < l := by
    rw [hl]; exact (add_lt_add_iff_left σ).2 (Nat.cast_lt.2 hk)
  have hk1l : σ + k + 1 ≤ l := Order.add_one_le_of_lt hkl
  have hbound : ∀ β, ulmDim p R β ≤ ℵ₀ := fun β =>
    (ulmDim_le_socleDim β).trans (socleDim_le_aleph0 β)
  -- the invariants of `Y_o` and of the Zippin group `Z_o` of length `σ`
  let fY : ULift.{u} ℕ → Ordinal.{u} → Cardinal.{u} := fun o β =>
    if β = σ + k then 1 else pieceInv R p σ o β
  let lenY : ULift.{u} ℕ → Ordinal.{u} := fun o => if o.down = 0 then l else σ + k + 1
  let fZ : ULift.{u} ℕ → Ordinal.{u} → Cardinal.{u} := fun o β =>
    if β < σ then pieceInv R p σ o β else 0
  have hfY : ∀ o, ∀ β < σ, fY o β = pieceInv R p σ o β := fun _ _ hβ =>
    ite_eq_right (hβ.trans_le hσk).ne
  have hfZ : ∀ o, ∀ β < σ, fZ o β = pieceInv R p σ o β := fun _ _ hβ => ite_eq_left hβ
  have hlenY : ∀ o, lenY o ≤ σ + n := fun o => by
    simp only [lenY]; split_ifs
    · exact hl.le
    · rw [add_assoc]
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hk
  have hσY : ∀ o, σ + k < lenY o := fun o => by
    simp only [lenY]; split_ifs
    · exact hkl
    · exact Order.lt_add_one_iff.2 le_rfl
  have hYex := fun o : ULift.{u} ℕ => hZA (lenY o) (fY o)
    (lt_of_le_of_lt (by simp only [lenY]; split_ifs <;> [exact le_rfl; exact hk1l]) hl1)
    (fun β => by
      simp only [fY]; split_ifs
      exacts [one_le_aleph0, (pieceInv_le σ β o).trans (hbound β)])
    (fun β hβ => by
      have hne : β ≠ σ + k := fun e => absurd (e ▸ hσY o) (not_lt.2 hβ)
      simp only [fY, ite_eq_right hne]
      have hσβ : σ ≤ β := hσk.trans (hσY o).le |>.trans hβ
      rw [pieceInv_of_ge hσβ]
      split_ifs with ho
      · simp only [lenY, ite_eq_left ho] at hβ
        exact ulmDim_of_reducedLength_le hβ
      · rfl)
    (fun β hβ => infinite_of_eq_pieceInv hR (hσdef ▸ hσl) o (hfY o)
      (lt_of_add_omega0_le (hβ.trans (hlenY o))))
    (fun δ hδ => by
      by_cases hδk : δ = σ + k
      · simp only [fY, ite_eq_left hδk]; exact one_ne_zero
      simp only [fY, ite_eq_right hδk]
      by_cases ho : o.down = 0
      · simp only [lenY, ite_eq_left ho] at hδ
        have hσδ : σ ≤ δ := Order.lt_add_one_iff.1
          (lt_of_le_of_ne (hδ ▸ hσl) (fun e => omega0_mul_ne_add_one γ δ e))
        rw [pieceInv_of_ge hσδ, ite_eq_left ho]
        exact ulmDim_ne_zero_of_reducedLength_eq_add_one hδ
      · simp only [lenY, ite_eq_right ho] at hδ
        exact absurd (Order.add_one_inj.1 hδ).symm hδk)
  have hZex := fun o : ULift.{u} ℕ => hZA σ (fZ o) (lt_of_le_of_lt hσl hl1)
    (fun β => by
      simp only [fZ]; split_ifs
      exacts [(pieceInv_le σ β o).trans (hbound β), zero_le])
    (fun β hβ => by simp only [fZ, ite_eq_right (not_lt.2 hβ)])
    (fun β hβ => infinite_of_eq_pieceInv hR (hσdef ▸ hσl) o (hfZ o)
      (lt_of_add_omega0_le (n := 0) (by simpa using hβ)))
    (fun δ hδ => absurd hδ (omega0_mul_ne_add_one γ δ))
  choose Y instY hppY hcY hredY hlenYeq huY using hYex
  choose Z instZ hppZ hcZ hredZ hlenZeq huZ using hZex
  -- Fuchs: `Z_o` embeds in `Y_o` preserving heights
  have hUZY : ∀ o β, ulmDim p (Z o) β ≤ ulmDim p (Y o) β := fun o β => by
    rw [huZ, huY]
    rcases lt_or_ge β σ with hβ | hβ
    · rw [hfZ o β hβ, hfY o β hβ]
    · simp only [fZ, ite_eq_right (not_lt.2 hβ), zero_le]
  have hemb : ∀ o, ∃ Ψ : Z o →+ Y o, Function.Injective Ψ ∧
      ∀ z, ulmHeight p (Y o) (Ψ z) = ulmHeight p (Z o) z := fun o => by
    let g : (⊥ : AddSubgroup (Z o)) ≃+ (⊥ : AddSubgroup (Y o)) := AddEquiv.ofUnique
    obtain ⟨Ψ, hinj, -, hht⟩ := Classical.fuchsLemma39 p (A := Y o) (B := Z o) (hredY o) (hredZ o)
      ⊥ ⊥ inferInstance g
      (fun x => by
        rw [AddSubgroup.mem_bot.1 x.2, AddSubgroup.mem_bot.1 (g x).2, ulmHeight_zero,
          ulmHeight_zero])
      (fun β => by rw [hillDim_bot, hillDim_bot]; exact hUZY o β)
    exact ⟨Ψ, hinj, hht⟩
  choose Ψ hΨinj hΨht using hemb
  let W : ∀ o, AddSubgroup (Y o) := fun o => (Ψ o).range
  let eW : ∀ o, Z o ≃+ W o := fun o => AddMonoidHom.ofInjective (hΨinj o)
  have heW : ∀ o z, ((eW o z : W o) : Y o) = Ψ o z := fun o z => rfl
  refine ⟨Y, instY, W, hppY, hcY, fun o y => ?_, fun o β hβ => ?_, fun o => ?_, fun o => ?_,
    fun o ho => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (eW o).surjective y
    rw [ulmHeight_map_equiv, heW, hΨht]
  · rw [← ulmDim_map_equiv (eW o), huZ, huY, hfZ o β hβ, hfY o β hβ]
  · rw [← ulmDim_map_equiv (eW o), huZ]
    simp only [fZ, ite_eq_right (not_lt.2 hσk)]
  · rw [huY]; simp only [fY, ite_eq_left rfl]
  · simpa only [hlenYeq, lenY, ite_eq_right ho] using (hredY o).ulmSubgroup_reducedLength
  · refine nonempty_addEquiv_of_ulmDim_eq_of_isReduced (ZippinA.isReduced_directSum hredY) hR
      fun β => (ZippinA.ulmDim_directSum β).trans ?_
    simp only [huY, fY]
    by_cases hβ : β = σ + k
    · simp only [ite_eq_left hβ, Cardinal.sum_const', Cardinal.mk_uLift, Cardinal.mk_nat, mul_one,
        Cardinal.lift_aleph0]
      rw [hβ, hu]
    · simp only [ite_eq_right hβ]
      exact sum_pieceInv σ β

end AbelianPGroups.RowFour
