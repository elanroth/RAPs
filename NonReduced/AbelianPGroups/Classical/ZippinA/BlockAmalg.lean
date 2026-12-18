/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.BlockQuot

/-!
# Zippin's existence theorem: the Ulm invariants of the amalgam below its top

For the amalgam `Amalg y = (⨁ n, K n) / ⟨y n - y 0⟩` of `TopBlockAmalgam.lean`, the map
`Amalg y → ⨁ n, K n / ⟨y n⟩` (reduce each coordinate modulo its own top) is onto, and its kernel
lies in `⟨t⟩`, the top of the amalgam. When `(Amalg y)_l = ⟨t⟩` for a limit `l`, the kernel is
inside `(Amalg y)_{γ+2}` for every `γ < l`, so (`ulmDim_eq_of_ker_le`) the amalgam and the direct
sum of the pieces `K n / ⟨y n⟩` have the same Ulm invariants below `l`.

This avoids a direct socle computation (the "sum minus the tops plus the new socle classes"
formula): the correction terms are absorbed into the invariants of the pieces `K n / ⟨y n⟩`,
which `quotTop` computes.

## Main results
* `amalgPieceMap`, `amalgPieceMap_surjective`, `ker_amalgPieceMap_le`.
* `ulmDim_amalg_eq_sum` : for `γ < l`, `u_{Amalg y}(γ) = Σ_n u_{K n / ⟨y n⟩}(γ)`.
-/

universe u

open Ordinal Cardinal DirectSum

namespace AbelianPGroups.ZippinA

variable {p : ℕ} {K : ℕ → Type u} [∀ n, AddCommGroup (K n)] (y : ∀ n, K n)

/-- The `n`-th piece cut at its top: `K n / ⟨y n⟩`. -/
abbrev AmalgPiece (n : ℕ) : Type u := K n ⧸ AddSubgroup.zmultiples (y n)

/-- Reduce every coordinate modulo its top. -/
def amalgPieceMap₀ : (⨁ n, K n) →+ ⨁ n, AmalgPiece y n :=
  DFinsupp.mapRange.addMonoidHom fun n => QuotientAddGroup.mk' (AddSubgroup.zmultiples (y n))

theorem amalgPieceMap₀_apply (a : ⨁ n, K n) (n : ℕ) :
    amalgPieceMap₀ y a n = QuotientAddGroup.mk' (AddSubgroup.zmultiples (y n)) (a n) := by
  rfl

theorem amalgRel_le_ker : amalgRel y ≤ (amalgPieceMap₀ y).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker]
  refine DirectSum.ext fun n => ?_
  rw [amalgPieceMap₀_apply, DirectSum.zero_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  exact apply_mem_zmultiples_of_mem_amalgRel y hx n

/-- The map `Amalg y → ⨁ n, K n / ⟨y n⟩`. -/
def amalgPieceMap : Amalg y →+ ⨁ n, AmalgPiece y n :=
  QuotientAddGroup.lift (amalgRel y) (amalgPieceMap₀ y) (amalgRel_le_ker y)

theorem amalgPieceMap_mk (a : ⨁ n, K n) : amalgPieceMap y (amalgMk y a) = amalgPieceMap₀ y a :=
  QuotientAddGroup.lift_mk' _ _ _

theorem amalgPieceMap₀_of (n : ℕ) (x : K n) :
    amalgPieceMap₀ y (DirectSum.of K n x) =
      DirectSum.of (AmalgPiece y) n (QuotientAddGroup.mk' _ x) := by
  classical
  refine DirectSum.ext fun k => ?_
  rw [amalgPieceMap₀_apply]
  by_cases h : n = k
  · subst h
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

theorem amalgPieceMap_surjective : Function.Surjective (amalgPieceMap y) := by
  intro b
  induction b using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n q =>
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact ⟨amalgMk y (DirectSum.of K n x), by rw [amalgPieceMap_mk, amalgPieceMap₀_of]⟩
  | add b c hb hc =>
    obtain ⟨x, rfl⟩ := hb
    obtain ⟨z, rfl⟩ := hc
    exact ⟨x + z, map_add _ _ _⟩

/-- The kernel of `amalgPieceMap` lies in the top `⟨t⟩`. -/
theorem ker_amalgPieceMap_le :
    (amalgPieceMap y).ker ≤ AddSubgroup.zmultiples (amalgTop y) := by
  classical
  intro x hx
  obtain ⟨a, rfl⟩ := amalgMk_surjective y x
  rw [AddMonoidHom.mem_ker, amalgPieceMap_mk] at hx
  have hcoord : ∀ n, a n ∈ AddSubgroup.zmultiples (y n) := fun n => by
    simpa only [amalgPieceMap₀_apply, DirectSum.zero_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] using congrArg (fun b : ⨁ n, AmalgPiece y n => b n) hx
  rw [← DirectSum.sum_support_of a, map_sum]
  refine AddSubgroup.sum_mem _ fun n _ => ?_
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hcoord n)
  rw [← hz, map_zsmul, map_zsmul, amalgMk_of]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

variable [Fact p.Prime] [∀ n, IsPPrimary p (K n)]

/-- **The Ulm invariants of the amalgam below its top.** Under the hypotheses of
`ulmSubgroup_amalg_top` (so that `(Amalg y)_l = ⟨t⟩`), for `γ < l`,
`u_{Amalg y}(γ) = Σ_n u_{K n / ⟨y n⟩}(γ)` (the sum indexed by `ULift ℕ`, to stay in `Type u`). -/
theorem ulmDim_amalg_eq_sum {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (β : ℕ → Ordinal.{u})
    (hβl : ∀ n, β n < l) (hyβ : ∀ n, y n ∈ ulmSubgroup p (K n) (β n))
    (hcyc : ∀ n, ulmSubgroup p (K n) (β n) ≤ AddSubgroup.zmultiples (y n))
    (hfin : ∀ ε < l, {n | β n < ε}.Finite) {γ : Ordinal.{u}} (hγ : γ < l) :
    ulmDim p (Amalg y) γ =
      Cardinal.sum fun i : ULift.{u} ℕ => ulmDim p (AmalgPiece y i.down) γ := by
  have htop := ulmSubgroup_amalg_top y hl β hβl hyβ hcyc hfin
  have hker : (amalgPieceMap y).ker ≤ ulmSubgroup p (Amalg y) (γ + 1 + 1) := by
    refine (ker_amalgPieceMap_le y).trans ?_
    rw [← htop]
    exact ulmSubgroup_le_of_le (hl.add_one_lt (hl.add_one_lt hγ)).le
  rw [← ulmDim_eq_of_ker_le (amalgPieceMap_surjective y) hker,
    ulmDim_map_equiv (DirectSum.equivCongrLeft (β := fun n => AmalgPiece y n)
      (Equiv.ulift.{u, 0}.symm)), ulmDim_directSum]
  rfl

end AbelianPGroups.ZippinA
