/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.ZMod.Defs

/-!
# Cardinal arithmetic used across the library

Two cardinals `≤ ℵ₀` with the same finite lower bounds are equal. This is the step that turns
"the sentence `Γ̂^m_β` passes for every `m`" into an equality of dimensions in the necessity
proofs (clauses (b*), (c), 1(d), 2(d) of [BF]). Written in Mathlib style, in the `Cardinal`
namespace, as a candidate for upstreaming.

## Main results
* `Cardinal.le_of_forall_natCast_le` : `a ≤ ℵ₀` and every `n ≤ a` is `≤ b` give `a ≤ b`.
* `Cardinal.eq_of_forall_natCast_le_iff` : `a, b ≤ ℵ₀` with the same finite lower bounds are equal.
* `Cardinal.exists_natCast_split` : `m ≤ r + κ` splits as `m₁ + m₂` with `m₁ ≤ r`, `m₂ ≤ κ`.
* `Cardinal.sum_ite_eq_self` : a sum with one nonzero term `c` is `c`.
* `AbelianPGroups.RowFour.sum_ite_le_lt_aleph0` : `Σ_o [o ≤ m]` is finite.
* `AbelianPGroups.ZippinA.mk_subtype_eq_add`, `mk_range_eq`, `mk_singleton_subtype` : counting
  `{i | P i}` by pieces.
* `AbelianPGroups.ZippinA.sum_ite_eq_mk` (`Σ_i [P i] = #{i // P i}`) and
  `mk_eq_of_equiv_nat` (a type in bijection with `{k : ℕ // k < c}`, `c ≤ ℵ₀`, has cardinality
  `c`).
* Instances `AbelianPGroups.countable_zmod` (`ZMod n` is countable) and
  `AbelianPGroups.countable_directSum` (a countable direct sum of countable groups is countable);
  Mathlib has neither instance.
-/

universe u

namespace Cardinal

/-- A cardinal `a ≤ ℵ₀` is `≤ b` as soon as every natural number below `a` is below `b`. -/
theorem le_of_forall_natCast_le {a b : Cardinal.{u}} (ha : a ≤ ℵ₀)
    (h : ∀ n : ℕ, (n : Cardinal) ≤ a → (n : Cardinal) ≤ b) : a ≤ b := by
  rcases ha.lt_or_eq with ha | rfl
  · obtain ⟨n, rfl⟩ := lt_aleph0.1 ha
    exact h n le_rfl
  · exact aleph0_le.2 fun n => h n (natCast_lt_aleph0 (n := n)).le

/-- Two cardinals `≤ ℵ₀` with the same natural lower bounds are equal. -/
theorem eq_of_forall_natCast_le_iff {a b : Cardinal.{u}} (ha : a ≤ ℵ₀) (hb : b ≤ ℵ₀)
    (h : ∀ n : ℕ, (n : Cardinal) ≤ a ↔ (n : Cardinal) ≤ b) : a = b :=
  le_antisymm (le_of_forall_natCast_le ha fun n => (h n).1)
    (le_of_forall_natCast_le hb fun n => (h n).2)

/-- Splitting a natural number below a sum of two cardinals. -/
theorem exists_natCast_split {r κ : Cardinal.{u}} {m : ℕ} (h : (m : Cardinal) ≤ r + κ) :
    ∃ m₁ m₂ : ℕ, m₁ + m₂ = m ∧ (m₁ : Cardinal) ≤ r ∧ (m₂ : Cardinal) ≤ κ := by
  rcases le_or_gt (m : Cardinal) r with hr | hr
  · exact ⟨m, 0, by simp, hr, by simp⟩
  · obtain ⟨r₀, rfl⟩ := lt_aleph0.1 (hr.trans natCast_lt_aleph0)
    have hr₀ : r₀ < m := by exact_mod_cast hr
    refine ⟨r₀, m - r₀, by omega, le_rfl, ?_⟩
    rcases lt_or_ge κ ℵ₀ with hκ | hκ
    · obtain ⟨k₀, rfl⟩ := lt_aleph0.1 hκ
      have : m ≤ r₀ + k₀ := by exact_mod_cast h
      exact_mod_cast (by omega : m - r₀ ≤ k₀)
    · exact natCast_lt_aleph0.le.trans hκ

/-- A sum with one nonzero term. -/
theorem sum_ite_eq_self {ι : Type u} [DecidableEq ι] (i₀ : ι) (c : Cardinal.{u}) :
    (Cardinal.sum fun i => if i = i₀ then c else 0) = c := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T : Type u, #T = c := ⟨c.out, Cardinal.mk_out c⟩
  have hi : ∀ i, (if i = i₀ then #T else 0) = #({_x : T // i = i₀}) := by
    intro i
    split_ifs with h
    · exact (Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun _ => h)).symm
    · rw [eq_comm, Cardinal.mk_eq_zero_iff]
      exact ⟨fun x => h x.2⟩
  simp_rw [hi]
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_congr
    { toFun := fun x => x.2.1
      invFun := fun t => ⟨i₀, t, rfl⟩
      left_inv := by rintro ⟨i, t, rfl⟩; rfl
      right_inv := fun _ => rfl }

end Cardinal

namespace AbelianPGroups.RowFour

open Cardinal in
/-- `Σ_o [o ≤ m]` is finite. -/
theorem sum_ite_le_lt_aleph0 (m : ℕ) :
    (Cardinal.sum fun o : ULift.{u} ℕ => if o.down ≤ m then (1 : Cardinal.{u}) else 0) < ℵ₀ := by
  have hf : ∀ o : ULift.{u} ℕ, (if o.down ≤ m then (1 : Cardinal.{u}) else 0) =
      #{_x : PUnit.{u + 1} // o.down ≤ m} := by
    intro o
    split_ifs with h
    · rw [Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun _ => h), Cardinal.mk_punit]
    · rw [eq_comm, Cardinal.mk_eq_zero_iff]
      exact ⟨fun x => h x.2⟩
  simp_rw [hf]
  rw [← Cardinal.mk_sigma]
  have : Finite (Σ o : ULift.{u} ℕ, {_x : PUnit.{u + 1} // o.down ≤ m}) := by
    refine Finite.of_injective (fun x => (⟨x.1.down, Nat.lt_succ_of_le x.2.2⟩ : Fin (m + 1))) ?_
    rintro ⟨⟨a⟩, ⟨⟨⟩, ha⟩⟩ ⟨⟨b⟩, ⟨⟨⟩, hb⟩⟩ h
    obtain rfl := Fin.mk.inj h
    rfl
  exact Cardinal.lt_aleph0_of_finite _

end AbelianPGroups.RowFour

/-! ### Cardinal bookkeeping for Zippin's existence theorem

Kept in `AbelianPGroups.ZippinA`: the name `mk_range_eq` would clash with Mathlib's
`Cardinal.mk_range_eq`. -/

namespace AbelianPGroups.ZippinA

open Cardinal

/-- `#{i | P i} = #{i ∈ R | P i} + #{i ∉ R | P i}`. -/
theorem mk_subtype_eq_add {ι : Type u} (P : ι → Prop) (R : Set ι) :
    #{i // P i} = #{i : R // P i} + #{i : ↥Rᶜ // P i} := by
  classical
  rw [Cardinal.add_def]
  refine Cardinal.mk_congr ((Equiv.sumCompl (fun x : {i // P i} => x.1 ∈ R)).symm.trans
    (Equiv.sumCongr ?_ ?_))
  · exact ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun _ => rfl,
      fun _ => rfl⟩
  · exact ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun _ => rfl,
      fun _ => rfl⟩

/-- For an injective `e : ℕ → ι`: `#{n | P (e n)} = #{i ∈ range e | P i}`. -/
theorem mk_range_eq {ι : Type u} {e : ℕ → ι} (he : Function.Injective e) (P : ι → Prop) :
    #{n : ULift.{u} ℕ // P (e n.down)} = #{i : Set.range e // P i} :=
  Cardinal.mk_congr (Equiv.subtypeEquiv (Equiv.ulift.trans (Equiv.ofInjective e he))
    fun _ => Iff.rfl)

open scoped Classical in
/-- `#{i ∈ {a} | P i} = 1_P(a)`. -/
theorem mk_singleton_subtype {ι : Type u} (a : ι) (P : ι → Prop) :
    #{i : ({a} : Set ι) // P i} = if P a then 1 else 0 := by
  split_ifs with h
  · have : Unique {i : ({a} : Set ι) // P i} :=
      { default := ⟨⟨a, rfl⟩, h⟩
        uniq := fun x => Subtype.ext (Subtype.ext x.1.2) }
    exact Cardinal.mk_eq_one _
  · have : IsEmpty {i : ({a} : Set ι) // P i} :=
      ⟨fun x => h (by have := x.2; rwa [show (x.1 : ι) = a from x.1.2] at this)⟩
    exact Cardinal.mk_eq_zero _

/-- `Σ_i (if P i then 1 else 0) = #{i // P i}`. -/
theorem sum_ite_eq_mk {ι : Type u} (P : ι → Prop) [DecidablePred P] :
    (Cardinal.sum fun i => if P i then (1 : Cardinal.{u}) else 0) = #{i // P i} := by
  have hi : ∀ i, (if P i then (1 : Cardinal.{u}) else 0) = #(ULift.{u} (PLift (P i))) := by
    intro i
    split_ifs with h
    · have : Unique (PLift (P i)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
      exact (Cardinal.mk_eq_one _).symm
    · have : IsEmpty (PLift (P i)) := ⟨fun x => h x.down⟩
      exact (Cardinal.mk_eq_zero _).symm
  simp_rw [hi]
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_congr
    ⟨fun x => ⟨x.1, x.2.down.down⟩, fun x => ⟨x.1, ⟨⟨x.2⟩⟩⟩, fun _ => rfl, fun _ => rfl⟩

/-- A type in bijection with `{k : ℕ // k < c}` has cardinality `c`, for `c ≤ ℵ₀`. -/
theorem mk_eq_of_equiv_nat {α : Type u} {c : Cardinal.{u}} (hc : c ≤ ℵ₀)
    (e : α ≃ {k : ℕ // (k : Cardinal.{u}) < c}) : #α = c := by
  rcases hc.lt_or_eq with hc | rfl
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hc
    have e' : α ≃ ULift.{u} (Fin n) :=
      e.trans ((Equiv.subtypeEquivRight fun k => by exact_mod_cast Iff.rfl).trans
        ((Fin.equivSubtype).symm.trans Equiv.ulift.symm))
    rw [Cardinal.mk_congr e', Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
  · have e' : α ≃ ULift.{u} ℕ :=
      e.trans ((Equiv.subtypeUnivEquiv fun k => Cardinal.natCast_lt_aleph0).trans Equiv.ulift.symm)
    rw [Cardinal.mk_congr e', Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]

end AbelianPGroups.ZippinA

/-! ### Countability of `ZMod n` and of direct sums -/

namespace AbelianPGroups

/-- `ZMod n` is countable (it is `ℤ` or `Fin n`). -/
instance countable_zmod (n : ℕ) : Countable (ZMod n) := by
  cases n
  · exact inferInstanceAs (Countable ℤ)
  · exact inferInstanceAs (Countable (Fin _))

/-- A direct sum of countable groups over a countable index type is countable. -/
instance countable_directSum {ι : Type*} [Countable ι] {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] [∀ i, Countable (β i)] : Countable (DirectSum ι β) :=
  inferInstanceAs (Countable (Π₀ i, β i))

end AbelianPGroups
