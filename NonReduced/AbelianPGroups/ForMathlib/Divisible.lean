/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Divisible

/-!
# Divisible groups and elements of prime-power order

General facts about abelian groups, candidates for Mathlib. A subgroup `K` with a `DivisibleBy K ℤ`
structure is a retract (Baer's criterion, `Module.Baer.of_divisible`), and the kernel of a
retraction is a complement.

## Main results
* `AbelianPGroups.exists_retraction_of_divisibleBy`
* `AbelianPGroups.isCompl_ker_of_retraction` (the `AddSubgroup` form of
  `LinearMap.isCompl_of_proj`)
* `AbelianPGroups.exists_isCompl_of_divisibleBy`
* `AbelianPGroups.zsmul_eq_zero_iff_of_pow` : for `s` of order `p^(m+1)`,
  `z • s = 0 ↔ p^(m+1) ∣ z`.
* `AbelianPGroups.TheoremAChain.exists_nsmul_eq` : in a divisible group `n • ·` is onto for
  `n ≠ 0`.
-/

universe u

namespace AbelianPGroups

/-! ### Divisible subgroups are direct summands (general abelian groups) -/

section General

variable {G : Type u} [AddCommGroup G]

/-- A divisible subgroup `K` (a `DivisibleBy K ℤ` structure) is a retract: there is `r : G →+ K`
fixing `K`. This is Baer's criterion (`Module.Baer.of_divisible`) applied to the inclusion. -/
theorem exists_retraction_of_divisibleBy (K : AddSubgroup G) [DivisibleBy K ℤ] :
    ∃ r : G →+ K, ∀ x : K, r x = x := by
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom K.subtype
    Subtype.val_injective (AddMonoidHom.id K)
  exact ⟨r, fun x => DFunLike.congr_fun hr x⟩

/-- The kernel of a retraction `r : G →+ K` is a complement of `K`. This is the `AddSubgroup`
twin of Mathlib's `LinearMap.isCompl_of_proj` (stated there for submodules). -/
theorem isCompl_ker_of_retraction {K : AddSubgroup G} (r : G →+ K) (hr : ∀ x : K, r x = x) :
    IsCompl K r.ker := by
  constructor
  · rw [AddSubgroup.disjoint_def]
    intro x hxK hxr
    have h1 : r x = ⟨x, hxK⟩ := hr ⟨x, hxK⟩
    rw [AddMonoidHom.mem_ker.1 hxr] at h1
    simpa using (congrArg Subtype.val h1).symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine AddSubgroup.mem_sup.2 ⟨r x, (r x).2, x - r x, ?_, add_sub_cancel _ _⟩
    rw [AddMonoidHom.mem_ker, map_sub, hr]
    exact sub_self _

/-- A divisible subgroup of an abelian group is a direct summand. -/
theorem exists_isCompl_of_divisibleBy (K : AddSubgroup G) [DivisibleBy K ℤ] :
    ∃ C : AddSubgroup G, IsCompl K C := by
  obtain ⟨r, hr⟩ := exists_retraction_of_divisibleBy K
  exact ⟨r.ker, isCompl_ker_of_retraction r hr⟩

end General

/-! ### Elements of prime-power order -/

section Order

variable {p : ℕ} {G : Type u} [AddCommGroup G] [Fact p.Prime]

/-- `z • s = 0 ↔ p^(m+1) ∣ z` for `s` of order `p^(m+1)` (`p` prime). -/
theorem zsmul_eq_zero_iff_of_pow {s : G} {m : ℕ} (h1 : p ^ (m + 1) • s = 0)
    (h0 : p ^ m • s ≠ 0) (z : ℤ) : z • s = 0 ↔ (p : ℤ) ^ (m + 1) ∣ z := by
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, addOrderOf_eq_prime_pow h0 h1]
  push_cast
  rfl

end Order

namespace TheoremAChain

/-- In a divisible group, `n • ·` is onto for `n ≠ 0`. -/
theorem exists_nsmul_eq {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] {n : ℕ} (hn : n ≠ 0)
    (a : D) : ∃ b : D, n • b = a :=
  ⟨DivisibleBy.div a (n : ℤ), by
    rw [← natCast_zsmul]; exact DivisibleBy.div_cancel a (by exact_mod_cast hn)⟩

end TheoremAChain

end AbelianPGroups
