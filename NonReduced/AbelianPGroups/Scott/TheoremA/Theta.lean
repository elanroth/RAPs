/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.ForMathlib.Extension
import Mathlib.Logic.Equiv.Nat

/-!
# Theorem A, step 1: maps onto `D[p]` from every level below `σ`

[Sc, Section 5] ("The chain"): for a summand `R_k` of `R`, [Sc] builds
`θ_k : R_k → D` with `θ_k(P^{R_k}_β) ⊇ D[p]` for every `β < σ`, by sending chosen elements
`t_i ∈ P_{ρ_i}` of distinct summands `A_i` to a basis of `D[p]` and extending (`D` is injective).
Here the same map is built without the decomposition into the `A_i`: if every `P^X_β`, `β ∈ S`
(`S` countable), is infinite and `D[p]` is countable, enumerate the pairs `(β, e)` with
`β ∈ S`, `e ∈ D[p]`, choose `t_m ∈ P_{β_m}` outside the span of the earlier ones (a finite
group, since `𝔽_p` is finite), so that `(t_m)` is linearly independent in the `𝔽_p`-space `X[p]`,
send `t_m ↦ e_m`, extend to `X[p]` (vector spaces) and then to `X` (Baer, `D` divisible).

## Main result
* `exists_hom_socle_surj` : there is `θ : X →+ D` such that for every `β ∈ S` and every
  `e ∈ D[p]` some `z ∈ P^X_β` has `θ z = e`.
-/

universe u

open Cardinal

namespace AbelianPGroups

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Maps onto `D[p]` from every level in `S`.** If `S` is countable, every `P^X_β` (`β ∈ S`)
is infinite, and `D` is divisible with `D` countable, there is `θ : X →+ D` such that each
`e ∈ D[p]` is `θ z` for some `z ∈ P^X_β`, for every `β ∈ S`. -/
theorem exists_hom_socle_surj {X D : Type u} [AddCommGroup X] [AddCommGroup D] [DivisibleBy D ℤ]
    [Countable D] {S : Set Ordinal.{u}} (hS : S.Countable)
    (hroom : ∀ β ∈ S, Infinite (socle p X β)) :
    ∃ θ : X →+ D, ∀ β ∈ S, ∀ e : D, p • e = 0 → ∃ z ∈ socle p X β, θ z = e := by
  classical
  let T := {x : Ordinal.{u} × D // x.1 ∈ S ∧ p • x.2 = 0}
  have hTc : Countable T :=
    Set.Countable.to_subtype (s := {x : Ordinal.{u} × D | x.1 ∈ S ∧ p • x.2 = 0})
      ((hS.prod (Set.countable_univ (α := D))).mono fun x hx =>
        show x ∈ S ×ˢ Set.univ from ⟨hx.1, Set.mem_univ _⟩)
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, fun β hβ e he => (hT.false ⟨(β, e), hβ, he⟩).elim⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat T
  -- the `𝔽_p`-spaces `X[p]` and `D[p]`
  let V0 := AddSubgroup.torsionBy X (p : ℤ)
  let E0 := AddSubgroup.torsionBy D (p : ℤ)
  have hV : ∀ v : V0, p • v = 0 := fun v =>
    Subtype.ext ((AddSubgroup.torsionBy.nsmul_iff (n := p)).1 v.2)
  have hE : ∀ v : E0, p • v = 0 := fun v =>
    Subtype.ext ((AddSubgroup.torsionBy.nsmul_iff (n := p)).1 v.2)
  let W : ℕ → Set V0 := fun m => {v | (v : X) ∈ socle p X (g m).1.1}
  have hW : ∀ m, (W m).Infinite := by
    intro m
    have hβ := hroom _ (g m).2.1
    let φ : socle p X (g m).1.1 → V0 := fun x =>
      ⟨x, (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 (mem_socle.1 x.2).2⟩
    have hφ : Function.Injective φ := fun _ _ hxy => Subtype.ext (congrArg Subtype.val hxy :)
    exact (Set.infinite_range_of_injective hφ).mono (by rintro _ ⟨x, rfl⟩; exact x.2)
  let e' : ℕ → E0 := fun m => ⟨(g m).1.2,
    (AddSubgroup.torsionBy.nsmul_iff (n := p)).2 (g m).2.2⟩
  obtain ⟨f1, hf1⟩ := exists_addMonoidHom_hit (AddCommGroup.zmodModule hV)
    (AddCommGroup.zmodModule hE) W hW e'
  let f2 : V0 →+ D := E0.subtype.comp f1
  obtain ⟨θ, hθ, -⟩ := exists_addMonoidHom_extend_of_agree V0 ⊥ f2 0 fun x y hxy => by
    rw [show x = 0 from Subtype.ext (hxy.trans (AddSubgroup.mem_bot.1 y.2)), map_zero,
      AddMonoidHom.zero_apply]
  refine ⟨θ, fun β hβ e he => ?_⟩
  obtain ⟨m, hm⟩ := hg ⟨(β, e), hβ, he⟩
  obtain ⟨v, hv, hfv⟩ := hf1 m
  refine ⟨v, (by rw [hm] : (g m).1.1 = β) ▸ hv, ?_⟩
  rw [hθ v]
  change ((f1 v : E0) : D) = e
  rw [hfv]
  exact (by rw [hm] : (g m).1.2 = e)

end AbelianPGroups
