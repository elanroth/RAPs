/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Targets

/-!
# Karp's theorem, converse direction

`KarpConverse.statement`: for countable structures `M`, `N`, if the level-`1` case holds (the
hypothesis `base` of `KarpConverse.Statement`, in both orientations), then for every `γ ≥ 1`,
agreement on `Σ_γ` formulas (every `Σ_γ` formula true of `b` in `N` is true of `a` in `M`) gives
`(M, a) ≤_γ (N, b)`.

## Proof (Ash-Knight Proposition 15.1 (2 ⇒ 1) with Lemma 6.6)
Induction on `γ`, for both orientations at once (the back-and-forth relation swaps the sides).
A challenge at level `0` is answered by the level-`1` relation that `base` gives. For a challenge
`d` at a level `γ'` with `1 ≤ γ' < γ`, let `Bad` be the set of tuples `c` of `M` for which some
`Σ_γ'` formula holds of `a c` in `M` and fails of `b d` in `N`; `M` is countable, so `Bad` is,
and the conjunction `Ψ` over `c ∈ Bad` of the negations of chosen such formulas is `Π_γ'`. The
formula `∃ȳ Ψ` is `Σ_γ` and true of `b` (witness `d`), hence true of `a`: its witness `c` is
not bad, which is the hypothesis of the induction at `γ'`, in the other orientation.
-/

universe u v w

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open BoundedFormulaω

section Step

variable {X Y : Type w} [L.Structure X] [L.Structure Y]

/-- The induction step of Karp's converse, for one orientation. -/
theorem karp_step [Countable X] {γ : Ordinal.{w}} (hγ : 1 ≤ γ)
    (base : ∀ (k : ℕ) (x : Fin k → X) (y : Fin k → Y),
      (∀ φ : L.BoundedFormulaω Empty k, φ.IsSigma (1 : Ordinal.{w}) →
        φ.Realize default y → φ.Realize default x) → L.BF (1 : Ordinal.{w}) x y)
    (ih : ∀ γ' < γ, 1 ≤ γ' → ∀ (k : ℕ) (x : Fin k → Y) (y : Fin k → X),
      (∀ φ : L.BoundedFormulaω Empty k, φ.IsSigma γ' →
        φ.Realize default y → φ.Realize default x) → L.BF γ' x y)
    {n : ℕ} (a : Fin n → X) (b : Fin n → Y)
    (h : ∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma γ →
      φ.Realize default b → φ.Realize default a) :
    L.BF γ a b := by
  have hγ0 : γ ≠ 0 := Order.one_le_iff_ne_zero.1 hγ
  have h1 : L.BF (1 : Ordinal.{w}) a b := base n a b fun φ hφ => h φ (hφ.mono hγ)
  rw [bf_iff_of_ne_zero hγ0]
  intro γ' hγ' m d
  rcases eq_or_ne γ' 0 with rfl | h0
  · exact h1.exists_answer zero_lt_one d
  · let Bad := {c : Fin m → X // ∃ φ : L.BoundedFormulaω Empty (n + m), φ.IsSigma γ' ∧
      φ.Realize default (Fin.append a c) ∧ ¬φ.Realize default (Fin.append b d)}
    let Ψ : L.BoundedFormulaω Empty (n + m) :=
      iInfOf fun c : Bad => (Classical.choose c.2).not
    have hΨ : Ψ.IsPi γ' := InClass.iInfOf h0 fun c => InClass.not (Classical.choose_spec c.2).1
    have hex : (exs m Ψ).IsSigma γ := InClass.exs hγ0 (InClass.lift hΨ hγ')
    have hb : (exs m Ψ).Realize default b :=
      (realize_exs m Ψ).2 ⟨d, (realize_iInfOf _).2 fun c => (Classical.choose_spec c.2).2.2⟩
    obtain ⟨c, hc⟩ := (realize_exs m Ψ).1 (h _ hex hb)
    refine ⟨c, ih γ' hγ' (Order.one_le_iff_ne_zero.2 h0) _ _ _ fun φ hφ hφc => ?_⟩
    by_contra hφd
    let c' : Bad := ⟨c, φ, hφ, hφc, hφd⟩
    exact ((realize_iInfOf _).1 hc c') (Classical.choose_spec c'.2).2.1

end Step

/-- **`KarpConverse.Statement` is proved.** -/
theorem KarpConverse.statement : KarpConverse.Statement.{u, v, w} L := by
  intro M N _ _ _ _ base γ hγ
  suffices H : ∀ γ : Ordinal.{w}, 1 ≤ γ →
      (∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N), (∀ φ : L.BoundedFormulaω Empty n,
        φ.IsSigma γ → φ.Realize default b → φ.Realize default a) → L.BF γ a b) ∧
      (∀ (n : ℕ) (a : Fin n → N) (b : Fin n → M), (∀ φ : L.BoundedFormulaω Empty n,
        φ.IsSigma γ → φ.Realize default b → φ.Realize default a) → L.BF γ a b) from
    fun {n} a b h => (H γ hγ).1 n a b h
  intro γ
  induction γ using WellFoundedLT.induction with
  | _ γ IH =>
    intro hγ
    exact ⟨fun n a b h => karp_step hγ (fun k x y => (base k x y).1)
        (fun γ' hγ' h1 => (IH γ' hγ' h1).2) a b h,
      fun n a b h => karp_step hγ (fun k x y => (base k y x).2)
        (fun γ' hγ' h1 => (IH γ' hγ' h1).1) a b h⟩

end Language

end FirstOrder
