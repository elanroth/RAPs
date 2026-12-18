/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Montalban.OmittingModel

/-!
# Montalbán's theorem, the isolation lemma, stage 4: the conclusion

`Montalban.isolationLemma : Montalban.IsolationLemma L`. In a countable language, let the
countable structure `M` have a `Π_{η+1}` Scott sentence `φ` (`η ≠ 0`), and suppose a tuple `a` were
`η`-free. Write `φ` in normal form `⋀ᵢ ∀x̄ σᵢ(x̄)` with `σᵢ ∈ Σ_η`. A generic sequence
(`OmittingGeneric.lean`) for `a` and the `σᵢ` exists, and its limit structure `B`
(`OmittingModel.lean`) is countable and, by the truth lemma, satisfies every `σᵢ` at every tuple,
hence `φ`; so `B ≅ M` (`g : M ≃ B`). The omitting task at the tuple `g ∘ a` committed `¬π` for a
`Π_η` formula `π` true of `a`; by the truth lemma `π` is false at `g ∘ a`, but isomorphisms
preserve formulas. Contradiction.

With `Montalban.statement_of_isolationLemma` (`Reduction.lean`) this proves Montalbán's theorem
(`MontalbanProof.lean`).

The empty tuple is never free (`⊤` isolates its type), so a free tuple makes `M` nonempty, which
the construction needs for its first assignment.
-/

universe u v w w₁

namespace FirstOrder

namespace Language

namespace Montalban

open BoundedFormulaω Henkin

variable {L : Language.{u, v}}

/-- The empty tuple is isolated (by `⊤`). -/
theorem isIsolated_zero {M : Type w} [L.Structure M] (η : Ordinal.{w₁}) (a : Fin 0 → M) :
    L.IsIsolated η a :=
  ⟨⊤, InClass.top, realize_top.2 trivial, fun b _ => by
    rw [Subsingleton.elim b a]; exact PiTypeLE.refl η a⟩

/-- **The isolation lemma** (Montalbán, "A robuster Scott rank", (U2) ⇒ (U4)): in a countable
language, if a countable structure has a `Π_{η+1}` Scott sentence and `η ≠ 0`, the `Π_η`-type of
every tuple is isolated by a `Σ_η` formula. -/
theorem isolationLemma : IsolationLemma.{u, v, w₁, w} L := by
  intro hL M _ _ η hη ⟨φ, hφ, hs⟩ n a
  by_contra hfree
  have hφ' : φ.IsPi (η + 1) := hφ
  have : Nonempty M := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (isIsolated_zero η a) hfree
    · exact ⟨a ⟨0, hn⟩⟩
  obtain ⟨χ, hχ, e⟩ := (InClass.hasNF hφ' : HasNF.{u, v, 0, w₁, w} _ _ _)
  obtain ⟨ms, σ, β, hβ, hσ, rfl⟩ := hχ.pi_data (InClass.add_one_ne_zero η)
  have hσS : ∀ i, (σ i).IsSigma η := fun i =>
    (hσ i).inClass.mono (Order.lt_add_one_iff.1 (hβ i))
  have hMχ := (e M default default).2 ((Sentenceω.realize_iff).1 hs.realize_self)
  have hM : ∀ i (c : Fin (0 + ms i) → M), (σ i).Realize default c := fun i =>
    (realize_alls_zero_iff _).1 ((realize_iInf _).1 hMχ i)
  have := countable_task hL n ms
  obtain ⟨G⟩ := Generic.nonempty (a := a) (σ := σ) hη hfree hσS hM
  -- by the truth lemma, `G.Model` satisfies every conjunct `σᵢ` at every tuple, hence `φ`
  have hB : G.Model ⊨ω φ := by
    rw [Sentenceω.realize_iff, ← e, realize_iInf]
    exact fun i => (realize_alls_zero_iff _).2 fun c =>
      (G.truth (σ i) c).1 (G.scott i fun j => (c j).2)
  obtain ⟨g⟩ := (hs G.Model).1 hB
  obtain ⟨π, hπ, hπa, hmem⟩ := G.exists_omitted (e := G.idx (g ∘ a)) fun i => (g (a i)).2
  exact realize_not.1 ((G.truth π.not (g ∘ a)).1 hmem) (PiTypeLE.of_equiv g η a π hπ hπa)

end Montalban

end Language

end FirstOrder
