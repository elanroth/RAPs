/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Targets

/-!
# The lower-bound lemma, and exactness from Miller's theorem

Results proved here from explicit target hypotheses (`InfinitaryLogic/Targets.lean`):

* `no_pi_scottSentence_of_bf`, `no_sigma_scottSentence_of_bf`: the **lower-bound lemma**. If
  `A ≤_γ B` (empty tuples) and `A ≇ B`, both countable, then **`A` has no `Π_γ` Scott sentence and
  `B` has no `Σ_γ` Scott sentence.** Proved from (T1). Orientation: `Π_γ` facts of `A` (the left)
  pass to `B`, so a `Π_γ` Scott sentence of `A` would hold in `B`; `Σ_γ` facts of `B` (the right)
  pass to `A`. The empty tuples are written `Fin.elim0`, not `default`: `default : Fin 0 → X`
  elaborates to different instances for a variable `X` and for a concrete inhabited `X`, so only
  `Fin.elim0` unifies with a caller's hypothesis on concrete groups.
* `isScottComplexity_pi_succ_of_miller`: `Π_{η+1}` upper bound plus no d-`Σ_η` gives exact
  complexity `Π_{η+1}`, from Miller's theorem (in a countable language).
-/

universe u v w w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

open ComplexityClass

section LowerBound

variable {A B : Type w} [L.Structure A] [L.Structure B] [Countable A] [Countable B]
  {γ : Ordinal.{w}}

/-- **Lower-bound lemma, `Π` half.** If `(A, ∅) ≤_γ (B, ∅)` and `A ≇ B`, then `A` has no `Π_γ`
Scott sentence. ([Sc], (B2): "if `G ≤_η H` and `H ≇ G`, then `G` has no `Π_η`
Scott sentence".) Uses (T1) as a hypothesis. -/
theorem no_pi_scottSentence_of_bf (hT : Transfer.Statement.{u, v, w} L)
    (h : L.BF γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) (hne : IsEmpty (A ≃[L] B)) :
    ¬L.HasScottSentenceIn (pi γ) A := by
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → A) default,
    Subsingleton.elim (Fin.elim0 : Fin 0 → B) default] at h
  rintro ⟨φ, hφ, hs⟩
  have hA : A ⊨ω φ := hs.realize_self
  have hB : B ⊨ω φ := (hT γ default default h).2 φ hφ hA
  exact hne.false (hs.nonempty_equiv hB).some

/-- **Lower-bound lemma, `Σ` half.** If `(A, ∅) ≤_γ (B, ∅)` and `A ≇ B`, then `B` has no `Σ_γ`
Scott sentence. ([Sc], (B2): "if `H' ≤_η G` and `H' ≇ G`, then `G` has no
`Σ_η` Scott sentence", with `H' = A`, `G = B`.) -/
theorem no_sigma_scottSentence_of_bf (hT : Transfer.Statement.{u, v, w} L)
    (h : L.BF γ (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) (hne : IsEmpty (A ≃[L] B)) :
    ¬L.HasScottSentenceIn (sigma γ) B := by
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → A) default,
    Subsingleton.elim (Fin.elim0 : Fin 0 → B) default] at h
  rintro ⟨φ, hφ, hs⟩
  have hB : B ⊨ω φ := hs.realize_self
  have hA : A ⊨ω φ := (hT γ default default h).1 φ hφ hB
  exact hne.false ((hs.nonempty_equiv hA).some.symm)

end LowerBound

/-- How [Sc] proves exact `Π_{η+1}` (after (B4)): give a `Π_{η+1}` Scott sentence, rule out
d-`Σ_η`; Miller's theorem rules out `Σ_{η+1}`. -/
theorem isScottComplexity_pi_succ_of_miller (hM : Miller.Statement.{u, v, w, w'} L)
    (hL : Countable L.Symbols) {M : Type w'} [L.Structure M] [Countable M] {η : Ordinal.{w}}
    (h : L.HasScottSentenceIn (pi (η + 1)) M) (hd : ¬L.HasScottSentenceIn (dSigma η) M) :
    L.IsScottComplexity M (pi (η + 1)) :=
  (isScottComplexity_pi_succ_iff η).2 ⟨h, hd, fun hs => hd (hM hL M η h hs)⟩

end Language

end FirstOrder
