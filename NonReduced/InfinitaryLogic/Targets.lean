/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Scott

/-!
# Targets of the language-generic library

Target statements, as `def … : Prop`. Each says where its proof sketch is, what it needs, and
which theorem proves it. All twelve are proved with no hypothesis.
Nothing here is assumed anywhere: a result that uses a target takes it as an explicit
hypothesis. This file holds only `def … : Prop`; results proved from these targets are in
`InfinitaryLogic/LowerBound.lean`, and the unconditional forms in `InfinitaryLogic/Transfer.lean`.

Back-and-forth and transfer:
* `Transfer.Statement` (T1): `≤_γ` transfers `Σ_γ` from right to left and `Π_γ` from left to right,
  for all structures. Fact (B2) of [Sc]; the direction (1 ⇒ 2) of Ash-Knight
  Proposition 15.1. **Every lower bound of the project rests on it.**
* `TransferWitness.Statement`: the invariant from which (T1) is proved, in the exported form that
  Alvir's chain theorem and the `γ = 0` lower bound use.
* `KarpConverse.Statement`: the converse, for countable structures, under the hypothesis that the
  converse holds at level `1` (it fails at level `1` in general with the base case `≤₀` of
  [M]; see the docstring).
* `NormalForm.Statement`: the closure classes are the Ash-Knight normal-form classes up to
  logical equivalence.

Scott sentences (facts (B1)-(B4) of [Sc, Section 2.1], [M]):
* `Miller`, `NoSigmaOne`, `NoSigmaLimit`, `NoSigmaTwo` (AGHT), `Montalban`, `AlvirChain`,
  `ScottExistence`, `ScottSentenceUniverse`.

The classical theorems (`Miller`, `NoSigmaOne`, `NoSigmaTwo`, `Montalban`, `ScottExistence`) carry
the hypothesis `Countable L.Symbols`, as in all their sources; `Language.addGroup` is
finite, so no group statement changes.

Universes: structures that are compared by `L.BF` and the levels `Ordinal` of the comparison are
in one universe `w` (as `BFRel` in `AbelianPGroups`); the targets that do not mention `L.BF` keep
the universe of levels independent of the universe of structures.
-/


namespace FirstOrder

namespace Language

open ComplexityClass

namespace Transfer

/-- **(T1)** If `(M, a) ≤_γ (N, b)`, then every `Σ_γ` formula true of `b` in `N` is true of `a` in
`M`, and every `Π_γ` formula true of `a` in `M` is true of `b` in `N`. For all `L`-structures, no
countability; `γ = 0` included (then both classes are the quantifier-free formulas; this case is
proved: `BF.realize_iff_of_level_zero`).

Proof sketch: [Sc] (B2); Ash-Knight Proposition 15.1,
(1 ⇒ 2). Because `InClass` is a closure class, prove the following stronger invariant by induction
on `InClass`, for `γ ≥ 1`. For a predicate `R` on pointed structures say `W_γ(R)` if: whenever
`R (N, b)` holds there are a tuple `d` in `N` and a level `β < γ` such that `R (M, a)` holds for
every `(M, a, c)` with `(N, b d) ≤_β (M, a c)`. Then `W_γ(R)` and `(M, a) ≤_γ (N, b)` give
`R (N, b) → R (M, a)` (answer the challenge `d`). Show: `InClass .sigma γ φ → W_γ(φ.Realize)` and
`InClass .pi γ φ → W_γ(¬φ.Realize)`; state it with `s`, `η`, `n`, `φ` all variables, so that one
`induction` on `InClass` suffices, and export it as `TransferWitness.Statement` (Alvir's
chain theorem uses the witness, not only the transfer). Closure of `W_γ` under `∨`,
countable `∨` and `∃` is direct; under finite `∧` concatenate the witnesses and use
`BF.restrict_skip`, `BF.append_assoc` and `BF.mono`. The rule `lift` from a level `β < γ`:
* **same polarity** (`Σ_β` into `Σ_γ`, or `Π_β` into `Π_γ`): use the induction hypothesis `W_β`;
  its witness sits at a level `β' < β < γ`;
* **polarity changes** (`Π_β` lifted into `Σ_γ`, or `Σ_β` into `Π_γ`): use the empty witness at
  level `β`; then `(N, b) ≤_β (M, a)` and the transfer at level `β` with the sides swapped (which
  follows from the induction hypothesis `W_β` of the formula) give the claim.
An empty witness in the same-polarity case would transfer `Σ_β` the wrong way.
Proved as `Transfer.statement` in `InfinitaryLogic/Transfer.lean`. -/
def Statement.{u₁, v₁, w₁} (L : Language.{u₁, v₁}) : Prop :=
  ∀ {M N : Type w₁} [L.Structure M] [L.Structure N] (γ : Ordinal.{w₁}) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N), L.BF γ a b →
      (∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma γ →
        φ.Realize default b → φ.Realize default a) ∧
      (∀ φ : L.BoundedFormulaω Empty n, φ.IsPi γ →
        φ.Realize default a → φ.Realize default b)

end Transfer

namespace TransferWitness

/-- **The witness invariant of (T1)**, the form in which the proof of (T1) is exported: for
`γ ≠ 0`, a `Σ_γ` formula true of `b` in `N` has a witness tuple `d` in `N` and a level `β < γ` such that it is true of `a` in `M` whenever `(N, b d) ≤_β (M, a c)` for some `c`; dually
for the failure of a `Π_γ` formula. `Transfer.Statement` follows by answering the challenge `d`.
Alvir's chain theorem and `AbelianPGroups.NoSigmaTwoTorsion` use the witness directly, so they
do not need `NormalForm`. Proof sketch: the docstring of `Transfer.Statement`. Proved as
`TransferWitness.statement` in `InfinitaryLogic/Transfer.lean`. -/
def Statement.{u₁, v₁, w₁} (L : Language.{u₁, v₁}) : Prop :=
  ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n) (γ : Ordinal.{w₁}), γ ≠ 0 →
    (φ.IsSigma γ → ∀ (N : Type w₁) [L.Structure N] (b : Fin n → N), φ.Realize default b →
      ∃ (m : ℕ) (d : Fin m → N) (β : Ordinal.{w₁}), β < γ ∧
        ∀ (M : Type w₁) [L.Structure M] (a : Fin n → M) (c : Fin m → M),
          L.BF β (Fin.append b d) (Fin.append a c) → φ.Realize default a) ∧
    (φ.IsPi γ → ∀ (N : Type w₁) [L.Structure N] (b : Fin n → N), ¬φ.Realize default b →
      ∃ (m : ℕ) (d : Fin m → N) (β : Ordinal.{w₁}), β < γ ∧
        ∀ (M : Type w₁) [L.Structure M] (a : Fin n → M) (c : Fin m → M),
          L.BF β (Fin.append b d) (Fin.append a c) → ¬φ.Realize default a)

end TransferWitness

namespace KarpConverse

/-- **Karp's theorem, converse direction**, for countable structures: if every `Σ_γ` formula true
of `b` in `N` is true of `a` in `M` (`γ ≥ 1`), then `(M, a) ≤_γ (N, b)`.

With the base case of [M] (same atomic type), the level-`1` case can fail
in a general language: in the language of one unary function, let `N` contain an element with an
infinite forward orbit and `M` be a disjoint union of cycles of every finite length; every finitary
`Σ₁` sentence true in `N` is true in `M`, yet no element of `M` has the atomic type of that element.
Ash-Knight avoid this by defining `≤₁` from finitary `Σ₁` formulas. So the statement takes the
level-`1` case, in both orientations and for all tuples of `M` and `N`, as the hypothesis `base`;
[M] proves `base` for torsion abelian groups
(`AbelianPGroups/Targets/Scott.lean`, `KarpBaseTorsion`). Proof sketch of the induction step:
Ash-Knight Proposition 15.1 (2 ⇒ 1) with Lemma 6.6 (a `Π_{γ'}` formula isolating the `Π_{γ'}` type
of a tuple among the tuples of the countable structures `M`, `N`). Proved as
`KarpConverse.statement` in `InfinitaryLogic/Karp.lean`. Not needed for the classification (only
(T1) is used). -/
def Statement.{u₁, v₁, w₁} (L : Language.{u₁, v₁}) : Prop :=
  ∀ (M N : Type w₁) [L.Structure M] [L.Structure N] [Countable M] [Countable N],
    (∀ (k : ℕ) (x : Fin k → M) (y : Fin k → N),
        ((∀ φ : L.BoundedFormulaω Empty k, φ.IsSigma (1 : Ordinal.{w₁}) →
          φ.Realize default y → φ.Realize default x) → L.BF (1 : Ordinal.{w₁}) x y) ∧
        ((∀ φ : L.BoundedFormulaω Empty k, φ.IsSigma (1 : Ordinal.{w₁}) →
          φ.Realize default x → φ.Realize default y) → L.BF (1 : Ordinal.{w₁}) y x)) →
    ∀ (γ : Ordinal.{w₁}), 1 ≤ γ → ∀ {n : ℕ} (a : Fin n → M) (b : Fin n → N),
      (∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma γ →
        φ.Realize default b → φ.Realize default a) → L.BF γ a b

end KarpConverse

namespace NormalForm

/-- **Normal form theorem**: every formula of the closure class `InClass s η` is logically
equivalent (in every structure of universe `w'`) to one in Ash-Knight normal form at the same
level. With `InClassNF.inClass` this says that the closure classes are the standard classes up to
equivalence, so an upper bound "has a `Π_η` Scott sentence" proved with `InClass` is the standard
statement. Proof sketch: Ash-Knight Section 6.1 (normal form, and the closure facts quoted in
[M]); induction on `InClass`, merging quantifier blocks and distributing finite
`∧`/`∨` over countable `⋁`/`⋀`. Proved as `NormalForm.statement` in
`InfinitaryLogic/NormalForm.lean` (with the `relabel`/`liftAt` API of
`InfinitaryLogic/Formula.lean`). -/
def Statement.{u₁, v₁, u₁', w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  ∀ {α : Type u₁'} (s : Polarity) (η : Ordinal.{w₁}) {n : ℕ} (φ : L.BoundedFormulaω α n),
    InClass s η φ → ∃ ψ : L.BoundedFormulaω α n, InClassNF s η ψ ∧
      ∀ (M : Type w₁') [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ φ.Realize v xs

end NormalForm

namespace Miller

/-- **A. Miller** (AGHT Theorem 2.5 at a successor; [Sc] (B4)): in a countable
language, a countable structure with a `Π_{η+1}` and a `Σ_{η+1}` Scott sentence has a d-`Σ_η` Scott
sentence. Proof sketch: AGHT p. 6 (Alvir's short proof): from `∃x̄ Φ(x̄)` with `Φ ∈ Π_η` and
Montalbán's theorem (orbits `Σ_η`-definable), `∃x̄ ψ_ā ∧ ∀x̄ (ψ_ā → Φ)` is d-`Σ_η`. Needs
`NormalForm` (to write the `Σ_{η+1}` sentence as `⋁ ∃x̄ Φ`) and `Montalban`. At `η = 0` it holds
because there are no `Σ₁` Scott sentences (`NoSigmaOne`). Proved as
`Miller.statement` in `InfinitaryLogic/MontalbanProof.lean` (from `Montalban.statement` by
`Miller.of_montalban`, `InfinitaryLogic/Miller.lean`). -/
def Statement.{u₁, v₁, w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₁') [L.Structure M] [Countable M] (η : Ordinal.{w₁}),
      L.HasScottSentenceIn (pi (η + 1)) M → L.HasScottSentenceIn (sigma (η + 1)) M →
        L.HasScottSentenceIn (dSigma η) M

end Miller

namespace NoSigmaOne

/-- **A. Miller** (AGHT, proof of Theorem 1.6): in a countable language, no countable structure
has a `Σ₁` Scott sentence. Proved as `NoSigmaOne.statement` in
`InfinitaryLogic/LowLevels.lean`. Not used by the classification of abelian `p`-groups (which
uses the stronger `NoSigmaTwo` for groups, see
`AbelianPGroups/Targets/Scott.lean`, `NoSigmaTwoTorsion`). -/
def Statement.{u₁, v₁, w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₁') [L.Structure M] [Countable M],
      ¬L.HasScottSentenceIn (sigma (1 : Ordinal.{w₁})) M

end NoSigmaOne

namespace NoSigmaLimit

/-- **AGHT, proof of Theorem 2.5, the limit case** (see also the proof of Theorem 2.6): a `Σ_λ`
Scott sentence, `λ` a limit, has a disjunct that is already a Scott sentence, of class `Σ_β` for
some `β < λ`; so `Σ_λ` is never a Scott complexity.
Proof sketch: by `NormalForm` the sentence is `⋁ᵢ ∃x̄ ψᵢ` with `ψᵢ ∈ Π_{βᵢ}`, `βᵢ < λ`; the disjunct
true in `M` is `Σ_{βᵢ+1}` with `βᵢ + 1 < λ`, holds in `M`, and implies the whole sentence, so it is
a Scott sentence. Proved as `NoSigmaLimit.statement` in `InfinitaryLogic/NormalForm.lean`. -/
def Statement.{u₁, v₁, w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  ∀ (M : Type w₁') [L.Structure M] [Countable M] (lam : Ordinal.{w₁}), Order.IsSuccLimit lam →
    L.HasScottSentenceIn (sigma lam) M → ∃ β < lam, L.HasScottSentenceIn (sigma β) M

end NoSigmaLimit

namespace NoSigmaTwo

/-- **AGHT Theorem 5.1**: in a countable language, a countable structure with a `Σ₂` Scott
sentence is finite and has a d-`Σ₁` Scott sentence. So `Σ₂` is never a Scott complexity, and,
since `Σ₁`, `Π₁` and d-`Σ₁` all lie in `Σ₂` (`IsDSigma.inClass_of_lt`), **an infinite countable
structure has no Scott sentence in any class below `Π₂`**. (AGHT p. 3 mentions "an infinite
structure" of complexity d-`Σ₁`; that sentence contradicts their own Theorem 5.1 and is a slip.) The finiteness proof uses that the language is countable.

**Used by the classification** at `γ = 0`: for `d ≥ 1`, cases 1 and 2 of `Classification`
(e.g. `Z(p^∞)^(d)`, `Z(p^∞) ⊕ Z_{p²}`, `Z(p^∞)^(ℵ₀)`) need "no d-`Σ₁` Scott sentence". The
classification takes it in the group form `AbelianPGroups.NoSigmaTwoTorsion`
(`AbelianPGroups/Targets/Scott.lean`), whose proof ([Div, Lemma 2.2]) needs no saturation.
Proved as `NoSigmaTwo.statement` in `InfinitaryLogic/LowLevels.lean`. -/
def Statement.{u₁, v₁, w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₁') [L.Structure M] [Countable M],
      L.HasScottSentenceIn (sigma (2 : Ordinal.{w₁})) M →
        Finite M ∧ L.HasScottSentenceIn (dSigma (1 : Ordinal.{w₁})) M

end NoSigmaTwo

namespace Montalban

/-- **Montalbán's theorem**, direction (1 ⇒ 2) (Montalbán 2015; AGHT Theorem 1.2): in a countable
language, if a countable structure has a `Π_{η+1}` Scott sentence, then every automorphism orbit of
a tuple is definable without parameters by a `Σ_η` formula. This is the only direction used (in the
proof of Miller's theorem).
Proved as `Montalban.statement` in `InfinitaryLogic/MontalbanProof.lean` (the isolation lemma
`Montalban.isolationLemma`, `Montalban/OmittingIsolation.lean`, by a Henkin construction for the
one Scott sentence, then `statement_of_isolationLemma`, `Montalban/Reduction.lean`). -/
def Statement.{u₁, v₁, w₁, w₁'} (L : Language.{u₁, v₁}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₁') [L.Structure M] [Countable M] (η : Ordinal.{w₁}),
      L.HasScottSentenceIn (pi (η + 1)) M →
        ∀ (n : ℕ) (a : Fin n → M), ∃ ψ : L.BoundedFormulaω Empty n, ψ.IsSigma η ∧
          ∀ b : Fin n → M, ψ.Realize default b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b

end Montalban

namespace AlvirChain

/-- **Alvir's chain theorem** ([M]; [ACM26, Theorem 4.1]; [Sc]
(B3)): let `M` be countable and `S₀ ≤ S₁ ≤ ⋯` substructures with union `M`, each
`Sᵢ ⪯_{Σ_η} Sᵢ₊₁`. If `M` is isomorphic to no `Sᵢ`, then `M` has no d-`Σ_{η+1}` Scott sentence.
Proof sketch: [ACM26, Theorem 4.1] / Alvir; uses only (T1) (as remarked in [M]),
`IsDSigma.exists_inf`, and that a `Σ_{η+1}` sentence true in the union is true in some `Sᵢ`
(its witnesses lie in some `Sᵢ`, then T1 at level `η` along the chain). With the witness invariant
exported by T1, `NormalForm` is not needed. Proved as `AlvirChain.statement` in
`InfinitaryLogic/Alvir.lean`. -/
def Statement.{u₁, v₁, w₁} (L : Language.{u₁, v₁}) : Prop :=
  ∀ (M : Type w₁) [L.Structure M] [Countable M] (η : Ordinal.{w₁})
    (S : ℕ → L.Substructure M) (hS : Monotone S), (⨆ i, S i) = ⊤ →
    (∀ i, Substructure.SigmaElementary η (hS (Nat.le_succ i))) →
    (∀ i, IsEmpty (M ≃[L] S i)) → ¬L.HasScottSentenceIn (dSigma (η + 1)) M

end AlvirChain

namespace ScottExistence

/-- **Scott's theorem**: in a countable language, every countable structure has a Scott sentence.
Proved as `ScottExistence.statement` in `InfinitaryLogic/ScottExistence.lean`. Not used by
the classification (every upper bound there is explicit). -/
def Statement.{u₁, v₁, w₁} (L : Language.{u₁, v₁}) : Prop :=
  Countable L.Symbols →
    ∀ (M : Type w₁) [L.Structure M] [Countable M], ∃ φ : L.Sentenceω, IsScottSentence φ M

end ScottExistence

namespace ScottSentenceUniverse

/-- Being a Scott sentence does not depend on the universe in which competitors are taken: an
isomorphism between structures in two universes carries Scott sentences. Proof sketch: a countable
structure in one universe has an isomorphic copy in any other (transport along `Countable → ℕ`).
Proved as `ScottSentenceUniverse.statement` in `InfinitaryLogic/LowLevels.lean`. -/
def Statement.{u₁, v₁, w₁, w₂} (L : Language.{u₁, v₁}) : Prop :=
  ∀ (M : Type w₁) (M' : Type w₂) [L.Structure M] [L.Structure M'] [Countable M],
    (M ≃[L] M') → ∀ φ : L.Sentenceω, IsScottSentence φ M ↔ IsScottSentence φ M'

end ScottSentenceUniverse

end Language

end FirstOrder
