/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Targets
import AbelianPGroups.Scott.Window
import AbelianPGroups.Basic.PPrimary
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.BackForth.Defs
import Mathlib.GroupTheory.Torsion
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Group-specific Scott statements: the bridge, the definability table, the classification

All statements are targets (`def … : Prop`); this file holds nothing else. All are proved
(each docstring names the theorem): `SameAtomicTypeIff`, `Bridge` (`Scott/Bridge.lean`), the
eleven `Definability.*` (`Scott/Definability/Meaning.lean`), `UpperBound`
(`Unconditional.upperBound`, `Assembly/Main.lean`), `NoSigmaTwoTorsion`
(`Scott/LowerBound/NoSigmaTwo.lean`), `Classification`
(`classification`, `Scott/ClassificationFinal.lean`), `ReducedClassification`, `NoSigma`,
`SuccessorClasses` (`Scott/Remaining/ReducedFinal.lean`), `Realizability` and `KarpBaseTorsion`
(`Scott/Remaining/`), all with no hypothesis; and `TheoremA` (`theoremA`, `Scott/TheoremA.lean`),
whose one hypothesis, Zippin's existence theorem, is proved (`Classical.zippinA`).
Naming: each target is a bare name (`AbelianPGroups.Bridge`,
`AbelianPGroups.Definability.Phi`, ...). It is indexed from
`AbelianPGroups/Targets/Statements.lean`. The language-generic targets (T1, Miller, Montalbán,
AGHT, Alvir, ...) are in `InfinitaryLogic/Targets.lean`.

The statements are written against the interface of `namespace AbelianPGroups`, for
`(p : ℕ) (G : Type u) [AddCommGroup G]`: `ulmSubgroup p G β`
(`G_β`), `socleDim p G β` (`dim P_β`, `P_β = G_β[p]`), `ulmDim p G β`
(`u_G(β) = dim P_β / P_{β+1}`, read in the whole group), `divisibleRank p G` (`d = dim D[p]`),
`reducedLength p G` (length of the reduced part; a divisible group has length `0`),
`BFRel γ a b` (`(A, a) ≤_γ (B, b)` on groups, no `p`), `QFEquiv a b` (same integer linear
relations), and the class `IsPPrimary p G`; and `windowSeq`, `GSentence`
(`AbelianPGroups/Scott/Window.lean`).

Related results that are not separate targets:
* Isomorphism as groups and as `Language.addGroup`-structures agree:
  `FirstOrder.Language.addGroup.nonempty_lEquiv_iff`, with the data
  `addGroup.addEquivEquivLEquiv : (A ≃+ B) ≃ (A ≃[Language.addGroup] B)`
  (`InfinitaryLogic/AddGroup.lean`).
* Direct sums for `Language.addGroup.BF`: `Bridge` composed with `Targets.BFRelDirectSum`
  (`Targets/Extension.lean`), which holds the proof.
* `Targets.Terms` is the group form of the terms lemma.

Notation: `ω * γ` is the `ω·γ` of [Sc], `2 * γ` its `2γ` (ordinal products, left factor
first). Levels of classes are `Ordinal.{u}`, the universe of the groups. "Countable ordinal" is
`γ.card ≤ ℵ₀`.

References: [Sc, Sections 1-3 and 6]; [M, Sections 4-6].
-/

universe u

open scoped Ordinal Cardinal

open FirstOrder FirstOrder.Language FirstOrder.Language.ComplexityClass

namespace AbelianPGroups

/-- **Bridge, base case.** In the language `{0, -, +}`, two tuples of abelian groups have the
same atomic type iff they satisfy the same integer linear relations (`QFEquiv`, the base case
of `BFRel`). Proof: every term in
`Fin n` realizes as `∑ cᵢ • xᵢ` with `c` read off the term (independent of the group), and every
`c` is realized by a term; `t₁ = t₂` iff `t₁ - t₂ = 0`. Proved as `sameAtomicTypeIff` in
`AbelianPGroups/Scott/Bridge.lean`. -/
def SameAtomicTypeIff : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (n : ℕ) (a : Fin n → A) (b : Fin n → B),
    Language.addGroup.SameAtomicType a b ↔ QFEquiv a b

/-- **Base case of Karp for torsion groups** ([M], after Definition 5.1): for torsion
abelian groups, finitary-`Σ₁` transfer gives `≤₁`. This is the hypothesis `base` of
`KarpConverse.Statement`. Proof: a finite tuple generates a finite subgroup, killed by some
`p^N`, so its atomic type is implied by one finitary quantifier-free formula.
The statement quantifies over all infinitary `Σ₁` formulas, a stronger hypothesis than the
finitary one of [M]; the proof uses only one finitary formula, and only `B` torsion, so the
finitary form holds as well.
Proved, with no hypothesis, as `karpBaseTorsion` in `Scott/Remaining/KarpBase.lean`.
Not needed for the classification. -/
def KarpBaseTorsion : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B], IsAddTorsion A → IsAddTorsion B →
    ∀ (k : ℕ) (x : Fin k → A) (y : Fin k → B),
      (∀ φ : Language.addGroup.BoundedFormulaω Empty k, φ.IsSigma (1 : Ordinal.{u}) →
        φ.Realize default y → φ.Realize default x) → Language.addGroup.BF (1 : Ordinal.{u}) x y

/-- **Bridge.** The generic back-and-forth relation of the language
`{0, -, +}` is the group relation `BFRel`, with the same orientation: `(A, a) ≤_γ (B, b)`,
challenges in `B`, answers in `A`. It holds for all abelian groups (no `p`). Proof: induction on
`γ`; the base case is
`SameAtomicTypeIff`; the game clauses are identical; `L.BF` carries the atomic clause at every
level and `BFRel` only at `0`, which `bf_iff_of_ne_zero` and `bfRel_iff_of_ne_zero` reconcile.
Proved as `bridge` in `AbelianPGroups/Scott/Bridge.lean`. -/
def Bridge : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (γ : Ordinal.{u}) (n : ℕ) (a : Fin n → A)
    (b : Fin n → B), Language.addGroup.BF γ a b ↔ BFRel γ a b

/-! ### The definability table ([Sc, Lemmas 2.4, 2.5 and Section 3]; [M, Definition 4.1] and its
table)

Stated as existence of a formula with the given class and meaning, uniformly in all abelian groups
`H` of the universe. The formulas are Barker's (`φ_β`, `ψ_β`) and the sentences `Γ̂`, `Θ̂`, `Γ`,
`Θ` of [M, Definition 4.1]. Write
`β = ω * γ + k`. The rows hold in every abelian group ([Sc, Lemma 2.4]: "reducedness and
countability of `H` are not used"); "dimension `= ℵ₀`" is stated as `ℵ₀ ≤`, which needs no
countability. -/

namespace Definability

/-- `φ_β` defines `G_β`; it is `Π_{2γ}` if `k = 0` and `Σ_{2γ+1}` if `k ≥ 1` ([Sc, Lemma 2.4];
Barker Proposition 5.1). Stated as a **family indexed by terms**:
`φ t` says "the value of the term `t` lies in `G_β`", for a term `t` in any number `n` of
variables, so the sentences of the table can apply `φ` at any variable position inside quantifier
blocks without formula substitution.
Proved as `Definability.phi_target` in `Scott/Definability/Meaning.lean`. -/
def Phi : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k : ℕ), γ.card ≤ ℵ₀ →
    ∃ φ : ∀ {n : ℕ}, Language.addGroup.Term (Empty ⊕ Fin n) →
        Language.addGroup.BoundedFormulaω Empty n,
      (∀ (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n)), k = 0 →
        (φ t).IsPi (2 * γ)) ∧
      (∀ (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n)), k ≠ 0 →
        (φ t).IsSigma (2 * γ + 1)) ∧
      ∀ (H : Type u) [AddCommGroup H] (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n))
        (xs : Fin n → H),
        (φ t).Realize default xs ↔ t.realize (Sum.elim default xs) ∈ ulmSubgroup p H (ω * γ + k)

/-- `ψ_β` defines `P_β = G_β[p]`, with the classes of `φ_β`; a family indexed by terms, as
`Phi`.
Proved as `Definability.psi_target` in `Scott/Definability/Meaning.lean`. -/
def Psi : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k : ℕ), γ.card ≤ ℵ₀ →
    ∃ ψ : ∀ {n : ℕ}, Language.addGroup.Term (Empty ⊕ Fin n) →
        Language.addGroup.BoundedFormulaω Empty n,
      (∀ (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n)), k = 0 →
        (ψ t).IsPi (2 * γ)) ∧
      (∀ (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n)), k ≠ 0 →
        (ψ t).IsSigma (2 * γ + 1)) ∧
      ∀ (H : Type u) [AddCommGroup H] (n : ℕ) (t : Language.addGroup.Term (Empty ⊕ Fin n))
        (xs : Fin n → H),
        (ψ t).Realize default xs ↔
          t.realize (Sum.elim default xs) ∈ ulmSubgroup p H (ω * γ + k) ∧
            p • t.realize (Sum.elim default xs) = 0

/-- `Γ̂^m_β`: `dim P_β ≥ m`, class `Σ_{2γ+1}`.
Proved as `Definability.gammaHat_target` in `Scott/Definability/Meaning.lean`. -/
def GammaHat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k m : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, σ.IsSigma (2 * γ + 1) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ (m : Cardinal.{u}) ≤ socleDim p H (ω * γ + k)

/-- `Θ̂^m_β`: `u_H(β) ≥ m`, class `Σ_{2γ+2}`.
Proved as `Definability.thetaHat_target` in `Scott/Definability/Meaning.lean`. -/
def ThetaHat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k m : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, σ.IsSigma (2 * γ + 2) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ (m : Cardinal.{u}) ≤ ulmDim p H (ω * γ + k)

/-- `Γ^m_β`: `dim P_β = m`, class d-`Σ_{2γ+1}`, and `Π_{2γ+1}` when `m = 0`.
Proved as `Definability.gammaEq_target` in `Scott/Definability/Meaning.lean`. -/
def GammaEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k m : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, IsDSigma (2 * γ + 1) σ ∧ (m = 0 → σ.IsPi (2 * γ + 1)) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ socleDim p H (ω * γ + k) = m

/-- `Γ^∞_β`: `dim P_β` infinite, class `Π_{2γ+2}`.
Proved as `Definability.gammaInf_target` in `Scott/Definability/Meaning.lean`. -/
def GammaInf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, σ.IsPi (2 * γ + 2) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ ℵ₀ ≤ socleDim p H (ω * γ + k)

/-- `Θ^m_β`: `u_H(β) = m`, class d-`Σ_{2γ+2}`, and `Π_{2γ+2}` when `m = 0`.
Proved as `Definability.thetaEq_target` in `Scott/Definability/Meaning.lean`. -/
def ThetaEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k m : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, IsDSigma (2 * γ + 2) σ ∧ (m = 0 → σ.IsPi (2 * γ + 2)) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ ulmDim p H (ω * γ + k) = m

/-- `Θ^∞_β`: `u_H(β)` infinite, class `Π_{2γ+3}`.
Proved as `Definability.thetaInf_target` in `Scott/Definability/Meaning.lean`. -/
def ThetaInf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (k : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, σ.IsPi (2 * γ + 3) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔ ℵ₀ ≤ ulmDim p H (ω * γ + k)

/-- `Ax`: the axioms of abelian `p`-groups, a `Π₂` sentence ([Sc, Section 3], "The conjuncts").
Its countable models are, up to isomorphism, exactly the abelian `p`-groups: every abelian
`p`-group satisfies it, and every `addGroup`-structure satisfying it is isomorphic to one.
Proved as `Definability.axioms_target` in `Scott/Definability/Meaning.lean`. -/
def Axioms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ σ : GSentence, σ.IsPi (2 : Ordinal.{u}) ∧
    (∀ (G : Type u) [AddCommGroup G] [IsPPrimary p G], G ⊨ω σ) ∧
    ∀ (N : Type u) [Language.addGroup.Structure N], N ⊨ω σ →
      ∃ (G : Type u) (_ : AddCommGroup G), IsPPrimary p G ∧ Nonempty (N ≃[Language.addGroup] G)

/-- `Div_{γ,n}`: `G_λ` is divisible, i.e. `G_{λ+1} = G_λ`, for `λ = ω·γ + n`; class `Π_{2γ+2}`
([Sc, Section 3]).
Proved as `Definability.div_target` in `Scott/Definability/Meaning.lean`. -/
def Div : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (n : ℕ), γ.card ≤ ℵ₀ →
    ∃ σ : GSentence, σ.IsPi (2 * γ + 2) ∧
      ∀ (H : Type u) [AddCommGroup H], H ⊨ω σ ↔
        ulmSubgroup p H (ω * γ + n + 1) = ulmSubgroup p H (ω * γ + n)

/-- `Ulm_{<ω·γ}`: the Ulm invariants below `ω·γ` are the given cardinals `f β ≤ ℵ₀`; class
`Π_{2γ+1}` ([Sc, Section 3]). Countability of `H` turns `≥ ℵ₀` into `= ℵ₀`.
Proved as `Definability.ulmBelow_target` in `Scott/Definability/Meaning.lean`. -/
def UlmBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ : Ordinal.{u}) (f : Ordinal.{u} → Cardinal.{u}), γ.card ≤ ℵ₀ →
    (∀ β, f β ≤ ℵ₀) → ∃ σ : GSentence, σ.IsPi (2 * γ + 1) ∧
      ∀ (H : Type u) [AddCommGroup H] [Countable H],
        H ⊨ω σ ↔ ∀ β < ω * γ, ulmDim p H β = f β

end Definability

/-! ### The classification -/

/-- **Upper bounds** ([Sc, Theorem 3.3 and Corollary 3.4]), for `d ≥ 1`: the
explicit sentence `Φ` gives a Scott sentence of class `Π_{2γ+2}` in cases 1 and 2 of the main
theorem, d-`Σ_{2γ+2}` in case 3, and `Π_{2γ+3}` in case 4. Uses Ulm's theorem (as a hypothesis
of its proof).
Proved as `Unconditional.upperBound` in `Assembly/Main.lean` (conditional form `upperBound hU` in
`Scott/UpperBound.lean`). -/
def UpperBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    ∀ (γ : Ordinal.{u}) (n : ℕ), reducedLength p G = ω * γ + n → divisibleRank p G ≠ 0 →
      ((∀ i, windowSeq p G γ n i < ℵ₀) →
        Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G γ n k → (∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) →
        (∀ j < k, windowSeq p G γ n j = 0) →
        Language.addGroup.HasScottSentenceIn (pi (2 * γ + 2)) G) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G γ n k → (∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) →
        (∃ j < k, windowSeq p G γ n j ≠ 0) →
        Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 2)) G) ∧
      (∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i → ℵ₀ ≤ windowSeq p G γ n j →
        Language.addGroup.HasScottSentenceIn (pi (2 * γ + 3)) G)

/-- **No `Σ₂` Scott sentence for an infinite torsion group** ([Div, Lemma 2.2]; the group case of
AGHT Theorem 5.1, `NoSigmaTwo`). Needed by the classification at `γ = 0`: for `d ≥ 1`, cases 1
and 2 with `γ = 0` (e.g. `Z(p^∞)^(d)`, `Z(p^∞) ⊕ Z_{p²}`, `Z(p^∞)^(ℵ₀)`) need "no d-`Σ₁` Scott
sentence", and d-`Σ₁ ⊆ Σ₂` (`IsDSigma.inClass_of_lt`); `TheoremA` covers only `γ ≠ 0`.
Proof ([Div, Lemma 2.2]; no saturation): a `Σ₂` sentence true in `G` holds in a finite
subgroup. By the witness invariant of (T1) (`Transfer.Statement`), a `Σ₂`
sentence true in `G` has a witness tuple `ā` and a level `β ≤ 1` such that it holds in every
`(M, c)` with `(G, ā) ≤_β (M, c)`; and `(G, ā) ≤₁ (⟨ā⟩, ā)` (the identity answers each
challenge), where `⟨ā⟩` is finite (finitely generated and torsion). So the sentence holds in a
finite group, not isomorphic to the infinite `G`.
Proved as `noSigmaTwoTorsion` in `Scott/LowerBound/NoSigmaTwo.lean`. -/
def NoSigmaTwoTorsion : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Countable G] [Infinite G], IsAddTorsion G →
    ¬Language.addGroup.HasScottSentenceIn (sigma (2 : Ordinal.{u})) G

/-- **Theorem A** ([Sc, Theorem 5.1]): for `γ ≥ 1`, a countable abelian
`p`-group with `d ≥ 1` whose reduced part has length at least `ω·γ` has no d-`Σ_{2γ+1}` Scott
sentence. Proof: a chain of reduced groups and Alvir's chain theorem.
Proved from `Targets.ZippinA` at every prime as `theoremA hZA` in `Scott/TheoremA.lean` (with
`Scott/TheoremA/{Theta,Split,Chain}.lean`); that hypothesis is proved
(`Classical.zippinA`), so `theoremA fun _ _ => Classical.zippinA : TheoremA` has no hypothesis. -/
def TheoremA : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    ∀ γ : Ordinal.{u}, γ ≠ 0 → divisibleRank p G ≠ 0 → ω * γ ≤ reducedLength p G →
      ¬Language.addGroup.HasScottSentenceIn (dSigma (2 * γ + 1)) G

/-- **Main theorem** ([Sc, Theorem 1.2]), `d ≥ 1`. **Scope:** countable abelian
`p`-groups with a nonzero divisible part (the hypothesis `divisibleRank p G ≠ 0` is inside the
statement); finite, bounded and all other reduced groups are not covered here but by
`ReducedClassification` (the main theorem of [M], the column `d = 0`). Let the reduced part have
length `ω·γ + n` and window sequence `a = (a₀, …, aₙ)`. Then:
1. no `aᵢ` infinite: Scott complexity `Π_{2γ+2}`;
2. exactly one `a_k` infinite and `aⱼ = 0` for all `j < k`: `Π_{2γ+2}`;
3. exactly one `a_k` infinite and some `aⱼ ≠ 0`, `j < k`: d-`Σ_{2γ+2}`;
4. two or more infinite: `Π_{2γ+3}`.
"Infinite" is `ℵ₀ ≤ aᵢ` (for countable `G`, `aᵢ = ℵ₀`). The four cases are exhaustive.
Proved, with no hypothesis, as `classification` in `Scott/ClassificationFinal.lean`:
`classification_of_zippinA_row4` (`Scott/ClassificationAssembled.lean`) with row 4 at `γ ≠ 0`
(`classification_case4_succ`, `Scott/RowFour/Main.lean`) and `Classical.zippinA`. By rows: the
slice `γ = 0` (`classification_zero'`); rows 1 and 2 (`classification_case1_of_zippinA`,
`classification_case2_of_zippinA`), row 3 (`classification_case3`,
`Scott/LowerBound/RowThree.lean`) and row 4 (`classification_case4_succ`) at `γ ≠ 0`, each from
`ZippinA`. -/
def Classification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    ∀ (γ : Ordinal.{u}) (n : ℕ), reducedLength p G = ω * γ + n → divisibleRank p G ≠ 0 →
      ((∀ i, windowSeq p G γ n i < ℵ₀) →
        Language.addGroup.IsScottComplexity G (pi (2 * γ + 2))) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G γ n k → (∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) →
        (∀ j < k, windowSeq p G γ n j = 0) →
        Language.addGroup.IsScottComplexity G (pi (2 * γ + 2))) ∧
      (∀ k, ℵ₀ ≤ windowSeq p G γ n k → (∀ i, i ≠ k → windowSeq p G γ n i < ℵ₀) →
        (∃ j < k, windowSeq p G γ n j ≠ 0) →
        Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2))) ∧
      (∀ i j, i ≠ j → ℵ₀ ≤ windowSeq p G γ n i → ℵ₀ ≤ windowSeq p G γ n j →
        Language.addGroup.IsScottComplexity G (pi (2 * γ + 3)))

/-- **The reduced case** ([M]; the column `d = 0` of the table of [Sc]): a
countable reduced abelian `p`-group of length `ω·γ + n` has Scott complexity
1. `Π_{2γ+1}` if `n = 0` (this includes the trivial group: `Π₁`);
2. (a) d-`Σ_{2γ+1}` if `n ≥ 1` and `dim P_{ω·γ}` is finite;
   (b) `Π_{2γ+2}` if exactly one window invariant `u(ω·γ+k)`, `k < n`, is infinite and
       `u(ω·γ+j) = 0` for all `j < k`;
   (c) d-`Σ_{2γ+2}` if exactly one is infinite and some `u(ω·γ+j) ≠ 0`, `j < k`;
   (d) `Π_{2γ+3}` if two are infinite.
It is the main theorem of [M], here as the `d = 0` half of the full classification.
Proved, with no hypothesis, as `reducedClassification` in `Scott/Remaining/ReducedFinal.lean`:
`reducedClassification_of` (`Scott/Remaining/Reduced.lean`) with its two chain lower
bounds `redCase2bZero` and `redCase2d` (`Scott/Remaining/ChainCase2b.lean`, `ChainCase2d.lean`). -/
def ReducedClassification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    divisibleRank p G = 0 →
    ∀ (γ : Ordinal.{u}) (n : ℕ), reducedLength p G = ω * γ + n →
      (n = 0 → Language.addGroup.IsScottComplexity G (pi (2 * γ + 1))) ∧
      (n ≠ 0 → socleDim p G (ω * γ) < ℵ₀ →
        Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 1))) ∧
      (∀ k < n, ℵ₀ ≤ ulmDim p G (ω * γ + k) →
        (∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀) →
        (∀ j < k, ulmDim p G (ω * γ + j) = 0) →
        Language.addGroup.IsScottComplexity G (pi (2 * γ + 2))) ∧
      (∀ k < n, ℵ₀ ≤ ulmDim p G (ω * γ + k) →
        (∀ i < n, i ≠ k → ulmDim p G (ω * γ + i) < ℵ₀) →
        (∃ j < k, ulmDim p G (ω * γ + j) ≠ 0) →
        Language.addGroup.IsScottComplexity G (dSigma (2 * γ + 2))) ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < n → ℵ₀ ≤ ulmDim p G (ω * γ + k₁) →
        ℵ₀ ≤ ulmDim p G (ω * γ + k₂) →
        Language.addGroup.IsScottComplexity G (pi (2 * γ + 3)))

/-- **Corollary** ([Sc, Corollary 1.3], first part): no countable abelian
`p`-group has Scott complexity `Σ_η`, for any `η`.
Proved, with no hypothesis, as `noSigma` in `Scott/Remaining/ReducedFinal.lean`, from
`noSigma_of_classification` (`Scott/Classification.lean`) with `classification` and
`reducedClassification`. -/
def NoSigma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    ∀ η : Ordinal.{u}, ¬Language.addGroup.IsScottComplexity G (sigma η)

/-- **Corollary**, second part: every Scott complexity of a countable abelian `p`-group is
`Π_{β+1}` or d-`Σ_{β+1}` (a successor level).
Proved, with no hypothesis, as `successorClasses` in `Scott/Remaining/ReducedFinal.lean`, from
`successorClasses_of_classification` (`Scott/Classification.lean`) with `classification` and
`reducedClassification`. -/
def SuccessorClasses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Countable G] [IsPPrimary p G],
    ∀ c : ComplexityClass.{u}, Language.addGroup.IsScottComplexity G c →
      ∃ β : Ordinal.{u}, c = pi (β + 1) ∨ c = dSigma (β + 1)

/-- **Corollary**, third part ([M], answer to Question 6.5): every `Π_{β+1}` and every
d-`Σ_{β+1}`, `β` countable, is the Scott complexity of a countable reduced abelian `p`-group; so
a divisible part gives no new class.
Proved, with no hypothesis, as `realizability` in `Scott/Remaining/Realizability.lean`. -/
def Realizability : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (β : Ordinal.{u}), β.card ≤ ℵ₀ →
    (∃ (G : Type u) (_ : AddCommGroup G) (_ : Countable G), IsPPrimary p G ∧
      divisibleRank p G = 0 ∧ Language.addGroup.IsScottComplexity G (pi (β + 1))) ∧
    (∃ (G : Type u) (_ : AddCommGroup G) (_ : Countable G), IsPPrimary p G ∧
      divisibleRank p G = 0 ∧ Language.addGroup.IsScottComplexity G (dSigma (β + 1)))

end AbelianPGroups
