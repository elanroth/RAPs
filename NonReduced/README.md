# Countable abelian `p`-groups with a divisible part, in Lean 4

A Lean 4 / Mathlib formalization of the back-and-forth relations `(A, ā) ≤_γ (B, b̄)` and of
the Scott complexity of countable abelian `p`-groups that are **not assumed reduced**. It extends
the reduced case, formalized in the main library `RAPs` of this repository, to groups
with a nonzero divisible part. It is work in progress, offered here for reading; it is not yet
part of the main library.

The folder holds two Lake libraries: `AbelianPGroups`, about abelian `p`-groups, and
`InfinitaryLogic`, a generic library for `L_{ω₁ω}`. They are self-contained: they import only
Mathlib, not `RAPs` or [UlmsTheorem](https://github.com/elanroth/UlmsTheorem), and carry their
own versions of the definitions (heights, Ulm invariants, the relations `≤_γ`), set up for groups
with a divisible part. All names below are in the namespace `AbelianPGroups` unless they are in
`InfinitaryLogic/`, where they are in `FirstOrder.Language`.

## The results

### Notation

For an abelian `p`-group `G`, write `G_β = p^β G` (with `G_0 = G`, `G_{β+1} = pG_β` and
intersections at limits), `D` for the divisible part (the largest subgroup with `pD = D`, equal to
`⋂_β G_β`), `d_G = dim D[p]` for the divisible rank, `λ_G` for the length of the reduced part
(the least `β` with `G_β = G_{β+1}`), `P_β = G_β[p]`, `u_G(β) = dim P_β / P_{β+1}` for the Ulm
invariants, and `h(x)` for the height of `x`, an ordinal or `∞`, with `h(x) = ∞` exactly when
`x ∈ D`. All of these are read in the whole group `G`, not in a reduced summand. For a subgroup
`E ≤ G`, the room `R_β(G, E) = P_β / (E ∩ P_β)`, the Hill invariant
`dim P_β / (P_β ∩ (E + G_{β+1}))` and the jump space `S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`
are as in the `RAPs` README. Dimensions are cardinals.

The relation `(A, ā) ≤_γ (B, b̄)` is the one of the `RAPs` library: `≤_0` means that the tuples
satisfy the same quantifier-free formulas, and for `γ > 0`, `(A, ā) ≤_γ (B, b̄)` if for every
`γ' < γ` and every tuple `d̄` in `B` there is a tuple `c̄` in `A` with `(B, b̄ d̄) ≤_γ' (A, ā c̄)`.
In Lean it is `BFRel γ a b`
([`AbelianPGroups/BackForth/Defs.lean`](AbelianPGroups/BackForth/Defs.lean)), defined directly on
abelian groups.

### Theorem W: the relations with parameters ([BF] Theorem 1.1)

> **Theorem.** Let `A`, `B` be countable abelian `p`-groups, not assumed reduced, `ā`, `b̄` tuples
> of the same length, `g` the map `b_i ↦ a_i`, `α < ω₁` and `θ = ωα`.
>
> 1. `(A, ā) ≤_{2α+1} (B, b̄)` if and only if
>    (a) `g` extends to an isomorphism `⟨b̄⟩ → ⟨ā⟩`;
>    (b*) `dim P^A_β = dim P^B_β` for every `β < θ`;
>    (c) `u_B(β) = u_A(β)` for every `β < θ`;
>    (d) `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for every `β ∈ [θ, θ + ω)`;
>    (e) for every `b ∈ ⟨b̄⟩` and `a = g(b)`: `h(b) = h(a) < θ`, or `h(b) ≥ θ` and
>    `h(a) ≥ min(h(b), θ + ω)`.
> 2. `(A, ā) ≤_{2α+2} (B, b̄)` if and only if (a), (b*) and (c) hold as above, together with
>    (d) for every `β ∈ [θ, θ + ω)`, the Hill invariant of `⟨b̄⟩` in `B` is at most that of `⟨ā⟩`
>    in `A`, and `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)`;
>    (e) for every `b ∈ ⟨b̄⟩` and `a = g(b)`: `h(b) = h(a) < θ + ω`, or `h(b), h(a) ≥ θ + ω`.
> 3. For `α` a limit ordinal or zero, `(A, ā) ≤_α (B, b̄)` if and only if (a), (b*) and (c) hold,
>    and for every `b ∈ ⟨b̄⟩` and `a = g(b)`: `h(b) = h(a) < θ`, or `h(b), h(a) ≥ θ`.

Compared with the reduced theorem in `RAPs`, the length clause (b) is replaced by the socle
clause (b*), heights may be `∞`, and the room clause of part 2 is stated as an equality. In Lean
([`AbelianPGroups/Assembly/Main.lean`](AbelianPGroups/Assembly/Main.lean)):

```lean
theorem theoremW : TheoremW.Statement p   -- = TheoremW.OddPart p ∧ TheoremW.EvenPart p ∧ TheoremW.LimitPart p
```

where, for instance, `TheoremW.OddPart p` says: for all countable `A B : Type u` with
`[IsPPrimary p A] [IsPPrimary p B]`, every `α < ω₁` and all tuples `a : Fin n → A`,
`b : Fin n → B`, `BFRel (2 * α + 1) a b ↔ OddClauses p α a b`. The statements are in
[`AbelianPGroups/Targets/TheoremW.lean`](AbelianPGroups/Targets/TheoremW.lean), and the clauses
are the structures `OddClauses`, `EvenClauses`, `LimitClauses` in
[`AbelianPGroups/Characterization/Clauses.lean`](AbelianPGroups/Characterization/Clauses.lean),
one field per clause (`a_iso`, `bstar_socle`, `c_ulm`, `d_room`, `d_hill`, `d_height`,
`e_height`). The kernel term of 1(d) is `tupleJumpKerDim`, defined from the tuples so that it
makes sense before one knows that `g` respects heights; it is `dim ker ḡ_β` whenever the jump map
is defined. The parts are also proved separately (`TheoremW.oddPart`, `TheoremW.evenPart`,
`TheoremW.limitPart`, and the sufficiency halves `TheoremW.oddSufficiency`, …).

On reduced groups, given the other clauses, (b*) is equivalent to the length clause of the
reduced theorem (`restrictBstarOdd`, `restrictBstarEven`, `restrictBstarLimit`), and the reduced
theorem of [M] is recovered from Theorem W as `m52Odd`, `m52Even`, `m52Limit`.

### Theorem C: the relations without parameters ([Sc] Theorem 8.1)

With empty tuples the clauses of Theorem W become conditions on the invariants alone. For `A`, `B`
countable abelian `p`-groups, `α < ω₁` and `θ = ωα`:

1. `A ≤_{2α+1} B` iff `u_A(β) = u_B(β)` and `dim P^A_β = dim P^B_β` for every `β < θ`, and
   `dim P^B_β ≤ dim P^A_β` for every `β ∈ [θ, θ + ω)`;
2. `A ≤_{2α+2} B` iff the same holds below `θ`, and `u_B(β) ≤ u_A(β)` and
   `dim P^B_β = dim P^A_β` for every `β ∈ [θ, θ + ω)`;
3. for `α` a limit ordinal, `A ≤_α B` iff `u_A(β) = u_B(β)` and `dim P^A_β = dim P^B_β` for every
   `β < θ`.

This is `theoremC : TheoremC.Statement p` in `Assembly/Main.lean`, derived from Theorem W
(`Assembly.cFromW`); the clauses are `COddClauses`, `CEvenClauses`, `CBase` in
`Characterization/Clauses.lean`. Given the Ulm clause below `θ`, the socle clause below `θ` is
equivalent to "if `λ_B < θ` then `d_A = d_B`" (`Unconditional.socleClause_iff`), and to "if
`λ_B < θ` then `A ≅ B`" (`TheoremC.socleClause_iff_nonempty_addEquiv`,
[`Characterization/ClauseC.lean`](AbelianPGroups/Characterization/ClauseC.lean)).

### Scott complexity

A Scott sentence for a countable group `G` is a sentence of `L_{ω₁ω}` in the language
`{0, -, +}` whose countable models are exactly the copies of `G`; competitors are arbitrary
countable structures in that language, so the sentence must itself say that its models are
groups. `G` has Scott complexity `c`, one of `Σ_η`, `Π_η`, d-`Σ_η`, if it has a Scott sentence
in `c` and `c` lies below every class in which it has one (`IsScottComplexity`,
[`InfinitaryLogic/Scott.lean`](InfinitaryLogic/Scott.lean)).

If `λ_G = ωγ + n` with `n < ω`, the **window sequence** of `G` is `(a_0, …, a_n)` with
`a_j = u_G(ωγ + j)` for `j < n` and `a_n = d_G` (`windowSeq`,
[`AbelianPGroups/Scott/Window.lean`](AbelianPGroups/Scott/Window.lean)).

> **Theorem** ([Sc] Theorem 1.2). Let `G` be a countable abelian `p`-group with `d_G ≠ 0` and
> `λ_G = ωγ + n`. Then the Scott complexity of `G` is
>
> 1. `Π_{2γ+2}` if no `a_i` is infinite;
> 2. `Π_{2γ+2}` if exactly one `a_k` is infinite and `a_j = 0` for every `j < k`;
> 3. d-`Σ_{2γ+2}` if exactly one `a_k` is infinite and `a_j ≠ 0` for some `j < k`;
> 4. `Π_{2γ+3}` if two or more `a_i` are infinite.

This is `classification`
([`AbelianPGroups/Scott/ClassificationFinal.lean`](AbelianPGroups/Scott/ClassificationFinal.lean)).
Its scope is the groups with a **nonzero divisible part**: `divisibleRank p G ≠ 0` is a hypothesis
inside the statement `Classification`. The reduced groups (`d_G = 0`) are covered by
`reducedClassification`
([`AbelianPGroups/Scott/Remaining/ReducedFinal.lean`](AbelianPGroups/Scott/Remaining/ReducedFinal.lean)),
which proves the classification of [M] for a countable reduced group of length `ωγ + n`: Scott
complexity `Π_{2γ+1}` if `n = 0`; d-`Σ_{2γ+1}` if `n ≥ 1` and `dim P_{ωγ}` is finite; and, reading
the window as `(u(ωγ), …, u(ωγ + n − 1))` without the divisible rank, `Π_{2γ+2}`, d-`Σ_{2γ+2}`
and `Π_{2γ+3}` under the hypotheses of parts 2, 3 and 4 above. Both statements are in
[`AbelianPGroups/Targets/Scott.lean`](AbelianPGroups/Targets/Scott.lean).

From the two classifications:

- `noSigma`: no countable abelian `p`-group has Scott complexity `Σ_η`, for any `η`;
- `successorClasses`: every Scott complexity of a countable abelian `p`-group is `Π_{β+1}` or
  d-`Σ_{β+1}` for some `β`;
- `realizability`: for every countable `β`, both `Π_{β+1}` and d-`Σ_{β+1}` are the Scott
  complexity of some countable reduced abelian `p`-group, so a divisible part gives no new class
  ([Sc] Corollary 1.3).

The main lower bound for groups with a divisible part is `theoremA_unconditional` ([Sc]
Theorem 5.1): if `γ ≥ 1`, `d_G ≠ 0` and `λ_G ≥ ωγ`, then `G` has no d-`Σ_{2γ+1}` Scott
sentence.

### Where to find them

| Result | Lean theorem | File |
|---|---|---|
| Theorem W | `theoremW` | [`AbelianPGroups/Assembly/Main.lean`](AbelianPGroups/Assembly/Main.lean) |
| Theorem C | `theoremC` | [`AbelianPGroups/Assembly/Main.lean`](AbelianPGroups/Assembly/Main.lean) |
| the reduced theorem of [M], from Theorem W | `m52Odd`, `m52Even`, `m52Limit` | [`AbelianPGroups/Assembly/Main.lean`](AbelianPGroups/Assembly/Main.lean) |
| classification, `d_G ≠ 0` | `classification` | [`AbelianPGroups/Scott/ClassificationFinal.lean`](AbelianPGroups/Scott/ClassificationFinal.lean) |
| classification, `d_G = 0` | `reducedClassification` | [`AbelianPGroups/Scott/Remaining/ReducedFinal.lean`](AbelianPGroups/Scott/Remaining/ReducedFinal.lean) |
| no d-`Σ_{2γ+1}` Scott sentence | `theoremA_unconditional` | [`AbelianPGroups/Scott/ClassificationFinal.lean`](AbelianPGroups/Scott/ClassificationFinal.lean) |
| no `Σ_η` complexity | `noSigma` | [`AbelianPGroups/Scott/Remaining/ReducedFinal.lean`](AbelianPGroups/Scott/Remaining/ReducedFinal.lean) |
| only successor classes | `successorClasses` | [`AbelianPGroups/Scott/Remaining/ReducedFinal.lean`](AbelianPGroups/Scott/Remaining/ReducedFinal.lean) |
| every successor class occurs | `realizability` | [`AbelianPGroups/Scott/Remaining/Realizability.lean`](AbelianPGroups/Scott/Remaining/Realizability.lean) |

Each statement is first written as a `def … : Prop` in `AbelianPGroups/Targets/` (or
`InfinitaryLogic/Targets.lean`), and the theorem proving it has exactly that type, with no
hypothesis beyond its own parameters (`p` with `[Fact p.Prime]`, or the language `L`). In the
statements about groups, the groups and the ordinals live in one universe `u`, and "countable
ordinal" is `α < ω₁`.

## The classical theorems proved here

The proofs use several published theorems about countable `p`-groups. They are proved in the
library, not assumed.

| Statement | Theorem | File | Source |
|---|---|---|---|
| Ulm's theorem: countable reduced `p`-groups are isomorphic iff their Ulm invariants agree | `Classical.ulm` | [`Classical/Ulm.lean`](AbelianPGroups/Classical/Ulm.lean) | [U]; [K] Theorem 14 |
| In a countable reduced `p`-group, a height-preserving isomorphism between finite subgroups extends to an automorphism | `Classical.kaplanskyEx38` | [`Classical/Kaplansky.lean`](AbelianPGroups/Classical/Kaplansky.lean) | [K] Exercise 38 |
| Zippin's existence theorem: every countable length `l` and function `f` satisfying the necessary conditions are the length and Ulm invariants of a countable reduced `p`-group | `Classical.zippinA` | [`Classical/ZippinAProof.lean`](AbelianPGroups/Classical/ZippinAProof.lean) | [Zippin] §9; [F] Ch. 11, Theorem 1.9 |
| The necessity half: if `β + ω ≤ λ_G`, infinitely many `u_G(β + j)` are nonzero | `Classical.zippinB` | [`Classical/Zippin.lean`](AbelianPGroups/Classical/Zippin.lean) | Zippin's theorem, as stated in [M] |
| For countable reduced `A`, `B`: extension of a height-preserving isomorphism `F → E`, `F ≤ B` finite, with Hill invariants of `F` at most those of `E`, to a height-preserving embedding `B → A` | `Classical.fuchsLemma39` | [`Classical/Fuchs.lean`](AbelianPGroups/Classical/Fuchs.lean) | [F] Ch. 11, Lemma 4.5 |
| Prüfer's theorem, countable bounded case: a countable group with `p^n G = 0` is a direct sum of cyclic groups `ℤ/p^k`, `1 ≤ k ≤ n` | `Classical.pruferBounded` | [`Classical/PruferBounded.lean`](AbelianPGroups/Classical/PruferBounded.lean) | [F] Ch. 3, Theorem 5.2 |
| Rado's theorem: finitely many subsets `L_j` of an `𝔽_p`-space have linearly independent representatives iff `dim span ⋃_{j ∈ J} L_j` is at least the number of elements of `J`, for every `J` | `Classical.rado` | [`Classical/RadoTarget.lean`](AbelianPGroups/Classical/RadoTarget.lean) | Rado's theorem, as used in [M] |

Paths in this table are relative to `AbelianPGroups/`. The statements are in
[`AbelianPGroups/Targets/Classical.lean`](AbelianPGroups/Targets/Classical.lean) and
[`AbelianPGroups/Targets/Existence.lean`](AbelianPGroups/Targets/Existence.lean).

## The generic infinitary-logic library

`InfinitaryLogic/` builds `L_{ω₁ω}` on top of Mathlib's first-order logic: formulas with countable
conjunctions, the classes `Σ_η`, `Π_η`, d-`Σ_η`, the back-and-forth relations `L.BF γ` in any
language, Scott sentences and Scott complexity. It does not import `AbelianPGroups`. Its main
theorems, all in the namespace `FirstOrder.Language`:

| Statement | Theorem | File | Source |
|---|---|---|---|
| If `(M, ā) ≤_γ (N, b̄)`, every `Σ_γ` formula true of `b̄` is true of `ā`, and every `Π_γ` formula true of `ā` is true of `b̄` | `Transfer.statement`, and the witness form `TransferWitness.statement` | [`Transfer.lean`](InfinitaryLogic/Transfer.lean) | Ash–Knight, Proposition 15.1 (1 ⇒ 2) |
| Karp's theorem, converse: for countable structures, if the converse holds at level `1`, then `Σ_γ` transfer gives `≤_γ` for every `γ ≥ 1` | `KarpConverse.statement` | [`Karp.lean`](InfinitaryLogic/Karp.lean) | Ash–Knight, Proposition 15.1 (2 ⇒ 1) |
| Every formula of the closure class `Σ_η` or `Π_η` is equivalent to one in normal form | `NormalForm.statement` | [`NormalForm.lean`](InfinitaryLogic/NormalForm.lean) | Ash–Knight §6.4 |
| A `Σ_λ` Scott sentence, `λ` a limit, can be replaced by a `Σ_β` one for some `β < λ` | `NoSigmaLimit.statement` | [`NormalForm.lean`](InfinitaryLogic/NormalForm.lean) | AGHT, proof of Theorem 2.5 |
| Scott's theorem: in a countable language every countable structure has a Scott sentence | `ScottExistence.statement` | [`ScottExistence.lean`](InfinitaryLogic/ScottExistence.lean) | D. Scott |
| Montalbán's theorem: if `M` has a `Π_{η+1}` Scott sentence, every automorphism orbit of a tuple is definable by a `Σ_η` formula without parameters | `Montalban.statement` | [`MontalbanProof.lean`](InfinitaryLogic/MontalbanProof.lean) | Montalbán; AGHT Theorem 1.2 |
| Miller's theorem: a `Π_{η+1}` and a `Σ_{η+1}` Scott sentence give a d-`Σ_η` one | `Miller.statement` | [`MontalbanProof.lean`](InfinitaryLogic/MontalbanProof.lean) | A. Miller; AGHT Theorem 2.5 |
| No countable structure has a `Σ_1` Scott sentence | `NoSigmaOne.statement` | [`LowLevels.lean`](InfinitaryLogic/LowLevels.lean) | A. Miller; AGHT |
| A countable structure with a `Σ_2` Scott sentence is finite and has a d-`Σ_1` one | `NoSigmaTwo.statement` | [`LowLevels.lean`](InfinitaryLogic/LowLevels.lean) | AGHT Theorem 5.1 |
| Alvir's chain theorem: if a countable `M` is the union of a chain of `Σ_η`-elementary substructures, none isomorphic to `M`, then `M` has no d-`Σ_{η+1}` Scott sentence | `AlvirChain.statement` | [`Alvir.lean`](InfinitaryLogic/Alvir.lean) | [ACM26] Theorem 4.1 |

The theorems of Scott, Montalbán and Miller and the two low-level results assume a countable
language. The statements are in [`InfinitaryLogic/Targets.lean`](InfinitaryLogic/Targets.lean).

The link with the groups is in `AbelianPGroups/Scott/`:

| Statement | Theorem | File | Source |
|---|---|---|---|
| On abelian groups, `L.BF γ` in the language `{0, -, +}` is `BFRel γ` | `bridge` | [`Scott/Bridge.lean`](AbelianPGroups/Scott/Bridge.lean) | |
| `L_{ω₁ω}` formulas of known class defining `G_β` and `P_β`, and sentences saying `dim P_β ≥ m`, `= m`, infinite, `u_G(β) ≥ m`, `= m`, infinite, the axioms of abelian `p`-groups, and others | `Definability.phi_target`, `Definability.psi_target`, … | [`Scott/Definability/Meaning.lean`](AbelianPGroups/Scott/Definability/Meaning.lean) | [Sc] Lemmas 2.4, 2.5; Barker |
| The upper bounds of the classification, by explicit Scott sentences | `Unconditional.upperBound` | [`Assembly/Main.lean`](AbelianPGroups/Assembly/Main.lean) | [Sc] Theorem 3.3, Corollary 3.4 |
| An infinite countable torsion abelian group has no `Σ_2` Scott sentence | `noSigmaTwoTorsion` | [`Scott/LowerBound/NoSigmaTwo.lean`](AbelianPGroups/Scott/LowerBound/NoSigmaTwo.lean) | [Div] Lemma 2.2 |
| For torsion abelian groups, `Σ_1` transfer gives `≤_1` (the hypothesis of Karp's converse) | `karpBaseTorsion` | [`Scott/Remaining/KarpBase.lean`](AbelianPGroups/Scott/Remaining/KarpBase.lean) | [M] |

Paths in this table are relative to `AbelianPGroups/`.

## Key definitions

| Lean name | Meaning | Why defined this way |
|---|---|---|
| `IsPPrimary p G` | every element of `G` is killed by a power of `p` | no reducedness, countability or finiteness; every statement also takes `[Fact p.Prime]`, since for `p = 0` the class holds for every group |
| `ulmSubgroup p G β` | `G_β = p^β G` | Mathlib's ordinal approximants of the greatest fixed point of `H ↦ pH`, starting from `G`, so the successor and limit steps come for free |
| `divisiblePart p G` | `D`, the largest `H` with `pH = H` | the greatest fixed point of the same map; it equals `⋂_β G_β`, with no reducedness assumed |
| `reducedLength p G` | `λ_G`, the least `β` with `G_β = G_{β+1}` | the length of the reduced part without choosing a complement of `D`; it is `0` for a divisible group |
| `ulmHeight p G x` | `h(x)`, in `WithTop Ordinal` | `⊤ = ∞` exactly on `D`, so there is no junk value; the group is an explicit argument, so the height in `G` and the height in a subgroup are visibly different |
| `fpDim p A B` | `dim_{𝔽_p} A / ((A ∩ B) + pA)`, a cardinal | one total function for every invariant; it equals `dim A/(A ∩ B)` when `pA ≤ B` |
| `socleDim`, `ulmDim`, `divisibleRank` | `dim P_β`, `u_G(β)`, `d_G` | all through `fpDim`, as cardinals: never subtracted and never cast to `ℕ` |
| `roomDim`, `hillDim`, `tupleJumpKerDim` | the room, the Hill invariant, and the kernel term of 1(d) | through `fpDim`; the kernel term is defined from the tuples, with no hypothesis on heights |
| `QFEquiv a b` | the tuples satisfy the same integer linear relations | this is `≤_0` and clause (a): `b_i ↦ a_i` extends to an isomorphism `⟨b̄⟩ → ⟨ā⟩` |
| `BFRel γ a b` | `(A, ā) ≤_γ (B, b̄)` | defined on abelian groups by well-founded recursion on `γ`; challenges in `B` (right), answers in `A` (left), the groups swapped at each step, so `Σ_γ` truth passes from right to left; no `p` |
| `windowSeq p G γ n` | the window sequence `(a_0, …, a_n)` | the divisible rank enters as the last entry, after the Ulm invariants of the window |
| `BoundedFormulaω` | formulas of `L_{ω₁ω}` | Mathlib's `BoundedFormula` with one more constructor, a conjunction indexed by `ℕ`; terms, structures and bound variables are Mathlib's |
| `InClass`, `IsSigma`, `IsPi`, `IsDSigma` | the classes `Σ_η`, `Π_η`, d-`Σ_η` | closure classes, convenient for induction; they agree with the normal-form classes up to equivalence (`NormalForm.statement`) |
| `L.BF γ` | `(M, ā) ≤_γ (N, b̄)` in any language | same orientation as `BFRel`, with which it agrees on groups (`bridge`) |
| `IsScottSentence`, `ComplexityClass`, `HasScottSentenceIn`, `IsScottComplexity` | Scott sentences and Scott complexity | competitors are all countable structures of the language, not only groups; `ComplexityClass` carries the order of the hierarchy |

## Layout

| Path | Contents |
|---|---|
| [`InfinitaryLogic/`](InfinitaryLogic) | `L_{ω₁ω}`: syntax, semantics, the hierarchy, back-and-forth in any language, transfer, Karp, normal form, Scott sentences, the theorems of Scott, Montalbán and Miller, Alvir's chain theorem; in `Wider/`, the relations for pure sets, linear orders, equivalence structures and finite structures, the one-element game, and how the relations depend on the language |
| [`AbelianPGroups/Basic/`](AbelianPGroups/Basic), [`Filtration/`](AbelianPGroups/Filtration), [`Dimension/`](AbelianPGroups/Dimension), [`Invariants/`](AbelianPGroups/Invariants) | `p`-groups; `G_β`, the divisible part, the reduced length, heights; `fpDim`; socles, Ulm invariants, divisible rank, rooms, Hill invariants, jump spaces, and the invariants of direct sums of cyclic groups |
| [`AbelianPGroups/Structure/`](AbelianPGroups/Structure) | the splitting `G = D ⊕ R`, the invariants of `G` and of `R`, divisible `p`-groups |
| [`AbelianPGroups/Tuples/`](AbelianPGroups/Tuples), [`BackForth/`](AbelianPGroups/BackForth) | tuples and their spans, `QFEquiv`, `BFRel` and its general lemmas (direct sums, how heights and dimensions pass along the game) |
| [`AbelianPGroups/Characterization/`](AbelianPGroups/Characterization) | the clauses of Theorems W and C as structures, and their relation to the reduced theorem |
| [`AbelianPGroups/Classical/`](AbelianPGroups/Classical) | the classical theorems listed above |
| [`AbelianPGroups/Extension/`](AbelianPGroups/Extension), [`LemmaM/`](AbelianPGroups/LemmaM) | extending height-preserving maps in groups with a divisible part; absorption by an infinite socle ([Sc] Lemma 6.2) |
| [`AbelianPGroups/Necessity/`](AbelianPGroups/Necessity), [`Sufficiency/`](AbelianPGroups/Sufficiency) | the two directions of Theorem W |
| [`AbelianPGroups/Assembly/`](AbelianPGroups/Assembly) | Theorems W and C and the reduced theorem, put together from the pieces |
| [`AbelianPGroups/Scott/`](AbelianPGroups/Scott) | Scott complexity of the groups: the bridge to `InfinitaryLogic`, definability, upper bounds, lower bounds, Theorem A, the two classifications and their corollaries |
| [`AbelianPGroups/Examples/`](AbelianPGroups/Examples) | concrete groups, and cross-checks of Theorem W at low levels against explicit games |
| [`AbelianPGroups/Applications/`](AbelianPGroups/Applications), [`Next/`](AbelianPGroups/Next) | further consequences: the symmetric form of Theorem C, an isomorphism from a high enough relation when one group has small reduced length, redundancy of (b*) in part 2 of Theorem W, the relations on torsion groups prime by prime, and others |
| [`AbelianPGroups/Wider/`](AbelianPGroups/Wider) | Theorems W and C for elementary abelian `p`-groups, and a vector-space form of the odd clause |
| [`AbelianPGroups/ForMathlib/`](AbelianPGroups/ForMathlib) | general facts about cardinals, ordinals, orders, divisible groups and extensions of homomorphisms |
| [`AbelianPGroups/Targets/`](AbelianPGroups/Targets) | every statement as a `def … : Prop`, indexed in `Targets/Statements.lean` |
| [`AbelianPGroups/All.lean`](AbelianPGroups/All.lean) | imports every module of both libraries |

## Building

1. Install Lean with [elan](https://github.com/leanprover/elan). The libraries use Lean
   `v4.35.0` and Mathlib `v4.35.0`.
2. From the root of the repository, `lake exe cache get` downloads prebuilt Mathlib.
3. `lake build AbelianPGroups InfinitaryLogic` builds both libraries.

The libraries build with no `sorry`, and the main theorems depend only on Lean's three standard
axioms, `propext`, `Classical.choice` and `Quot.sound`. [`AbelianPGroups/AxiomGate.lean`](AbelianPGroups/AxiomGate.lean)
records the axiom list of each main theorem, and the build checks it.

## Sources

The comments cite these works by tag.

- `[M]`: E. Roth, *Extending Isomorphisms of Reduced Abelian `p`-Groups*, the paper the `RAPs`
  library accompanies.
- `[BF]`, `[Sc]`, `[Div]`: three notes in preparation, on the back-and-forth relations of
  non-reduced groups, on their Scott complexity, and on the divisible part. They are not yet
  public; the comments use their internal numbering.
- `[ACM26]`: R. Alvir, B. F. Csima and L. MacLean, *Scott complexity of reduced abelian
  `p`-groups*, Ann. Pure Appl. Logic 177 (2026), no. 7, 103727.
- `[K]`: I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954.
- `[F]`: L. Fuchs, *Abelian Groups*, Springer, 2015.
- `[U]`: H. Ulm, *Zur Theorie der abzählbar-unendlichen Abelschen Gruppen*, Math. Ann. 107
  (1933).
- `[Zippin]`: L. Zippin, *Countable torsion groups*, Ann. of Math. 36 (1935).
- `[MS]`: *Scott Complexity of Countable Abelian `p`-Groups: Classification in the Reduced
  Case and the Realization Spectrum*, an unrefereed working manuscript on the web with no named
  author (GitHub repository `avg-netizen/logic-lineages-papers`, October 2026). The absorption
  lemma (`LemmaM` in `AbelianPGroups/LemmaM/Main.lean`) takes its statement and the idea of its
  proof from Lemma 7.1 there.

Other works named in the comments: C. J. Ash and J. F. Knight, *Computable Structures and the
Hyperarithmetical Hierarchy*, Elsevier, 2000 ("Ash–Knight"); R. Alvir, N. Greenberg,
M. Harrison-Trainor and D. Turetsky, *Scott complexity of countable structures*, J. Symb. Logic
86 (2021) ("AGHT"); A. Montalbán, *A robuster Scott rank*, Proc. Amer. Math. Soc. 143 (2015);
E. J. Barker, *Back and forth relations for reduced abelian `p`-groups*, Ann. Pure Appl. Logic 75
(1995).

## How this was made

The proofs were written with the help of AI coding assistants. Lean's kernel checks every proof;
the statements to read are the definitions and the theorems listed above.
