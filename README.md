# RAPs: back-and-forth relations on reduced abelian `p`-groups, in Lean 4

A Lean 4 / Mathlib formalization of an algebraic characterization of the back-and-forth
relations `(A, ā) ≤_γ (B, b̄)` between tuples in countable **r**educed **a**belian
**`p`**-groups, for every countable ordinal `γ`. It accompanies the paper *Extending
Isomorphisms of Reduced Abelian p-Groups* and builds on a separate formalization of Ulm's
theorem, [UlmsTheorem](https://github.com/elanroth/UlmsTheorem).

These relations are the input to computing Scott complexity: the paper uses the
characterization to find the Scott complexity of every countable reduced abelian `p`-group,
continuing work of Alvir, Csima and MacLean. The Scott complexity computation itself is
not formalized here; see [What is not here](#what-is-not-here).

## The result

Let `A` and `B` be structures and `ā`, `b̄` tuples of the same length. Then
`(A, ā) ≤_0 (B, b̄)` if the tuples satisfy the same quantifier-free formulas, and for
`γ > 0`, `(A, ā) ≤_γ (B, b̄)` if for every `γ' < γ` and every tuple `d̄` in `B` there is a
tuple `c̄` in `A` with `(B, b̄ d̄) ≤_γ' (A, ā c̄)`. In Lean this is `BFRel γ n a b`
([`RAPs/BackForth/Relations.lean`](RAPs/BackForth/Relations.lean)), defined by recursion on
`γ` with its successor and limit equations proved as `bfRel_succ` and `bfRel_limit`.

For an abelian `p`-group `G`, write `G_β = p^β G`, `P_β = G[p] ∩ G_β`, `h(x)` for the height
of `x`, `λ_G` for the length of `G`, and `f_G(β) = dim P_β / P_{β+1}` for the Ulm invariants.
For a subgroup `E ≤ G` and an ordinal `β`:

- the **room** is `R_β(G, E) = P_β / (E ∩ P_β)`;
- the **Hill invariant** is `dim P_β / (P_β ∩ (E + G_{β+1}))`;
- the **jump space** is `S_β(G, E) = (pE ∩ G_{β+1}) / p(E ∩ G_β)`, and an isomorphism
  `g : F → E` between subgroups of `B` and `A` that does not lower heights below `β + 1`
  induces the **jump map** `ḡ_β : S_β(B, F) → S_β(A, E)`.

> **Theorem.** Let `A`, `B` be countable reduced abelian `p`-groups, `ā`, `b̄` tuples of the
> same length, `g` the map `b_i ↦ a_i`, and `α` an ordinal.
>
> 1. `(A, ā) ≤_{2α+1} (B, b̄)` if and only if
>    (a) `g` extends to an isomorphism `⟨b̄⟩ → ⟨ā⟩`;
>    (b) `λ_A = λ_B < ωα`, or `ωα ≤ λ_B` and `λ_A ≥ min(λ_B, ωα + ω)`;
>    (c) `f_B(β) = f_A(β)` for every `β < ωα`;
>    (d) `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for every `β ∈ [ωα, ωα + ω)`;
>    (e) for every `b ∈ ⟨b̄⟩` and `a = g(b)`: `h(b) = h(a) < ωα`, or `h(b) ≥ ωα` and
>    `h(a) ≥ min(h(b), ωα + ω)`.
> 2. `(A, ā) ≤_{2α+2} (B, b̄)` if and only if (a) and (c) hold as above, together with
>    (b) `λ_A = λ_B < ωα + ω`, or `ωα + ω ≤ λ_A, λ_B`;
>    (d) for every `β ∈ [ωα, ωα + ω)`, the Hill invariant of `⟨b̄⟩` in `B` is at most that of
>    `⟨ā⟩` in `A`, and `dim R_β(A, ⟨ā⟩) ≤ dim R_β(B, ⟨b̄⟩)`;
>    (e) for every `b ∈ ⟨b̄⟩` and `a = g(b)`: `h(b) = h(a) < ωα + ω`, or `h(b), h(a) ≥ ωα + ω`.
> 3. For `α` a limit ordinal or zero, `(A, ā) ≤_α (B, b̄)` if and only if (a) and (c) hold,
>    `λ_A = λ_B < ωα` or `ωα ≤ λ_A, λ_B`, and for every `b ∈ ⟨b̄⟩` and `a = g(b)`:
>    `h(b) = h(a) < ωα`, or `h(b), h(a) ≥ ωα`.

Every ordinal is zero, a limit, `2α + 1` or `2α + 2`, so the three parts cover every `γ`.
In Lean ([`RAPs/BackForth/Characterization.lean`](RAPs/BackForth/Characterization.lean)),
for `G H : Type u` countable with `hG : IsReducedPGroup p G`, `hH : IsReducedPGroup p H`,
and tuples `a : Fin n → G`, `b : Fin n → H`:

```lean
theorem bf_odd_iff_algebraic   : BFRel (2 * α + 1) n a b ↔ AlgBFOddCond p hG hH α a b
theorem bf_even_iff_algebraic  : BFRel (2 * α + 2) n a b ↔ AlgBFEvenCond p hG hH α a b
theorem bf_limit_iff_algebraic (hα : Order.IsSuccLimit α ∨ α = 0) :
                                 BFRel α n a b ↔ AlgBFLimitCond p hG hH α a b
```

The conditions are the structures `AlgBFOddCondData`, `AlgBFEvenCondData` and
`AlgBFLimitCondData` in [`RAPs/BackForth/Algebraic.lean`](RAPs/BackForth/Algebraic.lean),
one field per clause. In part 2(d) the paper states the room clause as an equality; the
Lean condition asks only for the inequality shown above.

## What to read

| To check | Read |
|---|---|
| the relation `≤_γ` | `BFBase`, `BFRel`, `bfRel_zero`, `bfRel_succ`, `bfRel_limit` in [`Relations.lean`](RAPs/BackForth/Relations.lean) |
| room, jump space, jump map | [`JumpSpace.lean`](RAPs/BackForth/JumpSpace.lean), [`JumpMap.lean`](RAPs/BackForth/JumpMap.lean) |
| the three conditions | [`Algebraic.lean`](RAPs/BackForth/Algebraic.lean), and [`EvenWindow.lean`](RAPs/BackForth/EvenWindow.lean) for clause 2(d) |
| the three theorems | [`Characterization.lean`](RAPs/BackForth/Characterization.lean) |
| `p^β G`, `P_β`, heights, Ulm and Hill invariants, length | the [UlmsTheorem](https://github.com/elanroth/UlmsTheorem) library |

## Verifying

1. Install Lean with [elan](https://github.com/leanprover/elan). The version is pinned in
   `lean-toolchain`.
2. `lake exe cache get` downloads prebuilt Mathlib.
3. `lake build` builds the library and the tests.

The build fails if any proof is incomplete. [`RAPsTest/AxiomGate.lean`](RAPsTest/AxiomGate.lean)
records the axioms each main theorem depends on, and the build checks them against the
expected list, Lean's three standard axioms:

```
'bf_odd_iff_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An unfinished proof would add `sorryAx` to that list and the build would stop. The other
files in [`RAPsTest/`](RAPsTest) are regression tests: small examples that pin the
definitions. One of them,
[`JumpKernelCounterexample.lean`](RAPsTest/JumpKernelCounterexample.lean), gives finite
groups in which clause 1(d) fails although the rooms and the jump spaces have equal
dimensions, so the kernel term cannot be dropped.

## What is not here

- **Scott complexity.** The library proves the characterization of `≤_γ`. It does not
  define infinitary formulas or Scott sentences and proves no Scott complexity bounds.
- **Non-reduced groups.** Work in progress on countable abelian `p`-groups with a divisible
  part, including Scott complexity, is in [`NonReduced/`](NonReduced/README.md). It is a
  separate pair of libraries and is not used by `RAPs`.

## Layout

| Path | Contents |
|---|---|
| [`RAPs.lean`](RAPs.lean) | the three theorems, a map of the modules in reading order, and the notation |
| [`RAPs/BackForth/`](RAPs/BackForth) | tuples and the relations, the room and jump space, Rado's theorem and the finite extension arguments, sufficiency and necessity of the three conditions |
| [`RAPs/PGroups/`](RAPs/PGroups) | a reduced `p`-group with finite socle is finite |
| [`RAPsTest/`](RAPsTest) | the axiom check and regression tests |
| [`NonReduced/`](NonReduced) | work in progress on groups that are not reduced; see its [README](NonReduced/README.md) |

## How this was made

The proofs were written with the help of AI coding assistants and then cleaned up for
release. Lean's kernel checks every proof; the statements to read are the definitions and
the three theorems listed under [What to read](#what-to-read).

## Citing and license

See [`CITATION.cff`](CITATION.cff). Released under the Apache 2.0 license; see
[`LICENSE`](LICENSE).
