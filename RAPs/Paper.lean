/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Paper.Claim
import RAPs.Paper.HillInvariants
import RAPs.Paper.InducedSpaces
import RAPs.Paper.RootLemmas
import RAPs.Paper.BF.Statement
import RAPs.Paper.BF.BaseLimit
import RAPs.Paper.BF.OddSetup
import RAPs.Paper.BF.OddReachHeights
import RAPs.Paper.BF.OddBudget
import RAPs.Paper.BF.OddRest
import RAPs.Paper.BF.EvenNecessity

/-!
# The paper's proof, claim by claim

The library under `RAPs.BackForth` proves the characterization of the back and forth relations
in whatever way was convenient in Lean. The modules under `RAPs.Paper` are for a reader: they
follow the paper *Extending Isomorphisms of Reduced Abelian p-Groups* sentence by sentence, in
the paper's order and with the paper's objects, and state each assertion of each proof as a
theorem of its own. Someone reading the paper can keep the matching module open and see, for
every step, the statement Lean checked.

## How to read it

The paper's proofs were split into single assertions, called *claims*. A claim has an
identifier: the label of the statement or proof step it belongs to and its number there, for
example `lemma:rel-root/c06` or `thm:bf/proof-odd-step1-reach/c12`. A declaration that checks a
claim carries the tag `@[paper_claim "<identifier>"]`, and its docstring says in words what the
claim is. So a claim is checked exactly when some declaration carries its tag; a comment alone
counts for nothing. `RAPs.Paper.Claim` defines the tag, and the command `#paper_claims` lists
every tagged declaration.

Each module's opening text tells its part of the argument in order, naming the theorem for each
step, and ends with two lists:

* **Claims that Lean checks by a different argument.** The tagged statement is the paper's, but
  Lean's proof of it is not the reasoning the paper's sentence gives. For example, the paper
  proves the "only if" direction with infinitary formulas, and Lean proves the same conclusions
  with the back and forth game, because the library has no infinitary logic.
* **Claims of this part that Lean does not check.** No declaration carries the tag, and the
  reason is given.

## The modules, in the paper's order

| Paper | Module |
|---|---|
| Sections 2–3: height conditions, properness, adjoining an element, the Hill invariant, the correction lemma, the Ulm–Hill transfer lemma | `RAPs.Paper.HillInvariants` |
| Section 4, first half: the room, the necessity half of Zippin's theorem, the dimension of the socles, the jump space and jump map, the worked example | `RAPs.Paper.InducedSpaces` |
| Section 4, second half: the Relative and Proper Root Lemmas, the proper image lemma, the adjoining lemma, Rado's theorem | `RAPs.Paper.RootLemmas` |
| The back and forth relations and the statement of the main theorem, clause by clause | `RAPs.Paper.BF.Statement` |
| Proof of the main theorem: the base case and the limit case, with Kaplansky's Exercise 38 | `RAPs.Paper.BF.BaseLimit` |
| The odd case: the goals, the three cases, the short case, the set-up of the middle case | `RAPs.Paper.BF.OddSetup` |
| The odd middle case, Step 1: the reach, the filtration, Claims 1 and 2 | `RAPs.Paper.BF.OddReachHeights` |
| Step 1, continued: the maps `π_β` and `Δ_β`, Claims 3, 4 and 5 | `RAPs.Paper.BF.OddBudget` |
| Step 1, concluded: Claims 6, 7 and 8 and Rado's condition; Steps 2 and 3; the odd long case | `RAPs.Paper.BF.OddRest` |
| The even case, the "only if" direction, and the corollary without parameters | `RAPs.Paper.BF.EvenNecessity` |

The theorem itself, in the paper's form, is stated twice. `RAPs.Paper.BF.Statement.main_theorem`
derives it from the library's three finished theorems, before any of the proof is read.
`RAPs.Paper.BF.EvenNecessity.main_theorem` is the same statement at the end of the
walk-through, put together from the cases above it: the "if" direction from the base, limit,
odd and even cases as the paper proves them, the "only if" direction clause by clause. Part 2
has the paper's equality of rooms in clause 2(d), where the library's `bf_even_iff_algebraic`
has one inequality.

Three places where the walk-through does not follow the paper's own argument are worth knowing
before reading; each module's list has the details. Where the paper invokes the induction
hypothesis at a lower rank, Lean calls the library's finished theorem at that rank. In the even
short case the paper uses Fuchs' extension lemma, which is not formalized, and Lean uses the
library's construction. In the "only if" direction the paper argues with infinitary formulas,
and Lean plays the back and forth game directly.

Of the 620 claims, 511 are checked, 49 of them by a different argument; 36 are not checked;
73 are set-up sentences that fix notation or announce a plan and assert nothing.

## What the tags guarantee, and what they do not

`RAPsTest.PaperClaims` runs `#paper_claims_gate`, which fails the build unless every tagged
declaration depends only on Lean's three standard axioms: no `sorry`, no new axiom, no
`native_decide`. That is a guarantee about proofs. Whether a tagged *statement* says what the
paper's sentence says is a matter of reading, and Lean cannot check it. Every tagged statement
was compared with the paper in a second reading, independent of the one that wrote it, and the
docstrings are written so that a reader can repeat that comparison.

Not checked anywhere in this library: the Scott complexity theorem and everything that needs
infinitary formulas (the Ash–Knight facts, the table of formulas and their complexities); the
existence half of Zippin's theorem; Fuchs' extension lemma and nice systems.
-/
