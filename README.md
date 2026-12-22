# RAPs: back and forth relations on reduced abelian p-groups, in Lean 4

This library proves, in Lean 4 with Mathlib, an algebraic characterization of the back and
forth relations between tuples in countable **r**educed **a**belian **p**-groups. It
accompanies the paper *Extending Isomorphisms of Reduced Abelian p-Groups* and builds on
[UlmsTheorem](https://github.com/elanroth/UlmsTheorem), a formalization of Ulm's theorem.

[The theorem](#the-theorem) · [Scott complexity](#scott-complexity) · [Where it is in Lean](#where-it-is-in-lean) · [The proof, claim by claim](#the-proof-claim-by-claim) · [Checking the proofs](#checking-the-proofs) · [License](#license-and-citation)

## The theorem

Notation, for a countable reduced abelian $`p`$-group $`\mathcal{A}`$ (and the same for $`\mathcal{B}`$):

- $`G_0=\mathcal{A}`$, $`G_{\beta+1}=pG_\beta`$, and $`G_\beta=\bigcap_{\beta'<\beta}G_{\beta'}`$ at limits. The height $`h(x)`$ is the largest $`\beta`$ with $`x\in G_\beta`$, and $`h(0)=\infty`$. The length $`\lambda_{\mathcal{A}}`$ is the least $`\beta`$ with $`G_\beta=0`$.
- $`P_\beta=\{x\in G_\beta : px=0\}`$, and $`f_\beta(\mathcal{A})=P_\beta/P_{\beta+1}`$ is the Ulm invariant. Dimensions are over $`\mathbb{Z}/p`$.
- For a subgroup $`E`$: the Hill invariant $`f_\beta(\mathcal{A},E)=P_\beta/((E+G_{\beta+1})\cap P_\beta)`$, the room $`R_\beta(\mathcal{A},E)=P_\beta/(E\cap P_\beta)`$, and the jump space $`S_\beta(\mathcal{A},E)=(pE\cap G_{\beta+1})/p(E\cap G_\beta)`$.
- An isomorphism $`g\colon F\to E`$ that does not lower heights below $`\beta+1`$ induces the jump map $`\bar g_\beta\colon S_\beta(\mathcal{B},F)\to S_\beta(\mathcal{A},E)`$, $`[x]\mapsto[g(x)]`$.
- $`(\mathcal{A},\bar a)\le_0(\mathcal{B},\bar b)`$ if $`\bar a`$ and $`\bar b`$ satisfy the same quantifier-free formulas. For $`\gamma>0`$, $`(\mathcal{A},\bar a)\le_\gamma(\mathcal{B},\bar b)`$ if for every $`\gamma'<\gamma`$ and every tuple $`\bar d`$ in $`\mathcal{B}`$ there is a tuple $`\bar c`$ in $`\mathcal{A}`$ with $`(\mathcal{B},\bar b\bar d)\le_{\gamma'}(\mathcal{A},\bar a\bar c)`$.

**Theorem.** Let $`\mathcal{A},\mathcal{B}`$ be countable reduced abelian $`p`$-groups, let
$`\bar a`$ in $`\mathcal{A}`$ and $`\bar b`$ in $`\mathcal{B}`$ be tuples of the same length,
let $`g`$ be the map $`b_i\mapsto a_i`$, and let $`\alpha`$ be an ordinal.

1. $`(\mathcal{A},\bar a)\le_{2\alpha+1}(\mathcal{B},\bar b)`$ if and only if
   - **(a)** $`g`$ extends to an isomorphism $`g\colon\langle\bar b\rangle\to\langle\bar a\rangle`$;
   - **(b)** $`\lambda_{\mathcal{A}}=\lambda_{\mathcal{B}}<\omega\cdot\alpha`$, or $`\omega\cdot\alpha\le\lambda_{\mathcal{B}}`$ and $`\lambda_{\mathcal{A}}\ge\min\{\lambda_{\mathcal{B}},\,\omega\cdot\alpha+\omega\}`$;
   - **(c)** $`\dim\,f_\beta(\mathcal{B})=\dim\,f_\beta(\mathcal{A})`$ for every $`\beta<\omega\cdot\alpha`$;
   - **(d)** for every $`\beta\in[\omega\cdot\alpha,\,\omega\cdot\alpha+\omega)`$, $`\dim\,R_\beta(\mathcal{B},\langle\bar b\rangle)+\dim\,\ker\bar g_\beta\le\dim\,R_\beta(\mathcal{A},\langle\bar a\rangle)`$;
   - **(e)** for every $`b\in\langle\bar b\rangle`$ and $`a=g(b)`$: $`h(b)=h(a)<\omega\cdot\alpha`$, or $`h(b)\ge\omega\cdot\alpha`$ and $`h(a)\ge\min\{h(b),\,\omega\cdot\alpha+\omega\}`$.
2. $`(\mathcal{A},\bar a)\le_{2\alpha+2}(\mathcal{B},\bar b)`$ if and only if (a) and (c) hold, and
   - **(b)** $`\lambda_{\mathcal{A}}=\lambda_{\mathcal{B}}<\omega\cdot\alpha+\omega`$, or $`\lambda_{\mathcal{A}},\lambda_{\mathcal{B}}\ge\omega\cdot\alpha+\omega`$;
   - **(d)** for every $`\beta\in[\omega\cdot\alpha,\,\omega\cdot\alpha+\omega)`$, $`\dim\,f_\beta(\mathcal{B},\langle\bar b\rangle)\le\dim\,f_\beta(\mathcal{A},\langle\bar a\rangle)`$ and $`\dim\,R_\beta(\mathcal{A},\langle\bar a\rangle)\le\dim\,R_\beta(\mathcal{B},\langle\bar b\rangle)`$;
   - **(e)** for every $`b\in\langle\bar b\rangle`$ and $`a=g(b)`$: $`h(b)=h(a)<\omega\cdot\alpha+\omega`$, or $`h(b),h(a)\ge\omega\cdot\alpha+\omega`$.
3. If $`\alpha`$ is a limit or zero, then $`(\mathcal{A},\bar a)\le_\alpha(\mathcal{B},\bar b)`$ if and only if (a) and (c) hold, and
   - **(b)** $`\lambda_{\mathcal{A}}=\lambda_{\mathcal{B}}<\omega\cdot\alpha`$, or $`\lambda_{\mathcal{A}},\lambda_{\mathcal{B}}\ge\omega\cdot\alpha`$;
   - **(d)** for every $`b\in\langle\bar b\rangle`$ and $`a=g(b)`$: $`h(b)=h(a)<\omega\cdot\alpha`$, or $`h(b),h(a)\ge\omega\cdot\alpha`$.

Every ordinal is zero, a limit, $`2\alpha+1`$ or $`2\alpha+2`$, so the three parts cover every
$`\gamma`$. In part 1, clause (e) makes the jump map in (d) well defined.

This is the statement the library proves. It differs from the paper in two places: the paper
states the room clause of 2(d) as an equality, and it assumes $`\alpha`$ countable. The
paper's form, with the equality, is proved too: see
[the proof, claim by claim](#the-proof-claim-by-claim).

## Scott complexity

The paper uses the theorem to compute the Scott complexity of every countable reduced abelian
$`p`$-group. **This theorem is not formalized: the library has no infinitary formulas or Scott
sentences, so Lean does not check it.**

**Theorem (paper).** Let $`G`$ be a countable reduced abelian $`p`$-group of length
$`\lambda_G=\omega\cdot\gamma+n`$ with $`n<\omega`$.

1. If $`n=0`$, then $`G`$ has Scott complexity $`\Pi_{2\gamma+1}`$.
2. If $`n\ge1`$, then
   - **(a)** if $`\dim\,P_{\omega\cdot\gamma}<\aleph_0`$, then $`G`$ has Scott complexity $`\text{d-}\Sigma_{2\gamma+1}`$;
   - **(b)** if $`\dim\,f_{\omega\cdot\gamma+k}(G)=\infty`$ for exactly one $`k<n`$, and $`f_{\omega\cdot\gamma+j}(G)=0`$ for every $`j<k`$, then it is $`\Pi_{2\gamma+2}`$;
   - **(c)** if $`\dim\,f_{\omega\cdot\gamma+k}(G)=\infty`$ for exactly one $`k<n`$, and $`f_{\omega\cdot\gamma+j}(G)\ne0`$ for some $`j<k`$, then it is $`\text{d-}\Sigma_{2\gamma+2}`$;
   - **(d)** if $`\dim\,f_{\omega\cdot\gamma+k}(G)=\infty`$ for at least two $`k<n`$, then it is $`\Pi_{2\gamma+3}`$.

## Where it is in Lean

| Part | Theorem | Condition, one field per clause |
|---|---|---|
| 1 | [`bf_odd_iff_algebraic`](RAPs/BackForth/Characterization.lean) | [`AlgBFOddCondData`](RAPs/BackForth/Algebraic.lean) |
| 2 | [`bf_even_iff_algebraic`](RAPs/BackForth/Characterization.lean) | [`AlgBFEvenCondData`](RAPs/BackForth/Algebraic.lean) |
| 3 | [`bf_limit_iff_algebraic`](RAPs/BackForth/Characterization.lean) | [`AlgBFLimitCondData`](RAPs/BackForth/Algebraic.lean) |

The relation $`(\mathcal{A},\bar a)\le_\gamma(\mathcal{B},\bar b)`$ is `BFRel γ n a b` in
[`Relations.lean`](RAPs/BackForth/Relations.lean); the groups $`\mathcal{A},\mathcal{B}`$ are
called `G`, `H` there. [`RAPs.lean`](RAPs.lean) prints the three theorems in full and lists
the modules in reading order.

## The proof, claim by claim

The modules under [`RAPs/Paper`](RAPs/Paper) follow the paper's proofs sentence by sentence, in
the paper's order, and state each assertion as a theorem of its own, so the paper can be read
with the Lean statement of every step beside it. Start at [`RAPs/Paper.lean`](RAPs/Paper.lean),
which lists the modules in reading order.

- Each assertion (a *claim*) has an identifier such as `lemma:rel-root/c06`. A declaration that
  checks a claim carries the tag `@[paper_claim "lemma:rel-root/c06"]`, and its docstring says
  what the claim is.
- Each module lists the claims that Lean checks by a different argument than the paper gives,
  and the claims it does not check, with the reason.
- The theorem in the paper's form, with room equality in 2(d), is
  [`RAPs.Paper.BF.Statement.main_theorem`](RAPs/Paper/BF/Statement.lean). The same statement,
  put together from the cases of the walk-through, is
  [`RAPs.Paper.BF.EvenNecessity.main_theorem`](RAPs/Paper/BF/EvenNecessity.lean).
- Of the paper's 620 claims, 511 are checked (49 of them by a different argument), 36 are not
  checked, and 73 are set-up sentences that assert nothing. Of the 36, 28 need infinitary
  formulas; the others are the existence half of Zippin's theorem, Fuchs' extension lemma and
  nice systems, and four heuristic remarks with no precise statement.

| Paper | Module |
|---|---|
| Sections 2–3: heights, properness, the Hill invariant, the transfer lemma | [`HillInvariants`](RAPs/Paper/HillInvariants.lean) |
| Section 4: the room, the jump space and jump map, the worked example | [`InducedSpaces`](RAPs/Paper/InducedSpaces.lean) |
| Section 4: the root lemmas, the adjoining lemma, Rado's theorem | [`RootLemmas`](RAPs/Paper/RootLemmas.lean) |
| The relations and the statement of the theorem | [`BF/Statement`](RAPs/Paper/BF/Statement.lean) |
| Proof: base and limit cases | [`BF/BaseLimit`](RAPs/Paper/BF/BaseLimit.lean) |
| Proof: the odd case | [`BF/OddSetup`](RAPs/Paper/BF/OddSetup.lean), [`BF/OddReachHeights`](RAPs/Paper/BF/OddReachHeights.lean), [`BF/OddBudget`](RAPs/Paper/BF/OddBudget.lean), [`BF/OddRest`](RAPs/Paper/BF/OddRest.lean) |
| Proof: the even case, the "only if" direction, the corollary without parameters | [`BF/EvenNecessity`](RAPs/Paper/BF/EvenNecessity.lean) |

## Checking the proofs

Install Lean with [elan](https://github.com/leanprover/elan), download prebuilt Mathlib, and build:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
lake exe cache get
lake build
```

The Lean version is pinned in [`lean-toolchain`](lean-toolchain). The build fails if any
proof is incomplete, and [`RAPsTest/AxiomGate.lean`](RAPsTest/AxiomGate.lean) checks that the
three theorems use only Lean's standard axioms;
[`RAPsTest/PaperClaims.lean`](RAPsTest/PaperClaims.lean) checks the same for every declaration
tagged with a claim of the paper. The proofs were written with the help of AI
coding assistants; Lean's kernel checks every proof.

## License and citation

Apache 2.0; see [`LICENSE`](LICENSE). To cite, see [`CITATION.cff`](CITATION.cff).
