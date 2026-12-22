/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Characterization
import RAPs.Paper.Claim

/-!
# Section 6: the back-and-forth relations and the statement of the main theorem

This file follows the paper from the definition of the back-and-forth relations to the start of
the proof of the main theorem: Definition 6.1 (`def:bf`), the remarks after it, Theorem 6.2
(`thm:bf`), the remark after it, and the overview of the proof. The paper's groups `A` and `B`
are the library's `G` and `H`: the tuple `ā` and the left side of `≤_γ` live in `A`, challenges
are posed in `B` and answered in `A`, and the map `g` goes from `⟨b̄⟩` to `⟨ā⟩`.

## The relations

The relation `(A, ā) ≤_0 (B, b̄)` says that the two tuples satisfy the same quantifier-free
formulas. For abelian groups this means that `aᵢ ↦ bᵢ` extends to an isomorphism of the
generated subgroups, which is how Lean states it (`bf_zero_iff`). For a positive rank `γ`, the
relation says that for every smaller rank `γ'` and every finite challenge `d̄` in `B` there is an
answer `c̄` in `A` with `(B, b̄d̄) ≤_{γ'} (A, āc̄)`; the groups trade places. Lean defines the
relations by a successor/limit recursion, and `bf_pos_iff` shows that this is the paper's
definition.

The remarks after the definition are then checked in order. The relations decrease with the
rank (`bf_antitone`). For a positive smaller rank this is visible directly, since the
conditions at the smaller rank are among those at the larger one (`bf_antitone_of_ne_zero`).
For rank `0`, the empty challenge has the empty answer, which gives the reversed rank-zero
relation (`bf_zero_reverse_of_ne_zero`), and the rank-zero relation is symmetric
(`bf_zero_symm`). An isomorphism of the groups carrying `ā` to `b̄` gives the relation at
every rank, by induction on the rank, answering a challenge with its preimage
(`bf_of_addEquiv`).

The paper then compares these relations with those of Ash and Knight, defined through
infinitary formulas. The library has no formulas, so this comparison, and the appeal to Ash and
Knight's Proposition 15.1 that rests on it, are not checked (see the list at the end).

## The statement

Ranks are written `2α + 1`, `2α + 2`, or `α` with `α` a limit or zero. The arithmetic behind
this is `two_mul_eq_self` (`2α = α` for `α` a limit or zero), `two_mul_add_one_eq`
(`2(δ + 1) = 2δ + 2`), and `ordinal_cases` (every ordinal has one of the three forms or is `0`).

The main theorem has three parts. Each part is stated here as an equivalence between the
relation and a proposition listing the paper's clauses in the paper's order
(`PartOneConditions`, `PartTwoConditions`, `PartThreeConditions`): `bf_odd_iff`, `bf_even_iff`,
`bf_limit_iff`. In each clause the map `g` is the isomorphism `⟨b̄⟩ → ⟨ā⟩` of clause (a),
which is unique when it exists (`tupleIsoMap_eq`). Then each clause is a theorem of its own,
"if the relation holds, then the clause holds": `odd_clause_a` to `odd_clause_e`,
`even_clause_a` to `even_clause_e`, `limit_clause_a` to `limit_clause_d`. Read with the part's
iff, these check every clause of the paper against one Lean statement.

Clause 2(d) needs a word. The paper asks for an equality of the rooms,
`dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)`; the library's even condition (`AlgBFEvenCondData`) has only
the inequality `dim R_β(A, ⟨ā⟩) ≤ dim R_β(B, ⟨b̄⟩)`. The other inequality is forced: the
relation at `2α + 2` implies the relation at `2α + 1`, and clause 1(d) gives
`dim R_β(B, ⟨b̄⟩) ≤ dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)`. So the paper's form of
part 2, with the equality, holds (`bf_even_iff`, `even_clause_d`).

The remark after the theorem says that in part 1, clauses (a) and (e) make `g` height
nondecreasing below `ω·α + ω` (`odd_heights_nondecreasing`), so the jump maps `ḡ_β` of clause
(d) are defined for every `β < ω·α + ω` (`odd_jump_map_defined`).

The three parts are stated here and proved from the library's finished theorems
(`bf_odd_iff_algebraic`, `bf_even_iff_algebraic`, `bf_limit_iff_algebraic`), so that the
statement is available to every module that follows. The paper's own proof of them is what
those modules walk through, from `RAPs.Paper.BF.BaseLimit` to `RAPs.Paper.BF.EvenNecessity`.

## The plan of the proof

The proof shows, for every rank `γ` at once and uniformly in the groups and tuples, that the
relation at `γ` is equivalent to the conditions belonging to `γ`
(`characterization_at_every_rank`). The paper proves this by one induction on `γ`. Lean
proves sufficiency by one well-founded induction on `γ` (`algBFSufficiencyAtRank`) and
necessity without induction on the theorem (`algBFNecessityAtRank`). The remaining sentences
of the overview describe the plan of the cases that follow (base and limit, odd short, middle
and long, even short and long, the invariant `⋆`) and have no Lean statement of their own.
In each case the paper names the subgroups `⟨ā⟩`, `⟨b̄⟩` and `⟨b̄d̄⟩`; Lean writes them
`tupleSubgroup a`, `tupleSubgroup b` and `tupleSubgroup (Fin.append b d)`.

## Setup sentences with no Lean statement

* `def:bf/c09`: Ash and Knight's starting relation `≤_1` through finitary `Σ_1` formulas. The
  library has no formulas.
- `def:bf/c16`: the signpost saying where Proposition 15.1 is used.
* `thm:bf/c01`: the citation of Calvert for the height clauses.
* `thm:bf/c02`: the notation `2α` for the ordinal product `2 · α`, written `2 * α` in Lean.
* `thm:bf/c06`: the hypotheses of the theorem. They are the variables of the section
  "The main theorem" below. The paper assumes `α` countable; Lean states every part for all
  `α : Ordinal.{0}`, which covers it.
* `thm:bf/proof-overview/c02` to `c07`: the plan of the proof.

## Claims that Lean checks by a different argument

- `def:bf/c01`: the paper defines `≤_0` by equality of quantifier-free types; Lean has no
  formulas and checks the group-theoretic encoding (an isomorphism of the generated subgroups
  sending `ā` to `b̄`), without proving that it is the same as the quantifier-free type.
- `def:bf/c02`: the paper takes the "every `γ' < γ`" form as the definition; Lean defines the
  relation by a successor/limit recursion (`BFRel`) and proves the paper's form as a theorem
  (`bfRel_positive_iff`).
- `thm:bf/proof-overview/c01`: the paper proves the characterization at every rank by one
  induction on `γ`; here it is assembled from the three finished parts, which the library proves
  by a well-founded induction for sufficiency only (`algBFSufficiencyAtRank`) and without
  induction for necessity (`algBFNecessityAtRank`).

## Claims of this part that Lean does not check

- `def:bf/c10`: for abelian `p`-groups and `γ ≥ 1` the relations of Ash and Knight agree with
  those of the definition. Needs infinitary logic: the library has no formula syntax, no
  satisfaction relation and no Ash–Knight relations.
- `def:bf/c11`: at `γ = 1`, the paper's relation implies that every finitary `Σ_1` formula true
  of `b̄` in `B` is true of `ā` in `A`. Needs a formula library.
- `def:bf/c12`: a single quantifier-free formula, listing which small combinations of the
  entries of `b̄d̄` vanish, implies every quantifier-free formula true of `b̄d̄`. Needs a formula
  library (only the finiteness of `⟨b̄d̄⟩`, `tupleSubgroup_finite`, is in Lean).
- `def:bf/c13`: the existential closure of that formula transfers from `B` to `A` and its
  witness answers the challenge. Needs a formula library.
- `def:bf/c14`: for `γ > 1` the two definitions agree by induction. Needs the Ash–Knight
  relations; only the ingredient "`≤_1` implies `≤_0`" is in Lean (`bf_antitone`).
- `def:bf/c15`: Ash and Knight's Proposition 15.1, that `≤_γ` is the transfer of `Σ_γ`
  formulas from `B` to `A`. Needs infinitary logic (`L_{ω₁ω}`).
-/

open Ordinal Cardinal

universe u

namespace RAPs.Paper.BF.Statement

/-! ### Auxiliary: the map `g` of clause (a) is unique -/

section Auxiliary

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- There is at most one isomorphism `⟨b̄⟩ → ⟨ā⟩` sending each `bᵢ` to `aᵢ`. This is why the
paper can speak of "the" map `g` in every clause; the library proves the pointwise form
`TupleIsoMap.equiv_apply_eq`. -/
theorem tupleIsoMap_eq {a : Fin n → A} {b : Fin n → B} (g g' : TupleIsoMap a b) : g = g' := by
  rcases g with ⟨e, he⟩
  rcases g' with ⟨e', he'⟩
  have : e = e' :=
    AddEquiv.ext fun x => Subtype.ext (TupleIsoMap.equiv_apply_eq ⟨e, he⟩ ⟨e', he'⟩ x)
  subst this
  rfl

end Auxiliary

/-! ### Definition `def:bf` and the remarks after it

The relations need no hypothesis on the groups. The paper states the definition for arbitrary
structures; the library has it for abelian groups, the only structures the paper applies it
to. -/

section Definition

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- **Definition 6.1, rank zero.** `(A, ā) ≤_0 (B, b̄)` holds exactly when `aᵢ ↦ bᵢ` extends to
an isomorphism `⟨ā⟩ ≅ ⟨b̄⟩`. For abelian groups this is what it means for `ā` and `b̄` to satisfy
the same quantifier-free formulas (an atomic formula is a linear equation); the library has no
formulas, so this is the encoding of the paper's definition. Carried by `bfRel_zero`. -/
@[paper_claim "def:bf/c01"]
theorem bf_zero_iff (a : Fin n → A) (b : Fin n → B) :
    BFRel 0 n a b ↔
      ∃ φ : tupleSubgroup a ≃+ tupleSubgroup b, ∀ i : Fin n,
        φ ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
          ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ :=
  bfRel_zero n a b

/-- **Definition 6.1, positive rank.** For `γ > 0`, `(A, ā) ≤_γ (B, b̄)` holds exactly when for
every `γ' < γ` and every finite tuple `d̄` in `B` there is a tuple `c̄` in `A` with
`(B, b̄d̄) ≤_{γ'} (A, āc̄)`. The challenge is chosen in `B`, the group on the right, it is answered
in `A`, and `B` is on the left of the new relation (the remark `def:bf/c03`). Lean defines the
relation by a successor/limit recursion; this form is `bfRel_positive_iff` with the reversed
relation read through `bfRelReverse_iff_bfRel_swap`. -/
@[paper_claim "def:bf/c02", paper_claim "def:bf/c03"]
theorem bf_pos_iff (a : Fin n → A) (b : Fin n → B) (γ : Ordinal.{0}) (hγ : γ ≠ 0) :
    BFRel γ n a b ↔
      ∀ γ' < γ, ∀ (m : ℕ) (d : Fin m → B), ∃ c : Fin m → A,
        BFRel γ' (n + m) (Fin.append b d) (Fin.append a c) := by
  rw [bfRel_positive_iff γ hγ a b]
  simp only [bfRelReverse_iff_bfRel_swap]

/-- **Remark after Definition 6.1.** If `(A, ā) ≤_γ (B, b̄)` and `γ' ≤ γ`, then
`(A, ā) ≤_{γ'} (B, b̄)`. Proved as the paper argues: for `γ' > 0` the conditions at `γ'` are
among those at `γ` (restrict the quantifier in `bf_pos_iff`); for `γ' = 0 < γ` the empty
challenge has the empty answer, giving `(B, b̄) ≤_0 (A, ā)`, and `≤_0` is symmetric. The library
proves the same statement by induction on the rank (`bfRel_antitone`). -/
@[paper_claim "def:bf/c04"]
theorem bf_antitone (a : Fin n → A) (b : Fin n → B) {γ γ' : Ordinal.{0}} (hle : γ' ≤ γ)
    (h : BFRel γ n a b) : BFRel γ' n a b := by
  rcases eq_or_ne γ' 0 with rfl | hpos
  · rcases eq_or_ne γ 0 with rfl | hγ
    · exact h
    · obtain ⟨c, hc⟩ := (bf_pos_iff a b γ hγ).1 h 0 (pos_iff_ne_zero.mpr hγ) 0 Fin.elim0
      obtain rfl := Subsingleton.elim c Fin.elim0
      have h0 : BFRel 0 n b a := by simpa using hc
      exact (bfRel_zero n a b).2 ((bfRel_zero n b a).1 h0).symm
  · have hγ : γ ≠ 0 := by
      rintro rfl
      exact hpos (nonpos_iff_eq_zero.mp hle)
    rw [bf_pos_iff a b γ' hpos]
    exact fun γ'' hγ'' => (bf_pos_iff a b γ hγ).1 h γ'' (hγ''.trans_le hle)

/-- **Remark after Definition 6.1, positive case.** For `0 < γ' ≤ γ`, every condition in the
definition of `≤_{γ'}` is among the conditions in the definition of `≤_γ`, so `≤_γ` implies
`≤_{γ'}`. Proved this way from `bf_pos_iff`: restrict the quantifier over the ranks. -/
@[paper_claim "def:bf/c05"]
theorem bf_antitone_of_ne_zero (a : Fin n → A) (b : Fin n → B) {γ γ' : Ordinal.{0}}
    (hpos : γ' ≠ 0) (hle : γ' ≤ γ) (h : BFRel γ n a b) : BFRel γ' n a b := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    exact hpos (nonpos_iff_eq_zero.mp hle)
  rw [bf_pos_iff a b γ' hpos]
  exact fun γ'' hγ'' => (bf_pos_iff a b γ hγ).1 h γ'' (hγ''.trans_le hle)

/-- **Remark after Definition 6.1, rank zero.** If `γ > 0` and `(A, ā) ≤_γ (B, b̄)`, then the
empty challenge has the empty answer, so `(B, b̄) ≤_0 (A, ā)`. Proved from `bf_pos_iff` with
the empty challenge, as inside `bfRel_succ_self`. -/
@[paper_claim "def:bf/c06"]
theorem bf_zero_reverse_of_ne_zero (a : Fin n → A) (b : Fin n → B) {γ : Ordinal.{0}}
    (hγ : γ ≠ 0) (h : BFRel γ n a b) : BFRel 0 n b a := by
  obtain ⟨c, hc⟩ := (bf_pos_iff a b γ hγ).1 h 0 (pos_iff_ne_zero.mpr hγ) 0 Fin.elim0
  obtain rfl := Subsingleton.elim c Fin.elim0
  simpa using hc

/-- **Remark after Definition 6.1.** `≤_0` is symmetric: `(B, b̄) ≤_0 (A, ā)` gives
`(A, ā) ≤_0 (B, b̄)`. This is `BFBase.symm`. -/
@[paper_claim "def:bf/c07"]
theorem bf_zero_symm (a : Fin n → A) (b : Fin n → B) (h : BFRel 0 n b a) : BFRel 0 n a b :=
  (bfRel_zero n a b).2 ((bfRel_zero n b a).1 h).symm

/-- **Remark after Definition 6.1.** If `ι : A → B` is an isomorphism with `ι(ā) = b̄`, then
`(A, ā) ≤_γ (B, b̄)` for every `γ`. By induction on `γ`: a challenge `d̄` in `B` is answered by
`c̄ = ι⁻¹(d̄)`, and the induction hypothesis is applied to `ι⁻¹`. The library does not state this;
it is proved here. -/
@[paper_claim "def:bf/c08"]
theorem bf_of_addEquiv (γ : Ordinal.{0}) :
    ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
      (ι : A ≃+ B) (a : Fin n → A) (b : Fin n → B),
      (∀ i, ι (a i) = b i) → BFRel γ n a b := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
      intro A B _ _ n ι a b h
      rw [bfRel_zero]
      let g : TupleIsoMap a b :=
        TupleIsoMap.ofInjectiveOnGenerators
          (ι.symm.toAddMonoidHom.comp (tupleSubgroup b).subtype)
          (ι.symm.injective.comp Subtype.val_injective)
          (fun i => by simp [← h i])
      exact ⟨_, g.toBase.2⟩
  | add_one γ ih =>
      intro A B _ _ n ι a b h
      rw [← Order.succ_eq_add_one γ, bfRel_succ]
      intro m d
      refine ⟨fun j => ι.symm (d j), ?_⟩
      rw [bfRelReverse_iff_bfRel_swap]
      refine ih ι.symm _ _ fun i => ?_
      cases i using Fin.addCases <;> simp [← h]
  | limit o ho ih =>
      intro A B _ _ n ι a b h
      rw [bfRel_limit o ho]
      exact fun β hβ => ih β hβ ι a b h

end Definition

/-! ### Ordinal arithmetic before the theorem -/

/-- `2α = α` when `α` is a limit or zero (ordinal product, `2` on the left). For limits this is
`Ordinal.two_mul_eq_self_of_isSuccLimit`; for zero it is `mul_zero`. -/
@[paper_claim "thm:bf/c03"]
theorem two_mul_eq_self {α : Ordinal.{0}} (hα : Order.IsSuccLimit α ∨ α = 0) : 2 * α = α := by
  rcases hα with hα | rfl
  · exact Ordinal.two_mul_eq_self_of_isSuccLimit hα
  · exact mul_zero 2

/-- `2(δ + 1) = 2δ + 2`. This is `mul_add_one`. -/
@[paper_claim "thm:bf/c04"]
theorem two_mul_add_one_eq (δ : Ordinal.{0}) : 2 * (δ + 1) = 2 * δ + 2 :=
  mul_add_one 2 δ

/-- Every ordinal is `0`, a limit, `2α + 1`, or `2α + 2` for some `α`. This is
`Ordinal.zero_odd_even_limit_cases`, with the cases in the paper's order. -/
@[paper_claim "thm:bf/c05"]
theorem ordinal_cases (γ : Ordinal.{0}) :
    γ = 0 ∨ Order.IsSuccLimit γ ∨ (∃ α : Ordinal.{0}, γ = 2 * α + 1) ∨
      (∃ α : Ordinal.{0}, γ = 2 * α + 2) := by
  rcases Ordinal.zero_odd_even_limit_cases γ with h | h | h | h
  exacts [.inl h, .inr (.inr (.inl h)), .inr (.inr (.inr h)), .inr (.inl h)]

/-! ### The conditions of the main theorem

The conditions of the three parts, each clause in the paper's order and in the paper's letters.
`λ_A` is `ulmLength p hA`, `dim U_β(A)` is `ulmInvariant p β (G := A)`, `h(x)` is `ulmHeight p x`
(with `h(0) = ∞`), `R_β(A, ⟨ā⟩)` has dimension `roomInvariant p (tupleSubgroup a) β`,
`f_β(A, ⟨ā⟩)` is `hillInvariant p (tupleSubgroup a) β`, and `dim ker ḡ_β` is
`jumpKernelInvariant p g hs hβ`, where `hs` and `hβ` say that `g` does not lower heights at
`β + 1` and at `β`, which is what the jump map needs to be defined. All dimensions are cardinals.
-/

section Conditions

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

/-- **The conditions of part 1** (rank `2α + 1`): the map `bᵢ ↦ aᵢ` extends to an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩` (clause (a)) such that

* (b) `λ_A = λ_B < ω·α`, or `ω·α ≤ λ_B` and `λ_A ≥ min {λ_B, ω·α + ω}`;
* (c) `dim U_β(B) = dim U_β(A)` for every `β < ω·α`;
* (d) `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for every `β ∈ [ω·α, ω·α + ω)`;
* (e) for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and
  `h(g x) ≥ min {h(x), ω·α + ω}`.

In (d), `ḡ_β` is the jump map of `g`, for any proofs that it is defined; by (e) it is defined
on the whole window (`odd_jump_map_defined`). -/
def PartOneConditions (α : Ordinal.{0}) : Prop :=
  ∃ g : TupleIsoMap a b,
    ((ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hB ∧ min (ulmLength p hB) (ω * α + ω) ≤ ulmLength p hA)) ∧
    (∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      ∀ (hs : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
        (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β),
        roomInvariant p (tupleSubgroup b) β +
            jumpKernelInvariant p g.equiv.toAddMonoidHom hs hβ ≤
          roomInvariant p (tupleSubgroup a) β) ∧
    (∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : B) ∧
        min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : A)))

/-- **The conditions of part 2** (rank `2α + 2`): the map `bᵢ ↦ aᵢ` extends to an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩` (clause (a)) such that

* (b) `λ_A = λ_B < ω·α + ω`, or `ω·α + ω ≤ λ_A, λ_B`;
* (c) `dim U_β(B) = dim U_β(A)` for every `β < ω·α`;
* (d) for every `β ∈ [ω·α, ω·α + ω)`: `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` and
  `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)`;
* (e) for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α + ω`, or `h(x), h(g x) ≥ ω·α + ω`.

Clause (d) has the paper's equality of rooms, where the library's `AlgBFEvenCondData` has one
inequality. -/
def PartTwoConditions (α : Ordinal.{0}) : Prop :=
  ∃ g : TupleIsoMap a b,
    ((ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω) ∨
      (ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB)) ∧
    (∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β ∧
        roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β) ∧
    (∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A)))

/-- **The conditions of part 3** (rank `α`, a limit or zero): the map `bᵢ ↦ aᵢ` extends to an
isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` (clause (a)) such that

* (b) `λ_A = λ_B < ω·α`, or `ω·α ≤ λ_A, λ_B`;
* (c) `dim U_β(B) = dim U_β(A)` for every `β < ω·α`;
* (d) for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or `h(x), h(g x) ≥ ω·α`. -/
def PartThreeConditions (α : Ordinal.{0}) : Prop :=
  ∃ g : TupleIsoMap a b,
    ((ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hA ∧ ω * α ≤ ulmLength p hB)) ∧
    (∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A)) ∧
    (∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A)))

omit [Fact p.Prime] in
/-- **Remark after Theorem 6.2.** In part 1, if `g : ⟨b̄⟩ → ⟨ā⟩` is the isomorphism of clause
(a) and clause (e) holds, then `g` is height nondecreasing below `ω·α + ω`:
`min {h(x), ω·α + ω} ≤ min {h(g x), ω·α + ω}` for every `x ∈ ⟨b̄⟩`. Direct from (e). -/
@[paper_claim "thm:bf/c10"]
theorem odd_heights_nondecreasing {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (g : TupleIsoMap a b)
    (he : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : B) ∧
        min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : A)))
    (x : tupleSubgroup b) :
    min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      min (ulmHeight p (g.equiv x : A)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  rcases he x with ⟨heq, _⟩ | ⟨_, hmin⟩
  · rw [heq]
  · exact le_min hmin (min_le_right _ _)

/-- **Remark after Theorem 6.2.** Hence, in part 1, the jump map `ḡ_β` of clause (d) is defined
for every `β < ω·α + ω`: `g` does not lower heights at `β + 1` and at `β`, the two hypotheses of
the jump map `jumpLinearMap`. Proved as the paper argues: by `odd_heights_nondecreasing`, `g` is
height nondecreasing below `ω·α + ω`, and since `β + 1 ≤ ω·α + ω` this gives the floors at `β + 1`
and `β` (the easy direction of Proposition `prop:height-forms` (1), redone inline). -/
@[paper_claim "thm:bf/c11"]
theorem odd_jump_map_defined {α : Ordinal.{0}} {a : Fin n → A} {b : Fin n → B}
    (g : TupleIsoMap a b)
    (he : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : B) ∧
        min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : A)))
    {β : Ordinal.{0}} (hβ : β < ω * α + ω) :
    IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β) ∧
      IsHeightFloorAt p g.equiv.toAddMonoidHom β := by
  have floor : ∀ γ : Ordinal.{0}, γ ≤ ω * α + ω → IsHeightFloorAt p g.equiv.toAddMonoidHom γ := by
    intro γ hγ x hx
    rw [mem_ulmSubgroup_iff_le_ulmHeight] at hx ⊢
    exact (le_min hx (WithTop.coe_le_coe.mpr hγ)).trans
      ((odd_heights_nondecreasing p g he x).trans (min_le_left _ _))
  exact ⟨floor _ (Order.succ_le_of_lt hβ), floor _ hβ.le⟩

end Conditions

/-! ### The main theorem

Standing assumptions (the hypotheses of Theorem 6.2): `p` is a prime, `A` and `B` are countable
reduced abelian `p`-groups (`hA`, `hB`), and `ā`, `b̄` are tuples of the same length `n` in `A`
and in `B`. The ordinal `α` ranges over all of `Ordinal.{0}`, which contains every countable
ordinal. -/

section MainTheorem

variable (p : ℕ) [Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Countable A] [Countable B]
variable (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
variable {n : ℕ} (a : Fin n → A) (b : Fin n → B)

/-- **Theorem 6.2, part 1.** `(A, ā) ≤_{2α+1} (B, b̄)` if and only if conditions 1(a)–1(e)
hold. From `bf_odd_iff_algebraic`; `AlgBFOddCondData` has the same clauses. -/
@[paper_claim "thm:bf/c07"]
theorem bf_odd_iff (α : Ordinal.{0}) :
    BFRel (2 * α + 1) n a b ↔ PartOneConditions p hA hB a b α := by
  rw [bf_odd_iff_algebraic p hA hB α a b]
  constructor
  · rintro ⟨C⟩
    exact ⟨C.iso, C.lengths, C.ulm_below, fun β h₁ h₂ _ _ => C.kernel_room β h₁ h₂, C.heights⟩
  · rintro ⟨g, hb, hc, hd, he⟩
    exact ⟨{
      iso := g
      lengths := hb
      ulm_below := hc
      heights := he
      kernel_room := fun β h₁ h₂ => hd β h₁ h₂ _ _ }⟩

/-- **Theorem 6.2, part 2.** `(A, ā) ≤_{2α+2} (B, b̄)` if and only if conditions 2(a)–2(e) hold,
with the paper's equality of rooms in 2(d). From `bf_even_iff_algebraic`, whose room clause is
`dim R_β(A, ⟨ā⟩) ≤ dim R_β(B, ⟨b̄⟩)`; the reverse inequality comes from the relation at
`2α + 1` (`bfRel_antitone`) and clause 1(d) (`bf_odd_iff_algebraic`). -/
@[paper_claim "thm:bf/c08"]
theorem bf_even_iff (α : Ordinal.{0}) :
    BFRel (2 * α + 2) n a b ↔ PartTwoConditions p hA hB a b α := by
  constructor
  · intro h
    obtain ⟨C⟩ := (bf_even_iff_algebraic p hA hB α a b).1 h
    have hodd : BFRel (2 * α + 1) n a b :=
      bfRel_antitone (add_le_add le_rfl (by norm_num)) a b h
    obtain ⟨D⟩ := (bf_odd_iff_algebraic p hA hB α a b).1 hodd
    exact ⟨C.iso, C.lengths, C.ulm_below, fun β h₁ h₂ =>
      ⟨C.window.hill_forward β h₁ h₂,
        le_antisymm (le_self_add.trans (D.kernel_room β h₁ h₂)) (C.window.room_reverse β h₁ h₂)⟩,
      C.heights⟩
  · rintro ⟨g, hb, hc, hd, he⟩
    exact (bf_even_iff_algebraic p hA hB α a b).2
      ⟨{
        iso := g
        lengths := hb
        ulm_below := hc
        heights := he
        window := ⟨fun β h₁ h₂ => (hd β h₁ h₂).1, fun β h₁ h₂ => (hd β h₁ h₂).2.ge⟩ }⟩

/-- **Theorem 6.2, part 3.** For `α` a limit or zero, `(A, ā) ≤_α (B, b̄)` if and only if
conditions 3(a)–3(d) hold. From `bf_limit_iff_algebraic`; `AlgBFLimitCondData` has the same
clauses. -/
@[paper_claim "thm:bf/c09"]
theorem bf_limit_iff (α : Ordinal.{0}) (hα : Order.IsSuccLimit α ∨ α = 0) :
    BFRel α n a b ↔ PartThreeConditions p hA hB a b α := by
  rw [bf_limit_iff_algebraic p hA hB α hα a b]
  constructor
  · rintro ⟨C⟩
    exact ⟨C.iso, C.lengths, C.ulm_below, C.heights⟩
  · rintro ⟨g, hb, hc, hd⟩
    exact ⟨{ iso := g, lengths := hb, ulm_below := hc, heights := hd }⟩

/-! #### Part 1, clause by clause -/

variable {a b}

include hA hB

/-- **Clause 1(a).** If `(A, ā) ≤_{2α+1} (B, b̄)`, then `bᵢ ↦ aᵢ` extends to an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩`. From `bf_odd_iff`. -/
@[paper_claim "thm:bf/clause-1a/c01"]
theorem odd_clause_a {α : Ordinal.{0}} (h : BFRel (2 * α + 1) n a b) :
    ∃ g : tupleSubgroup b ≃+ tupleSubgroup a, ∀ i : Fin n,
      g ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
        ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ := by
  obtain ⟨g, -⟩ := (bf_odd_iff p hA hB a b α).1 h
  exact ⟨g.equiv, g.map_gen⟩

/-- **Clause 1(b).** If `(A, ā) ≤_{2α+1} (B, b̄)`, then `λ_A = λ_B < ω·α`, or `ω·α ≤ λ_B` and
`λ_A ≥ min {λ_B, ω·α + ω}`. From `bf_odd_iff`. -/
@[paper_claim "thm:bf/clause-1b/c01"]
theorem odd_clause_b {α : Ordinal.{0}} (h : BFRel (2 * α + 1) n a b) :
    (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hB ∧ min (ulmLength p hB) (ω * α + ω) ≤ ulmLength p hA) := by
  obtain ⟨_, hb, -⟩ := (bf_odd_iff p hA hB a b α).1 h
  exact hb

/-- **Clause 1(c).** If `(A, ā) ≤_{2α+1} (B, b̄)`, then `dim U_β(B) = dim U_β(A)` for every
`β < ω·α`. From `bf_odd_iff`. -/
@[paper_claim "thm:bf/clause-1c/c01"]
theorem odd_clause_c {α : Ordinal.{0}} (h : BFRel (2 * α + 1) n a b) :
    ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  obtain ⟨_, -, hc, -⟩ := (bf_odd_iff p hA hB a b α).1 h
  exact hc

/-- **Clause 1(d).** If `(A, ā) ≤_{2α+1} (B, b̄)` and `g : ⟨b̄⟩ → ⟨ā⟩` is the isomorphism of
clause (a), then `dim R_β(B, ⟨b̄⟩) + dim ker ḡ_β ≤ dim R_β(A, ⟨ā⟩)` for every
`β ∈ [ω·α, ω·α + ω)`. The jump map `ḡ_β` is taken with any proofs that it is defined; such
proofs exist by `odd_jump_map_defined` and `odd_clause_e`. From `bf_odd_iff` and the uniqueness
of `g`. -/
@[paper_claim "thm:bf/clause-1d/c01"]
theorem odd_clause_d {α : Ordinal.{0}} (h : BFRel (2 * α + 1) n a b) (g : TupleIsoMap a b) :
    ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      ∀ (hs : IsHeightFloorAt p g.equiv.toAddMonoidHom (Order.succ β))
        (hβ : IsHeightFloorAt p g.equiv.toAddMonoidHom β),
        roomInvariant p (tupleSubgroup b) β +
            jumpKernelInvariant p g.equiv.toAddMonoidHom hs hβ ≤
          roomInvariant p (tupleSubgroup a) β := by
  obtain ⟨g', -, -, hd, -⟩ := (bf_odd_iff p hA hB a b α).1 h
  obtain rfl := tupleIsoMap_eq g g'
  exact hd

/-- **Clause 1(e).** If `(A, ā) ≤_{2α+1} (B, b̄)` and `g : ⟨b̄⟩ → ⟨ā⟩` is the isomorphism of
clause (a), then for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or `h(x) ≥ ω·α` and
`h(g x) ≥ min {h(x), ω·α + ω}`. From `bf_odd_iff` and the uniqueness of `g`. -/
@[paper_claim "thm:bf/clause-1e/c01"]
theorem odd_clause_e {α : Ordinal.{0}} (h : BFRel (2 * α + 1) n a b) (g : TupleIsoMap a b) :
    ∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧ ulmHeight p (x : B) < ω * α) ∨
      (ω * α ≤ ulmHeight p (x : B) ∧
        min (ulmHeight p (x : B)) ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (g.equiv x : A)) := by
  obtain ⟨g', -, -, -, he⟩ := (bf_odd_iff p hA hB a b α).1 h
  obtain rfl := tupleIsoMap_eq g g'
  exact he

/-! #### Part 2, clause by clause -/

/-- **Clause 2(a).** If `(A, ā) ≤_{2α+2} (B, b̄)`, then `bᵢ ↦ aᵢ` extends to an isomorphism
`g : ⟨b̄⟩ → ⟨ā⟩`. From `bf_even_iff`. -/
@[paper_claim "thm:bf/clause-2a/c01"]
theorem even_clause_a {α : Ordinal.{0}} (h : BFRel (2 * α + 2) n a b) :
    ∃ g : tupleSubgroup b ≃+ tupleSubgroup a, ∀ i : Fin n,
      g ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
        ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ := by
  obtain ⟨g, -⟩ := (bf_even_iff p hA hB a b α).1 h
  exact ⟨g.equiv, g.map_gen⟩

/-- **Clause 2(b).** If `(A, ā) ≤_{2α+2} (B, b̄)`, then `λ_A = λ_B < ω·α + ω`, or
`ω·α + ω ≤ λ_A, λ_B`. From `bf_even_iff`. -/
@[paper_claim "thm:bf/clause-2b/c01"]
theorem even_clause_b {α : Ordinal.{0}} (h : BFRel (2 * α + 2) n a b) :
    (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α + ω) ∨
      (ω * α + ω ≤ ulmLength p hA ∧ ω * α + ω ≤ ulmLength p hB) := by
  obtain ⟨_, hb, -⟩ := (bf_even_iff p hA hB a b α).1 h
  exact hb

/-- **Clause 2(c).** If `(A, ā) ≤_{2α+2} (B, b̄)`, then `dim U_β(B) = dim U_β(A)` for every
`β < ω·α`. From `bf_even_iff`. -/
@[paper_claim "thm:bf/clause-2c/c01"]
theorem even_clause_c {α : Ordinal.{0}} (h : BFRel (2 * α + 2) n a b) :
    ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  obtain ⟨_, -, hc, -⟩ := (bf_even_iff p hA hB a b α).1 h
  exact hc

/-- **Clause 2(d).** If `(A, ā) ≤_{2α+2} (B, b̄)`, then for every `β ∈ [ω·α, ω·α + ω)`,
`dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` and `dim R_β(B, ⟨b̄⟩) = dim R_β(A, ⟨ā⟩)`. The equality of
rooms is the paper's form; the library's even condition has one inequality, and the other comes
from clause 1(d) at the lower rank `2α + 1` (see `bf_even_iff`). -/
@[paper_claim "thm:bf/clause-2d/c01"]
theorem even_clause_d {α : Ordinal.{0}} (h : BFRel (2 * α + 2) n a b) :
    ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      hillInvariant p (tupleSubgroup b) β ≤ hillInvariant p (tupleSubgroup a) β ∧
        roomInvariant p (tupleSubgroup b) β = roomInvariant p (tupleSubgroup a) β := by
  obtain ⟨_, -, -, hd, -⟩ := (bf_even_iff p hA hB a b α).1 h
  exact hd

/-- **Clause 2(e).** If `(A, ā) ≤_{2α+2} (B, b̄)` and `g : ⟨b̄⟩ → ⟨ā⟩` is the isomorphism of
clause (a), then for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α + ω`, or `h(x), h(g x) ≥ ω·α + ω`.
From `bf_even_iff` and the uniqueness of `g`. -/
@[paper_claim "thm:bf/clause-2e/c01"]
theorem even_clause_e {α : Ordinal.{0}} (h : BFRel (2 * α + 2) n a b) (g : TupleIsoMap a b) :
    ∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A)) := by
  obtain ⟨g', -, -, -, he⟩ := (bf_even_iff p hA hB a b α).1 h
  obtain rfl := tupleIsoMap_eq g g'
  exact he

/-! #### Part 3, clause by clause -/

/-- **Clause 3(a).** If `α` is a limit or zero and `(A, ā) ≤_α (B, b̄)`, then `bᵢ ↦ aᵢ` extends
to an isomorphism `g : ⟨b̄⟩ → ⟨ā⟩`. From `bf_limit_iff`. -/
@[paper_claim "thm:bf/clause-3a/c01"]
theorem limit_clause_a {α : Ordinal.{0}} (hα : Order.IsSuccLimit α ∨ α = 0)
    (h : BFRel α n a b) :
    ∃ g : tupleSubgroup b ≃+ tupleSubgroup a, ∀ i : Fin n,
      g ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
        ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ := by
  obtain ⟨g, -⟩ := (bf_limit_iff p hA hB a b α hα).1 h
  exact ⟨g.equiv, g.map_gen⟩

/-- **Clause 3(b).** If `α` is a limit or zero and `(A, ā) ≤_α (B, b̄)`, then `λ_A = λ_B < ω·α`,
or `ω·α ≤ λ_A, λ_B`. From `bf_limit_iff`. -/
@[paper_claim "thm:bf/clause-3b/c01"]
theorem limit_clause_b {α : Ordinal.{0}} (hα : Order.IsSuccLimit α ∨ α = 0)
    (h : BFRel α n a b) :
    (ulmLength p hA = ulmLength p hB ∧ ulmLength p hA < ω * α) ∨
      (ω * α ≤ ulmLength p hA ∧ ω * α ≤ ulmLength p hB) := by
  obtain ⟨_, hb, -⟩ := (bf_limit_iff p hA hB a b α hα).1 h
  exact hb

/-- **Clause 3(c).** If `α` is a limit or zero and `(A, ā) ≤_α (B, b̄)`, then
`dim U_β(B) = dim U_β(A)` for every `β < ω·α`. From `bf_limit_iff`. -/
@[paper_claim "thm:bf/clause-3c/c01"]
theorem limit_clause_c {α : Ordinal.{0}} (hα : Order.IsSuccLimit α ∨ α = 0)
    (h : BFRel α n a b) :
    ∀ β < ω * α, ulmInvariant p β (G := B) = ulmInvariant p β (G := A) := by
  obtain ⟨_, -, hc, -⟩ := (bf_limit_iff p hA hB a b α hα).1 h
  exact hc

/-- **Clause 3(d).** If `α` is a limit or zero, `(A, ā) ≤_α (B, b̄)`, and `g : ⟨b̄⟩ → ⟨ā⟩` is the
isomorphism of clause (a), then for every `x ∈ ⟨b̄⟩`: `h(x) = h(g x) < ω·α`, or
`h(x), h(g x) ≥ ω·α`. From `bf_limit_iff` and the uniqueness of `g`. -/
@[paper_claim "thm:bf/clause-3d/c01"]
theorem limit_clause_d {α : Ordinal.{0}} (hα : Order.IsSuccLimit α ∨ α = 0)
    (h : BFRel α n a b) (g : TupleIsoMap a b) :
    ∀ x : tupleSubgroup b,
      (ulmHeight p (x : B) = ulmHeight p (g.equiv x : A) ∧
        ulmHeight p (x : B) < ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (x : B) ∧
        ((ω * α : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ ulmHeight p (g.equiv x : A)) := by
  obtain ⟨g', -, -, hd⟩ := (bf_limit_iff p hA hB a b α hα).1 h
  obtain rfl := tupleIsoMap_eq g g'
  exact hd

end MainTheorem

/-! ### The overview of the proof -/

/-- **Overview of the proof.** For every rank `γ`, and for all countable reduced abelian
`p`-groups `A`, `B` and tuples `ā`, `b̄`, the relation `(A, ā) ≤_γ (B, b̄)` holds if and only if the
conditions of Theorem 6.2 belonging to `γ` hold: part 1 when `γ = 2α + 1`, part 2 when
`γ = 2α + 2`, part 3 when `γ` is a limit or zero. The paper proves this by one induction on
`γ`; Lean proves sufficiency by one well-founded induction on `γ` (`algBFSufficiencyAtRank`)
and necessity directly (`algBFNecessityAtRank`), and the statement here is assembled from
`bf_odd_iff`, `bf_even_iff`, `bf_limit_iff`. -/
@[paper_claim "thm:bf/proof-overview/c01"]
theorem characterization_at_every_rank (p : ℕ) [Fact p.Prime] (γ : Ordinal.{0}) :
    (∀ α : Ordinal.{0}, γ = 2 * α + 1 →
      ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Countable A] [Countable B]
        (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
        {n : ℕ} (a : Fin n → A) (b : Fin n → B),
        BFRel γ n a b ↔ PartOneConditions p hA hB a b α) ∧
    (∀ α : Ordinal.{0}, γ = 2 * α + 2 →
      ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Countable A] [Countable B]
        (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
        {n : ℕ} (a : Fin n → A) (b : Fin n → B),
        BFRel γ n a b ↔ PartTwoConditions p hA hB a b α) ∧
    ((Order.IsSuccLimit γ ∨ γ = 0) →
      ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Countable A] [Countable B]
        (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
        {n : ℕ} (a : Fin n → A) (b : Fin n → B),
        BFRel γ n a b ↔ PartThreeConditions p hA hB a b γ) := by
  refine ⟨?_, ?_, fun hγ _ _ _ _ _ _ hA hB _ a b => bf_limit_iff p hA hB a b γ hγ⟩
  · rintro α rfl _ _ _ _ _ _ hA hB _ a b
    exact bf_odd_iff p hA hB a b α
  · rintro α rfl _ _ _ _ _ _ hA hB _ a b
    exact bf_even_iff p hA hB a b α

-- In each case of the proof, the subgroups `⟨ā⟩`, `⟨b̄⟩` and `⟨b̄d̄⟩` (called `A`, `B`, `D` there)
-- are `tupleSubgroup a`, `tupleSubgroup b` and `tupleSubgroup (Fin.append b d)`.
attribute [paper_claim "thm:bf/proof-overview/c08"] tupleSubgroup

/-- **Theorem 6.2 (`thm:bf`), in one piece.** Let `A`, `B` be countable reduced abelian
`p`-groups, `ā`, `b̄` tuples of the same length in `A` and `B`, and `α` an ordinal. Then
`(A, ā) ≤_{2α+1} (B, b̄)` iff the conditions of part 1 hold, `(A, ā) ≤_{2α+2} (B, b̄)` iff the
conditions of part 2 hold (with the paper's equality of rooms in 2(d)), and, when `α` is a limit
or zero, `(A, ā) ≤_α (B, b̄)` iff the conditions of part 3 hold. Assembled from `bf_odd_iff`,
`bf_even_iff` and `bf_limit_iff`. -/
theorem main_theorem (p : ℕ) [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Countable A] [Countable B] (hA : IsReducedPGroup p A) (hB : IsReducedPGroup p B)
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) (α : Ordinal.{0}) :
    (BFRel (2 * α + 1) n a b ↔ PartOneConditions p hA hB a b α) ∧
    (BFRel (2 * α + 2) n a b ↔ PartTwoConditions p hA hB a b α) ∧
    ((Order.IsSuccLimit α ∨ α = 0) → (BFRel α n a b ↔ PartThreeConditions p hA hB a b α)) :=
  ⟨bf_odd_iff p hA hB a b α, bf_even_iff p hA hB a b α,
    fun hα => bf_limit_iff p hA hB a b α hα⟩

end RAPs.Paper.BF.Statement
