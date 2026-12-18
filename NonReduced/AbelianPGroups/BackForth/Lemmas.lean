/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.BackForth.Defs
import AbelianPGroups.Tuples.Iso
import AbelianPGroups.Targets.NoteResults

/-!
# The back-and-forth relations: transport, transitivity, terms, direct sums, unions

API for `BFRel` on top of `BackForth/Defs.lean`. Throughout, `BFRel γ a b` is
`(A, ā) ≤_γ (B, b̄)` ([M]): challenges are chosen in the right-hand group `B`,
answered in the left-hand group `A`, and the recursive call has the groups swapped.

## Main results
* `BFRel.map_addEquiv`, `bfRel_of_addEquiv` (alias `BFRel.of_addEquiv`): `≤_γ` is invariant
  under isomorphisms of both groups, and isomorphic pointed groups are related at every level
  (both ways). Both groups stay in one universe.
* `BFRel.trans`: `(A, ā) ≤_γ (B, b̄) ≤_γ (C, c̄)` gives `(A, ā) ≤_γ (C, c̄)`; `BFRel.trans_le`.
* `BFRel.swap_of_add_one`, `BFRel.mono_add_one`: small level arithmetic.
* `BFRel.terms` ([Sc, Lemma 2.6]; target `Targets.Terms`, proved as
  `AbelianPGroups.terms`), and its consequence `bfRel_append_tupleComb_iff`: adding entries of
  the spans (the same combinations on both sides) does not change `≤_γ`.
* Reindexing corollaries of `BFRel.comp`: `BFRel.perm`, `BFRel.of_append_right`.
* `BFRel.directSum` ([Sc, Lemma 2.7]; target `Targets.BFRelDirectSum`, proved as
  `AbelianPGroups.bfRelDirectSum`) and its subgroup form `BFRel.prod_of_forall`.
* `BFRel.coe_of_chain`, `BFRel.add_one_coe_of_chain` ([BF, Lemma 5.1], union lemma;
  target `Targets.UnionLemma`, proved as `AbelianPGroups.unionLemma`).
* `AbelianPGroups.sandwich` ([BF, Lemma 5.2]; target `Targets.Sandwich`).

## Implementation notes
The term bookkeeping (`extendTerms`, `directSumTerms` and their evaluation lemmas) and the chain
lemma `exists_forall_mem_of_iSup_eq_top` are `private`. `QFEquiv.append_iff` lives in
`Tuples/Iso.lean`. Every proof by induction on the level uses `WellFoundedLT.induction`,
generalizing over both groups (the recursive call swaps them), and unfolds `BFRel` only with
`rw [bfRel_iff]` or the case lemmas.
-/

universe u

namespace AbelianPGroups

/-! ### Tuples and `Fin.append` -/

/-- Applying a function entrywise commutes with concatenation. -/
theorem fin_append_map {α β : Type*} {n m : ℕ} (f : α → β) (x : Fin n → α) (y : Fin m → α) :
    (fun i => f (Fin.append x y i)) = Fin.append (fun i => f (x i)) (fun i => f (y i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

section TwoGroups

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℕ}

/-! ### Invariance under isomorphisms -/

/-- **Invariance under isomorphisms.** If `(A, ā) ≤_γ (B, b̄)` and `e : A ≃+ A'`, `f : B ≃+ B'`,
then `(A', e ā) ≤_γ (B', f b̄)`. -/
theorem BFRel.map_addEquiv {γ : Ordinal.{u}} {A' B' : Type u} [AddCommGroup A']
    [AddCommGroup B'] {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b) (e : A ≃+ A')
    (f : B ≃+ B') : BFRel γ (fun i => e (a i)) (fun i => f (b i)) := by
  induction γ using WellFoundedLT.induction generalizing A B A' B' n with
  | ind γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨fun h0 => (h.1 h0).map_addEquiv e f, fun γ' hγ' m d => ?_⟩
    obtain ⟨c, hc⟩ := h.2 γ' hγ' m (fun i => f.symm (d i))
    refine ⟨fun i => e (c i), ?_⟩
    have := ih γ' hγ' hc f e
    rw [fin_append_map, fin_append_map] at this
    simpa only [AddEquiv.apply_symm_apply] using this

/-- **Isomorphic pointed groups are related at every level**: if `e : A ≃+ B` sends `ā` to `b̄`,
then `(A, ā) ≤_γ (B, b̄)` for every `γ` (and, applied to `e.symm`, `(B, b̄) ≤_γ (A, ā)`). -/
theorem bfRel_of_addEquiv (γ : Ordinal.{u}) (e : A ≃+ B) {a : Fin n → A} {b : Fin n → B}
    (he : ∀ i, e (a i) = b i) : BFRel γ a b := by
  have := (BFRel.refl γ a).map_addEquiv (AddEquiv.refl A) e
  simpa only [AddEquiv.refl_apply, he] using this

/-- Alias of `bfRel_of_addEquiv`. It works within
one universe: `A` and `B` both live in `Type u`. -/
alias BFRel.of_addEquiv := bfRel_of_addEquiv

/-! ### Transitivity and level arithmetic -/

/-- **Transitivity** at a fixed level: `(A, ā) ≤_γ (B, b̄)` and `(B, b̄) ≤_γ (C, c̄)` give
`(A, ā) ≤_γ (C, c̄)`. A challenge `d̄` in `C` is answered by `ē` in `B` (second relation), and
`ē` as a challenge in `B` is answered by `f̄` in `A` (first relation); the induction hypothesis
composes `(C, c̄d̄) ≤ (B, b̄ē) ≤ (A, āf̄)`. -/
theorem BFRel.trans {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} {c : Fin n → C}
    (h : BFRel γ a b) (h' : BFRel γ b c) : BFRel γ a c := by
  induction γ using WellFoundedLT.induction generalizing A B C n with
  | ind γ ih =>
    rw [bfRel_iff] at h h' ⊢
    refine ⟨fun h0 => (h.1 h0).trans (h'.1 h0), fun γ' hγ' m d => ?_⟩
    obtain ⟨e, he⟩ := h'.2 γ' hγ' m d
    obtain ⟨f, hf⟩ := h.2 γ' hγ' m e
    exact ⟨f, ih γ' hγ' he hf⟩

/-- Transitivity at the smaller of two levels. -/
theorem BFRel.trans_le {γ δ η : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} {c : Fin n → C}
    (h : BFRel γ a b) (h' : BFRel δ b c) (hγ : η ≤ γ) (hδ : η ≤ δ) : BFRel η a c :=
  (h.mono hγ).trans (h'.mono hδ)

/-- `≤_{γ+1}` implies `≤_γ`. -/
theorem BFRel.mono_add_one {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (γ + 1) a b) : BFRel γ a b :=
  h.mono (Order.le_succ γ)

/-- `(A, ā) ≤_{γ+1} (B, b̄)` gives `(B, b̄) ≤_γ (A, ā)`. -/
theorem BFRel.swap_of_add_one {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : BFRel (γ + 1) a b) : BFRel γ b a :=
  h.swap_of_lt (Order.lt_add_one_iff.2 le_rfl)

/-! ### Reindexing -/

/-- `≤_γ` is preserved by permuting the entries of both tuples in the same way. -/
theorem BFRel.perm {γ : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b)
    (σ : Equiv.Perm (Fin n)) : BFRel γ (a ∘ σ) (b ∘ σ) :=
  h.comp σ

/-- Restriction to a final segment. -/
theorem BFRel.of_append_right {γ : Ordinal.{u}} {m : ℕ} {a : Fin n → A} {a' : Fin m → A}
    {b : Fin n → B} {b' : Fin m → B} (h : BFRel γ (Fin.append a a') (Fin.append b b')) :
    BFRel γ a' b' := by
  have := h.comp (Fin.natAdd n)
  simpa [Function.comp_def] using this

/-! ### Terms ([Sc, Lemma 2.6]) -/

/-- The coefficient vectors used at the recursive step of `BFRel.terms`: the terms `s` on the
first `n` variables, followed by the `k` new variables themselves. -/
private def extendTerms {m k : ℕ} (s : Fin m → Fin n → ℤ) : Fin (m + k) → Fin (n + k) → ℤ :=
  Fin.append (fun j => Fin.append (s j) 0) (fun l => Pi.single (Fin.natAdd n l) 1)

/-- Evaluating `extendTerms s` at `x ++ y` gives the terms `s` at `x`, followed by `y`. -/
private theorem tupleComb_extendTerms {X : Type u} [AddCommGroup X] {m k : ℕ}
    (s : Fin m → Fin n → ℤ) (x : Fin n → X) (y : Fin k → X) :
    (fun j => tupleComb (Fin.append x y) (extendTerms s j)) =
      Fin.append (fun j => tupleComb x (s j)) y := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [extendTerms, tupleComb_append_zero, tupleComb_single]

/-- **Terms lemma** ([Sc, Lemma 2.6]): if `(A, ā) ≤_γ (B, b̄)` then
`(A, t̄(ā)) ≤_γ (B, t̄(b̄))` for every tuple `t̄` of integer combinations (the terms of the
language `(0, +, -)`), `t j = ∑ i, s j i • x i`. Induction on `γ`: a challenge `d̄` is answered
as for `b̄`, and the induction hypothesis is applied to the terms `t̄` together with the new
variables (`extendTerms`). -/
theorem BFRel.terms {γ : Ordinal.{u}} {m : ℕ} {a : Fin n → A} {b : Fin n → B} (h : BFRel γ a b)
    (s : Fin m → Fin n → ℤ) :
    BFRel γ (fun j => tupleComb a (s j)) (fun j => tupleComb b (s j)) := by
  induction γ using WellFoundedLT.induction generalizing A B n m with
  | ind γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨fun h0 => (h.1 h0).terms s, fun γ' hγ' k d => ?_⟩
    obtain ⟨c, hc⟩ := h.2 γ' hγ' k d
    have := ih γ' hγ' hc (extendTerms (k := k) s)
    exact ⟨c, by rwa [tupleComb_extendTerms, tupleComb_extendTerms] at this⟩

/-- **Target `Targets.Terms`** ([Sc, Lemma 2.6]) holds. -/
theorem terms : Targets.Terms.{u} :=
  fun _ _ _ _ _ _ _ _ _ t h => h.terms t

/-- **Adding entries of the span does not matter**: appending the same combinations of `ā` and
`b̄` to both tuples does not change `≤_γ`. -/
theorem bfRel_append_tupleComb_iff {γ : Ordinal.{u}} {m : ℕ} {a : Fin n → A} {b : Fin n → B}
    (s : Fin m → Fin n → ℤ) :
    BFRel γ (Fin.append a fun j => tupleComb a (s j))
        (Fin.append b fun j => tupleComb b (s j)) ↔ BFRel γ a b := by
  refine ⟨BFRel.of_append, fun h => ?_⟩
  have key : ∀ {X : Type u} [AddCommGroup X] (x : Fin n → X),
      (fun j => tupleComb x (Fin.append (fun i => (Pi.single i 1 : Fin n → ℤ)) s j)) =
        Fin.append x fun j => tupleComb x (s j) := fun x => funext fun j => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [tupleComb_single]
  have := h.terms (Fin.append (fun i => (Pi.single i 1 : Fin n → ℤ)) s)
  rwa [key, key] at this

/-! ### Direct sums ([Sc, Lemma 2.7]) -/

/-- The coefficient vectors used in the proof of `BFRel.directSum`: from the tuple
`(w̄v̄, 0) ++ (0, x̄ȳ)` (length `(k + m) + (n + m)`) they produce `(w̄, 0) ++ (0, x̄)` followed
by the sums `(v j, 0) + (0, y j)`. -/
private def directSumTerms (k n m : ℕ) : Fin ((k + n) + m) → Fin ((k + m) + (n + m)) → ℤ :=
  Fin.append
    (Fin.append (fun i => Pi.single (Fin.castAdd (n + m) (Fin.castAdd m i)) 1)
      (fun i => Pi.single (Fin.natAdd (k + m) (Fin.castAdd m i)) 1))
    (fun j => Pi.single (Fin.castAdd (n + m) (Fin.natAdd k j)) 1 +
      Pi.single (Fin.natAdd (k + m) (Fin.natAdd n j)) 1)

/-- Evaluating `directSumTerms` at `(w̄v̄, 0) ++ (0, x̄ȳ)` in `C × X` gives
`(w̄, 0) ++ (0, x̄)` followed by the pairs `(v j, y j)`. -/
private theorem tupleComb_directSumTerms {X : Type u} [AddCommGroup X] {k m : ℕ} (w : Fin k → C)
    (v : Fin m → C) (x : Fin n → X) (y : Fin m → X) :
    (fun j => tupleComb
        (Fin.append (fun i => ((Fin.append w v i, 0) : C × X))
          (fun i => ((0, Fin.append x y i) : C × X))) (directSumTerms k n m j)) =
      Fin.append (Fin.append (fun i => ((w i, 0) : C × X)) (fun i => ((0, x i) : C × X)))
        (fun j => ((v j, y j) : C × X)) := by
  funext j
  refine Fin.addCases (fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j) (fun i => ?_) j <;>
    simp [directSumTerms, tupleComb_single]

/-- `tupleComb` of the tuple `(w̄, 0) ++ (0, ā)` in `C × A`, by blocks. -/
private theorem tupleComb_inl_inr {k : ℕ} (w : Fin k → C) (a : Fin n → A) (c : Fin k → ℤ)
    (c' : Fin n → ℤ) :
    tupleComb (fun i => ((w i, 0) : C × A)) c + tupleComb (fun i => ((0, a i) : C × A)) c' =
      (tupleComb w c, tupleComb a c') := by
  rw [show (fun i => ((w i, 0) : C × A)) = fun i => AddMonoidHom.inl C A (w i) from rfl,
    show (fun i => ((0, a i) : C × A)) = fun i => AddMonoidHom.inr C A (a i) from rfl,
    tupleComb_map, tupleComb_map]
  simp

/-- **Direct sums** ([Sc, Lemma 2.7], [Div, Lemma 2.4]): if `(A, ā) ≤_γ (B, b̄)`
then `(C ⊕ A, ūā) ≤_γ (C ⊕ B, ūb̄)`, with `ū` placed in the first coordinate and `ā`, `b̄` in the
second. Induction on `γ` for all `A`, `B` and all `ū` at once: a challenge `d_i = (v_i, e_i)` in
`C × B` is split, `ē` is answered by `c̄` in `A`, the induction hypothesis (with `ūv̄` in place of
`ū`) is applied, and the terms lemma recombines `(v_i, 0) + (0, e_i)`. -/
theorem BFRel.directSum {γ : Ordinal.{u}} {k : ℕ} (w : Fin k → C) {a : Fin n → A}
    {b : Fin n → B} (h : BFRel γ a b) :
    BFRel γ (Fin.append (fun i => ((w i, 0) : C × A)) (fun i => ((0, a i) : C × A)))
      (Fin.append (fun i => ((w i, 0) : C × B)) (fun i => ((0, b i) : C × B))) := by
  induction γ using WellFoundedLT.induction generalizing A B n k with
  | ind γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨fun h0 => ?_, fun γ' hγ' m d => ?_⟩
    · rw [QFEquiv.append_iff]
      intro c c'
      rw [tupleComb_inl_inr, tupleComb_inl_inr, Prod.mk_eq_zero, Prod.mk_eq_zero, h.1 h0 c']
    · obtain ⟨c, hc⟩ := h.2 γ' hγ' m (fun i => (d i).2)
      refine ⟨fun i => ((d i).1, c i), ?_⟩
      have := (ih γ' hγ' (Fin.append w fun i => (d i).1) hc).terms (directSumTerms k n m)
      rw [tupleComb_directSumTerms, tupleComb_directSumTerms] at this
      simpa only [Prod.mk.eta] using this

/-- **Target `Targets.BFRelDirectSum`** ([Sc, Lemma 2.7]) holds. -/
theorem bfRelDirectSum : Targets.BFRelDirectSum.{u} :=
  fun _ _ _ _ _ _ _ _ _ w _ _ h => h.directSum w

/-- The "in particular" of [Sc, Lemma 2.7] (used in the proof of [Sc, Proposition 4.1]): if `F ≤ B`
and `(F, t̄) ≤_η (B, t̄)` for every tuple `t̄` of `F`, then `(C ⊕ F, x̄) ≤_η (C ⊕ B, x̄)` for every
tuple `x̄` of `C × F` (read in `C × B` on the right). -/
theorem BFRel.prod_of_forall {η : Ordinal.{u}} {F : AddSubgroup B}
    (hF : ∀ {m : ℕ} (t : Fin m → F), BFRel η t (fun i => (t i : B))) {m : ℕ}
    (x : Fin m → C × F) :
    BFRel η x (fun i => (((x i).1, ((x i).2 : B)) : C × B)) := by
  have h := (hF (fun i => (x i).2)).directSum (C := C) (fun i => (x i).1)
  have := h.terms (fun j : Fin m => (Pi.single (Fin.castAdd m j) 1 + Pi.single (Fin.natAdd m j) 1 :
      Fin (m + m) → ℤ))
  convert this using 1 <;> funext j <;>
    simp only [map_add, tupleComb_single, Fin.append_left, Fin.append_right] <;>
    ext <;> simp

end TwoGroups

/-! ### Unions of chains ([BF, Lemmas 5.1, 5.2]) -/

section Chains

variable {G : Type u} [AddCommGroup G]

/-- In an increasing union `⋃ H_k = G`, every finite tuple lies in some `H_M` with `M ≥ k₀`. -/
private theorem exists_forall_mem_of_iSup_eq_top {H : ℕ → AddSubgroup G} (hH : Monotone H)
    (hsup : (⨆ k, H k) = ⊤) (k₀ : ℕ) {m : ℕ} (d : Fin m → G) :
    ∃ M, k₀ ≤ M ∧ ∀ i, d i ∈ H M := by
  have hmem : ∀ i, ∃ j, d i ∈ H j := fun i =>
    (AddSubgroup.mem_iSup_of_directed hH.directed_le).1 (hsup ▸ AddSubgroup.mem_top (d i))
  choose j hj using hmem
  refine ⟨k₀ + ∑ i, j i, Nat.le_add_right _ _, fun i => hH ?_ (hj i)⟩
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)

/-- Along a chain with `(H_k, x̄) ≤_η (H_{k+1}, x̄)` for all `k` and all `x̄` in `H_k`, also
`(H_k, x̄) ≤_η (H_M, x̄)` for `k ≤ M` (transitivity). -/
theorem BFRel.of_chain {H : ℕ → AddSubgroup G} (hH : Monotone H) {η : Ordinal.{u}}
    (hyp : ∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
      BFRel η x (fun i => AddSubgroup.inclusion (hH k.le_succ) (x i)))
    {k M : ℕ} (hkM : k ≤ M) {n : ℕ} (x : Fin n → H k) :
    BFRel η x (fun i => AddSubgroup.inclusion (hH hkM) (x i)) := by
  induction M, hkM using Nat.le_induction with
  | base => exact BFRel.refl η x
  | succ M hkM ihM => exact ihM.trans (hyp M fun i => AddSubgroup.inclusion (hH hkM) (x i))

/-- Part (ii) of the union lemma from part (i): if `(F, z̄) ≤_η (G, z̄)` for every tuple `z̄` of a
subgroup `F`, then `(G, ȳ) ≤_{η+1} (F, ȳ)` for every tuple `ȳ` of `F` (answer each challenge in
`F` by itself). -/
theorem BFRel.add_one_coe_of {F : AddSubgroup G} {η : Ordinal.{u}}
    (h : ∀ {m : ℕ} (z : Fin m → F), BFRel η z (fun i => (z i : G))) {n : ℕ} (y : Fin n → F) :
    BFRel (η + 1) (fun i => (y i : G)) y := by
  refine bfRel_add_one_iff.2 fun m d => ⟨fun i => (d i : G), ?_⟩
  have := h (Fin.append y d)
  rwa [fin_append_map (fun z : F => (z : G))] at this

/-- **Union lemma, part (i)** ([BF, Lemma 5.1]): for an increasing chain `H_k`
with union `G` and `(H_k, x̄) ≤_η (H_{k+1}, x̄)` for all `k` and `x̄` in `H_k`, we have
`(H_k, x̄) ≤_η (G, x̄)`. Induction on `η`: a challenge `d̄` in `G` lies in some `H_M`, `M ≥ k`;
the chain gives `c̄` in `H_k` with `(H_M, x̄d̄) ≤_{η'} (H_k, x̄c̄)`, and part (ii) at `η'` gives
`(G, x̄d̄) ≤_{η'+1} (H_M, x̄d̄)`; compose. -/
theorem BFRel.coe_of_chain {H : ℕ → AddSubgroup G} (hH : Monotone H) (hsup : (⨆ k, H k) = ⊤)
    {η : Ordinal.{u}}
    (hyp : ∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
      BFRel η x (fun i => AddSubgroup.inclusion (hH k.le_succ) (x i)))
    (k : ℕ) {n : ℕ} (x : Fin n → H k) : BFRel η x (fun i => (x i : G)) := by
  induction η using WellFoundedLT.induction generalizing k n with
  | ind η ih =>
    rw [bfRel_iff]
    refine ⟨fun _ => qfEquiv_map_of_injective x (H k).subtype Subtype.val_injective,
      fun η' hη' m d => ?_⟩
    obtain ⟨M, hkM, hd⟩ := exists_forall_mem_of_iSup_eq_top hH hsup k d
    have hyp' : ∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
        BFRel η' x (fun i => AddSubgroup.inclusion (hH k.le_succ) (x i)) :=
      fun k _ x => (hyp k x).mono hη'.le
    have hchain := BFRel.of_chain hH hyp hkM x
    rw [bfRel_iff] at hchain
    obtain ⟨c, hc⟩ := hchain.2 η' hη' m (fun i => ⟨d i, hd i⟩)
    refine ⟨c, ?_⟩
    have h2 := BFRel.add_one_coe_of (fun z => ih η' hη' hyp' M z)
      (Fin.append (fun i => AddSubgroup.inclusion (hH hkM) (x i)) fun i => ⟨d i, hd i⟩)
    have h3 := h2.mono_add_one.trans hc
    rwa [fin_append_map (fun z : H M => (z : G))] at h3

/-- **Union lemma, part (ii)** ([BF, Lemma 5.1]): under the same hypotheses,
`(G, x̄) ≤_{η+1} (H_k, x̄)`. -/
theorem BFRel.add_one_coe_of_chain {H : ℕ → AddSubgroup G} (hH : Monotone H)
    (hsup : (⨆ k, H k) = ⊤) {η : Ordinal.{u}}
    (hyp : ∀ (k : ℕ) {n : ℕ} (x : Fin n → H k),
      BFRel η x (fun i => AddSubgroup.inclusion (hH k.le_succ) (x i)))
    (k : ℕ) {n : ℕ} (x : Fin n → H k) : BFRel (η + 1) (fun i => (x i : G)) x :=
  BFRel.add_one_coe_of (fun z => BFRel.coe_of_chain hH hsup hyp k z) x

/-- **Target `Targets.UnionLemma`** ([BF, Lemma 5.1]) holds. -/
theorem unionLemma : Targets.UnionLemma.{u} := by
  intro G _ H hH hsup η hyp k n x
  exact ⟨BFRel.coe_of_chain hH hsup hyp k x, BFRel.add_one_coe_of_chain hH hsup hyp k x⟩

/-- **Target `Targets.Sandwich`** ([BF, Lemma 5.2], sandwich with parameters) holds.
A challenge `d̄` in `B` lies in some `B_{j₀}`; take a cofinal `j ≥ j₀` and its `k`, and
answer `d̄` in `A_k` by `c̄` with `(B_j, b̄d̄) ≤_η (A_k, āc̄)`; then
`(B, b̄d̄) ≤_{ζ+1} (B_j, b̄d̄)` (union lemma (ii), lowered to `η`), and
`(A_k, āc̄) ≤_η (A, āc̄)` (union lemma (i)); compose. -/
theorem sandwich : Targets.Sandwich.{u} := by
  intro A B _ _ HA HB hA hB hsA hsB η ζ hηζ hypA hypB n a b hcof
  refine bfRel_add_one_iff.2 fun m d => ?_
  obtain ⟨j₀, -, hd⟩ := exists_forall_mem_of_iSup_eq_top hB hsB 0 d
  obtain ⟨j, hj, hb, k, ha, hab⟩ := hcof j₀
  rw [bfRel_add_one_iff] at hab
  obtain ⟨c, hc⟩ := hab m (fun i => ⟨d i, hB hj (hd i)⟩)
  refine ⟨fun i => (c i : A), ?_⟩
  have h1 := (BFRel.add_one_coe_of_chain hB hsB hypB j
    (Fin.append (fun i => (⟨b i, hb i⟩ : HB j)) fun i => ⟨d i, hB hj (hd i)⟩)).mono hηζ
  have h3 := BFRel.coe_of_chain hA hsA hypA k
    (Fin.append (fun i => (⟨a i, ha i⟩ : HA k)) c)
  have := (h1.trans hc).trans h3
  rwa [fin_append_map (fun z : HB j => (z : B)), fin_append_map (fun z : HA k => (z : A))] at this

end Chains

end AbelianPGroups
