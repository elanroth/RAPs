/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.BackForth.Lemmas
import AbelianPGroups.Assembly.Main
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD

/-!
# Back-and-forth relations on torsion groups, prime by prime

`BFRel γ x y` is `(A, x̄) ≤_γ (B, ȳ)` ([M, Definition 5.1]; challenges in the right-hand group).
It is defined for arbitrary abelian groups and takes no prime. Nothing here assumes countability.

## Main results
* `BFRel.prod` (products, any groups): if the first coordinates are related at level `γ` and the
  second coordinates are related at level `γ`, the tuples of the product are related at level `γ`.
  `BFRel.prod_mk` is the same statement for pairs of tuples, `BFRel.pi` for an arbitrary product.
* `BFRel.map_of_ker` (definable projections): a pair of surjective homomorphisms whose kernels are
  cut out by the same disjunction `∃ M, S M ∧ M • z = 0` carries `≤_γ` to the images.
* `BFRel.fst_of_coprime`, `BFRel.snd_of_coprime`, `bfRel_prod_iff_of_coprime`: for
  `A₁, B₁` `p`-primary and `A₂, B₂` torsion prime to `p`, the relation on `A₁ × A₂`, `B₁ × B₂`
  holds iff it holds on both factors. `bfRel_prod_iff_of_ne`: the same for a `p`-group times a
  `q`-group, `p ≠ q` primes.
* `primaryProj hG hp : G →+ primaryComponent G p`, the projection of a torsion abelian group onto
  its `p`-primary component along the elements of order prime to `p`.
* `bfRel_iff_forall_primaryProj`: for torsion abelian groups `G`, `H` and tuples
  `x̄`, `ȳ`, `(G, x̄) ≤_γ (H, ȳ)` iff `(G_p, x̄_p) ≤_γ (H_p, ȳ_p)` for every prime `p`.
  `bfRel_elim0_iff_forall_primaryComponent`: the parameter-free form.
* `bfRel_odd_iff_forall_oddClauses`, `bfRel_even_iff_forall_evenClauses`,
  `bfRel_limit_iff_forall_limitClauses`: for countable torsion groups, the
  three parts of Theorem W (`TheoremW.oddPart`, `evenPart`, `limitPart`) applied at every prime.
-/

universe u

open Finset

namespace AbelianPGroups.Next.Torsion

/-! ### Small facts about combinations -/

section Comb

variable {X : Type u} [AddCommGroup X] {n : ℕ}

/-- `M • ∑ c i • x i = ∑ (M c i) • x i`. -/
theorem nsmul_tupleComb_eq (M : ℕ) (x : Fin n → X) (c : Fin n → ℤ) :
    M • tupleComb x c = tupleComb x ((M : ℤ) • c) := by
  rw [map_zsmul, natCast_zsmul]

/-- An element killed by two coprime numbers is zero. -/
theorem eq_zero_of_coprime {z : X} {a b : ℕ} (hab : Nat.Coprime a b) (ha : a • z = 0)
    (hb : b • z = 0) : z = 0 := by
  have h := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ha) (addOrderOf_dvd_of_nsmul_eq_zero hb)
  rwa [Nat.Coprime.gcd_eq_one hab, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h

/-- Appending zeros to both tuples keeps `≤_γ`. -/
theorem BFRel.append_zero {Y : Type u} [AddCommGroup Y] {γ : Ordinal.{u}} {m : ℕ}
    {a : Fin n → X} {b : Fin n → Y} (h : BFRel γ a b) :
    BFRel γ (Fin.append a (fun _ : Fin m => (0 : X))) (Fin.append b fun _ : Fin m => (0 : Y)) := by
  have := (bfRel_append_tupleComb_iff (γ := γ) (a := a) (b := b)
    (fun _ : Fin m => (0 : Fin n → ℤ))).2 h
  simpa only [map_zero] using this

end Comb

/-! ### Products of relations, with tuples, any groups -/

section Prod

variable {A₁ A₂ B₁ B₂ : Type u} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁]
  [AddCommGroup B₂] {n : ℕ}

theorem tupleComb_fst (x : Fin n → A₁ × A₂) (c : Fin n → ℤ) :
    tupleComb (fun i => (x i).1) c = (tupleComb x c).1 :=
  tupleComb_map (AddMonoidHom.fst A₁ A₂) x c

theorem tupleComb_snd (x : Fin n → A₁ × A₂) (c : Fin n → ℤ) :
    tupleComb (fun i => (x i).2) c = (tupleComb x c).2 :=
  tupleComb_map (AddMonoidHom.snd A₁ A₂) x c

/-- Quantifier-free equivalence on both coordinates gives it on the product. -/
theorem qfEquiv_prod {x : Fin n → A₁ × A₂} {y : Fin n → B₁ × B₂}
    (h₁ : QFEquiv (fun i => (x i).1) (fun i => (y i).1))
    (h₂ : QFEquiv (fun i => (x i).2) (fun i => (y i).2)) : QFEquiv x y := by
  intro c
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero,
    ← tupleComb_fst, ← tupleComb_fst, ← tupleComb_snd, ← tupleComb_snd, h₁ c, h₂ c]

/-- **Products of relations, with tuples** (the direction ⇐ of `bfRel_iff_forall_primaryProj`, for
two factors, with parameters). For arbitrary abelian groups and every ordinal `γ`: if the first
coordinates satisfy `(A₁, x̄.1) ≤_γ (B₁, ȳ.1)` and the second coordinates satisfy
`(A₂, x̄.2) ≤_γ (B₂, ȳ.2)`, then `(A₁ × A₂, x̄) ≤_γ (B₁ × B₂, ȳ)`. No prime, no torsion, no
countability. -/
theorem BFRel.prod {γ : Ordinal.{u}} {x : Fin n → A₁ × A₂} {y : Fin n → B₁ × B₂}
    (h₁ : BFRel γ (fun i => (x i).1) (fun i => (y i).1))
    (h₂ : BFRel γ (fun i => (x i).2) (fun i => (y i).2)) : BFRel γ x y := by
  induction γ using WellFoundedLT.induction generalizing A₁ A₂ B₁ B₂ n with
  | ind γ ih =>
    rw [bfRel_iff] at h₁ h₂ ⊢
    refine ⟨fun h0 => qfEquiv_prod (h₁.1 h0) (h₂.1 h0), fun γ' hγ' m d => ?_⟩
    obtain ⟨c₁, hc₁⟩ := h₁.2 γ' hγ' m (fun i => (d i).1)
    obtain ⟨c₂, hc₂⟩ := h₂.2 γ' hγ' m (fun i => (d i).2)
    exact ⟨fun i => (c₁ i, c₂ i), ih γ' hγ'
      (by rwa [fin_append_map Prod.fst, fin_append_map Prod.fst])
      (by rwa [fin_append_map Prod.snd, fin_append_map Prod.snd])⟩

/-- `BFRel.prod` for pairs of tuples: `(A₁, ā₁) ≤_γ (B₁, b̄₁)` and `(A₂, ā₂) ≤_γ (B₂, b̄₂)` give
`(A₁ × A₂, (ā₁, ā₂)) ≤_γ (B₁ × B₂, (b̄₁, b̄₂))`, entry by entry. -/
theorem BFRel.prod_mk {γ : Ordinal.{u}} {a₁ : Fin n → A₁} {a₂ : Fin n → A₂} {b₁ : Fin n → B₁}
    {b₂ : Fin n → B₂} (h₁ : BFRel γ a₁ b₁) (h₂ : BFRel γ a₂ b₂) :
    BFRel γ (fun i => (a₁ i, a₂ i)) (fun i => (b₁ i, b₂ i)) :=
  BFRel.prod h₁ h₂

/-- **Arbitrary products.** For a family of abelian groups indexed by any `ι : Type u` and
every `γ`: if `(A i, x̄ i) ≤_γ (B i, ȳ i)` for every `i`, then `(∏ A i, x̄) ≤_γ (∏ B i, ȳ)`.
(The answers are chosen coordinate by coordinate, with the axiom of choice.) -/
theorem BFRel.pi {ι : Type u} {A B : ι → Type u} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] {γ : Ordinal.{u}} {x : Fin n → ∀ i, A i} {y : Fin n → ∀ i, B i}
    (h : ∀ i, BFRel γ (fun j => x j i) (fun j => y j i)) : BFRel γ x y := by
  induction γ using WellFoundedLT.induction generalizing A B n with
  | ind γ ih =>
    refine bfRel_iff.2 ⟨fun h0 c => ?_, fun γ' hγ' m d => ?_⟩
    · have key : ∀ {C : ι → Type u} [∀ i, AddCommGroup (C i)] (z : Fin n → ∀ i, C i),
          tupleComb z c = 0 ↔ ∀ i, tupleComb (fun j => z j i) c = 0 := by
        intro C _ z
        rw [funext_iff]
        exact forall_congr' fun i =>
          iff_of_eq (congrArg (· = 0) (tupleComb_map (Pi.evalAddMonoidHom C i) z c).symm)
      rw [key, key]
      exact forall_congr' fun i => (bfRel_iff.1 (h i)).1 h0 c
    · choose c hc using fun i => (bfRel_iff.1 (h i)).2 γ' hγ' m fun j => d j i
      refine ⟨fun j i => c i j, ih γ' hγ' fun i => ?_⟩
      rw [fin_append_map (fun z : ∀ i, B i => z i), fin_append_map (fun z : ∀ i, A i => z i)]
      exact hc i

end Prod

/-! ### Definable projections, and the converse for coprime factors -/

section Projection

variable {A A' B B' : Type u} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  [AddCommGroup B'] {n : ℕ} {S : ℕ → Prop}

/-- Quantifier-free equivalence passes to images under homomorphisms whose kernels are cut out by
the same disjunction of atomic formulas `∃ M, S M ∧ M • z = 0`. -/
theorem QFEquiv.map_of_ker (πA : A →+ A') (πB : B →+ B')
    (hA : ∀ z, πA z = 0 ↔ ∃ M, S M ∧ M • z = 0) (hB : ∀ z, πB z = 0 ↔ ∃ M, S M ∧ M • z = 0)
    {x : Fin n → A} {y : Fin n → B} (h : QFEquiv x y) :
    QFEquiv (fun i => πA (x i)) (fun i => πB (y i)) := by
  intro c
  rw [tupleComb_map, tupleComb_map, hA, hB]
  refine exists_congr fun M => and_congr_right fun _ => ?_
  rw [nsmul_tupleComb_eq, nsmul_tupleComb_eq]
  exact h _

/-- **Definable projections.** Let `πA : A →+ A'` and `πB : B →+ B'` be surjective, with kernels
defined by the same countable disjunction of atomic formulas: `πA z = 0 ↔ ∃ M, S M ∧ M • z = 0`,
and the same for `πB`. Then `(A, x̄) ≤_γ (B, ȳ)` gives `(A', πA x̄) ≤_γ (B', πB ȳ)`, for every `γ`.
A challenge in `B'` is lifted to `B` (surjectivity of `πB`) and the answer in `A` is projected. -/
theorem BFRel.map_of_ker {γ : Ordinal.{u}} (πA : A →+ A') (πB : B →+ B')
    (hπA : Function.Surjective πA) (hπB : Function.Surjective πB)
    (hA : ∀ z, πA z = 0 ↔ ∃ M, S M ∧ M • z = 0) (hB : ∀ z, πB z = 0 ↔ ∃ M, S M ∧ M • z = 0)
    {x : Fin n → A} {y : Fin n → B} (h : BFRel γ x y) :
    BFRel γ (fun i => πA (x i)) (fun i => πB (y i)) := by
  induction γ using WellFoundedLT.induction generalizing A A' B B' n with
  | ind γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨fun h0 => QFEquiv.map_of_ker πA πB hA hB (h.1 h0), fun γ' hγ' m d => ?_⟩
    choose d' hd' using fun j => hπB (d j)
    obtain ⟨c, hc⟩ := h.2 γ' hγ' m d'
    refine ⟨fun j => πA (c j), ?_⟩
    have := ih γ' hγ' πB πA hπB hπA hB hA hc
    rwa [fin_append_map, fin_append_map, show (fun j => πB (d' j)) = d from funext hd'] at this

end Projection

section Coprime

variable {A₁ A₂ B₁ B₂ : Type u} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁]
  [AddCommGroup B₂] {n : ℕ} {p : ℕ}

/-- In `A₁ × A₂` with `A₁` `p`-primary and every element of `A₂` killed by a number prime to `p`,
the first coordinate vanishes iff a number prime to `p` kills the element. -/
theorem fst_eq_zero_iff_of_coprime [IsPPrimary p A₁]
    (hA₂ : ∀ z : A₂, ∃ M, Nat.Coprime p M ∧ M • z = 0) (z : A₁ × A₂) :
    (AddMonoidHom.fst A₁ A₂) z = 0 ↔ ∃ M, Nat.Coprime p M ∧ M • z = 0 := by
  change z.1 = 0 ↔ _
  constructor
  · intro h
    obtain ⟨M, hM, hz⟩ := hA₂ z.2
    exact ⟨M, hM, Prod.ext (by simp [h]) (by simp [hz])⟩
  · rintro ⟨M, hM, hz⟩
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := p) z.1
    refine eq_zero_of_coprime (Nat.Coprime.pow_left k hM) hk ?_
    rw [← Prod.smul_fst, hz, Prod.fst_zero]

/-- The second coordinate vanishes iff a power of `p` kills the element (same hypotheses). -/
theorem snd_eq_zero_iff_of_coprime [IsPPrimary p A₁]
    (hA₂ : ∀ z : A₂, ∃ M, Nat.Coprime p M ∧ M • z = 0) (z : A₁ × A₂) :
    (AddMonoidHom.snd A₁ A₂) z = 0 ↔ ∃ M, (∃ k, M = p ^ k) ∧ M • z = 0 := by
  change z.2 = 0 ↔ _
  constructor
  · intro h
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := p) z.1
    exact ⟨p ^ k, ⟨k, rfl⟩, Prod.ext (by simp [hk]) (by simp [h])⟩
  · rintro ⟨M, ⟨k, rfl⟩, hz⟩
    obtain ⟨N, hN, hzN⟩ := hA₂ z.2
    refine eq_zero_of_coprime (Nat.Coprime.pow_left k hN) ?_ hzN
    rw [← Prod.smul_snd, hz, Prod.snd_zero]

variable [IsPPrimary p A₁] [IsPPrimary p B₁]
  (hA₂ : ∀ z : A₂, ∃ M, Nat.Coprime p M ∧ M • z = 0)
  (hB₂ : ∀ z : B₂, ∃ M, Nat.Coprime p M ∧ M • z = 0)
include hA₂ hB₂

/-- **Restriction to the `p`-part** (direction ⇒ of `bfRel_iff_forall_primaryProj`, two factors).
Let `A₁`, `B₁` be `p`-primary and let every element of `A₂` and of `B₂` be killed by a number prime
to `p` (for instance `A₂`, `B₂` torsion with no `p`-torsion). If `(A₁ × A₂, x̄) ≤_γ (B₁ × B₂, ȳ)`
then `(A₁, x̄.1) ≤_γ (B₁, ȳ.1)`. True for every natural number `p` (primality is not used). -/
theorem BFRel.fst_of_coprime {γ : Ordinal.{u}} {x : Fin n → A₁ × A₂} {y : Fin n → B₁ × B₂}
    (h : BFRel γ x y) : BFRel γ (fun i => (x i).1) (fun i => (y i).1) :=
  BFRel.map_of_ker (AddMonoidHom.fst A₁ A₂) (AddMonoidHom.fst B₁ B₂) Prod.fst_surjective
    Prod.fst_surjective (fst_eq_zero_iff_of_coprime hA₂) (fst_eq_zero_iff_of_coprime hB₂) h

/-- **Restriction to the part prime to `p`** (same hypotheses as `BFRel.fst_of_coprime`): if
`(A₁ × A₂, x̄) ≤_γ (B₁ × B₂, ȳ)` then `(A₂, x̄.2) ≤_γ (B₂, ȳ.2)`. -/
theorem BFRel.snd_of_coprime {γ : Ordinal.{u}} {x : Fin n → A₁ × A₂} {y : Fin n → B₁ × B₂}
    (h : BFRel γ x y) : BFRel γ (fun i => (x i).2) (fun i => (y i).2) :=
  BFRel.map_of_ker (AddMonoidHom.snd A₁ A₂) (AddMonoidHom.snd B₁ B₂) Prod.snd_surjective
    Prod.snd_surjective (snd_eq_zero_iff_of_coprime hA₂) (snd_eq_zero_iff_of_coprime hB₂) h

/-- **Coprime factors, both directions.** For `A₁`, `B₁` `p`-primary and `A₂`, `B₂` groups in which
every element is killed by a number prime to `p`, and every ordinal `γ`:
`(A₁ × A₂, x̄) ≤_γ (B₁ × B₂, ȳ)` iff `(A₁, x̄.1) ≤_γ (B₁, ȳ.1)` and `(A₂, x̄.2) ≤_γ (B₂, ȳ.2)`. -/
theorem bfRel_prod_iff_of_coprime {γ : Ordinal.{u}} {x : Fin n → A₁ × A₂}
    {y : Fin n → B₁ × B₂} :
    BFRel γ x y ↔
      BFRel γ (fun i => (x i).1) (fun i => (y i).1) ∧
        BFRel γ (fun i => (x i).2) (fun i => (y i).2) :=
  ⟨fun h => ⟨BFRel.fst_of_coprime hA₂ hB₂ h, BFRel.snd_of_coprime hA₂ hB₂ h⟩,
    fun h => BFRel.prod h.1 h.2⟩

end Coprime

/-- **Two distinct primes.** For a `p`-group times a `q`-group, `p ≠ q` primes, and every `γ`:
`(A₁ × A₂, x̄) ≤_γ (B₁ × B₂, ȳ)` iff the relation holds on both coordinates. -/
theorem bfRel_prod_iff_of_ne {A₁ A₂ B₁ B₂ : Type u} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₁] [AddCommGroup B₂] {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [IsPPrimary p A₁] [IsPPrimary p B₁] [IsPPrimary q A₂] [IsPPrimary q B₂] {γ : Ordinal.{u}}
    {x : Fin n → A₁ × A₂} {y : Fin n → B₁ × B₂} :
    BFRel γ x y ↔
      BFRel γ (fun i => (x i).1) (fun i => (y i).1) ∧
        BFRel γ (fun i => (x i).2) (fun i => (y i).2) := by
  have hcop : ∀ (X : Type u) [AddCommGroup X] [IsPPrimary q X] (z : X),
      ∃ M, Nat.Coprime p M ∧ M • z = 0 := by
    intro X _ _ z
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow_nsmul_eq_zero (p := q) z
    exact ⟨q ^ k, Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq).2 hpq), hk⟩
  exact bfRel_prod_iff_of_coprime (hcop A₂) (hcop B₂)

/-! ### Torsion groups and their primary components -/

section Torsion

variable {G : Type u} [AddCommGroup G] {p : ℕ}

variable (G p) in
/-- The elements of `G` killed by some number prime to `p` (the "`p'`-part"). For `G` torsion and
`p` prime this is the sum of the `q`-primary components, `q ≠ p`. -/
def coprimeComponent : Submodule ℤ G where
  carrier := {z | ∃ M, Nat.Coprime p M ∧ M • z = 0}
  zero_mem' := ⟨1, Nat.coprime_one_right p, smul_zero 1⟩
  add_mem' := by
    rintro x y ⟨M₁, h₁, hx⟩ ⟨M₂, h₂, hy⟩
    refine ⟨M₁ * M₂, Nat.Coprime.mul_right h₁ h₂, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm M₁ M₂ x, hx, hy, smul_zero, smul_zero, add_zero]
  smul_mem' := by
    rintro c x ⟨M, hM, hx⟩
    exact ⟨M, hM, by rw [smul_comm, hx, smul_zero]⟩

theorem mem_coprimeComponent {z : G} :
    z ∈ coprimeComponent G p ↔ ∃ M, Nat.Coprime p M ∧ M • z = 0 :=
  Iff.rfl

theorem mem_range_primaryComponent_subtype {z : G} :
    z ∈ LinearMap.range (AddCommGroup.primaryComponent G p).subtype.toIntLinearMap ↔
      z ∈ AddCommGroup.primaryComponent G p :=
  ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

/-- For `G` torsion and `p` prime, `G = G_p ⊕ G_{p'}` (as `ℤ`-modules). -/
theorem isCompl_primaryComponent (hG : IsAddTorsion G) (hp : p.Prime) :
    IsCompl (LinearMap.range (AddCommGroup.primaryComponent G p).subtype.toIntLinearMap)
      (coprimeComponent G p) := by
  refine ⟨Submodule.disjoint_def.2 fun z h1 h2 => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun z _ => Submodule.mem_sup.2 ?_)⟩
  · obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.1 (mem_range_primaryComponent_subtype.1 h1)
    obtain ⟨M, hM, hz⟩ := h2
    exact eq_zero_of_coprime (Nat.Coprime.pow_left k hM) hk hz
  · set N := addOrderOf z with hNdef
    have hN : N ≠ 0 := (hG z).addOrderOf_pos.ne'
    set a := p ^ N.factorization p
    set b := N / p ^ N.factorization p
    have hab : a * b = N := Nat.ordProj_mul_ordCompl_eq_self N p
    have hcop : Nat.Coprime a b := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hN)
    have hbez := Nat.Coprime.gcd_eq_one hcop ▸ Nat.gcd_eq_gcd_ab a b
    have hNz : ∀ w : ℤ, ((a : ℤ) * b * w) • z = 0 := by
      intro w
      rw [mul_comm, mul_smul, ← Nat.cast_mul, hab, natCast_zsmul, hNdef,
        addOrderOf_nsmul_eq_zero, smul_zero]
    refine ⟨((b : ℤ) * Nat.gcdB a b) • z, ⟨⟨_, N.factorization p, ?_⟩, rfl⟩,
      ((a : ℤ) * Nat.gcdA a b) • z, ⟨b, Nat.coprime_ordCompl hp hN, ?_⟩, ?_⟩
    · change a • (((b : ℤ) * Nat.gcdB a b) • z) = 0
      rw [← natCast_zsmul, smul_smul, ← mul_assoc]
      exact hNz _
    · rw [← natCast_zsmul, smul_smul, ← mul_assoc, mul_comm (b : ℤ) a]
      exact hNz _
    · rw [← add_smul, add_comm, ← hbez, Nat.cast_one, one_smul]

theorem injective_subtype_toIntLinearMap :
    Function.Injective (AddCommGroup.primaryComponent G p).subtype.toIntLinearMap :=
  Subtype.val_injective

/-- The projection of a torsion abelian group onto its `p`-primary component, as a `ℤ`-linear map
(`G = G_p ⊕ G_{p'}`, `isCompl_primaryComponent`). -/
noncomputable def primaryProjₗ (hG : IsAddTorsion G) (hp : p.Prime) :
    G →ₗ[ℤ] AddCommGroup.primaryComponent G p :=
  LinearMap.linearProjOfIsCompl (coprimeComponent G p)
    (AddCommGroup.primaryComponent G p).subtype.toIntLinearMap injective_subtype_toIntLinearMap
    (isCompl_primaryComponent hG hp)

/-- **The `p`-part** `x ↦ x_p` of a torsion abelian group `G`: the projection
`G →+ G_p = primaryComponent G p` along the elements of order prime to `p`. -/
noncomputable def primaryProj (hG : IsAddTorsion G) (hp : p.Prime) :
    G →+ AddCommGroup.primaryComponent G p :=
  (primaryProjₗ hG hp).toAddMonoidHom

variable (hG : IsAddTorsion G) (hp : p.Prime)

/-- The projection is the identity on `G_p`. -/
@[simp]
theorem primaryProj_coe (w : AddCommGroup.primaryComponent G p) :
    primaryProj hG hp (w : G) = w :=
  LinearMap.linearProjOfIsCompl_apply_left (coprimeComponent G p) _
    injective_subtype_toIntLinearMap (isCompl_primaryComponent hG hp) w

theorem primaryProj_surjective : Function.Surjective (primaryProj hG hp) :=
  fun w => ⟨w, primaryProj_coe hG hp w⟩

/-- **The kernel of the projection is definable**: `z_p = 0` iff a number prime to `p` kills
`z`. -/
theorem primaryProj_eq_zero_iff (z : G) :
    primaryProj hG hp z = 0 ↔ ∃ M, Nat.Coprime p M ∧ M • z = 0 := by
  change primaryProjₗ hG hp z = 0 ↔ _
  rw [← LinearMap.mem_ker, primaryProjₗ, LinearMap.ker_linearProjOfIsCompl]
  exact Iff.rfl

include hp in
/-- The `q`-part of an element of `G_p` is `0` for primes `q ≠ p`. -/
theorem primaryProj_coe_of_ne {q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    (w : AddCommGroup.primaryComponent G p) : primaryProj hG hq (w : G) = 0 := by
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.1 w.2
  exact (primaryProj_eq_zero_iff hG hq _).2
    ⟨p ^ k, Nat.Coprime.pow_right k ((Nat.coprime_primes hq hp).2 hpq.symm), hk⟩

/-- An element of a torsion group is `0` iff all its primary parts are `0`. -/
theorem eq_zero_iff_forall_primaryProj (z : G) :
    z = 0 ↔ ∀ (q : ℕ) (hq : q.Prime), primaryProj hG hq z = 0 := by
  refine ⟨fun h q hq => by rw [h, map_zero], fun h => ?_⟩
  rw [← AddMonoid.addOrderOf_eq_one_iff, Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  obtain ⟨M, hM, hz⟩ := (primaryProj_eq_zero_iff hG hq z).1 (h q hq)
  exact (Nat.Prime.coprime_iff_not_dvd hq).1 hM (hdvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hz))

instance isPPrimary_primaryComponent : IsPPrimary p (AddCommGroup.primaryComponent G p) :=
  ⟨fun w => by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.1 w.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩⟩

end Torsion

section TorsionBF

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H] {n : ℕ}

/-- **Restriction to a primary component** (direction ⇒ of `bfRel_iff_forall_primaryProj`). For
torsion abelian groups `G`, `H`, a prime `p` and every `γ`: `(G, x̄) ≤_γ (H, ȳ)` gives
`(G_p, x̄_p) ≤_γ (H_p, ȳ_p)`, where `x̄_p` is the tuple of `p`-parts, read in the primary component.
-/
theorem BFRel.primaryProj (hG : IsAddTorsion G) (hH : IsAddTorsion H) {p : ℕ} (hp : p.Prime)
    {γ : Ordinal.{u}} {x : Fin n → G} {y : Fin n → H} (h : BFRel γ x y) :
    BFRel γ (fun i => primaryProj hG hp (x i)) (fun i => primaryProj hH hp (y i)) :=
  BFRel.map_of_ker _ _ (primaryProj_surjective hG hp) (primaryProj_surjective hH hp)
    (primaryProj_eq_zero_iff hG hp) (primaryProj_eq_zero_iff hH hp) h

/-- **Assembly from the primary components** (direction ⇐ of `bfRel_iff_forall_primaryProj`, all
primes at once). For torsion abelian groups `G`, `H` and every `γ`: if `(G_p, x̄_p) ≤_γ (H_p, ȳ_p)`
for every prime `p`, then `(G, x̄) ≤_γ (H, ȳ)`. A challenge `d̄` involves only the finitely many
primes dividing the orders of its entries; at those primes the components answer, and the answer is
their sum; at every other prime the answer is `0`. -/
theorem bfRel_of_forall_primaryProj (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {γ : Ordinal.{u}} {x : Fin n → G} {y : Fin n → H}
    (h : ∀ (p : ℕ) (hp : p.Prime),
      BFRel γ (fun i => primaryProj hG hp (x i)) (fun i => primaryProj hH hp (y i))) :
    BFRel γ x y := by
  induction γ using WellFoundedLT.induction generalizing G H n with
  | ind γ ih =>
    rw [bfRel_iff]
    refine ⟨fun _ c => ?_, fun γ' hγ' m d => ?_⟩
    · rw [eq_zero_iff_forall_primaryProj hG, eq_zero_iff_forall_primaryProj hH]
      refine forall₂_congr fun p hp => ?_
      rw [← tupleComb_map (primaryProj hG hp) x c, ← tupleComb_map (primaryProj hH hp) y c]
      exact (h p hp).qfEquiv c
    · -- Step: answer the projected challenge at every prime, and sum the answers over the primes
      -- dividing the orders of the challenge.
      have hγ : γ ≠ 0 := (lt_of_le_of_lt zero_le hγ').ne'
      choose c hc using fun (p : ℕ) (hp : p.Prime) =>
        (bfRel_iff_of_ne_zero hγ).1 (h p hp) γ' hγ' m fun j => primaryProj hH hp (d j)
      have hN0 : (∏ j, addOrderOf (d j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => (hH (d j)).addOrderOf_pos.ne'
      set P := (∏ j, addOrderOf (d j)).primeFactors
      let c' : Fin m → G := fun j =>
        ∑ p ∈ P, if hp : p.Prime then ((c p hp j : AddCommGroup.primaryComponent G p) : G) else 0
      have hterm : ∀ (q : ℕ) (hq : q.Prime) (p : ℕ), p ≠ q → ∀ j,
          primaryProj hG hq
            (if hp : p.Prime then ((c p hp j : AddCommGroup.primaryComponent G p) : G)
              else 0) = 0 := by
        intro q hq p hpq j
        split_ifs with hp
        exacts [primaryProj_coe_of_ne hG hp hq hpq _, map_zero _]
      -- Step: at each prime `q` the sum projects to the answer at `q`, or everything is `0`.
      refine ⟨c', ih γ' hγ' hH hG fun q hq => ?_⟩
      rw [fin_append_map, fin_append_map]
      by_cases hqP : q ∈ P
      · have e : (fun j => primaryProj hG hq (c' j)) = c q hq := by
          funext j
          simp only [c', map_sum]
          rw [Finset.sum_eq_single q (fun p _ hpq => hterm q hq p hpq j)
            (absurd hqP), dite_eq_left hq, primaryProj_coe]
        rw [e]
        exact hc q hq
      · have ed : (fun j => primaryProj hH hq (d j)) = fun _ => 0 := by
          funext j
          refine (primaryProj_eq_zero_iff hH hq _).2 ⟨addOrderOf (d j), ?_,
            addOrderOf_nsmul_eq_zero (d j)⟩
          refine (Nat.Prime.coprime_iff_not_dvd hq).2 fun hdvd => hqP ?_
          exact Nat.mem_primeFactors.2
            ⟨hq, hdvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)), hN0⟩
        have ec : (fun j => primaryProj hG hq (c' j)) = fun _ => 0 := by
          funext j
          simp only [c', map_sum]
          exact Finset.sum_eq_zero fun p hpP => hterm q hq p (ne_of_mem_of_not_mem hpP hqP) j
        rw [ed, ec]
        exact BFRel.append_zero ((h q hq).swap_of_lt hγ')

/-- **Prime-by-prime back-and-forth.** For torsion abelian groups `G`,
`H` (no countability), tuples `x̄`, `ȳ` of the same length and every ordinal `γ`:
`(G, x̄) ≤_γ (H, ȳ)` iff for every prime `p`, `(G_p, x̄_p) ≤_γ (H_p, ȳ_p)`, where `G_p` is the
`p`-primary component and `x̄_p` the tuple of `p`-parts (`primaryProj`). -/
theorem bfRel_iff_forall_primaryProj (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {γ : Ordinal.{u}} {x : Fin n → G} {y : Fin n → H} :
    BFRel γ x y ↔ ∀ (p : ℕ) (hp : p.Prime),
      BFRel γ (fun i => primaryProj hG hp (x i)) (fun i => primaryProj hH hp (y i)) :=
  ⟨fun h _ hp => BFRel.primaryProj hG hH hp h, bfRel_of_forall_primaryProj hG hH⟩

/-- **Parameter-free form.** For torsion abelian groups `G`, `H` and every `γ`: `G ≤_γ H` iff
`G_p ≤_γ H_p` for every prime `p`. -/
theorem bfRel_elim0_iff_forall_primaryComponent (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {γ : Ordinal.{u}} :
    BFRel γ (Fin.elim0 : Fin 0 → G) (Fin.elim0 : Fin 0 → H) ↔ ∀ (p : ℕ), p.Prime →
      BFRel γ (Fin.elim0 : Fin 0 → AddCommGroup.primaryComponent G p)
        (Fin.elim0 : Fin 0 → AddCommGroup.primaryComponent H p) := by
  rw [bfRel_iff_forall_primaryProj hG hH]
  refine forall₂_congr fun p hp => ?_
  rw [Subsingleton.elim (fun i => primaryProj hG hp ((Fin.elim0 : Fin 0 → G) i)) Fin.elim0,
    Subsingleton.elim (fun i => primaryProj hH hp ((Fin.elim0 : Fin 0 → H) i)) Fin.elim0]

/-! ### Theorem W at every prime -/

variable [Countable G] [Countable H]

open Ordinal in
/-- **Theorem W at every prime, odd levels.** For countable torsion abelian groups `G`, `H`, tuples
`x̄`, `ȳ` and `α < ω₁`: `(G, x̄) ≤_{2α+1} (H, ȳ)` iff for every prime `p` the clauses of Theorem W,
part 1 hold for `(G_p, x̄_p)` and `(H_p, ȳ_p)` (heights, Ulm invariants and socles read in the
primary components). -/
theorem bfRel_odd_iff_forall_oddClauses (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {α : Ordinal.{u}} (hα : α < ω₁) {x : Fin n → G} {y : Fin n → H} :
    BFRel (2 * α + 1) x y ↔ ∀ (p : ℕ) [hp : Fact p.Prime],
      OddClauses p α (fun i => primaryProj hG hp.out (x i))
        (fun i => primaryProj hH hp.out (y i)) := by
  rw [bfRel_iff_forall_primaryProj hG hH]
  refine ⟨fun h p hp => (TheoremW.oddPart p α hα _ _).1 (h p hp.out), fun h p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact (TheoremW.oddPart p α hα _ _).2 (h p)

open Ordinal in
/-- **Theorem W at every prime, even levels.** As `bfRel_odd_iff_forall_oddClauses`, at level
`2α + 2` with the clauses of Theorem W, part 2. -/
theorem bfRel_even_iff_forall_evenClauses (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {α : Ordinal.{u}} (hα : α < ω₁) {x : Fin n → G} {y : Fin n → H} :
    BFRel (2 * α + 2) x y ↔ ∀ (p : ℕ) [hp : Fact p.Prime],
      EvenClauses p α (fun i => primaryProj hG hp.out (x i))
        (fun i => primaryProj hH hp.out (y i)) := by
  rw [bfRel_iff_forall_primaryProj hG hH]
  refine ⟨fun h p hp => (TheoremW.evenPart p α hα _ _).1 (h p hp.out), fun h p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact (TheoremW.evenPart p α hα _ _).2 (h p)

open Ordinal in
/-- **Theorem W at every prime, limit levels and level 0.** As `bfRel_odd_iff_forall_oddClauses`, at
a level `α < ω₁` that is a limit or `0`, with the clauses of Theorem W, part 3. -/
theorem bfRel_limit_iff_forall_limitClauses (hG : IsAddTorsion G) (hH : IsAddTorsion H)
    {α : Ordinal.{u}} (hα : α < ω₁) (hl : Order.IsSuccLimit α ∨ α = 0) {x : Fin n → G}
    {y : Fin n → H} :
    BFRel α x y ↔ ∀ (p : ℕ) [hp : Fact p.Prime],
      LimitClauses p α (fun i => primaryProj hG hp.out (x i))
        (fun i => primaryProj hH hp.out (y i)) := by
  rw [bfRel_iff_forall_primaryProj hG hH]
  refine ⟨fun h p hp => (TheoremW.limitPart p α hα hl _ _).1 (h p hp.out), fun h p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact (TheoremW.limitPart p α hα hl _ _).2 (h p)

end TorsionBF

end AbelianPGroups.Next.Torsion
