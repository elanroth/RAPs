/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.Algebraic
import Ulm.Extension

/-!
# Definitions from the Ulm library and the back-and-forth relations

This file pins the definitions that the characterization is stated in, as RAPs uses them:

* primary, reduced and separable are different properties, and `IsReducedPGroup` includes
  being primary;
* a primary group with `p^ω G ≠ 0` and `p^(ω+1) G = 0` is reduced but not separable;
* a stage of Ulm's back-and-forth construction is an isomorphism between finite subgroups,
  so being in its codomain means being in its image;
* the base relation `BFBase` and the recursion equations of `BFRel` and `BFRelReverse`;
* the Hill, marked-graded and relative Ulm invariants, their denominators, and the rank
  identities between them;
* Kaplansky's extension lemma, which needs reducedness of the source only.

The test fails if any of these definitions or equations changes.
-/

/-- `ℤ` is not a `2`-group. -/
example : ¬ IsPrimaryPGroup 2 ℤ := fun h => by simpa using h 1

/-- A reduced `p`-group is a `p`-group. -/
example {p : ℕ} {G : Type*} [AddCommGroup G]
    (h : IsReducedPGroup p G) : IsPrimaryPGroup p G :=
  h.primary

/-- A `p`-group with `p^(ω+1) G = 0` and a nonzero element of `p^ω G`, such as the
generalized Prüfer group `H_(ω+1)`, is reduced but not separable. -/
example {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    (hprimary : IsPrimaryPGroup p G)
    (hωsucc : ulmSubgroup p (Order.succ (Ordinal.omega0 : Ordinal.{0})) (G := G) = ⊥)
    (x : G) (hxω : x ∈ ulmSubgroup p (Ordinal.omega0 : Ordinal.{0})) (hx0 : x ≠ 0) :
    IsReducedPGroup p G ∧ ¬ IsPSeparable p G :=
  ⟨⟨hprimary, _, hωsucc⟩, fun hs => hx0 <| hs x fun n => (mem_ulmSubgroup_nat_iff p n x).mp <|
    ulmSubgroup_antitone p (Ordinal.natCast_lt_omega0 n).le hxω⟩

universe u

/-- A stage of Ulm's construction is onto its codomain. -/
example {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (s : UlmStage p (G := G) (H := H)) : Function.Surjective s.e :=
  s.e.surjective

/-- Its domain and codomain are finite. -/
example {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (s : UlmStage p (G := G) (H := H)) :
    Set.Finite (s.A : Set G) ∧ Set.Finite (s.B : Set H) :=
  ⟨s.hAfinite, s.hBfinite⟩

/-- `BFBase` asks for an isomorphism of generated subgroups matching the tuples. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    BFBase n a b ↔
      ∃ φ : AddSubgroup.closure (Set.range a) ≃+
          AddSubgroup.closure (Set.range b),
        ∀ i : Fin n,
          φ ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
            ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ :=
  Iff.rfl

/-- The inverse tuple isomorphism has the inverse map. -/
example {p : ℕ} [Fact p.Prime] {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H} (g : TupleIsoMap a b) :
    g.symm.equiv = g.equiv.symm :=
  TupleIsoMap.symm_equiv g

/-- `≤_0` is `BFBase`. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    BFRel 0 n a b ↔ BFBase n a b :=
  bfRel_zero n a b

/-- At a successor, challenges come from `H` and the orientation reverses. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) :
    BFRel (Order.succ α) n a b ↔
      ∀ (m : ℕ) (c : Fin m → H), ∃ d : Fin m → G,
        BFRelReverse α (n + m) (Fin.append b c) (Fin.append a d) :=
  bfRel_succ α n a b

/-- The reverse relation at a successor: challenges come from `G`. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (α : Ordinal.{0}) (b : Fin n → H) (a : Fin n → G) :
    BFRelReverse (Order.succ α) n b a ↔
      ∀ (m : ℕ) (d : Fin m → G), ∃ c : Fin m → H,
        BFRel α (n + m) (Fin.append a d) (Fin.append b c) :=
  bfRelReverse_succ α n b a

/-- At a limit, `≤_o` is the conjunction of all `≤_β` with `β < o`. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (o : Ordinal.{0}) (ho : Order.IsSuccLimit o)
    (a : Fin n → G) (b : Fin n → H) :
    BFRel o n a b ↔ ∀ β (_hβ : β < o), BFRel β n a b :=
  bfRel_limit o ho n a b

/-- The same for the reverse relation. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (o : Ordinal.{0}) (ho : Order.IsSuccLimit o)
    (b : Fin n → H) (a : Fin n → G) :
    BFRelReverse o n b a ↔ ∀ β (_hβ : β < o), BFRelReverse β n b a :=
  bfRelReverse_limit o ho n b a

/-- The reverse relation is `BFRel` with the groups swapped. -/
example {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (α : Ordinal.{0}) (b : Fin n → H) (a : Fin n → G) :
    BFRelReverse α n b a ↔ BFRel (G := H) (H := G) α n b a :=
  bfRelReverse_iff_bfRel_swap α n b a

/-- The Hill invariant of the zero subgroup is the Ulm invariant. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (α : Ordinal.{0}) :
    hillInvariant p (⊥ : AddSubgroup G) α = ulmInvariant p α (G := G) :=
  hillInvariant_bot p α

/-- Hill invariant plus overhang equals the marked-graded invariant. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    hillInvariant p S α +
        Module.rank (ZMod p) (overhangSubmodule p S α) =
      markedGradedInvariant p S α :=
  hillInvariant_add_overhangInvariant p S α

/-- The relative Ulm invariant is the Hill invariant, by definition. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    relativeUlmInvariant p S α = hillInvariant p S α :=
  rfl

/-- The Hill denominator is `P_α ∩ (S + p^(α+1) G)`, by definition. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    hillDen p S α =
      (pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α))).comap
        (pSocleAt p α).subtype :=
  rfl

/-- The marked-graded denominator is `P_{α+1} + (S ∩ P_α)`, by definition. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    markedGradedDen p S α =
      (pSocleAt p (Order.succ α) ⊔ (S ⊓ pSocleAt p α)).comap
        (pSocleAt p α).subtype :=
  rfl

/-- `InfiniteAtLevel α k` says that `P_(ω·α+k)` is infinite. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (α : Ordinal.{0}) (k : ℕ) :
    InfiniteAtLevel p (G := G) α k ↔
      Set.Infinite (pSocleAt p (Ordinal.omega0 * α + k) (G := G) : Set G) :=
  Iff.rfl

/-- `FiniteAtLevel α k` says that `P_(ω·α+k)` is finite. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (α : Ordinal.{0}) (k : ℕ) :
    FiniteAtLevel p (G := G) α k ↔
      Set.Finite (pSocleAt p (Ordinal.omega0 * α + k) (G := G) : Set G) :=
  Iff.rfl

/-- Relative Ulm invariant plus the occupied rank equals the Ulm invariant. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    relativeUlmInvariant p S α +
        Module.rank (ZMod p) (relativeOccupiedSubmodule p S α) =
      ulmInvariant p α (G := G) :=
  relativeUlmInvariant_add_occupiedInvariant p S α

/-- In a reduced `p`-group every nonzero element has an ordinal height. -/
example {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]
    (hG : IsReducedPGroup p G) {x : G} (hx0 : x ≠ 0) :
    ∃ α : Ordinal.{0},
      x ∈ ulmSubgroup p α ∧ x ∉ ulmSubgroup p (Order.succ α) :=
  exists_ulmHeight_eq_of_ne_zero (p := p) hG hx0

/-- **Kaplansky's extension lemma** needs reducedness of the source only; reducedness of
the target is used when the lemma is applied in the other direction. -/
example {p : ℕ} [Fact p.Prime]
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (hG : IsReducedPGroup p G)
    (hinv : ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H))
    (s : UlmStage p (G := G) (H := H)) (g : G) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      g ∈ s'.A ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a :=
  kaplansky_extend (p := p) hG hinv s g
