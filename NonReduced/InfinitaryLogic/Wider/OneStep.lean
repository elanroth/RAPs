/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth

/-!
# The one-element back-and-forth relations `(M, a) ≤¹_γ (N, b)`

Same recursion as `L.BF` (`InfinitaryLogic/BackForth.lean`), except that a challenge is a single
element `y` of `N` appended to `b`, and the answer a single element `x` of `M` appended to `a`:

* `(M, a) ≤¹_γ (N, b)` iff `a` and `b` have the same atomic type and, for every `γ' < γ` and every
  `y : N`, there is `x : M` with `(N, b y) ≤¹_{γ'} (M, a x)`.

**Orientation** is the library's: challenges on the right (in `N`), answers on the left (in `M`),
sides swapped in the recursive call. This is the quantifier-rank game (one quantifier per round), as
opposed to the tuple game `L.BF` (one block of like quantifiers per round).

## Main results
* `bfOne_iff`, `bfOne_zero_iff`, `bfOne_add_one_iff`, `bfOne_iff_of_isSuccLimit` (unfolding)
* `BFOne.mono` (monotone in the level), `BFOne.comp` (reindexing tuples)
* `BF.bfOne` : `(M, a) ≤_γ (N, b)` implies `(M, a) ≤¹_γ (N, b)` (same level, same orientation)
* `BFOne.of_equiv`, `BFOne.refl`, `BFOne.trans`, `BFOne.map_equiv`
* `BFOne.swap` : `≤¹_{δ+1}` gives `≤¹_δ` with the sides exchanged, if the challenge side is nonempty
* `BFOne.exists_tuple_answer` : `≤¹_{δ + 2m}` answers a challenge tuple of length `m`,
  landing in `≤¹_δ` in the same orientation (nonempty structures)
* `BFOne.toBF` : for nonempty structures, `(M, a) ≤¹_{ω·γ} (N, b)` implies `(M, a) ≤_γ (N, b)`
* `bfOne_iff_bf_of_omega0_mul_eq` : at levels with `ω·γ = γ` (the multiples of `ω^ω`) the two
  relations coincide (nonempty structures)
-/

universe u v w

namespace FirstOrder

namespace Language

open Ordinal

variable (L : Language.{u, v})

/-- The one-element back-and-forth relation `(M, a) ≤¹_γ (N, b)`: atomic types agree, and for every
`γ' < γ` and every single challenge `y : N` there is a single answer `x : M` with
`(N, b y) ≤¹_{γ'} (M, a x)`. -/
def BFOne {M N : Type w} [L.Structure M] [L.Structure N] (γ : Ordinal.{w}) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) : Prop :=
  L.SameAtomicType a b ∧
    ∀ γ' < γ, ∀ y : N, ∃ x : M,
      BFOne γ' (Fin.snoc b y : Fin (n + 1) → N) (Fin.snoc a x : Fin (n + 1) → M)
termination_by γ

variable {L}

section BFOne

variable {M N : Type w} [L.Structure M] [L.Structure N] {γ γ' δ : Ordinal.{w}} {n : ℕ}
  {a : Fin n → M} {b : Fin n → N}

/-- Unfolding equation of `BFOne`. -/
theorem bfOne_iff : L.BFOne γ a b ↔ L.SameAtomicType a b ∧
    ∀ γ' < γ, ∀ y : N, ∃ x : M,
      L.BFOne γ' (Fin.snoc b y : Fin (n + 1) → N) (Fin.snoc a x : Fin (n + 1) → M) := by
  rw [BFOne]

theorem BFOne.sameAtomicType (h : L.BFOne γ a b) : L.SameAtomicType a b :=
  (bfOne_iff.1 h).1

/-- Answer a one-element challenge. -/
theorem BFOne.exists_answer (h : L.BFOne γ a b) (hγ' : γ' < γ) (y : N) :
    ∃ x : M, L.BFOne γ' (Fin.snoc b y : Fin (n + 1) → N) (Fin.snoc a x : Fin (n + 1) → M) :=
  (bfOne_iff.1 h).2 γ' hγ' y

/-- `≤¹₀` is having the same atomic type. -/
theorem bfOne_zero_iff : L.BFOne (0 : Ordinal.{w}) a b ↔ L.SameAtomicType a b := by
  rw [bfOne_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun γ' hγ' => absurd hγ' (not_lt_bot)⟩⟩

/-- Monotone in the level: `≤¹_γ` implies `≤¹_{γ'}` for `γ' ≤ γ`. -/
theorem BFOne.mono (h : L.BFOne γ a b) (hle : γ' ≤ γ) : L.BFOne γ' a b := by
  rw [bfOne_iff] at h ⊢
  exact ⟨h.1, fun γ'' hγ'' => h.2 γ'' (hγ''.trans_le hle)⟩

/-- Successor unfolding. -/
theorem bfOne_add_one_iff (γ : Ordinal.{w}) :
    L.BFOne (γ + 1) a b ↔ L.SameAtomicType a b ∧
      ∀ y : N, ∃ x : M,
        L.BFOne γ (Fin.snoc b y : Fin (n + 1) → N) (Fin.snoc a x : Fin (n + 1) → M) := by
  rw [bfOne_iff]
  refine and_congr Iff.rfl ⟨fun h y => h γ (Order.lt_add_one_iff.2 le_rfl) y,
    fun h γ' hγ' y => ?_⟩
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, hx.mono (Order.lt_add_one_iff.1 hγ')⟩

/-- Limit unfolding: at a limit level, `≤¹_γ` is `≤¹_{γ'}` for every `γ' < γ`. -/
theorem bfOne_iff_of_isSuccLimit (hγ : Order.IsSuccLimit γ) :
    L.BFOne γ a b ↔ ∀ γ' < γ, L.BFOne γ' a b := by
  refine ⟨fun h γ' hγ' => h.mono hγ'.le, fun h => ?_⟩
  rw [bfOne_iff]
  refine ⟨(h 0 hγ.bot_lt).sameAtomicType, fun γ' hγ' y => ?_⟩
  exact (h (γ' + 1) (hγ.add_one_lt hγ')).exists_answer (Order.lt_add_one_iff.2 le_rfl) y

/-- Reindexing a tuple (dropping, repeating or permuting entries) preserves `≤¹_γ`. -/
theorem BFOne.comp {k : ℕ} (σ : Fin k → Fin n) (h : L.BFOne γ a b) :
    L.BFOne γ (a ∘ σ) (b ∘ σ) := by
  induction γ using WellFoundedLT.induction generalizing M N n k with
  | _ γ ih =>
    rw [bfOne_iff] at h ⊢
    refine ⟨h.1.comp σ, fun γ' hγ' y => ?_⟩
    obtain ⟨x, hx⟩ := h.2 γ' hγ' y
    refine ⟨x, ?_⟩
    let σ' : Fin (k + 1) → Fin (n + 1) :=
      Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))
    have key : ∀ {X : Type w} (u : Fin n → X) (z : X),
        (Fin.snoc u z : Fin (n + 1) → X) ∘ σ' = (Fin.snoc (u ∘ σ) z : Fin (k + 1) → X) := by
      intro X u z
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [σ']
    have := ih γ' hγ' σ' hx
    rwa [key, key] at this

/-- Dropping the last entry. -/
theorem BFOne.init {x : M} {y : N}
    (h : L.BFOne γ (Fin.snoc a x : Fin (n + 1) → M) (Fin.snoc b y : Fin (n + 1) → N)) :
    L.BFOne γ a b := by
  have := h.comp Fin.castSucc
  rwa [Fin.snoc_comp_castSucc, Fin.snoc_comp_castSucc] at this

/-- **Tuple game to one-element game, same level.** `(M, a) ≤_γ (N, b)` implies
`(M, a) ≤¹_γ (N, b)`. -/
theorem BF.bfOne (h : L.BF γ a b) : L.BFOne γ a b := by
  induction γ using WellFoundedLT.induction generalizing M N n with
  | _ γ ih =>
    rw [bfOne_iff]
    refine ⟨h.sameAtomicType, fun γ' hγ' y => ?_⟩
    obtain ⟨c, hc⟩ := h.exists_answer hγ' (![y] : Fin 1 → N)
    have hc1 : c = ![c 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hc1, ← BF.snoc_iff] at hc
    exact ⟨c 0, ih γ' hγ' hc⟩

/-- Isomorphic pointed structures are `≤¹_γ`-related at every level. -/
theorem BFOne.of_equiv (g : M ≃[L] N) (γ : Ordinal.{w}) (a : Fin n → M) :
    L.BFOne γ a (g ∘ a) :=
  (BF.of_equiv g γ a).bfOne

/-- Reflexivity. -/
theorem BFOne.refl (γ : Ordinal.{w}) (a : Fin n → M) : L.BFOne γ a a :=
  (BF.refl γ a).bfOne

/-- Transitivity: `(M, a) ≤¹_γ (N, b) ≤¹_γ (P, c)` gives `(M, a) ≤¹_γ (P, c)`. -/
theorem BFOne.trans {P : Type w} [L.Structure P] {c : Fin n → P} (h₁ : L.BFOne γ a b)
    (h₂ : L.BFOne γ b c) : L.BFOne γ a c := by
  induction γ using WellFoundedLT.induction generalizing M N P n with
  | _ γ ih =>
    rw [bfOne_iff] at h₁ h₂ ⊢
    refine ⟨h₁.1.trans h₂.1, fun γ' hγ' z => ?_⟩
    obtain ⟨y, hy⟩ := h₂.2 γ' hγ' z
    obtain ⟨x, hx⟩ := h₁.2 γ' hγ' y
    exact ⟨x, ih γ' hγ' hy hx⟩

/-- Transport along isomorphisms on both sides (invariance under isomorphism). -/
theorem BFOne.map_equiv {M' N' : Type w} [L.Structure M'] [L.Structure N'] (e : M ≃[L] M')
    (f : N ≃[L] N') (h : L.BFOne γ a b) : L.BFOne γ (e ∘ a) (f ∘ b) := by
  have h₁ : L.BFOne γ (e ∘ a) a := by
    simpa [Function.comp_def] using BFOne.of_equiv e.symm γ (e ∘ a)
  exact h₁.trans (h.trans (BFOne.of_equiv f γ b))

/-- **Swap.** If the challenge side `N` is nonempty, `(M, a) ≤¹_{δ+1} (N, b)` gives
`(N, b) ≤¹_δ (M, a)`: challenge any `y`, answer `x`, then forget the new entries. (Without
nonemptiness this fails: with `N` empty and `n = 0`, `≤¹_{δ+1}` holds for every `M`.) -/
theorem BFOne.swap [Nonempty N] (h : L.BFOne (δ + 1) a b) : L.BFOne δ b a := by
  obtain ⟨x, hx⟩ := h.exists_answer (Order.lt_add_one_iff.2 le_rfl) (Classical.arbitrary N)
  exact hx.init

/-- **A challenge tuple costs two levels per element.** For nonempty `M` and `N`, if
`(M, a) ≤¹_{δ + 2m} (N, b)` then every `d : Fin m → N` has an answer `c : Fin m → M` with
`(M, a c) ≤¹_δ (N, b d)` (same orientation: the next challenge is again in `N`). -/
theorem BFOne.exists_tuple_answer [Nonempty M] [Nonempty N] (m : ℕ) :
    ∀ {δ : Ordinal.{w}} {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.BFOne (δ + ((2 * m : ℕ) : Ordinal.{w})) a b → ∀ d : Fin m → N,
        ∃ c : Fin m → M, L.BFOne δ (Fin.append a c) (Fin.append b d) := by
  induction m with
  | zero =>
    intro δ n a b h d
    refine ⟨Fin.elim0, ?_⟩
    rw [Fin.append_right_eq_self, Fin.append_right_eq_self]
    simpa using h
  | succ m ih =>
    intro δ n a b h d
    have hlev : δ + ((2 * (m + 1) : ℕ) : Ordinal.{w}) =
        (δ + 1 + 1) + ((2 * m : ℕ) : Ordinal.{w}) := by
      rw [add_assoc, add_assoc]
      congr 1
      norm_cast
      omega
    rw [hlev] at h
    obtain ⟨c', hc'⟩ := ih h (Fin.init d)
    obtain ⟨x, hx⟩ := hc'.exists_answer (Order.lt_add_one_iff.2 le_rfl) (d (Fin.last m))
    refine ⟨Fin.snoc c' x, ?_⟩
    rw [← Fin.snoc_init_self d, Fin.append_snoc, Fin.append_snoc]
    exact hx.swap

/-- **One-element game at `ω·γ` gives the tuple game at `γ`.** For nonempty `M` and `N`,
`(M, a) ≤¹_{ω·γ} (N, b)` implies `(M, a) ≤_γ (N, b)` (same orientation). -/
theorem BFOne.toBF [Nonempty M] [Nonempty N] (h : L.BFOne (ω * γ) a b) : L.BF γ a b := by
  induction γ using WellFoundedLT.induction generalizing M N n with
  | _ γ ih =>
    rw [bf_iff]
    refine ⟨h.sameAtomicType, fun γ' hγ' m d => ?_⟩
    have hle : (ω * γ' + 1) + ((2 * m : ℕ) : Ordinal.{w}) ≤ ω * γ := by
      rw [add_assoc]
      have hfin : (1 : Ordinal.{w}) + ((2 * m : ℕ) : Ordinal.{w}) < ω := by
        exact_mod_cast natCast_lt_omega0 (1 + 2 * m)
      calc ω * γ' + ((1 : Ordinal.{w}) + ((2 * m : ℕ) : Ordinal.{w}))
          ≤ ω * γ' + ω := (add_lt_add_iff_left _).2 hfin |>.le
        _ = ω * (γ' + 1) := (mul_add_one ω γ').symm
        _ ≤ ω * γ := mul_le_mul_right (Order.add_one_le_of_lt hγ') ω
    obtain ⟨c, hc⟩ := BFOne.exists_tuple_answer m (h.mono hle) d
    exact ⟨c, ih γ' hγ' hc.swap⟩

/-- At levels fixed by `γ ↦ ω·γ` (the multiples of `ω^ω`) the one-element and tuple relations
coincide, for nonempty structures. -/
theorem bfOne_iff_bf_of_omega0_mul_eq [Nonempty M] [Nonempty N] (hγ : ω * γ = γ) :
    L.BFOne γ a b ↔ L.BF γ a b :=
  ⟨fun h => BFOne.toBF (hγ.symm ▸ h), BF.bfOne⟩

end BFOne

end Language

end FirstOrder
