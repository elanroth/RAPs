/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.BackForth

/-!
# Functoriality of `L.BF` in the language

Three facts about how the back-and-forth relations `(M, a) ≤_γ (N, b)` (`L.BF γ a b`,
`InfinitaryLogic/BackForth.lean`) depend on the language. Orientation is the library's throughout:
challenges on the right (in `N`), answers on the left (in `M`), sides swapped in the recursive call.

1. **Atomic types drive everything.** If, between `M` and `N`, having the same `L₁`-atomic type
   implies having the same `L₂`-atomic type, then `L₁.BF γ a b` implies `L₂.BF γ a b` at every
   level `γ` and for every tuple (`bf_of_sameAtomicType_imp`).
2. **Reducts.** For a language map `ϕ : L →ᴸ L'` and `L'`-structures that expand `L`-structures
   along `ϕ`, `L'.BF γ a b` implies `L.BF γ a b` (`BF.reduct`). If moreover the `L'`-atomic type is
   determined by the `L`-atomic type (every new symbol quantifier-free definable, in the abstract
   form `L.SameAtomicType → L'.SameAtomicType`), the two relations coincide (`bf_iff_of_qfDetermined`).
3. **Existentially defined expansions: the one-level shift.** Say the `L'`-atomic facts of tuples are
   *witnessed* by `L` (`Witnessed`): for every tuple `y` of `N` there is a finite tuple `w` of `N`
   such that, whenever `(x, v)` in `M` has the same `L`-atomic type as `(y, w)`, every `L'`-atomic
   fact true of `y` in `N` is true of `x` in `M`. This is what "every new relation is defined by an
   existential formula `∃ z̄ ψ(x̄, z̄)`, `ψ` quantifier-free, and each tuple has only finitely many
   `L'`-atomic facts up to the `L`-atomic type" gives (take `w` to be witnesses for the true facts).
   Then, with `Witnessed` in both directions:
   * `bf_of_bf_add_one` : `L.BF (γ+1) a b` together with "the `L'`-atomic facts of `a` in `M` hold
     of `b` in `N`" gives `L'.BF γ a b`, for every ordinal `γ`;
   * `bf_of_bf_add_one_of_ne_zero` : for `γ ≠ 0`, `L.BF (γ+1) a b` alone gives `L'.BF γ a b`;
   * `sameAtomicType_of_bf_one` : for `γ = 0` the side condition is needed, and `≤₁` in both
     directions gives the same `L'`-atomic type.
   The tuple game is what makes the shift exactly one level: the witnesses `w` are appended to the
   challenge, so one round of the `L`-game pays for the existential quantifiers of all the new
   atomic facts at once.

The quantifier-free case is the case `m = 0` of `Witnessed` (`witnessed_of_qfDetermined`).

## What is not here
* A concrete syntactic form (`L' = L.sum L₂` with each `L₂`-relation given by a Mathlib formula
  `∃ z̄ ψ`): the abstract hypothesis `Witnessed` is what the proof uses; deriving it from syntax needs
  finiteness of the atomic facts per tuple (true for a finite relational `L₂` over a relational `L`,
  and for `p ∣ x` over abelian groups by finite generation, neither formalized here).
* Sharpness of the shift (an example where `L.BF (γ+1)` holds but `L'.BF (γ+1)` fails).
-/

universe u v u' v' w

namespace FirstOrder

namespace Language

namespace Wider

section Up

variable (L : Language.{u, v})

/-- `AtomicUp L x y`: every positive `L`-atomic fact (an equation of terms, or a relation applied
to terms) true of `y` in `N` is true of `x` in `M`. -/
def AtomicUp {M N : Type w} [L.Structure M] [L.Structure N] {n : ℕ} (x : Fin n → M)
    (y : Fin n → N) : Prop :=
  (∀ t₁ t₂ : L.Term (Fin n), t₁.realize y = t₂.realize y → t₁.realize x = t₂.realize x) ∧
    ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i => (ts i).realize y) →
        Structure.RelMap R (fun i => (ts i).realize x)

variable {L}

/-- Same atomic type is `AtomicUp` both ways. -/
theorem sameAtomicType_iff_atomicUp {M N : Type w} [L.Structure M] [L.Structure N] {n : ℕ}
    {x : Fin n → M} {y : Fin n → N} :
    L.SameAtomicType x y ↔ AtomicUp L x y ∧ AtomicUp L y x := by
  constructor
  · intro h
    exact ⟨⟨fun t₁ t₂ e => (h.1 t₁ t₂).2 e, fun R ts r => (h.2 R ts).2 r⟩,
      ⟨fun t₁ t₂ e => (h.1 t₁ t₂).1 e, fun R ts r => (h.2 R ts).1 r⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun t₁ t₂ => ⟨h₂.1 t₁ t₂, h₁.1 t₁ t₂⟩, fun R ts => ⟨h₂.2 R ts, h₁.2 R ts⟩⟩

end Up

/-! ### 1. A change of language that carries atomic types carries `BF` -/

section Transfer

variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}

/-- **Atomic types drive `BF`.** If between `M` and `N` the `L₁`-atomic type determines the
`L₂`-atomic type, then `(M, a) ≤_γ (N, b)` in `L₁` implies `(M, a) ≤_γ (N, b)` in `L₂`, at every
level and for every tuple, same orientation. -/
theorem bf_of_sameAtomicType_imp {M N : Type w} [L₁.Structure M] [L₁.Structure N]
    [L₂.Structure M] [L₂.Structure N]
    (hMN : ∀ {n : ℕ} (x : Fin n → M) (y : Fin n → N),
      L₁.SameAtomicType x y → L₂.SameAtomicType x y)
    {γ : Ordinal.{w}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L₁.BF γ a b) :
    L₂.BF γ a b := by
  have hNM : ∀ {n : ℕ} (y : Fin n → N) (x : Fin n → M),
      L₁.SameAtomicType y x → L₂.SameAtomicType y x :=
    fun y x hyx => (hMN x y hyx.symm).symm
  induction γ using WellFoundedLT.induction generalizing M N n with
  | _ γ ih =>
    rw [bf_iff] at h ⊢
    refine ⟨hMN a b h.1, fun γ' hγ' m d => ?_⟩
    obtain ⟨c, hc⟩ := h.2 γ' hγ' m d
    exact ⟨c, ih γ' hγ' (fun y x => hNM y x) hc (fun x y => hMN x y)⟩

end Transfer

/-! ### 2. Reducts and quantifier-free definable expansions -/

section Reduct

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- An expansion along a language map keeps atomic types when read back in the smaller language. -/
theorem sameAtomicType_reduct (ϕ : L →ᴸ L') {M N : Type w} [L.Structure M] [L.Structure N]
    [L'.Structure M] [L'.Structure N] [ϕ.IsExpansionOn M] [ϕ.IsExpansionOn N] {n : ℕ}
    {x : Fin n → M} {y : Fin n → N} (h : L'.SameAtomicType x y) : L.SameAtomicType x y := by
  refine ⟨fun t₁ t₂ => ?_, fun R ts => ?_⟩
  · have := h.1 (ϕ.onTerm t₁) (ϕ.onTerm t₂)
    simpa only [LHom.realize_onTerm] using this
  · have := h.2 (ϕ.onRelation R) (fun i => ϕ.onTerm (ts i))
    simpa only [LHom.realize_onTerm, LHom.map_onRelation] using this

/-- **Reducts.** If the `L'`-structures `M`, `N` expand `L`-structures along `ϕ : L →ᴸ L'`, then
`(M, a) ≤_γ (N, b)` in `L'` implies `(M, a) ≤_γ (N, b)` in `L`, every level, same orientation. -/
theorem BF.reduct (ϕ : L →ᴸ L') {M N : Type w} [L.Structure M] [L.Structure N]
    [L'.Structure M] [L'.Structure N] [ϕ.IsExpansionOn M] [ϕ.IsExpansionOn N]
    {γ : Ordinal.{w}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L'.BF γ a b) : L.BF γ a b :=
  bf_of_sameAtomicType_imp (fun _ _ hxy => sameAtomicType_reduct ϕ hxy) h

/-- **Quantifier-free definable expansions change nothing.** If `M`, `N` expand along `ϕ` and the
`L`-atomic type determines the `L'`-atomic type (in both directions of reading; this is what
"every new symbol is quantifier-free definable in `L`" gives), then `≤_γ` in `L` and in `L'` are
the same relation, every level, every tuple. -/
theorem bf_iff_of_qfDetermined (ϕ : L →ᴸ L') {M N : Type w} [L.Structure M] [L.Structure N]
    [L'.Structure M] [L'.Structure N] [ϕ.IsExpansionOn M] [ϕ.IsExpansionOn N]
    (hdet : ∀ {n : ℕ} (x : Fin n → M) (y : Fin n → N),
      L.SameAtomicType x y → L'.SameAtomicType x y)
    {γ : Ordinal.{w}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.BF γ a b ↔ L'.BF γ a b :=
  ⟨bf_of_sameAtomicType_imp hdet, BF.reduct ϕ⟩

end Reduct

/-! ### 3. Existentially defined expansions: the one-level shift -/

section Shift

variable (L : Language.{u, v}) (L' : Language.{u', v'})

/-- `Witnessed L L' M N`: the positive `L'`-atomic facts of any tuple `y` of `N` are witnessed by a
finite tuple `w` of `N`, in the sense that any `(x, v)` in `M` with the same `L`-atomic type as
`(y, w)` makes every `L'`-atomic fact true of `y` in `N` true of `x` in `M`. -/
def Witnessed (M N : Type w) [L.Structure M] [L.Structure N] [L'.Structure M]
    [L'.Structure N] : Prop :=
  ∀ {n : ℕ} (y : Fin n → N), ∃ (m : ℕ) (w : Fin m → N), ∀ (x : Fin n → M) (v : Fin m → M),
    L.SameAtomicType (Fin.append x v) (Fin.append y w) → AtomicUp L' x y

variable {L L'}

/-- The quantifier-free case is the case of no witnesses. -/
theorem witnessed_of_qfDetermined {M N : Type w} [L.Structure M] [L.Structure N]
    [L'.Structure M] [L'.Structure N]
    (hdet : ∀ {n : ℕ} (x : Fin n → M) (y : Fin n → N),
      L.SameAtomicType x y → L'.SameAtomicType x y) :
    Witnessed L L' M N := by
  intro n y
  refine ⟨0, Fin.elim0, fun x v hxv => ?_⟩
  rw [Fin.append_right_eq_self, Fin.append_right_eq_self] at hxv
  exact (sameAtomicType_iff_atomicUp.1 (hdet x y hxv)).1

variable {M N : Type w} [L.Structure M] [L.Structure N] [L'.Structure M] [L'.Structure N]

/-- Positive level in `L` passes the `L'`-atomic facts from the challenge side to the answer side:
`(M, a) ≤_γ (N, b)` in `L` with `γ > 0` gives `AtomicUp L' a b`. -/
theorem atomicUp_of_bf (W : Witnessed L L' M N) {γ : Ordinal.{w}} (hγ : 0 < γ) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : L.BF γ a b) : AtomicUp L' a b := by
  obtain ⟨m, w, hw⟩ := W b
  obtain ⟨v, hv⟩ := h.exists_answer hγ w
  exact hw a v hv.sameAtomicType.symm

/-- **The one-level shift.** With the `L'`-atomic facts witnessed by `L` in both directions,
`(M, a) ≤_{γ+1} (N, b)` in `L`, together with "every `L'`-atomic fact true of `a` in `M` is true of
`b` in `N`", gives `(M, a) ≤_γ (N, b)` in `L'`, for every ordinal `γ`, same orientation. -/
theorem bf_of_bf_add_one (WMN : Witnessed L L' M N) (WNM : Witnessed L L' N M)
    (γ : Ordinal.{w}) {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.BF (γ + 1) a b)
    (hup : AtomicUp L' b a) : L'.BF γ a b := by
  induction γ using WellFoundedLT.induction generalizing M N n with
  | _ γ ih =>
    rw [bf_iff]
    refine ⟨sameAtomicType_iff_atomicUp.2
      ⟨atomicUp_of_bf WMN (Order.lt_add_one_iff.2 zero_le) h, hup⟩, fun γ' hγ' m d => ?_⟩
    obtain ⟨k, w, hw⟩ := WMN (Fin.append b d)
    have hlt : γ' + 1 < γ + 1 :=
      (Order.add_one_le_of_lt hγ').trans_lt (Order.lt_add_one_iff.2 le_rfl)
    obtain ⟨c', hc'⟩ := h.exists_answer hlt (Fin.append d w)
    set c : Fin m → M := c' ∘ Fin.castAdd k
    set v : Fin k → M := c' ∘ Fin.natAdd m
    have hcv : Fin.append c v = c' := Fin.append_castAdd_natAdd
    rw [← hcv] at hc'
    have h₂ := BF.append_assoc hc'
    have hup' : AtomicUp L' (Fin.append a c) (Fin.append b d) :=
      hw (Fin.append a c) v h₂.sameAtomicType.symm
    exact ⟨c, ih γ' hγ' WNM WMN h₂.restrict_left hup'⟩

/-- **The one-level shift, without side condition, from level 1 on.** For `γ ≠ 0`,
`(M, a) ≤_{γ+1} (N, b)` in `L` gives `(M, a) ≤_γ (N, b)` in `L'`. -/
theorem bf_of_bf_add_one_of_ne_zero (WMN : Witnessed L L' M N) (WNM : Witnessed L L' N M)
    {γ : Ordinal.{w}} (hγ : γ ≠ 0) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BF (γ + 1) a b) : L'.BF γ a b := by
  have hba : L.BF γ b a := h.swap_of_lt (Order.lt_add_one_iff.2 le_rfl)
  exact bf_of_bf_add_one WMN WNM γ h (atomicUp_of_bf WNM (pos_iff_ne_zero.2 hγ) hba)

/-- At level `0`: `≤₁` in `L` in both directions gives the same `L'`-atomic type. -/
theorem sameAtomicType_of_bf_one (WMN : Witnessed L L' M N) (WNM : Witnessed L L' N M) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h₁ : L.BF 1 a b) (h₂ : L.BF 1 b a) :
    L'.SameAtomicType a b :=
  sameAtomicType_iff_atomicUp.2
    ⟨atomicUp_of_bf WMN zero_lt_one h₁, atomicUp_of_bf WNM zero_lt_one h₂⟩

end Shift

end Wider

end Language

end FirstOrder
