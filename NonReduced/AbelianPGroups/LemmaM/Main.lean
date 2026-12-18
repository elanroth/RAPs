/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.LemmaM.Adjoin
import AbelianPGroups.Targets.LemmaM
import AbelianPGroups.ForMathlib.Order
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Lemma M (absorption by an infinite socle)

[Sc, Lemma 6.2], proved for countable abelian `p`-groups that need
not be reduced: the targets `LemmaM.M1`, `LemmaM.M2`, `LemmaM.M3` and `LemmaM.Statement` of
`Targets/LemmaM.lean`. The proof follows [Sc]: one induction on the level for all pairs of
groups and tuples at once; (M1) at `γ` calls (M2) at `γ'` (`γ = γ' + 1`), (M3) at `γ` (`γ` a limit)
or (M0) (`γ = 0`) for the swapped pair; (M2) at `γ` calls (M1) at `γ` for the swapped pair; (M3) at
`η` calls (M2) at levels `ζ < η`.

The heart of (M1) and (M2) is the extension of `g : ⟨b̄⟩ → ⟨ā⟩` to `⟨b̄d̄⟩` one element at a time
(`exists_extension`), each step one of the two cases of [M] Lemma 3.13 (`LemmaM/Adjoin.lean`). The
element adjoined is given by the normalizing lemma `exists_isProper_of_not_le`, which in a
non-reduced group may have height `⊤`: the steps split on `h(x) < δ` (an ordinal, [M] Lemma 3.12
and 3.13(1)) versus `h(x) ≥ δ` (possibly `⊤`, [M] Lemma 3.10 with the room and 3.13(2)), as in
[Sc], and never assume that `h(x)` is an ordinal in the second case.

The countability of the groups and the bound `γ < ω₁` in the targets are not used: the statements
`M1At`, `M2At`, `M3At` drop them.

## Main definitions
* `M1At p γ`, `M2At p γ`, `M3At p η`: (M1), (M2), (M3) at one level, for all `p`-primary groups
  (no countability).

## Main results
* `LemmaM.exists_extension`: the one-element-at-a-time extension loop, for any family of conditions
  `P k` that a step takes from `k + 1` to `k`.
* `LemmaM.exists_answer`: the answer `c̄` read off the extended pair.
* `LemmaM.exists_nat_forall_of_finite`: in a finite subgroup, heights in `[δ, δ + ω)` are below some
  `δ + M` (the choice of `M` in the proof of (M2)).
* `respectsI_of_heightClause`, and `Sufficiency.O2.respectsI_of_oddCore`: the height clause gives
  `I(δ, δ + K)`; clause 1(e) gives `I(θ, θ + ω)`.
* `m3At_of`, `m1At_of`, `m2At_of`, `m1At_and_m2At_and_m3At`.
* **Targets:** `LemmaM.m1 : LemmaM.M1 p`, `LemmaM.m2 : LemmaM.M2 p`, `LemmaM.m3 : LemmaM.M3 p`,
  `LemmaM.statement : LemmaM.Statement p`.
-/

universe u

open Ordinal Cardinal Order

namespace AbelianPGroups

/-! ### The extension loop -/

namespace LemmaM

section Extension

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

omit [AddCommGroup A] [AddCommGroup B] in
/-- A family `P k` that is antitone in `k` passes from `k + r` to `k`. -/
theorem of_add_of_antitone {P : ℕ → (N : ℕ) → (Fin N → A) → (Fin N → B) → Prop}
    (hmono : ∀ k N a b, P (k + 1) N a b → P k N a b) {k r N : ℕ} {a : Fin N → A}
    {b : Fin N → B} (h : P (k + r) N a b) : P k N a b := by
  induction r with
  | zero => simpa using h
  | succ r ih => exact ih (hmono _ _ _ _ (by rwa [← add_assoc] at h))

/-- **The extension loop** ([Sc], proof of Lemma 6.2, "Setting for (M1) and
(M2)"). Let `F ≤ B` be finite, and let `P k` be conditions on pairs of tuples, antitone in `k`,
such that a pair satisfying `P (k + 1)` extends by any `x ∈ F \ ⟨b̄⟩` with `p • x ∈ ⟨b̄⟩` and `x`
proper with respect to `⟨b̄⟩` to a pair satisfying `P k`. Then a pair with `⟨b̄⟩ ≤ F` satisfying
`P (k + r)`, where `r` bounds the number of missing elements, extends to a pair `(ā', b̄')`
satisfying `P k` with `F ≤ ⟨b̄'⟩`, in which `ā`, `b̄` are the same combinations of `ā'`, `b̄'`. -/
theorem exists_extension [Fact p.Prime] [IsPPrimary p B]
    (P : ℕ → (N : ℕ) → (Fin N → A) → (Fin N → B) → Prop)
    (hmono : ∀ k N a b, P (k + 1) N a b → P k N a b) (F : AddSubgroup B) [Finite F]
    (hstep : ∀ k N (a : Fin N → A) (b : Fin N → B) (x : B), P (k + 1) N a b → x ∈ F →
      x ∉ tupleSpan b → p • x ∈ tupleSpan b → IsProper p (tupleSpan b) x →
      ∃ w : A, P k (N + 1) (Fin.snoc a w) (Fin.snoc b x)) :
    ∀ (r k N : ℕ) (a : Fin N → A) (b : Fin N → B), tupleSpan b ≤ F →
      Nat.card F ≤ Nat.card (tupleSpan b) + r → P (k + r) N a b →
      ∃ (N' : ℕ) (a' : Fin N' → A) (b' : Fin N' → B), P k N' a' b' ∧ F ≤ tupleSpan b' ∧
        ∀ i, ∃ t : Fin N' → ℤ, tupleComb b' t = b i ∧ tupleComb a' t = a i := by
  intro r
  induction r with
  | zero =>
    intro k N a b hbF hcard hP
    refine ⟨N, a, b, hP, (AddSubgroup.eq_of_le_of_card_ge hbF (by omega)).ge,
      fun i => ⟨Pi.single i 1, tupleComb_single b i, tupleComb_single a i⟩⟩
  | succ r ih =>
    intro k N a b hbF hcard hP
    by_cases hFb : F ≤ tupleSpan b
    · exact ⟨N, a, b, of_add_of_antitone hmono hP, hFb, fun i => ⟨Pi.single i 1,
        tupleComb_single b i, tupleComb_single a i⟩⟩
    have : Finite (tupleSpan b) := finite_addSubgroup_of_le hbF
    obtain ⟨x, hxF, hxb, hpx, hxP⟩ := exists_isProper_of_not_le (p := p) hbF hFb
    obtain ⟨w, hw⟩ := hstep (k + r) N a b x (by rwa [← add_assoc] at hP) hxF hxb hpx hxP
    have hle : tupleSpan (Fin.snoc b x : Fin (N + 1) → B) ≤ F := by
      rw [tupleSpan_snoc]
      exact sup_le hbF (AddSubgroup.zmultiples_le.2 hxF)
    have hlt : tupleSpan b < tupleSpan (Fin.snoc b x : Fin (N + 1) → B) := by
      refine lt_of_le_of_ne (tupleSpan_le_tupleSpan_snoc b x) fun h => hxb ?_
      rw [h]
      exact mem_tupleSpan_snoc_self b x
    have : Finite (tupleSpan (Fin.snoc b x : Fin (N + 1) → B)) := finite_addSubgroup_of_le hle
    have hc := AddSubgroup.card_lt_of_lt hlt
    obtain ⟨N', a', b', hP', hF', hrep⟩ :=
      ih k (N + 1) (Fin.snoc a w) (Fin.snoc b x) hle (by omega) hw
    exact ⟨N', a', b', hP', hF', fun i => (hrep (Fin.castSucc i)).imp fun t ht => by simpa using ht⟩

/-- **The answer.** If `⟨b̄d̄⟩ ≤ ⟨b̄'⟩` and `ā`, `b̄` are the same combinations of `ā'`, `b̄'`,
then there is `c̄` (`c_j = g'(d_j)`) such that every combination of `(b̄, d̄)` and the same
combination of `(ā, c̄)` are one combination `T c₀` of `b̄'` and of `ā'`. Every pointwise property
of the pair `(ā', b̄')` therefore holds for `(ā c̄, b̄ d̄)`. -/
theorem exists_answer {n m N : ℕ} (a : Fin n → A) (b : Fin n → B) (d : Fin m → B)
    (a' : Fin N → A) (b' : Fin N → B) (hF : tupleSpan (Fin.append b d) ≤ tupleSpan b')
    (hrep : ∀ i, ∃ t : Fin N → ℤ, tupleComb b' t = b i ∧ tupleComb a' t = a i) :
    ∃ (c : Fin m → A) (T : (Fin (n + m) → ℤ) → Fin N → ℤ), ∀ c₀,
      tupleComb (Fin.append b d) c₀ = tupleComb b' (T c₀) ∧
        tupleComb (Fin.append a c) c₀ = tupleComb a' (T c₀) := by
  choose s hs using hrep
  have hd : ∀ j, ∃ t : Fin N → ℤ, tupleComb b' t = d j := fun j => by
    have := hF (mem_tupleSpan_self (Fin.append b d) (Fin.natAdd n j))
    rw [Fin.append_right] at this
    exact mem_tupleSpan.1 this
  choose t ht using hd
  refine ⟨fun j => tupleComb a' (t j), fun c₀ k => ∑ i, c₀ i * Fin.append s t i k,
    fun c₀ => ?_⟩
  have eB : Fin.append b d = fun i => tupleComb b' (Fin.append s t i) := funext fun i =>
    Fin.addCases (fun i => by simp [(hs i).1]) (fun j => by simp [ht j]) i
  have eA : Fin.append a (fun j => tupleComb a' (t j)) =
      fun i => tupleComb a' (Fin.append s t i) := funext fun i =>
    Fin.addCases (fun i => by simp [(hs i).2]) (fun j => by simp) i
  rw [eB, eA, tupleComb_tupleComb, tupleComb_tupleComb]
  exact ⟨rfl, rfl⟩

/-- **The choice of `M`** in the proof of (M2): in a finite subgroup `F`, there is `M < ω` such
that every `y ∈ F` with `h(y) ≥ δ + M` has `h(y) ≥ δ + ω` (heights `⊤` allowed). -/
theorem exists_nat_forall_of_finite (F : AddSubgroup B) [Finite F] (δ : Ordinal.{u}) :
    ∃ M : ℕ, ∀ y ∈ F, ((δ + M : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B y →
      ((δ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B y := by
  have key : ∀ y : B, ∃ k : ℕ,
      ((δ + k : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B y →
        ((δ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B y := by
    intro y
    by_cases h : ((δ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B y
    · exact ⟨0, fun _ => h⟩
    rw [not_le] at h
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [← ho, WithTop.coe_lt_coe] at h
    obtain ⟨e, he, hoe⟩ := (lt_add_iff omega0_ne_zero).1 h
    obtain ⟨j, rfl⟩ := lt_omega0.1 he
    refine ⟨j + 1, fun h' => absurd h' ?_⟩
    rw [← ho, WithTop.coe_le_coe, not_le]
    refine hoe.trans_lt ((add_lt_add_iff_left δ).2 ?_)
    exact_mod_cast Nat.lt_succ_self j
  choose k hk using key
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y : F => k y
  refine ⟨k y₀, fun y hy h => hk y (le_trans ?_ h)⟩
  exact WithTop.coe_le_coe.2 ((add_le_add_iff_left δ).2 (by exact_mod_cast hy₀ ⟨y, hy⟩))

/-- **The loop and the answer** of (M1) and (M2): `exists_extension` on `F = ⟨b̄d̄⟩` from `P |F|`
down to `P 0`, then `exists_answer`; `b̄d̄ ↦ āc̄` is an isomorphism when `P 0` implies `QFEquiv`. -/
private theorem exists_answer_of_loop [Fact p.Prime] [IsPPrimary p B]
    (P : ℕ → (N : ℕ) → (Fin N → A) → (Fin N → B) → Prop)
    (hmono : ∀ k N a b, P (k + 1) N a b → P k N a b)
    (hq : ∀ N (a : Fin N → A) (b : Fin N → B), P 0 N a b → QFEquiv a b)
    {n m : ℕ} (a : Fin n → A) (b : Fin n → B) (d : Fin m → B)
    (hstep : ∀ k N (a' : Fin N → A) (b' : Fin N → B) (x : B), P (k + 1) N a' b' →
      x ∈ tupleSpan (Fin.append b d) → x ∉ tupleSpan b' → p • x ∈ tupleSpan b' →
      IsProper p (tupleSpan b') x → ∃ w : A, P k (N + 1) (Fin.snoc a' w) (Fin.snoc b' x))
    (hP : P (Nat.card (tupleSpan (Fin.append b d))) n a b) :
    ∃ (c : Fin m → A) (N' : ℕ) (a' : Fin N' → A) (b' : Fin N' → B)
      (T : (Fin (n + m) → ℤ) → Fin N' → ℤ),
      QFEquiv (Fin.append b d) (Fin.append a c) ∧ P 0 N' a' b' ∧ ∀ c₀,
        tupleComb (Fin.append b d) c₀ = tupleComb b' (T c₀) ∧
          tupleComb (Fin.append a c) c₀ = tupleComb a' (T c₀) := by
  have : Finite (tupleSpan (Fin.append b d)) :=
    tupleSpan_finite p (Fact.out : p.Prime).ne_zero _
  have hbF : tupleSpan b ≤ tupleSpan (Fin.append b d) := tupleSpan_append b d ▸ le_sup_left
  obtain ⟨N', a', b', hP', hF', hrep⟩ := exists_extension P hmono _ hstep
    (Nat.card (tupleSpan (Fin.append b d))) 0 n a b hbF (by omega) (by rwa [zero_add])
  obtain ⟨c, T, hT⟩ := exists_answer a b d a' b' hF' hrep
  refine ⟨c, N', a', b', T, fun c₀ => ?_, hP', hT⟩
  rw [(hT c₀).1, (hT c₀).2]
  exact (hq _ _ _ hP' (T c₀)).symm

end Extension

end LemmaM

/-! ### The height clause of (M1) gives `I(δ, δ + K)` -/

section Clause

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- The height clause of (M1) (clause 1(e) at `δ`) says that `g` respects `I(δ, δ + K)` for every
`K < ω` ("`g_0` satisfies `⋆_n`" in the proof of Lemma 6.2). -/
theorem respectsI_of_heightClause {a : Fin n → A} {b : Fin n → B} {δ : Ordinal.{u}}
    (he : ∀ c : Fin n → ℤ,
      (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
          ulmHeight p B (tupleComb b c) < (δ : WithTop Ordinal.{u})) ∨
        ((δ : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
          min (ulmHeight p B (tupleComb b c)) ((δ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
            ulmHeight p A (tupleComb a c)))
    (K : ℕ) : RespectsI p a b δ (δ + K) := by
  have hK : ((δ + K : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ((δ + ω : Ordinal.{u})) :=
    WithTop.coe_le_coe.2 ((add_le_add_iff_left δ).2 (natCast_lt_omega0 K).le)
  have hδω : (δ : WithTop Ordinal.{u}) ≤ ((δ + ω : Ordinal.{u})) :=
    WithTop.coe_le_coe.2 le_self_add
  constructor
  · intro c
    rcases he c with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [min_eq_right h1, min_eq_right ((le_min h1 hδω).trans h2)]
  · intro c
    rcases he c with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1]
    · exact le_min ((min_le_min_left _ hK).trans h2) (min_le_right _ _)

namespace Sufficiency.O2

/-- Clause 1(e) says that `g` respects `I(θ, θ + ω)` ("`g_0` satisfies `⋆`"). -/
theorem respectsI_of_oddCore {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : OddCore p α a b) : RespectsI p a b (ω * α) (ω * α + ω) := by
  have hle : ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ((ω * α + ω : Ordinal.{u})) :=
    WithTop.coe_le_coe.2 le_self_add
  constructor
  · intro c
    rcases h.e_height c with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [min_eq_right h1, min_eq_right ((le_min h1 hle).trans h2)]
  · intro c
    rcases h.e_height c with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1]
    · exact le_min h2 (min_le_right _ _)

end Sufficiency.O2

end Clause

/-! ### Lemma M -/

namespace LemmaM

variable (p : ℕ)

/-- (M1) at the level `γ` (`δ = ω * γ`), for all `p`-primary groups `A`, `B` (countability not
needed): the statement of `LemmaM.M1` with `γ` fixed. -/
def M1At (γ : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * γ, ulmDim p A β = ulmDim p B β) →
    Room p A (ω * γ + ω) → Room p B (ω * γ) →
    (∀ c : Fin n → ℤ,
      (ulmHeight p B (tupleComb b c) = ulmHeight p A (tupleComb a c) ∧
          ulmHeight p B (tupleComb b c) < ((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u})) ∨
        (((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p B (tupleComb b c) ∧
          min (ulmHeight p B (tupleComb b c)) ((ω * γ + ω : Ordinal.{u}) : WithTop Ordinal.{u}) ≤
            ulmHeight p A (tupleComb a c))) →
    BFRel (2 * γ + 1) a b

/-- (M2) at the level `γ`, for all `p`-primary groups: the statement of `LemmaM.M2` with `γ`
fixed. -/
def M2At (γ : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * γ, ulmDim p A β = ulmDim p B β) →
    (∀ β, ω * γ ≤ β → β < ω * γ + ω → ulmDim p B β ≤ ulmDim p A β) →
    Room p A (ω * γ + ω) → Room p B (ω * γ + ω) →
    HtPresBelow p a b (ω * γ + ω) →
    BFRel (2 * γ + 2) a b

/-- (M3) at the level `η` (a limit), for all `p`-primary groups: the statement of `LemmaM.M3`
with `η` fixed. -/
def M3At (η : Ordinal.{u}) : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B), QFEquiv a b →
    (∀ β < ω * η, ulmDim p A β = ulmDim p B β) →
    Room p A (ω * η) → Room p B (ω * η) →
    HtPresBelow p a b (ω * η) →
    BFRel η a b

variable {p} [Fact p.Prime]

omit [Fact p.Prime] in
/-- **(M3) from (M2) below** (proof of Lemma 6.2, (M3)). For `ε < η`, `ζ = ε / 2 < η` and
`ε < 2ζ + 2`; (M2) at `ζ` applies, since `ω ζ + ω ≤ ω η`. -/
theorem m3At_of {η : Ordinal.{u}} (hη : IsSuccLimit η) (ih : ∀ ζ < η, M2At p ζ) :
    M3At p η := by
  intro A B _ _ _ _ n a b hab hulm hroomA hroomB hpres
  rw [bfRel_iff_forall_lt_of_isSuccLimit hη]
  intro ε hε
  have h2 : (0 : Ordinal.{u}) < 2 := by simp
  have hζε : ε / 2 ≤ ε := (le_mul_right (ε / 2) h2).trans (mul_div_le ε 2)
  have hζη : ε / 2 < η := hζε.trans_lt hε
  have hle : ω * (ε / 2) + ω ≤ ω * η := by
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt hζη) ω
  have hεlt : ε < 2 * (ε / 2) + 2 := by
    conv_lhs => rw [← div_add_mod ε 2]
    exact (add_lt_add_iff_left _).2 (mod_lt ε h2.ne')
  refine (ih _ hζη a b hab (fun β hβ => hulm β (hβ.trans_le (le_self_add.trans hle)))
    (fun β _ hβ => (hulm β (hβ.trans_le hle)).ge) (hroomA.mono hle) (hroomB.mono hle)
    (hpres.mono hle)).mono hεlt.le

/-- **(M1) from (M2) and (M3) at the right levels** (proof of Lemma 6.2, (M1)). -/
theorem m1At_of {γ : Ordinal.{u}} (ih2 : ∀ γ', γ = γ' + 1 → M2At p γ')
    (ih3 : IsSuccLimit γ → M3At p γ) : M1At p γ := by
  intro A B _ _ _ _ n a b hab hulm hroomA hroomB he
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hδ : IsSuccPrelimit (ω * γ) := isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right ω γ)
  have hkk : ∀ k : ℕ, ω * γ + (k : Ordinal.{u}) ≤ ω * γ + ((k + 1 : ℕ) : Ordinal.{u}) :=
    fun k => (add_le_add_iff_left _).2 (by exact_mod_cast Nat.le_succ k)
  rw [bfRel_add_one_iff]
  intro m d
  -- `⋆_k`: an isomorphism respecting `I(δ, δ + k)`
  let P : ℕ → (N : ℕ) → (Fin N → A) → (Fin N → B) → Prop := fun k N a' b' =>
    QFEquiv a' b' ∧ RespectsI p a' b' (ω * γ) (ω * γ + k)
  have hmono : ∀ k N a' b', P (k + 1) N a' b' → P k N a' b' := fun k N a' b' h =>
    ⟨h.1, h.2.mono le_rfl (hkk k)⟩
  have hstep : ∀ k N (a' : Fin N → A) (b' : Fin N → B) (x : B), P (k + 1) N a' b' →
      x ∈ tupleSpan (Fin.append b d) → x ∉ tupleSpan b' → p • x ∈ tupleSpan b' →
      IsProper p (tupleSpan b') x → ∃ w : A, P k (N + 1) (Fin.snoc a' w) (Fin.snoc b' x) := by
    intro k N a' b' x hP _ hxb hpx hxP
    obtain ⟨hqf, hR⟩ := hP
    obtain ⟨s, hs⟩ := mem_tupleSpan.1 hpx
    have : Finite (tupleSpan a') := tupleSpan_finite p hp0 a'
    rcases lt_or_ge (ulmHeight p B x) ((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u}) with hxδ | hxδ
    · -- `h(x) = ξ < δ`: [M] Lemmas 3.12 and 3.13 (1)
      obtain ⟨ξ, hξ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hxδ)
      rw [← hξ, WithTop.coe_lt_coe] at hxδ
      have hξ2 : ξ + 2 ≤ ω * γ := by simpa using (hδ.add_natCast_lt hxδ 2).le
      obtain ⟨w, hpw, hwξ, hwP⟩ := exists_isProper_root hqf (hR.1.mono hξ2) hxP hξ.symm
        hs.symm (hulm ξ hxδ).ge
      have hadj := adjoin_of_isProper hqf hR hs.symm hpw hxP
        (by rw [← hξ]; exact WithTop.coe_ne_top) hwP (by rw [← hξ, hwξ])
      exact ⟨w, hadj.1, hadj.2.mono le_rfl (hkk k)⟩
    · -- `h(x) ≥ δ`, possibly `⊤`: [M] Lemmas 3.10 (with the room) and 3.13 (2)
      obtain ⟨β', hβ'⟩ : ∃ β' : Ordinal.{u}, (β' : WithTop Ordinal.{u}) =
          min (ulmHeight p B x) ((ω * γ + k : Ordinal.{u}) : WithTop Ordinal.{u}) :=
        WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
      have hβ'x : (β' : WithTop Ordinal.{u}) ≤ ulmHeight p B x := hβ' ▸ min_le_left _ _
      have hβ'k : β' ≤ ω * γ + k := WithTop.coe_le_coe.1 (hβ' ▸ min_le_right _ _)
      have hxβ' : x ∈ ulmSubgroup p B β' := coe_le_ulmHeight_iff.1 hβ'x
      have hy : tupleComb a' s ∈ ulmSubgroup p A (β' + 1) := by
        refine (htNondecBelow_iff_forall_mem.1 hR.2) (β' + 1) ?_ s ?_
        · rw [Nat.cast_add_one, ← add_assoc]
          exact add_le_add_left hβ'k 1
        · rw [hs]
          exact nsmul_mem_ulmSubgroup_add_one hxβ'
      have hroom : socleDim p A β' = ℵ₀ :=
        hroomA β' (hβ'k.trans_lt ((add_lt_add_iff_left _).2 (natCast_lt_omega0 k)))
      obtain ⟨w, hpw, hwβ', hwa⟩ := exists_root_not_mem_of_socleDim (E := tupleSpan a') hroom hy
      refine ⟨w, adjoin_of_le le_self_add hqf (hR.mono le_rfl (hkk k)) hs.symm hpw hxb hxP hxδ
        hwa ?_⟩
      rw [← hβ']
      exact coe_le_ulmHeight_iff.2 hwβ'
  -- run the loop from `⋆_{|F|}` down to `⋆_0`; the swapped pair `(B, b̄d̄)`, `(A, āc̄)`
  obtain ⟨c, N', a', b', T, hqf', hP', hT⟩ := exists_answer_of_loop P hmono
    (fun _ _ _ h => h.1) a b d hstep ⟨hab, respectsI_of_heightClause he _⟩
  refine ⟨c, ?_⟩
  have hpres' : HtPresBelow p (Fin.append b d) (Fin.append a c) (ω * γ) := fun c₀ => by
    rw [(hT c₀).1, (hT c₀).2]
    exact (hP'.2.1 (T c₀)).symm
  have hulm' : ∀ β < ω * γ, ulmDim p B β = ulmDim p A β := fun β hβ => (hulm β hβ).symm
  rcases zero_or_succ_or_isSuccLimit γ with h0 | ⟨γ', hγ'⟩ | hlim
  · rw [h0, mul_zero, bfRel_zero_iff]
    exact hqf'
  · obtain rfl : γ = γ' + 1 := by rw [← hγ', Order.succ_eq_add_one]
    rw [mul_add_one] at hulm' hroomA hroomB hpres' ⊢
    exact ih2 γ' rfl (Fin.append b d) (Fin.append a c) hqf'
      (fun β hβ => hulm' β (hβ.trans_le le_self_add)) (fun β _ hβ => (hulm' β hβ).ge) hroomB
      (hroomA.mono le_self_add) hpres'
  · have e2 : 2 * γ = γ := mul_omega0_dvd zero_lt_two (by simpa using natCast_lt_omega0 2)
      (isSuccPrelimit_iff_omega0_dvd.1 hlim.isSuccPrelimit)
    rw [e2]
    exact ih3 hlim (Fin.append b d) (Fin.append a c) hqf' hulm' hroomB
      (hroomA.mono le_self_add) hpres'

/-- **(M2) from (M1) at the same level** (proof of Lemma 6.2, (M2)). -/
theorem m2At_of {γ : Ordinal.{u}} (h1 : M1At p γ) : M2At p γ := by
  intro A B _ _ _ _ n a b hab hulm hwin hroomA hroomB hpres
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have e2 : 2 * γ + 2 = 2 * γ + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  rw [e2, bfRel_add_one_iff]
  intro m d
  have : Finite (tupleSpan (Fin.append b d)) := tupleSpan_finite p hp0 _
  obtain ⟨M, hM⟩ := exists_nat_forall_of_finite (p := p) (tupleSpan (Fin.append b d)) (ω * γ)
  have hkk : ∀ k : ℕ, ω * γ + ((M + k : ℕ) : Ordinal.{u}) ≤
      ω * γ + ((M + (k + 1) : ℕ) : Ordinal.{u}) :=
    fun k => (add_le_add_iff_left _).2 (by exact_mod_cast Nat.add_le_add_left (Nat.le_succ k) M)
  have hkω : ∀ k : ℕ, ω * γ + ((M + k : ℕ) : Ordinal.{u}) < ω * γ + ω :=
    fun k => (add_lt_add_iff_left _).2 (natCast_lt_omega0 _)
  have hsucc : ∀ k : ℕ, ω * γ + ((M + (k + 1) : ℕ) : Ordinal.{u}) =
      ω * γ + ((M + k : ℕ) : Ordinal.{u}) + 1 := by
    intro k
    rw [← Nat.add_assoc, Nat.cast_add_one, add_assoc]
  -- `⋆_k`: an isomorphism height preserving below `δ + M + k`
  let P : ℕ → (N : ℕ) → (Fin N → A) → (Fin N → B) → Prop := fun k N a' b' =>
    QFEquiv a' b' ∧ HtPresBelow p a' b' (ω * γ + ((M + k : ℕ) : Ordinal.{u}))
  have hmono : ∀ k N a' b', P (k + 1) N a' b' → P k N a' b' := fun k N a' b' h =>
    ⟨h.1, h.2.mono (hkk k)⟩
  have hstep : ∀ k N (a' : Fin N → A) (b' : Fin N → B) (x : B), P (k + 1) N a' b' →
      x ∈ tupleSpan (Fin.append b d) → x ∉ tupleSpan b' → p • x ∈ tupleSpan b' →
      IsProper p (tupleSpan b') x → ∃ w : A, P k (N + 1) (Fin.snoc a' w) (Fin.snoc b' x) := by
    intro k N a' b' x hP hxF hxb hpx hxP
    obtain ⟨hqf, hR⟩ := hP
    obtain ⟨s, hs⟩ := mem_tupleSpan.1 hpx
    have : Finite (tupleSpan a') := tupleSpan_finite p hp0 a'
    rcases lt_or_ge (ulmHeight p B x) ((ω * γ + ω : Ordinal.{u}) : WithTop Ordinal.{u})
      with hxω | hxω
    · -- `h(x) = ξ < δ + ω`, so `ξ < δ + M`: [M] Lemmas 3.12 and 3.13 (1)
      obtain ⟨ξ, hξ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hxω)
      have hξM : ξ < ω * γ + M := lt_of_not_ge fun hge =>
        (hM x hxF (by rw [← hξ]; exact WithTop.coe_le_coe.2 hge)).not_gt hxω
      have hξ2 : ξ + 2 ≤ ω * γ + ((M + (k + 1) : ℕ) : Ordinal.{u}) := by
        rw [hsucc, add_two_eq]
        refine add_le_add_left (Order.add_one_le_of_lt (hξM.trans_le ?_)) 1
        exact (add_le_add_iff_left _).2 (by exact_mod_cast Nat.le_add_right M k)
      have hulmξ : ulmDim p B ξ ≤ ulmDim p A ξ := by
        rcases lt_or_ge ξ (ω * γ) with h | h
        · exact (hulm ξ h).ge
        · rw [← hξ, WithTop.coe_lt_coe] at hxω
          exact hwin ξ h hxω
      obtain ⟨w, hpw, hwξ, hwP⟩ := exists_isProper_root hqf (hR.mono hξ2) hxP hξ.symm
        hs.symm hulmξ
      have hadj := adjoin_of_isProper hqf (respectsI_self_iff.2 hR) hs.symm hpw hxP
        (by rw [← hξ]; exact WithTop.coe_ne_top) hwP (by rw [← hξ, hwξ])
      exact ⟨w, hadj.1, (respectsI_self_iff.1 hadj.2).mono (hkk k)⟩
    · -- `h(x) ≥ δ + ω`, possibly `⊤`: [M] Lemmas 3.10 (with the room) and 3.13 (2)
      set l := ω * γ + ((M + k : ℕ) : Ordinal.{u})
      have hlx : (l : WithTop Ordinal.{u}) ≤ ulmHeight p B x :=
        (WithTop.coe_le_coe.2 (hkω k).le).trans hxω
      have hxl : x ∈ ulmSubgroup p B l := coe_le_ulmHeight_iff.1 hlx
      have hy : tupleComb a' s ∈ ulmSubgroup p A (l + 1) := by
        refine ((htPresBelow_iff_forall_mem.1 hR) (l + 1) (hsucc k).ge s).1 ?_
        rw [hs]
        exact nsmul_mem_ulmSubgroup_add_one hxl
      obtain ⟨w, hpw, hwl, hwa⟩ :=
        exists_root_not_mem_of_socleDim (E := tupleSpan a') (hroomA l (hkω k)) hy
      have hadj := adjoin_of_le le_rfl hqf (respectsI_self_iff.2 (hR.mono (hkk k))) hs.symm hpw
        hxb hxP hlx hwa ((min_le_right _ _).trans (coe_le_ulmHeight_iff.2 hwl))
      exact ⟨w, hadj.1, respectsI_self_iff.1 hadj.2⟩
  -- run the loop from `⋆_{|F|}` down to `⋆_0`; (M1) for the swapped pair `(B, b̄d̄)`, `(A, āc̄)`
  obtain ⟨c, N', a', b', T, hqf', hP', hT⟩ := exists_answer_of_loop P hmono
    (fun _ _ _ h => h.1) a b d hstep ⟨hab, hpres.mono (hkω _).le⟩
  refine ⟨c, ?_⟩
  refine h1 (Fin.append b d) (Fin.append a c) hqf' (fun β hβ => (hulm β hβ).symm) hroomB
    (hroomA.mono le_self_add) fun c₀ => ?_
  have hMc := hM _ (tupleComb_mem_tupleSpan (Fin.append b d) c₀)
  have hpe := hP'.2 (T c₀)
  rw [(hT c₀).1] at hMc
  rw [(hT c₀).1, (hT c₀).2]
  simp only [Nat.add_zero] at hpe
  set u := ulmHeight p B (tupleComb b' (T c₀))
  set v := ulmHeight p A (tupleComb a' (T c₀))
  have hδM : ((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ((ω * γ + M : Ordinal.{u})) :=
    WithTop.coe_le_coe.2 le_self_add
  rcases lt_or_ge v ((ω * γ : Ordinal.{u}) : WithTop Ordinal.{u}) with hv | hv
  · exact Or.inl ⟨(eq_of_min_eq_min_of_lt hpe (hv.trans_le hδM)).symm, hv⟩
  · refine Or.inr ⟨hv, ?_⟩
    rcases lt_or_ge v ((ω * γ + M : Ordinal.{u}) : WithTop Ordinal.{u}) with hvM | hvM
    · rw [eq_of_min_eq_min_of_lt hpe hvM]
      exact min_le_left _ _
    · rw [min_eq_right hvM] at hpe
      exact (min_le_right _ _).trans (hMc (min_eq_right_iff.1 hpe))

/-- **Lemma M at every level**, by one induction on the level. -/
theorem m1At_and_m2At_and_m3At (γ : Ordinal.{u}) :
    M1At p γ ∧ M2At p γ ∧ (IsSuccLimit γ → M3At p γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    have h3 : IsSuccLimit γ → M3At p γ := fun hγ => m3At_of hγ fun ζ hζ => (ih ζ hζ).2.1
    have h1 : M1At p γ := m1At_of (fun γ' e => (ih γ' (e ▸ Order.lt_add_one_iff.2 le_rfl)).2.1) h3
    exact ⟨h1, m2At_of h1, h3⟩

/-- **(M1)** ([Sc, Lemma 6.2]). -/
theorem m1 : M1.{u} p := fun _ _ _ _ _ _ _ _ γ _ _ a b => (m1At_and_m2At_and_m3At γ).1 a b

/-- **(M2)** ([Sc, Lemma 6.2]). -/
theorem m2 : M2.{u} p := fun _ _ _ _ _ _ _ _ γ _ _ a b => (m1At_and_m2At_and_m3At γ).2.1 a b

/-- **(M3)** ([Sc, Lemma 6.2]). -/
theorem m3 : M3.{u} p := fun _ _ _ _ _ _ _ _ η _ hη _ a b =>
  (m1At_and_m2At_and_m3At η).2.2 hη a b

/-- **Lemma M** ([Sc, Lemma 6.2]): (M1), (M2), (M3). -/
theorem statement : Statement.{u} p := ⟨m1, m2, m3⟩

end LemmaM

end AbelianPGroups
