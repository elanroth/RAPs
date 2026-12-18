/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Filtration.Proper
import AbelianPGroups.Invariants.Lemmas

/-!
# Extending a partial isomorphism by one element ([M] Lemmas 3.10, 3.12, 3.13, non-reduced)

[M] is the paper on the reduced case; the non-reduced reading is [Sc, Lemma 2.3]: heights take
values in `WithTop Ordinal`, with `⊤` exactly on the divisible part.

The partial isomorphism `g : ⟨b̄⟩ → ⟨ā⟩` is never built as a map here. As everywhere in the library
(`Tuples/Basic.lean`) it is the pair of tuples `a : Fin n → A`, `b : Fin n → B` read through the
combination maps: `g (∑ c • b) = ∑ c • a`, and `QFEquiv a b` says that `g` is a well-defined
isomorphism. Adjoining `x ∈ B` with image `w ∈ A` is `Fin.snoc`: the new pair is
`(Fin.snoc a w, Fin.snoc b x)`. The condition `p • w = g (p • x)` of [M] is written with one
coefficient vector `s`: `p • x = ∑ s • b` and `p • w = ∑ s • a`.

* **`RespectsI p a b γ δ`** ([M], before the definition of the Hill invariant): `g` respects the
  interval `I(γ, δ)`, that is, it is height preserving below `γ` and height nondecreasing below `δ`.
* **The adjoining lemma of [M]**: `qfEquiv_snoc` (the extension is an isomorphism iff
  `w ∉ ⟨ā⟩`; the direction used here), `RespectsI.snoc_of_isProper` (case (1): `w` proper with
  `h(w) = h(x)`), `RespectsI.snoc_of_le` (case (2): `γ ≤ h(x)`, `h(w) ≥ min (h x) δ`,
  `w ∉ ⟨ā⟩`). Case (2) allows `h(x) = ⊤`; case (1) is used only for an ordinal height, and the
  combined form `adjoin_of_isProper` asks `h(x) ≠ ⊤` (in a non-reduced group a proper element of
  height `⊤` may lie in `⟨ā⟩`, so `h(w) = h(x) = ⊤` would not give `w ∉ ⟨ā⟩`).
* **The relative root lemma of [M]** (used through the room): `exists_root_not_mem_of_socleDim`:
  if `dim P^A_β = ℵ₀`, every `y ∈ A_{β+1}` has a root `w ∈ A_β` outside a given finite subgroup.
* **The lemma of [M] on proper images**: `exists_isProper_root`: for `g` height preserving
  below `β + 2`, `x` proper with respect to `⟨b̄⟩` of ordinal height `β` with `p • x ∈ ⟨b̄⟩`, and
  `u_B(β) ≤ u_A(β)`, there is `w` proper with respect to `⟨ā⟩` with `h(w) = β` and
  `p • w = g (p • x)`.

All statements are for `p` prime and `p`-primary groups, not assumed reduced or countable.

## Main definitions
* `RespectsI p a b γ δ`

## Main results
* `exists_tupleComb_snoc_eq` (normal form `t + r • x`, `r < p`, of an element of `⟨b̄, x⟩`). The
  `Fin.snoc` lemmas `tupleComb_snoc` (`Tuples/Basic.lean`), `tupleSpan_snoc`,
  `tupleSpan_le_tupleSpan_snoc`, `mem_tupleSpan_snoc_self` (`Tuples/Iso.lean`) and
  `IsProper.ulmHeight_add_nsmul` (`Filtration/Proper.lean`) are in the core files.
* `qfEquiv_snoc`, `RespectsI.snoc_of_isProper`, `RespectsI.snoc_of_le`, `adjoin_of_isProper`,
  `adjoin_of_le`.
* `exists_root_not_mem_of_socleDim`, `exists_isProper_root`.
* `Sufficiency.O2.exists_root_ulmHeight_le`: if `g` is
  height nondecreasing below `δ` and `λ_A + 1 ≤ δ`, then `g (p • x)` has a root `w` with
  `h(x) ≤ h(w)` (`⊤` allowed; the "root in `D`" branch).
-/

universe u

open Cardinal

namespace AbelianPGroups

section TwoGroups

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- **Normal form in `⟨b̄, x⟩`.** If `p • x = ∑ s • b` and `p • w = ∑ s • a` (the condition
`p • w = g (p • x)` of [M] Lemma 3.13), then every combination of `(b̄, x)` is `t + r • x` with
`t ∈ ⟨b̄⟩` and `r < p`, and the same coefficients give `g(t) + r • w` on the other side. -/
theorem exists_tupleComb_snoc_eq [hp : Fact p.Prime] {a : Fin n → A} {b : Fin n → B} {w : A}
    {x : B} {s : Fin n → ℤ} (hx : p • x = tupleComb b s) (hw : p • w = tupleComb a s)
    (c : Fin (n + 1) → ℤ) :
    ∃ (c' : Fin n → ℤ) (r : ℕ), r < p ∧
      tupleComb (Fin.snoc b x : Fin (n + 1) → B) c = tupleComb b c' + r • x ∧
      tupleComb (Fin.snoc a w : Fin (n + 1) → A) c = tupleComb a c' + r • w := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hk : c (Fin.last n) = (((c (Fin.last n)) % p).toNat : ℤ) + p * (c (Fin.last n) / p) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne'), Int.emod_add_mul_ediv]
  have hlt : ((c (Fin.last n)) % p).toNat < p := by
    have := Int.emod_lt_of_pos (c (Fin.last n)) hp0
    omega
  refine ⟨Fin.init c + (c (Fin.last n) / p) • s, ((c (Fin.last n)) % p).toNat, hlt, ?_, ?_⟩ <;>
  · rw [tupleComb_snoc, map_add, map_zsmul]
    simp only [← hx, ← hw]
    conv_lhs => rw [hk]
    rw [add_zsmul, natCast_zsmul, mul_comm, mul_zsmul, natCast_zsmul]
    abel

/-- In a `p`-primary group, `t + r • x = 0` with `t ∈ E`, `0 < r < p` forces `x ∈ E`. -/
theorem mem_of_add_nsmul_eq_zero [Fact p.Prime] [IsPPrimary p B] {E : AddSubgroup B} {t x : B}
    (ht : t ∈ E) {r : ℕ} (hr0 : r ≠ 0) (hrp : r < p) (h : t + r • x = 0) : x ∈ E := by
  have hrx : r • x ∈ E := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact E.neg_mem ht
  exact (nsmul_mem_iff_of_coprime (Nat.coprime_of_lt_prime hr0 hrp (Fact.out : p.Prime)).symm).1 hrx

/-- **[M] Lemma 3.13, the isomorphism.** If `x ∉ ⟨b̄⟩`, `w ∉ ⟨ā⟩`, `p • x = ∑ s • b` and
`p • w = ∑ s • a`, then `g' : t + r x ↦ g(t) + r w` is an isomorphism `⟨b̄, x⟩ → ⟨ā, w⟩`. -/
theorem qfEquiv_snoc [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] {a : Fin n → A}
    {b : Fin n → B} {w : A} {x : B} {s : Fin n → ℤ} (hab : QFEquiv a b)
    (hx : p • x = tupleComb b s) (hw : p • w = tupleComb a s) (hxb : x ∉ tupleSpan b)
    (hwa : w ∉ tupleSpan a) :
    QFEquiv (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) := by
  intro c
  obtain ⟨c', r, hrp, eb, ea⟩ := exists_tupleComb_snoc_eq hx hw c
  rw [eb, ea]
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using hab c'
  · exact ⟨fun h => absurd (mem_of_add_nsmul_eq_zero (tupleComb_mem_tupleSpan a c') hr0 hrp h)
      hwa, fun h => absurd (mem_of_add_nsmul_eq_zero (tupleComb_mem_tupleSpan b c') hr0 hrp h)
      hxb⟩

variable (p) in
/-- **`g` respects `I(γ, δ)`** ([M], before the definition of the Hill invariant):
`g : ⟨b̄⟩ → ⟨ā⟩` is height preserving below `γ` and height nondecreasing below `δ`. Pointwise:
for every coefficient vector `c`, `min (h(∑ c b)) γ = min (h(∑ c a)) γ` and
`min (h(∑ c b)) δ ≤ min (h(∑ c a)) δ`. The paper assumes `γ ≤ δ`; the definition does not. -/
def RespectsI (a : Fin n → A) (b : Fin n → B) (γ δ : Ordinal.{u}) : Prop :=
  HtPresBelow p a b γ ∧ HtNondecBelow p a b δ

theorem RespectsI.mono {a : Fin n → A} {b : Fin n → B} {γ δ γ' δ' : Ordinal.{u}}
    (h : RespectsI p a b γ δ) (hγ : γ' ≤ γ) (hδ : δ' ≤ δ) : RespectsI p a b γ' δ' :=
  ⟨h.1.mono hγ, h.2.mono hδ⟩

/-- Height preserving below `l` is respecting `I(l, l)`. -/
theorem respectsI_self_iff {a : Fin n → A} {b : Fin n → B} {l : Ordinal.{u}} :
    RespectsI p a b l l ↔ HtPresBelow p a b l :=
  ⟨fun h => h.1, fun h => ⟨h, fun c => (h c).le⟩⟩

/-- **[M] Lemma 3.13 (1), heights.** If `g` respects `I(γ, δ)`, `x` is proper with respect to
`⟨b̄⟩`, `w` is proper with respect to `⟨ā⟩` and `h(w) = h(x)`, then the extension respects
`I(γ, δ)`. -/
theorem RespectsI.snoc_of_isProper [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {a : Fin n → A} {b : Fin n → B} {w : A} {x : B} {s : Fin n → ℤ} {γ δ : Ordinal.{u}}
    (hR : RespectsI p a b γ δ) (hx : p • x = tupleComb b s) (hw : p • w = tupleComb a s)
    (hxP : IsProper p (tupleSpan b) x) (hwP : IsProper p (tupleSpan a) w)
    (hxw : ulmHeight p B x = ulmHeight p A w) :
    RespectsI p (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) γ δ := by
  constructor
  · intro c
    obtain ⟨c', r, hrp, eb, ea⟩ := exists_tupleComb_snoc_eq hx hw c
    rw [eb, ea]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using hR.1 c'
    · rw [hxP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan b c') hr0 hrp,
        hwP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan a c') hr0 hrp, hxw, min_right_comm,
        hR.1 c', min_right_comm]
  · intro c
    obtain ⟨c', r, hrp, eb, ea⟩ := exists_tupleComb_snoc_eq hx hw c
    rw [eb, ea]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using hR.2 c'
    · rw [hxP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan b c') hr0 hrp,
        hwP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan a c') hr0 hrp, hxw, min_right_comm,
        min_right_comm (ulmHeight p A _)]
      exact min_le_min_right _ (hR.2 c')

/-- **[M] Lemma 3.13 (2), heights.** If `g` respects `I(γ, δ)` with `γ ≤ δ`, `x` is proper with
respect to `⟨b̄⟩`, `γ ≤ h(x)` and `h(w) ≥ min (h x) δ`, then the extension respects `I(γ, δ)`.
Here `h(x) = ⊤` is allowed ([Sc, Lemma 2.3]: every `β ≤ δ` is then in the
branch `β ≤ h(x)`). -/
theorem RespectsI.snoc_of_le [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {a : Fin n → A} {b : Fin n → B} {w : A} {x : B} {s : Fin n → ℤ} {γ δ : Ordinal.{u}}
    (hγδ : γ ≤ δ) (hR : RespectsI p a b γ δ) (hx : p • x = tupleComb b s)
    (hw : p • w = tupleComb a s) (hxP : IsProper p (tupleSpan b) x)
    (hγx : (γ : WithTop Ordinal.{u}) ≤ ulmHeight p B x)
    (hwx : min (ulmHeight p B x) (δ : WithTop Ordinal.{u}) ≤ ulmHeight p A w) :
    RespectsI p (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) γ δ := by
  have hγδ' : (γ : WithTop Ordinal.{u}) ≤ δ := WithTop.coe_le_coe.2 hγδ
  -- the image side: `h(t' + r w) ≥ min (h t') (h w)`, with equality when `h t' < h w`
  have hlow : ∀ (t : A) (r : ℕ), min (ulmHeight p A t) (ulmHeight p A w) ≤
      ulmHeight p A (t + r • w) := fun t r =>
    (min_le_min_left _ (ulmHeight_le_ulmHeight_nsmul r w)).trans
      (min_ulmHeight_le_ulmHeight_add t _)
  constructor
  · intro c
    obtain ⟨c', r, hrp, eb, ea⟩ := exists_tupleComb_snoc_eq hx hw c
    rw [eb, ea]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using hR.1 c'
    rw [hxP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan b c') hr0 hrp]
    set u := ulmHeight p B (tupleComb b c')
    set v := ulmHeight p A (tupleComb a c')
    have h1 : min u (γ : WithTop Ordinal.{u}) = min v γ := hR.1 c'
    have hγw : (γ : WithTop Ordinal.{u}) ≤ ulmHeight p A w := (le_min hγx hγδ').trans hwx
    have hL : min (min u (ulmHeight p B x)) (γ : WithTop Ordinal.{u}) = min u γ := by
      rw [min_right_comm, min_eq_left ((min_le_right _ _).trans hγx)]
    rw [hL, h1]
    rcases lt_or_ge v γ with hv | hv
    · rw [ulmHeight_add_eq_left_of_lt
        (hv.trans_le (hγw.trans (ulmHeight_le_ulmHeight_nsmul r w)))]
    · rw [min_eq_right hv, min_eq_right ((le_min hv hγw).trans (hlow _ r))]
  · intro c
    obtain ⟨c', r, hrp, eb, ea⟩ := exists_tupleComb_snoc_eq hx hw c
    rw [eb, ea]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using hR.2 c'
    rw [hxP.ulmHeight_add_nsmul (tupleComb_mem_tupleSpan b c') hr0 hrp]
    refine le_min ((le_min ?_ ?_).trans (hlow _ r)) (min_le_right _ _)
    · exact (min_le_min_right _ (min_le_left _ _)).trans ((hR.2 c').trans (min_le_left _ _))
    · exact (min_le_min_right _ (min_le_right _ _)).trans hwx

/-- **[M] Lemma 3.13 (1).** For `x ∉ ⟨b̄⟩` proper with respect to `⟨b̄⟩` of **ordinal** height,
and `w` proper with respect to `⟨ā⟩` with `h(w) = h(x)`, `p • x = ∑ s • b`, `p • w = ∑ s • a`:
the extension is an isomorphism and respects `I(γ, δ)` if `g` does. -/
theorem adjoin_of_isProper [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {a : Fin n → A} {b : Fin n → B} {w : A} {x : B} {s : Fin n → ℤ} {γ δ : Ordinal.{u}}
    (hab : QFEquiv a b) (hR : RespectsI p a b γ δ) (hx : p • x = tupleComb b s)
    (hw : p • w = tupleComb a s) (hxP : IsProper p (tupleSpan b) x)
    (hxt : ulmHeight p B x ≠ ⊤) (hwP : IsProper p (tupleSpan a) w)
    (hxw : ulmHeight p B x = ulmHeight p A w) :
    QFEquiv (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) ∧
      RespectsI p (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) γ δ :=
  ⟨qfEquiv_snoc hab hx hw (hxP.not_mem hxt) (hwP.not_mem (hxw ▸ hxt)),
    hR.snoc_of_isProper hx hw hxP hwP hxw⟩

/-- **[M] Lemma 3.13 (2).** For `x ∉ ⟨b̄⟩` proper with respect to `⟨b̄⟩` (any height, `⊤`
allowed) with `γ ≤ h(x)`, and `w ∉ ⟨ā⟩` with `h(w) ≥ min (h x) δ`, `p • x = ∑ s • b`,
`p • w = ∑ s • a`: the extension is an isomorphism and respects `I(γ, δ)` if `g` does. -/
theorem adjoin_of_le [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {a : Fin n → A} {b : Fin n → B} {w : A} {x : B} {s : Fin n → ℤ} {γ δ : Ordinal.{u}}
    (hγδ : γ ≤ δ) (hab : QFEquiv a b) (hR : RespectsI p a b γ δ) (hx : p • x = tupleComb b s)
    (hw : p • w = tupleComb a s) (hxb : x ∉ tupleSpan b) (hxP : IsProper p (tupleSpan b) x)
    (hγx : (γ : WithTop Ordinal.{u}) ≤ ulmHeight p B x) (hwa : w ∉ tupleSpan a)
    (hwx : min (ulmHeight p B x) (δ : WithTop Ordinal.{u}) ≤ ulmHeight p A w) :
    QFEquiv (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) ∧
      RespectsI p (Fin.snoc a w : Fin (n + 1) → A) (Fin.snoc b x : Fin (n + 1) → B) γ δ :=
  ⟨qfEquiv_snoc hab hx hw hxb hwa, hR.snoc_of_le hγδ hx hw hxP hγx hwx⟩

/-! ### Finding roots -/

/-- **[M] Lemma 3.10 with room.** If `dim P^A_β = ℵ₀` and `E ≤ A` is finite, every
`y ∈ A_{β+1}` has a root `w ∈ A_β` (`p • w = y`) with `w ∉ E`. No reducedness: `P^A_β` may
contain the socle of the divisible part. -/
theorem exists_root_not_mem_of_socleDim {E : AddSubgroup A} [Finite E] {β : Ordinal.{u}}
    (hroom : socleDim p A β = ℵ₀) {y : A} (hy : y ∈ ulmSubgroup p A (β + 1)) :
    ∃ w : A, p • w = y ∧ w ∈ ulmSubgroup p A β ∧ w ∉ E := by
  refine (exists_root_not_mem_iff E y β).2 ⟨hy, Or.inl fun hle => ?_⟩
  have : Finite (socle p A β) := finite_addSubgroup_of_le hle
  exact (fpDim_lt_aleph0_of_finite (p := p) (socle p A β) ⊥).ne hroom

/-- **The lemma on proper images**, for tuples, not assuming reduced. Let
`g : ⟨b̄⟩ → ⟨ā⟩` be an isomorphism (`QFEquiv a b`) height preserving below `β + 2`, let
`x ∈ B` be proper with respect to `⟨b̄⟩` with `h(x) = β` (an ordinal) and `p • x = ∑ s • b`, and
let `u_B(β) ≤ u_A(β)`. Then some `w ∈ A` is proper with respect to `⟨ā⟩`, has `h(w) = β`, and
`p • w = ∑ s • a` (`= g (p • x)`). -/
theorem exists_isProper_root [hp : Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {a : Fin n → A} {b : Fin n → B} {s : Fin n → ℤ} {β : Ordinal.{u}} {x : B}
    (hab : QFEquiv a b) (hpres : HtPresBelow p a b (β + 2)) (hxP : IsProper p (tupleSpan b) x)
    (hxβ : ulmHeight p B x = β) (hx : p • x = tupleComb b s)
    (hulm : ulmDim p B β ≤ ulmDim p A β) :
    ∃ w : A, p • w = tupleComb a s ∧ ulmHeight p A w = β ∧ IsProper p (tupleSpan a) w := by
  have hmem := (htPresBelow_iff_forall_mem (p := p)).1 hpres
  have hβ1 : β + 1 ≤ β + 2 := add_le_add_right (by norm_num : (1 : Ordinal.{u}) ≤ 2) β
  set E := tupleSpan a
  set F := tupleSpan b
  have : Finite E := tupleSpan_finite p hp.out.ne_zero a
  -- it suffices to find a root `w ∈ A_β` outside `E + A_{β+1}`
  suffices h : ∃ w : A, p • w = tupleComb a s ∧ w ∈ ulmSubgroup p A β ∧
      w ∉ E ⊔ ulmSubgroup p A (β + 1) by
    obtain ⟨w, hpw, hwβ, hwE⟩ := h
    have hwβ' : ulmHeight p A w = β :=
      ulmHeight_eq_coe_iff.2 ⟨hwβ, fun h => hwE (AddSubgroup.mem_sup_right h)⟩
    exact ⟨w, hpw, hwβ', (isProper_iff_not_mem_sup hwβ').2 hwE⟩
  obtain ⟨hxβm, hxβ1⟩ := ulmHeight_eq_coe_iff.1 hxβ
  have hxF := (isProper_iff_not_mem_sup hxβ).1 hxP
  -- the conditions of the relative root lemma on the `B` side
  obtain ⟨hpx1, hB⟩ := (exists_root_not_mem_iff (F ⊔ ulmSubgroup p B (β + 1)) (p • x) β).1
    ⟨x, rfl, hxβm, hxF⟩
  refine (exists_root_not_mem_iff (E ⊔ ulmSubgroup p A (β + 1)) (tupleComb a s) β).2
    ⟨(hmem _ hβ1 s).1 (hx ▸ hpx1), ?_⟩
  rcases hB with hP | hJ
  · -- a nonzero Hill invariant transfers along `g`
    left
    have hF0 : hillDim p F β ≠ 0 := fun h0 =>
      hP ((fpDim_eq_zero_iff (mulP_socle_le β _)).1 h0)
    have hg : ∀ γ ≤ β + 2, ∀ y : F,
        (y : B) ∈ ulmSubgroup p B γ ↔ (hab.addEquiv y : A) ∈ ulmSubgroup p A γ :=
      fun γ hγ => hab.mem_iff_addEquiv (hmem γ hγ)
    have hle := (hillDim_le_hillDim_iff_ulmDim_le_ulmDim hab.addEquiv hg).2 hulm
    intro hPA
    exact hF0 (le_zero_iff.1 (hle.trans_eq ((fpDim_eq_zero_iff (mulP_socle_le β _)).2 hPA)))
  · -- `p x ∉ p((F + B_{β+1}) ∩ B_β)` transfers along `g⁻¹`
    right
    intro hy
    apply hJ
    obtain ⟨e', he', hpe'⟩ := mem_mulP.1 hy
    obtain ⟨he'E, he'β⟩ := AddSubgroup.mem_inf.1 he'
    obtain ⟨e, he, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 he'E
    obtain ⟨c, rfl⟩ := mem_tupleSpan.1 he
    have heβ : tupleComb a c ∈ ulmSubgroup p A β := by
      simpa using (ulmSubgroup p A β).sub_mem he'β (ulmSubgroup_add_one_le β hz)
    have hcβ : tupleComb b c ∈ ulmSubgroup p B β := (hmem β le_self_add c).2 heβ
    -- `p z = ∑ (s - p c) • a ∈ A_{β+2}`
    have hpz : tupleComb a (s - p • c) = p • z := by
      rw [map_sub, map_nsmul, ← hpe', smul_add]
      abel
    have hz2 : tupleComb a (s - p • c) ∈ ulmSubgroup p A (β + 2) := by
      rw [hpz, add_two_eq]
      exact nsmul_mem_ulmSubgroup_add_one hz
    have hb2 := (hmem _ le_rfl _).2 hz2
    rw [add_two_eq] at hb2
    obtain ⟨v, hv, hpv⟩ := mem_ulmSubgroup_add_one.1 hb2
    refine mem_mulP.2 ⟨tupleComb b c + v, AddSubgroup.mem_inf.2
      ⟨AddSubgroup.add_mem_sup (tupleComb_mem_tupleSpan b c) hv,
        (ulmSubgroup p B β).add_mem hcβ (ulmSubgroup_add_one_le β hv)⟩, ?_⟩
    rw [smul_add, hpv, map_sub, map_nsmul, hx]
    abel

namespace Sufficiency.O2

/-- **Roots that do not lower heights.** Let `g : ⟨b̄⟩ → ⟨ā⟩` be height nondecreasing below `δ`
with `λ_A + 1 ≤ δ`, and `p • x = ∑ s • b`. Then some `w` has `p • w = ∑ s • a` and
`h(x) ≤ h(w)`. If `h(x) ≤ λ_A` the root is taken in `A_{h(x)}`; otherwise in `A_{λ_A} = D_A`,
where every element has height `⊤` (the "root in `D`" branch, Fact T). -/
theorem exists_root_ulmHeight_le {a : Fin n → A} {b : Fin n → B} {δ : Ordinal.{u}}
    (hnd : HtNondecBelow p a b δ) (hlen : reducedLength p A + 1 ≤ δ) {x : B} {s : Fin n → ℤ}
    (hx : p • x = tupleComb b s) :
    ∃ w : A, p • w = tupleComb a s ∧ ulmHeight p B x ≤ ulmHeight p A w := by
  obtain ⟨β, hβ⟩ : ∃ β : Ordinal.{u}, (β : WithTop Ordinal.{u}) =
      min (ulmHeight p B x) (reducedLength p A : WithTop Ordinal.{u}) :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hxβ : x ∈ ulmSubgroup p B β := coe_le_ulmHeight_iff.1 (hβ ▸ min_le_left _ _)
  have hβl : β ≤ reducedLength p A := WithTop.coe_le_coe.1 (hβ ▸ min_le_right _ _)
  have hy : tupleComb a s ∈ ulmSubgroup p A (β + 1) := by
    refine (htNondecBelow_iff_forall_mem.1 hnd) (β + 1) ((add_le_add_left hβl 1).trans hlen) s ?_
    rw [← hx]
    exact nsmul_mem_ulmSubgroup_add_one hxβ
  obtain ⟨w, hwβ, hpw⟩ := mem_ulmSubgroup_add_one.1 hy
  refine ⟨w, hpw, ?_⟩
  rcases le_or_gt (ulmHeight p B x) (reducedLength p A : WithTop Ordinal.{u}) with hle | hlt
  · rw [min_eq_left hle] at hβ
    exact hβ ▸ coe_le_ulmHeight_iff.2 hwβ
  · rw [min_eq_right hlt.le, WithTop.coe_eq_coe] at hβ
    rw [hβ, ulmSubgroup_reducedLength, ← ulmHeight_eq_top_iff] at hwβ
    exact hwβ ▸ le_top

end Sufficiency.O2

end TwoGroups

end AbelianPGroups
