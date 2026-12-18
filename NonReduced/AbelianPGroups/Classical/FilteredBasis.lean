/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.HeightRado
import AbelianPGroups.Filtration.Height
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bases compatible with a filtration

The Height–Rado step (`Classical/HeightRado.lean`) needs a basis of the source space compatible
with a filtration: every level is spanned by the basis vectors it contains, and each basis vector
carries a *reach* (its height) so that `X β = span {b i | β ≤ r i}`
(`HeightRado.CompatibleWithReach`).

* `exists_compatible_set`, `exists_basis_set`, `exists_compatible_basis`: an increasing
  `ℕ`-indexed filtration has a basis whose subfamilies span the levels.
* `exists_adapted_of_isChain`: the same for any finite chain of subspaces of any
  vector space.
* `exists_basis_compatibleWithReach_of_height`: for a filtration given by a
  *height function*
  `ht : V → Λ` (`v ∈ X β ↔ β ≤ ht v`) on a finite-dimensional space, with `Λ` any linear order,
  there is a basis compatible with the reach `ht ∘ b`. This is the form that allows the value `⊤`;
  the odd middle case applies it to its coset reach (`Sufficiency/O2/Step1.lean`).
* `exists_basis_compatibleWithReach` (universe-polymorphic): an ordinal filtration that
  starts at `⊤` and is `⊥` from a natural stage `N` on has a compatible reach basis.
* **Group-facing form.** For an additive map `e : V →+ G` from a `ZMod p`-space into a group, the
  levels `ulmLevel p G e β = {v | β ≤ ulmHeight p G (e v)}` (`β : WithTop Ordinal`) are subspaces,
  and `exists_basis_compatibleWithReach_ulmHeight` gives a basis compatible with the reach
  `i ↦ ulmHeight p G (e (b i))`. Heights are read in the whole group `G`; heights `⊤` (divisible
  elements) are allowed, so no reducedness or finite-height hypothesis is needed. Its reach is
  `ulmHeight ∘ e`, not the coset reach of the odd middle case; for that, use
  `exists_basis_compatibleWithReach_of_height`.
* The reach-basis theorems return the index set `s` with a `Fintype` instance
  (`∃ (s : Set V) (_ : Fintype s) (b : Basis s K V), …`), so the result plugs into the
  `[Fintype ι]` statements of `HeightRado` without `Fintype.ofFinite`.
-/

noncomputable section

open Function Module Set Submodule

universe u v w

namespace AbelianPGroups.Classical.FilteredBasis

section Field

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Up to any finite stage `n` of an increasing filtration `X : ℕ → Submodule K V`, there is one
linearly independent set `b ⊆ X n` spanning `X n` and containing a spanning subset of every earlier
`X k`. -/
theorem exists_compatible_set (X : ℕ → Submodule K V) (hX : Monotone X) (n : ℕ) :
    ∃ b : Set V, b ⊆ X n ∧ LinearIndepOn K id b ∧ span K b = X n ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k := by
  induction n with
  | zero =>
      obtain ⟨b, hbX, hbspan, hbind⟩ := exists_linearIndependent K (X 0 : Set V)
      have hbspan' : span K b = X 0 := by simpa using hbspan
      exact ⟨b, hbX, hbind, hbspan', fun k hk ↦ ⟨b, subset_rfl, by rwa [Nat.le_zero.1 hk]⟩⟩
  | succ n ih =>
      obtain ⟨b, hbX, hbind, -, hbcompat⟩ := ih
      have hbXsucc : b ⊆ X (n + 1) := hbX.trans (SetLike.coe_mono (hX (Nat.le_succ n)))
      obtain ⟨b', hb'X, hbb', hXspan, hb'ind⟩ := exists_linearIndepOn_id_extension hbind hbXsucc
      have hb'span : span K b' = X (n + 1) :=
        le_antisymm (span_le.mpr hb'X) fun x hx ↦ hXspan hx
      refine ⟨b', hb'X, hb'ind, hb'span, fun k hk ↦ ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hkn
      · exact ⟨b', subset_rfl, hb'span⟩
      · obtain ⟨c, hcb, hcspan⟩ := hbcompat k (Nat.le_of_lt_succ hkn)
        exact ⟨c, hcb.trans hbb', hcspan⟩

/-- If the last member of the filtration is the whole space, the compatible set is a basis set. -/
theorem exists_basis_set (X : ℕ → Submodule K V) (hX : Monotone X) (n : ℕ) (hTop : X n = ⊤) :
    ∃ b : Set V, LinearIndepOn K id b ∧ span K b = ⊤ ∧
      ∀ k ≤ n, ∃ c : Set V, c ⊆ b ∧ span K c = X k := by
  obtain ⟨b, -, hbind, hbspan, hbcompat⟩ := exists_compatible_set X hX n
  exact ⟨b, hbind, hbspan.trans hTop, hbcompat⟩

/-- A linearly independent spanning set `s`, as a basis indexed by `s` whose vectors are the
elements of `s`. -/
private theorem basis_of_set {s : Set V} (hsli : LinearIndepOn K id s) (hsspan : span K s = ⊤) :
    ∃ b : Basis s K V, (∀ i, b i = i) := by
  have hli : LinearIndependent K (Subtype.val : s → V) := linearIndependent_subtype_iff.mpr hsli
  have hsp : ⊤ ≤ span K (Set.range (Subtype.val : s → V)) := by
    rw [Subtype.range_coe, hsspan]
  exact ⟨Basis.mk hli hsp, fun i ↦ by simp⟩

/-- A finite increasing filtration ending at `⊤` of a finite-dimensional space has a basis
(indexed by a finite set `s ⊆ V`) whose suitable subfamilies span every level. -/
theorem exists_compatible_basis [FiniteDimensional K V] (X : ℕ → Submodule K V)
    (hX : Monotone X) (n : ℕ) (hTop : X n = ⊤) :
    ∃ (s : Set V) (b : Basis s K V), Finite s ∧ ∀ k ≤ n, ∃ I : Set s, span K (b '' I) = X k := by
  obtain ⟨s, hsli, hsspan, hscompat⟩ := exists_basis_set X hX n hTop
  obtain ⟨b, hb⟩ := basis_of_set hsli hsspan
  refine ⟨s, b, (linearIndependent_subtype_iff.mpr hsli).finite, fun k hk ↦ ?_⟩
  obtain ⟨c, hcs, hcspan⟩ := hscompat k hk
  refine ⟨{i | (i : V) ∈ c}, ?_⟩
  rw [show ⇑b = Subtype.val from funext hb, Subtype.coe_image_of_subset hcs, hcspan]

/-- A nonempty finite chain of subspaces has a greatest member. -/
theorem exists_greatest_of_isChain {S : Finset (Submodule K V)} (hS : S.Nonempty)
    (hchain : IsChain (· ≤ ·) (S : Set (Submodule K V))) :
    ∃ M ∈ S, ∀ W ∈ S, W ≤ M := by
  obtain ⟨M, hMS, hMmax⟩ := S.exists_maximal hS
  exact ⟨M, hMS, fun W hW ↦ (hchain.total hW hMS).elim id fun h ↦ hMmax hW h⟩

/-- **An independent set spanning each member of a finite chain.** For any finite chain `S` of
subspaces of any vector space there is a linearly independent `b ⊆ ⨆ S` with `span (b ∩ W) = W`
for every `W ∈ S`.
(Strong induction on `|S|`: extend the set built for `S \ {max S}` inside `max S`.) -/
theorem exists_adapted_of_isChain (S : Finset (Submodule K V))
    (hchain : IsChain (· ≤ ·) (S : Set (Submodule K V))) :
    ∃ b : Set V, LinearIndepOn K id b ∧ (∀ x ∈ b, ∃ W ∈ S, x ∈ W) ∧
      ∀ W ∈ S, span K (b ∩ W) = W := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, linearIndepOn_empty K id, by simp, by simp⟩
      obtain ⟨M, hMS, hMgr⟩ := exists_greatest_of_isChain hne hchain
      obtain ⟨b', hb'li, hb'mem, hb'span⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hMS)
        (S.erase M) (hchain.mono (by simp)) rfl
      have hb'M : b' ⊆ M := fun x hx ↦ by
        obtain ⟨W, hW, hxW⟩ := hb'mem x hx
        exact hMgr W (Finset.mem_of_mem_erase hW) hxW
      obtain ⟨b, hbM, hb'b, hMspan, hbli⟩ := exists_linearIndepOn_id_extension hb'li hb'M
      refine ⟨b, hbli, fun x hx ↦ ⟨M, hMS, hbM hx⟩, fun W hW ↦ ?_⟩
      apply le_antisymm (span_le.mpr Set.inter_subset_right)
      by_cases hWM : W = M
      · subst hWM
        rw [Set.inter_eq_left.mpr hbM]
        exact fun x hx ↦ hMspan hx
      · exact (hb'span W (Finset.mem_erase.mpr ⟨hWM, hW⟩)).ge.trans
          (span_mono (Set.inter_subset_inter_left _ hb'b))

/-- A finite chain of subspaces admits a **basis** (indexed by a set `s ⊆ V`) such that every member
of the chain is spanned by the basis vectors it contains. -/
theorem exists_basis_adapted_of_isChain (S : Finset (Submodule K V))
    (hchain : IsChain (· ≤ ·) (S : Set (Submodule K V))) :
    ∃ (s : Set V) (b : Basis s K V), (∀ i, b i = i) ∧
      ∀ W ∈ S, W = span K (b '' {i | b i ∈ W}) := by
  classical
  have hchain' : IsChain (· ≤ ·) ((insert ⊤ S : Finset (Submodule K V)) : Set (Submodule K V)) := by
    rw [Finset.coe_insert]
    exact hchain.insert fun W _ _ ↦ Or.inr le_top
  obtain ⟨s, hsli, -, hsspan⟩ := exists_adapted_of_isChain (insert ⊤ S) hchain'
  have hstop : span K s = ⊤ := by
    simpa using hsspan ⊤ (Finset.mem_insert_self _ _)
  obtain ⟨b, hb⟩ := basis_of_set hsli hstop
  refine ⟨s, b, hb, fun W hW ↦ ?_⟩
  rw [show ⇑b = Subtype.val from funext hb]
  exact ((congrArg (span K) (Subtype.image_preimage_coe s (W : Set V))).trans
    (hsspan W (Finset.mem_insert_of_mem hW))).symm

/-- An antitone family of subspaces of a finite-dimensional space takes finitely many values. -/
theorem finite_range_of_antitone [FiniteDimensional K V] {Λ : Type w} [LinearOrder Λ]
    {X : Λ → Submodule K V} (hX : Antitone X) : (Set.range X).Finite := by
  have hchain : IsChain (· ≤ ·) (Set.range X) := hX.isChain_range
  refine Set.Finite.of_finite_image (f := fun W : Submodule K V ↦ Module.finrank K W) ?_ ?_
  · refine (Set.finite_Iic (Module.finrank K V)).subset ?_
    rintro _ ⟨W, -, rfl⟩
    exact Submodule.finrank_le W
  · intro W hW W' hW' h
    rcases hchain.total hW hW' with hle | hle
    · exact Submodule.eq_of_le_of_finrank_eq hle h
    · exact (Submodule.eq_of_le_of_finrank_eq hle h.symm).symm

/-- **Compatible reach basis from a height function.** Let `Λ` be any linear order and
`X : Λ → Submodule K V` a filtration of a finite-dimensional space given by a height function:
`v ∈ X β ↔ β ≤ ht v`. Then some basis `b` (indexed by a finite set) is compatible with the reach
`ht ∘ b`: `X β = span {b i | β ≤ ht (b i)}` for every `β`. Heights may be the top of `Λ`
(for instance `⊤ : WithTop Ordinal`). The index set comes with a `Fintype` instance, so the
basis feeds the `[Fintype ι]` theorems of `HeightRado` directly (`obtain ⟨s, _, b, hb⟩ := …`).

This is the tool for the coset reach of the odd middle case ([M] Step 1; case (O2) of
[BF, Lemma 6.1]): there `ht` is the (truncated) coset reach on a quotient space, and the consumer
proves `hX`. -/
theorem exists_basis_compatibleWithReach_of_height [FiniteDimensional K V] {Λ : Type w}
    [LinearOrder Λ] (X : Λ → Submodule K V) (ht : V → Λ) (hX : ∀ β v, v ∈ X β ↔ β ≤ ht v) :
    ∃ (s : Set V) (_ : Fintype s) (b : Basis s K V),
      HeightRado.CompatibleWithReach b (fun i ↦ ht (b i)) X := by
  classical
  have hanti : Antitone X := fun β γ hβγ v hv ↦ (hX β v).2 (hβγ.trans ((hX γ v).1 hv))
  have hfin := finite_range_of_antitone hanti
  have hchain : IsChain (· ≤ ·) (↑hfin.toFinset : Set (Submodule K V)) := by
    rw [Set.Finite.coe_toFinset]
    exact hanti.isChain_range
  obtain ⟨s, b, -, hb⟩ := exists_basis_adapted_of_isChain hfin.toFinset hchain
  refine ⟨s, @Fintype.ofFinite s (Module.Finite.finite_basis b), b, fun β ↦ ?_⟩
  have hset : {i : s | b i ∈ X β} = {i | β ≤ ht (b i)} := Set.ext fun i ↦ hX β (b i)
  rw [← hset]
  exact hb (X β) (by simp)

end Field

/-! ### Ordinal filtrations that vanish at a natural stage -/

section Ordinal

open Ordinal

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A finite-dimensional ordinal filtration `X` with `X 0 = ⊤` and `X N = ⊥` for a natural `N`
admits a finite basis with an ordinal reach for every basis vector (the last natural level at which
it occurs). Levels `≥ N` are `⊥`. For filtrations that do not vanish (non-reduced groups), use
`exists_basis_compatibleWithReach_of_height` with `WithTop Ordinal` levels. -/
theorem exists_basis_compatibleWithReach [FiniteDimensional K V]
    (X : Ordinal.{w} → Submodule K V) (hX : Antitone X) (N : ℕ) (hzero : X 0 = ⊤)
    (hN : X (N : Ordinal) = ⊥) :
    ∃ (s : Set V) (_ : Fintype s) (b : Basis s K V), ∃ r : s → Ordinal.{w},
      HeightRado.CompatibleWithReach b r X := by
  classical
  let Y : ℕ → Submodule K V := fun k ↦ X (N - k : ℕ)
  have hY : Monotone Y := fun k l hkl ↦ hX (by exact_mod_cast Nat.sub_le_sub_left hkl N)
  have hYtop : Y N = ⊤ := by simpa [Y] using hzero
  obtain ⟨s, b, hsfinite, hb⟩ := exists_compatible_basis Y hY N hYtop
  let reachNat : s → ℕ := fun i ↦ Nat.findGreatest (fun k ↦ b i ∈ X (k : Ordinal)) N
  have hreach_mem : ∀ i : s, b i ∈ X (reachNat i : Ordinal) := fun i ↦
    Nat.findGreatest_spec (P := fun k ↦ b i ∈ X (k : Ordinal)) (m := 0) (Nat.zero_le N)
      (by simp [hzero])
  have hnat : ∀ k ≤ N, X (k : Ordinal) = span K (b '' {i : s | k ≤ reachNat i}) := by
    intro k hkN
    obtain ⟨I, hI⟩ := hb (N - k) (Nat.sub_le N k)
    have hI' : span K (b '' I) = X (k : Ordinal) := by
      simpa only [Y, Nat.sub_sub_self hkN] using hI
    apply le_antisymm
    · rw [← hI']
      apply span_mono
      rintro x ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      apply Nat.le_findGreatest hkN
      rw [← hI']
      exact subset_span ⟨i, hi, rfl⟩
    · apply span_le.2
      rintro x ⟨i, hi, rfl⟩
      exact hX (by exact_mod_cast hi) (hreach_mem i)
  refine ⟨s, @Fintype.ofFinite s hsfinite, b, fun i ↦ (reachNat i : Ordinal), fun β ↦ ?_⟩
  rcases le_total β (N : Ordinal) with hβN | hNβ
  · obtain ⟨k, rfl⟩ := lt_omega0.1 (hβN.trans_lt (natCast_lt_omega0 N))
    simpa using hnat k (by exact_mod_cast hβN)
  · rw [eq_bot_iff.2 (hN ▸ hX hNβ : X β ≤ ⊥), eq_comm, span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    have hreach : reachNat i = N := le_antisymm (Nat.findGreatest_le N)
      (by exact_mod_cast (show (N : Ordinal) ≤ reachNat i from hNβ.trans hi))
    simpa [hreach, hN] using hreach_mem i

end Ordinal

/-! ### Group-facing form: the Ulm filtration pulled back to a `ZMod p`-space -/

section Ulm

open Ordinal

variable (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G]
variable {V : Type v} [AddCommGroup V] [Module (ZMod p) V]

/-- The **Ulm filtration pulled back along `e : V →+ G`**: for `β : WithTop Ordinal`,
`ulmLevel p G e β = {v ∈ V | β ≤ ulmHeight p G (e v)}`, a `ZMod p`-subspace. Heights are read in
the whole group `G`. For an ordinal `β` this is `e⁻¹ (G_β)`
(`mem_ulmLevel_coe`); at `β = ⊤` it is `e⁻¹ (D_G)`, the preimage of the divisible part, which may
be nonzero since `G` is not assumed reduced. If `e` is not injective, `ker e` lies in every level
(the height of `0` is `⊤`), so consumers should take `e` injective. -/
def ulmLevel (e : V →+ G) (β : WithTop Ordinal.{u}) : Submodule (ZMod p) V where
  carrier := {v | β ≤ ulmHeight p G (e v)}
  zero_mem' := by simp [ulmHeight_zero]
  add_mem' {x y} hx hy := by
    change β ≤ ulmHeight p G (e (x + y))
    rw [map_add]
    exact (le_min hx hy).trans (min_ulmHeight_le_ulmHeight_add (p := p) (e x) (e y))
  smul_mem' c x hx := by
    change β ≤ ulmHeight p G (e (c • x))
    have hc : c • x = c.val • x := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [hc, map_nsmul]
    exact hx.trans (ulmHeight_le_ulmHeight_nsmul _ _)

variable {p G}

/-- `v ∈ ulmLevel p G e β` iff the height of `e v` in `G` is at least `β`. -/
theorem mem_ulmLevel {e : V →+ G} {β : WithTop Ordinal.{u}} {v : V} :
    v ∈ ulmLevel p G e β ↔ β ≤ ulmHeight p G (e v) :=
  Iff.rfl

/-- Sanity: at an ordinal level, `ulmLevel` is the preimage of the Ulm subgroup `G_β`. -/
theorem mem_ulmLevel_coe {e : V →+ G} {β : Ordinal.{u}} {v : V} :
    v ∈ ulmLevel p G e β ↔ e v ∈ ulmSubgroup p G β :=
  coe_le_ulmHeight_iff

/-- Sanity: at level `⊤`, `ulmLevel` is the preimage of the divisible part. -/
theorem mem_ulmLevel_top {e : V →+ G} {v : V} :
    v ∈ ulmLevel p G e ⊤ ↔ e v ∈ divisiblePart p G := by
  rw [mem_ulmLevel, top_le_iff, ulmHeight_eq_top_iff]

/-- Sanity: level `0` is everything. -/
theorem ulmLevel_zero (e : V →+ G) : ulmLevel p G e (0 : Ordinal.{u}) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_ulmLevel_coe.2 (by simp [ulmSubgroup_zero])

/-- Sanity: the levels decrease. -/
theorem ulmLevel_antitone (e : V →+ G) : Antitone (ulmLevel p G e) :=
  fun _ _ h _ hv ↦ h.trans hv

/-- **Compatible reach basis for the Ulm filtration, with `⊤` heights.** Let `V` be a
finite-dimensional `ZMod p`-space and `e : V →+ G` additive. Some basis `b` of `V` (indexed by a
finite set) satisfies, for every `β : WithTop Ordinal`,
`ulmLevel p G e β = span {b i | β ≤ ulmHeight p G (e (b i))}`. No reducedness: basis vectors whose
image is divisible get reach `⊤`.

**Scope.** The reach here is `ulmHeight ∘ e`, the height of the image of a vector of a space mapped
*into* `G` (for instance a subspace of the socle). It is **not** the coset reach of the odd middle
case ([M] Step 1; case (O2) of [BF, Lemma 6.1]), `r [x] = max_{b ∈ B₀} min (h (x + b)) μ` on a
quotient space, which is not of the form `ulmHeight ∘ e` for any additive `e`. For that reach use
`exists_basis_compatibleWithReach_of_height` with the reach function and its level property `hX`,
as `Sufficiency/O2/Step1.lean` does. Consumers should take `e` injective (see `ulmLevel`: `ker e`
lies in every level). -/
theorem exists_basis_compatibleWithReach_ulmHeight [FiniteDimensional (ZMod p) V] (e : V →+ G) :
    ∃ (s : Set V) (_ : Fintype s) (b : Basis s (ZMod p) V),
      HeightRado.CompatibleWithReach b (fun i ↦ ulmHeight p G (e (b i))) (ulmLevel p G e) :=
  exists_basis_compatibleWithReach_of_height (ulmLevel p G e) (fun v ↦ ulmHeight p G (e v))
    fun _ _ ↦ Iff.rfl

end Ulm

end AbelianPGroups.Classical.FilteredBasis
