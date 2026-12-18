/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.LemmaM.Adjoin
import AbelianPGroups.ForMathlib.Order
import AbelianPGroups.Targets.Classical

/-!
# Kaplansky's Exercise 38: extending height-preserving partial isomorphisms

[K] = Kaplansky, *Infinite abelian groups*, Exercise 38 and the proof of Theorem 14 (Ulm's theorem,
p. 30). [M], Lemmas 3.12, 3.13.

Let `G`, `H` be countable reduced `p`-primary groups with the same Ulm invariants. A finite
height-preserving partial isomorphism `F ≃+ E` (`F ≤ G`, `E ≤ H`, heights read in the whole
groups) extends to an isomorphism `G ≃+ H`.

**Partial isomorphisms as graphs.** A finite partial isomorphism is recorded here as its graph: a
finite subgroup `Γ ≤ G × H` with `h_G(x) = h_H(y)` for every `(x, y) ∈ Γ` (`IsHeightGraph`). In
reduced groups this already makes `Γ` the graph of an isomorphism between its two projections
(`(0, y) ∈ Γ` forces `h(y) = ⊤`, so `y = 0`). Extensions are inclusions `Γ ≤ Γ'`, the back step is
the forth step for the swapped graph, and the limit of a chain is the union `⨆ Γₙ`.

**The one-step extension** ([K] p. 30, [M] Lemma 3.13 (1)) is
`IsHeightGraph.exists_extend_of_nsmul_mem`: for `x ∈ G` with `p • x ∈ π₁ Γ`, pick
`x' ∈ x + π₁ Γ` of maximal height in its coset (proper, [M] Lemma 2.5, `exists_isProper_add`); its
height is an ordinal `β`; [M] Lemma 3.12 (`exists_isProper_root`, which uses the relative (Hill)
invariant and `u_G(β) ≤ u_H(β)`) supplies a proper `w ∈ H` of height `β` with `p • w` the image of
`p • x'`; [M] Lemma 3.13 (`adjoin_of_isProper`) shows `⟨Γ, (x', w)⟩` is again a height
graph. Primary groups then give any `x` (`IsHeightGraph.exists_extend`), and countability gives
the back-and-forth (`exists_addEquiv_of_backForth`, pure group theory).

## Main definitions
* `IsHeightGraph p Γ` : every `(x, y) ∈ Γ ≤ G × H` has `h_G(x) = h_H(y)`.

## Main results
* `isHeightGraph_tupleSpan` : a tuple of pairs with equal heights spans a height graph (it uses
  `tupleComb_prod`, `Tuples/Basic.lean`, and `exists_tupleSpan_eq`, `Tuples/Iso.lean`).
* `IsHeightGraph.exists_extend_of_nsmul_mem` : the one-step extension (`p • x ∈ π₁ Γ`).
* `IsHeightGraph.exists_extend`, `IsHeightGraph.exists_extend_snd` : forth and back.
* `exists_addEquiv_of_backForth` : a back-and-forth system of subgroups of `G × H` in countable
  groups gives an isomorphism (no heights).
* `exists_addEquiv_of_isHeightGraph`, `exists_addEquiv_extend` : the two-group Kaplansky theorem.
* `Classical.kaplanskyEx38 : Targets.KaplanskyEx38 p`; it uses `withTop_eq_of_forall_min_eq`
  (`ForMathlib/Order.lean`).
-/

universe u

open Cardinal

namespace AbelianPGroups

/-! ### Height graphs -/

section Graph

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]

variable (p) in
/-- **Height graph.** A subgroup `Γ ≤ G × H` all of whose elements `(x, y)` have
`h_G(x) = h_H(y)` (heights read in the whole groups, `ulmHeight`). A finite height graph is the
graph of a height-preserving partial isomorphism between finite subgroups when `G` and `H` are
reduced (`IsHeightGraph.fst_eq_zero_iff`). Finiteness is not part of the definition (it is a
separate hypothesis where needed), and being a graph needs reducedness: in a non-reduced group
`(x, 0)` with `x` divisible is in a height graph. Degenerate case: `⊥` is a height graph
(`isHeightGraph_bot`). -/
def IsHeightGraph (Γ : AddSubgroup (G × H)) : Prop :=
  ∀ z ∈ Γ, ulmHeight p G z.1 = ulmHeight p H z.2

theorem isHeightGraph_bot : IsHeightGraph p (⊥ : AddSubgroup (G × H)) := by
  intro z hz
  simp [AddSubgroup.mem_bot.1 hz, ulmHeight_zero]

theorem IsHeightGraph.mono {Γ Γ' : AddSubgroup (G × H)} (h : IsHeightGraph p Γ') (hle : Γ ≤ Γ') :
    IsHeightGraph p Γ :=
  fun z hz => h z (hle hz)

/-- In reduced groups the two coordinates of an element of a height graph vanish together. -/
theorem IsHeightGraph.fst_eq_zero_iff {Γ : AddSubgroup (G × H)} (h : IsHeightGraph p Γ)
    (hG : IsReduced p G) (hH : IsReduced p H) {z : G × H} (hz : z ∈ Γ) : z.1 = 0 ↔ z.2 = 0 := by
  rw [← hG.ulmHeight_eq_top_iff, ← hH.ulmHeight_eq_top_iff, h z hz]

/-- The graph swapped: `(y, x) ∈ Γ.swap ↔ (x, y) ∈ Γ`. -/
def graphSwap (Γ : AddSubgroup (G × H)) : AddSubgroup (H × G) :=
  Γ.comap (AddEquiv.prodComm (M := H) (N := G)).toAddMonoidHom

@[simp]
theorem mem_graphSwap {Γ : AddSubgroup (G × H)} {z : H × G} : z ∈ graphSwap Γ ↔ z.swap ∈ Γ :=
  Iff.rfl

theorem graphSwap_graphSwap (Γ : AddSubgroup (G × H)) : graphSwap (graphSwap Γ) = Γ := by
  ext z
  simp

theorem IsHeightGraph.swap {Γ : AddSubgroup (G × H)} (h : IsHeightGraph p Γ) :
    IsHeightGraph p (graphSwap Γ) :=
  fun _ hz => (h _ hz).symm

theorem finite_graphSwap {Γ : AddSubgroup (G × H)} [Finite Γ] : Finite (graphSwap Γ) :=
  Finite.of_injective (fun z : graphSwap Γ => (⟨(z : H × G).swap, z.2⟩ : Γ)) fun z z' hzz' =>
    Subtype.ext (by simpa using congrArg (fun t : Γ => (t : G × H).swap) hzz')

end Graph

/-! ### The one-step extension -/

section OneStep

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- A tuple of pairs whose combinations have equal heights in the two coordinates spans a height
graph. -/
theorem isHeightGraph_tupleSpan {n : ℕ} {b : Fin n → G} {a : Fin n → H}
    (h : ∀ c, ulmHeight p G (tupleComb b c) = ulmHeight p H (tupleComb a c)) :
    IsHeightGraph p (tupleSpan fun i => (b i, a i)) := by
  intro z hz
  obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hz
  rw [tupleComb_prod]
  exact h c

variable [hp : Fact p.Prime] [IsPPrimary p G] [IsPPrimary p H]

/-- **Kaplansky's one-step extension** ([K] p. 30; [M] Lemmas 3.12, 3.13). Let `G`, `H` be reduced
`p`-primary groups with `u_G(β) ≤ u_H(β)` for every `β`, and `Γ ≤ G × H` a finite height graph.
If `x ∈ G` has `p • x ∈ π₁ Γ`, then a finite height graph `Γ' ≥ Γ` has `x ∈ π₁ Γ'`.

Only the Ulm invariant at the height of the chosen representative is used. No countability. -/
theorem IsHeightGraph.exists_extend_of_nsmul_mem (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p G β ≤ ulmDim p H β) {Γ : AddSubgroup (G × H)} [Finite Γ]
    (hΓ : IsHeightGraph p Γ) {x : G} (hpx : p • x ∈ Γ.map (AddMonoidHom.fst G H)) :
    ∃ Γ' : AddSubgroup (G × H), Finite Γ' ∧ IsHeightGraph p Γ' ∧ Γ ≤ Γ' ∧
      x ∈ Γ'.map (AddMonoidHom.fst G H) := by
  obtain ⟨n, z, hz⟩ := exists_tupleSpan_eq Γ
  set b : Fin n → G := fun i => (z i).1 with hb
  set a : Fin n → H := fun i => (z i).2 with ha
  have hzba : z = fun i => (b i, a i) := rfl
  -- the tuple form of `Γ`
  have hht : ∀ c, ulmHeight p G (tupleComb b c) = ulmHeight p H (tupleComb a c) := fun c => by
    have := hΓ _ (hz ▸ tupleComb_mem_tupleSpan z c)
    rwa [hzba, tupleComb_prod] at this
  have hqf : QFEquiv a b := fun c => by
    rw [← hG.ulmHeight_eq_top_iff, ← hH.ulmHeight_eq_top_iff, hht c]
  have hspan : tupleSpan b = Γ.map (AddMonoidHom.fst G H) := by
    rw [← hz, ← tupleSpan_map]
    rfl
  have hpres : ∀ l : Ordinal.{u}, HtPresBelow p a b l := fun l c => by rw [hht c]
  by_cases hxb : x ∈ tupleSpan b
  · exact ⟨Γ, inferInstance, hΓ, le_rfl, hspan ▸ hxb⟩
  have : Finite (tupleSpan b) := tupleSpan_finite p hp.out.ne_zero b
  -- the representative of maximal height in `x + ⟨b̄⟩`
  obtain ⟨f, hf, hxP⟩ := exists_isProper_add (p := p) (tupleSpan b) x
  set x' := x + f with hx'
  have hx'b : x' ∉ tupleSpan b := fun h => hxb (by
    simpa only [hx', add_sub_cancel_right] using (tupleSpan b).sub_mem h hf)
  have hx'0 : x' ≠ 0 := fun h => hx'b (h ▸ (tupleSpan b).zero_mem)
  obtain ⟨β, hβ⟩ := hG.exists_ulmHeight_eq_coe hx'0
  have hpx' : p • x' ∈ tupleSpan b := by
    rw [hx', smul_add]
    exact (tupleSpan b).add_mem (hspan ▸ hpx) ((tupleSpan b).nsmul_mem hf p)
  obtain ⟨s, hs⟩ := mem_tupleSpan.1 hpx'
  -- [M] Lemma 3.12: the image
  obtain ⟨w, hpw, hwβ, hwP⟩ :=
    exists_isProper_root hqf (hpres (β + 2)) hxP hβ hs.symm (hU β)
  -- [M] Lemma 3.13: the extended tuple `(b, x'), (a, w)` is height preserving below every level
  let b' : Fin (n + 1) → G := Fin.snoc b x'
  let a' : Fin (n + 1) → H := Fin.snoc a w
  have hht' : ∀ c, ulmHeight p G (tupleComb b' c) = ulmHeight p H (tupleComb a' c) := fun c =>
    withTop_eq_of_forall_min_eq fun l =>
      (adjoin_of_isProper hqf (respectsI_self_iff.2 (hpres l)) hs.symm hpw hxP
        (hβ ▸ WithTop.coe_ne_top) hwP (hβ.trans hwβ.symm)).2.1 c
  refine ⟨tupleSpan fun i => (b' i, a' i), tupleSpan_finite p hp.out.ne_zero _,
    isHeightGraph_tupleSpan hht', ?_, ?_⟩
  · rw [← hz]
    refine tupleSpan_le_iff.2 fun i => ?_
    simpa only [b', a', Fin.snoc_castSucc] using
      mem_tupleSpan_self (fun i => (b' i, a' i)) (Fin.castSucc i)
  · have hx'm : x' ∈ (tupleSpan fun i => (b' i, a' i)).map (AddMonoidHom.fst G H) :=
      ⟨_, mem_tupleSpan_self (fun i => (b' i, a' i)) (Fin.last n), by simp [b']⟩
    have hfm : f ∈ (tupleSpan fun i => (b' i, a' i)).map (AddMonoidHom.fst G H) := by
      rw [← tupleSpan_map]
      exact tupleSpan_le_tupleSpan_snoc b x' hf
    simpa only [hx', add_sub_cancel_right] using AddSubgroup.sub_mem _ hx'm hfm

/-- **Forth.** Under the hypotheses of the one-step extension, every `x ∈ G` enters the first
projection of some finite height graph `Γ' ≥ Γ` (induction on the least `k` with `p^k • x ∈ π₁ Γ`,
as in [K] p. 30). -/
theorem IsHeightGraph.exists_extend (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p G β ≤ ulmDim p H β) {Γ : AddSubgroup (G × H)} [Finite Γ]
    (hΓ : IsHeightGraph p Γ) (x : G) :
    ∃ Γ' : AddSubgroup (G × H), Finite Γ' ∧ IsHeightGraph p Γ' ∧ Γ ≤ Γ' ∧
      ∃ y : H, (x, y) ∈ Γ' := by
  suffices h : ∀ k : ℕ, ∀ Γ : AddSubgroup (G × H), Finite Γ → IsHeightGraph p Γ →
      p ^ k • x ∈ Γ.map (AddMonoidHom.fst G H) →
      ∃ Γ' : AddSubgroup (G × H), Finite Γ' ∧ IsHeightGraph p Γ' ∧ Γ ≤ Γ' ∧
        x ∈ Γ'.map (AddMonoidHom.fst G H) by
    obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
    obtain ⟨Γ', h1, h2, h3, ⟨⟨x₀, y⟩, hxy, rfl⟩⟩ :=
      h k Γ inferInstance hΓ (hk ▸ (Γ.map _).zero_mem)
    exact ⟨Γ', h1, h2, h3, y, hxy⟩
  intro k
  induction k with
  | zero => exact fun Γ hfin hΓ hx => ⟨Γ, hfin, hΓ, le_rfl, by simpa using hx⟩
  | succ k ih =>
    intro Γ hfin hΓ hx
    obtain ⟨Γ₁, hf₁, hΓ₁, hle₁, hx₁⟩ :=
      hΓ.exists_extend_of_nsmul_mem hG hH hU (by rwa [← mul_smul, ← pow_succ'])
    obtain ⟨Γ₂, hf₂, hΓ₂, hle₂, hx₂⟩ := ih Γ₁ hf₁ hΓ₁ hx₁
    exact ⟨Γ₂, hf₂, hΓ₂, hle₁.trans hle₂, hx₂⟩

/-- **Back.** The forth step for the swapped graph. -/
theorem IsHeightGraph.exists_extend_snd (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p H β ≤ ulmDim p G β) {Γ : AddSubgroup (G × H)} [Finite Γ]
    (hΓ : IsHeightGraph p Γ) (y : H) :
    ∃ Γ' : AddSubgroup (G × H), Finite Γ' ∧ IsHeightGraph p Γ' ∧ Γ ≤ Γ' ∧
      ∃ x : G, (x, y) ∈ Γ' := by
  have : Finite (graphSwap Γ) := finite_graphSwap
  obtain ⟨Γ', h1, h2, h3, x, hx⟩ := hΓ.swap.exists_extend hH hG hU y
  refine ⟨graphSwap Γ', finite_graphSwap, h2.swap, fun z hz => ?_, x, hx⟩
  exact h3 (show z.swap.swap ∈ Γ by simpa using hz)

end OneStep

/-! ### Back and forth -/

section BackForth

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- **Back and forth** (pure group theory). In countable groups, let `S` be a property of subgroups
of `G × H` whose members are graphs (`z.1 = 0 ↔ z.2 = 0`) and which can be extended to cover any
given first or second coordinate. Then every `Γ₀` with `S Γ₀` lies in the graph of an
isomorphism `G ≃+ H`: the union of a chain `Γ₀ ≤ Γ₁ ≤ ⋯` covering enumerations of `G` and `H`. -/
theorem exists_addEquiv_of_backForth [Countable G] [Countable H]
    (S : AddSubgroup (G × H) → Prop) (hS : ∀ Γ, S Γ → ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0)
    (forth : ∀ Γ, S Γ → ∀ x : G, ∃ Γ', S Γ' ∧ Γ ≤ Γ' ∧ ∃ y : H, (x, y) ∈ Γ')
    (back : ∀ Γ, S Γ → ∀ y : H, ∃ Γ', S Γ' ∧ Γ ≤ Γ' ∧ ∃ x : G, (x, y) ∈ Γ')
    {Γ₀ : AddSubgroup (G × H)} (h₀ : S Γ₀) : ∃ Φ : G ≃+ H, ∀ z ∈ Γ₀, Φ z.1 = z.2 := by
  obtain ⟨eG, heG⟩ := exists_surjective_nat G
  obtain ⟨eH, heH⟩ := exists_surjective_nat H
  have step : ∀ (n : ℕ) (Γ : {Γ // S Γ}), ∃ Γ' : {Γ // S Γ}, Γ.1 ≤ Γ'.1 ∧
      (∃ y, (eG n, y) ∈ Γ'.1) ∧ ∃ x, (x, eH n) ∈ Γ'.1 := fun n Γ => by
    obtain ⟨Γ₁, h₁, hle₁, y, hy⟩ := forth Γ.1 Γ.2 (eG n)
    obtain ⟨Γ₂, h₂, hle₂, x, hx⟩ := back Γ₁ h₁ (eH n)
    exact ⟨⟨Γ₂, h₂⟩, hle₁.trans hle₂, ⟨y, hle₂ hy⟩, x, hx⟩
  choose next hle hfst hsnd using step
  let c : ℕ → {Γ // S Γ} := fun n => Nat.rec ⟨Γ₀, h₀⟩ (fun k Γ => next k Γ) n
  have hmono : Monotone fun n => (c n).1 := monotone_nat_of_le_succ fun n => hle n (c n)
  set U := ⨆ n, (c n).1 with hU
  have hmem : ∀ z, z ∈ U ↔ ∃ n, z ∈ (c n).1 := fun z =>
    AddSubgroup.mem_iSup_of_directed hmono.directed_le
  have hU0 : ∀ z ∈ U, z.1 = 0 ↔ z.2 = 0 := fun z hz => by
    obtain ⟨n, hn⟩ := (hmem z).1 hz
    exact hS _ (c n).2 z hn
  let f₁ : U →+ G := (AddMonoidHom.fst G H).comp U.subtype
  let f₂ : U →+ H := (AddMonoidHom.snd G H).comp U.subtype
  have hf₁ : Function.Bijective f₁ := by
    refine ⟨(injective_iff_map_eq_zero f₁).2 fun z hz => ?_, fun x => ?_⟩
    · exact Subtype.ext (Prod.ext hz ((hU0 z z.2).1 hz))
    · obtain ⟨n, rfl⟩ := heG x
      obtain ⟨y, hy⟩ := hfst n (c n)
      exact ⟨⟨_, (hmem _).2 ⟨n + 1, hy⟩⟩, rfl⟩
  have hf₂ : Function.Bijective f₂ := by
    refine ⟨(injective_iff_map_eq_zero f₂).2 fun z hz => ?_, fun y => ?_⟩
    · exact Subtype.ext (Prod.ext ((hU0 z z.2).2 hz) hz)
    · obtain ⟨n, rfl⟩ := heH y
      obtain ⟨x, hx⟩ := hsnd n (c n)
      exact ⟨⟨_, (hmem _).2 ⟨n + 1, hx⟩⟩, rfl⟩
  let e₁ := AddEquiv.ofBijective f₁ hf₁
  let e₂ := AddEquiv.ofBijective f₂ hf₂
  refine ⟨e₁.symm.trans e₂, fun z hz => ?_⟩
  have hzU : z ∈ U := (hmem z).2 ⟨0, hz⟩
  have h1 : e₁.symm z.1 = ⟨z, hzU⟩ := e₁.symm_apply_eq.2 rfl
  simp only [AddEquiv.trans_apply, h1]
  rfl

end BackForth

/-! ### Kaplansky's theorem -/

section Kaplansky

variable {p : ℕ} [Fact p.Prime] {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [IsPPrimary p G] [IsPPrimary p H] [Countable G] [Countable H]

/-- **Kaplansky's extension theorem, graph form.** Countable reduced `p`-groups with the same Ulm
invariants: every finite height graph `Γ ≤ G × H` lies in the graph of an isomorphism. -/
theorem exists_addEquiv_of_isHeightGraph (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p G β = ulmDim p H β) {Γ : AddSubgroup (G × H)} [Finite Γ]
    (hΓ : IsHeightGraph p Γ) : ∃ Φ : G ≃+ H, ∀ z ∈ Γ, Φ z.1 = z.2 :=
  exists_addEquiv_of_backForth (fun Γ => Finite Γ ∧ IsHeightGraph p Γ)
    (fun _ h z hz => h.2.fst_eq_zero_iff hG hH hz)
    (fun _ h x => by
      have := h.1
      obtain ⟨Γ', h1, h2, h3, h4⟩ := h.2.exists_extend hG hH (fun β => (hU β).le) x
      exact ⟨Γ', ⟨h1, h2⟩, h3, h4⟩)
    (fun _ h y => by
      have := h.1
      obtain ⟨Γ', h1, h2, h3, h4⟩ := h.2.exists_extend_snd hG hH (fun β => (hU β).ge) y
      exact ⟨Γ', ⟨h1, h2⟩, h3, h4⟩)
    ⟨inferInstance, hΓ⟩

/-- **Kaplansky's extension theorem** ([K] Exercise 38, two groups). Let `G`, `H` be countable
reduced `p`-groups with the same Ulm invariants, `F ≤ G` finite and `g : F ≃+ E` (`E ≤ H`) height
preserving (heights in `G` and `H`). Then `g` extends to an isomorphism `G ≃+ H`. -/
theorem exists_addEquiv_extend (hG : IsReduced p G) (hH : IsReduced p H)
    (hU : ∀ β : Ordinal.{u}, ulmDim p G β = ulmDim p H β) {F : AddSubgroup G} {E : AddSubgroup H}
    [Finite F] (g : F ≃+ E) (hg : ∀ x : F, ulmHeight p H (g x) = ulmHeight p G x) :
    ∃ Φ : G ≃+ H, ∀ x : F, Φ x = g x := by
  let φ : F →+ G × H := F.subtype.prod (E.subtype.comp g.toAddMonoidHom)
  have : Finite φ.range := Set.finite_range φ |>.to_subtype
  have hΓ : IsHeightGraph p φ.range := by
    rintro _ ⟨x, rfl⟩
    exact (hg x).symm
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_of_isHeightGraph hG hH hU hΓ
  exact ⟨Φ, fun x => hΦ (φ x) ⟨x, rfl⟩⟩

end Kaplansky

namespace Classical

/-- **`Targets.KaplanskyEx38` holds** ([K] Exercise 38): in a countable reduced `p`-group, a
height-preserving isomorphism between finite subgroups extends to an automorphism. -/
theorem kaplanskyEx38 (p : ℕ) [Fact p.Prime] : Targets.KaplanskyEx38.{u} p := by
  intro G _ _ _ hG F F' hF g hg
  exact exists_addEquiv_extend hG hG (fun _ => rfl) g hg

end Classical

end AbelianPGroups
