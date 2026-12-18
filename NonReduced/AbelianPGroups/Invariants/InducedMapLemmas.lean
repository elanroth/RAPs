/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Tuples.Iso
import AbelianPGroups.Targets.TheoremC

/-!
# The induced map `ḡ_β` and the kernel term of Theorem W

The clause 1(d) of Theorem W ([BF, Theorem 1.1]) uses the total kernel term
`tupleJumpKerDim p a b β` (a subgroup of `B` read through `fpDim`, no proof arguments).
The proofs use the induced map `inducedMap g h1 h0 : S_β(B, ⟨b̄⟩) → S_β(A, ⟨ā⟩)` ([M]).
This file proves that the two agree whenever the map is defined
(`tupleJumpKerDim_eq_rank_ker`), through a general fact about maps of `fpDim` quotients:

* `fpDim_eq_rank_ker`: for `φ : A →+ A'` inducing `ψ : A/B → A'/B'` (with `pA ≤ B`,
  `pA' ≤ B'`), the kernel of `ψ` has dimension `fpDim p K B` where
  `K = {x ∈ A : φ x ∈ B'}` (as a subgroup of the ambient group).

## Main results
* `fpDim_eq_rank_ker`, `mem_kerNum`.
* `tupleJumpKer_eq_kerNum`, `tupleJumpKerDim_eq_rank_ker` (for any `g : ⟨b̄⟩ →+ ⟨ā⟩` with
  `g (∑ c • b) = ∑ c • a`), `QFEquiv.tupleJumpKerDim_eq_rank_ker` (for the isomorphism of
  clause (a)), `QFEquiv.htFloorAt` (height floors from the tuple form), and the floors that
  clause (e) supplies below `θ + ω`: `OddCore.htFloorAt`, `EvenCore.htFloorAt`,
  `EvenCore.tupleComb_mem_ulmSubgroup_iff` (two-sided, even levels).
* The injectivity lemma for `ḡ_β` of [M]: `inducedMap_injective`; with tuples,
  `tupleJumpKerDim_eq_zero_of_reflect` (no map needed) and `rank_ker_inducedMap_eq_zero`.
* `tupleJumpKerDim_elim0`, `tupleJumpKerDim_lt_aleph0` (finite in a `p`-group),
  `tupleJumpKerDim_le_jumpDim`, `rank_ker_inducedMap_eq_zero_iff`.
* Restriction to an earlier level: `jumpRestriction`, `jumpRestriction_mk`,
  `jumpRestriction_self`, and naturality `jumpRestriction_inducedMap`.
* Targets: `TheoremC.oddClausesElim0_iff : TheoremC.OddClausesElim0_iff p`,
  `TheoremC.evenClausesElim0_iff : TheoremC.EvenClausesElim0_iff p` ([BF, Corollary 1.2(ii)]).
-/

universe u

open Cardinal Ordinal

namespace AbelianPGroups

/-! ### The kernel of an induced map, as an `fpDim` -/

section KernelAsFpDim

variable {p : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- The numerator of the kernel of the map induced by `φ : A →+ A'` on `A/B → A'/B'`: the
`x ∈ A` with `φ x ∈ B'`, as a subgroup of the ambient group `G`. -/
def kerNum {A : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A') : AddSubgroup G :=
  ((B'.addSubgroupOf A').comap φ).map A.subtype

theorem kerNum_le {A : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A') :
    kerNum (B' := B') φ ≤ A :=
  AddSubgroup.map_subtype_le _

theorem mem_kerNum {A : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A') (x : A) :
    (x : G) ∈ kerNum (B' := B') φ ↔ (φ x : H) ∈ B' :=
  AddSubgroup.mem_map_iff_mem A.subtype_injective

/-- **The kernel term as an `fpDim`.** Let `φ : A →+ A'` (for `A ≤ G`, `A' ≤ H`) induce the
linear map `ψ : FpQuot p A B → FpQuot p A' B'`, `ψ [x] = [φ x]`, with `pA ≤ B` and `pA' ≤ B'`.
Then `dim ker ψ = fpDim p K B` for `K = {x ∈ A : φ x ∈ B'} = kerNum φ`. (The condition
`φ(A ∩ B) ≤ B'`, which makes `ψ` well defined, is implied by the existence of `ψ`.) -/
theorem fpDim_eq_rank_ker {A B : AddSubgroup G} {A' B' : AddSubgroup H} (φ : A →+ A')
    (ψ : FpQuot p A B →ₗ[ZMod p] FpQuot p A' B')
    (hψ : ∀ x, ψ (FpQuot.mk p A B x) = FpQuot.mk p A' B' (φ x))
    (hpA : mulP p G A ≤ B) (hpA' : mulP p H A' ≤ B') :
    fpDim p (kerNum (B' := B') φ) B = Module.rank (ZMod p) (LinearMap.ker ψ) := by
  set K := kerNum (B' := B') φ
  have hKA : K ≤ A := kerNum_le φ
  have hpK : mulP p G K ≤ B := ((mulP p G).monotone hKA).trans hpA
  have hmem : ∀ k : K, FpQuot.mk p A B (AddSubgroup.inclusion hKA k) ∈ LinearMap.ker ψ := by
    intro k
    rw [LinearMap.mem_ker, hψ, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA']
    exact (mem_kerNum φ (AddSubgroup.inclusion hKA k)).1 k.2
  let f : K →+ LinearMap.ker ψ :=
    { toFun := fun k => ⟨FpQuot.mk p A B (AddSubgroup.inclusion hKA k), hmem k⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun k l => Subtype.ext (by simp) }
  have hf : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := FpQuot.mk_surjective A B q
    rw [LinearMap.mem_ker, hψ, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le hpA'] at hq
    exact ⟨⟨x, (mem_kerNum φ x).2 hq⟩, rfl⟩
  have hker : fpDen p K B = f.ker := by
    ext k
    rw [mem_fpDen_of_mulP_le hpK, AddMonoidHom.mem_ker, ← Subtype.coe_inj]
    exact ((FpQuot.mk_eq_zero_iff (x := AddSubgroup.inclusion hKA k)).trans
      (mem_fpDen_of_mulP_le hpA)).symm
  exact fpDim_eq_rank_of_addEquiv
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf))

end KernelAsFpDim

/-! ### `tupleJumpKerDim` is the dimension of `ker ḡ_β` -/

section TupleKernel

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- `tupleJumpKer` is the numerator of the kernel of `ḡ_β`, for any homomorphism
`g : ⟨b̄⟩ →+ ⟨ā⟩` with `g (∑ c • b) = ∑ c • a` (such a `g` exists iff (a) holds). -/
theorem tupleJumpKer_eq_kerNum {a : Fin n → A} {b : Fin n → B}
    (g : tupleSpan b →+ tupleSpan a)
    (hg : ∀ c, (g ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ : A) = tupleComb a c)
    {β : Ordinal.{u}} (h1 : HtFloorAt p g (β + 1)) :
    tupleJumpKer p a b β = kerNum (B' := jumpDen p (tupleSpan a) β) (jumpNumMap g h1) := by
  ext y
  rw [mem_tupleJumpKer]
  constructor
  · rintro ⟨c, hc1, hc2, rfl⟩
    exact (mem_kerNum (jumpNumMap g h1) ⟨tupleComb b c, hc1⟩).2 (by rwa [jumpNumMap_coe, hg c])
  · intro hy
    have hyA : y ∈ jumpNum p (tupleSpan b) β := kerNum_le _ hy
    obtain ⟨c, rfl⟩ := mem_tupleSpan.1 (jumpNum_le_self _ β hyA)
    have hk := (mem_kerNum (jumpNumMap g h1) ⟨_, hyA⟩).1 hy
    rw [jumpNumMap_coe, hg c] at hk
    exact ⟨c, hyA, hk, rfl⟩

/-- **`tupleJumpKerDim` computes `dim ker ḡ_β`**. For any homomorphism
`g : ⟨b̄⟩ →+ ⟨ā⟩` with `g (∑ c • b) = ∑ c • a` that does not lower heights at `β + 1` and `β`,
`tupleJumpKerDim p a b β = dim ker (ḡ_β : S_β(B, ⟨b̄⟩) → S_β(A, ⟨ā⟩))`. -/
theorem tupleJumpKerDim_eq_rank_ker {a : Fin n → A} {b : Fin n → B}
    (g : tupleSpan b →+ tupleSpan a)
    (hg : ∀ c, (g ⟨tupleComb b c, tupleComb_mem_tupleSpan b c⟩ : A) = tupleComb a c)
    {β : Ordinal.{u}} (h1 : HtFloorAt p g (β + 1)) (h0 : HtFloorAt p g β) :
    tupleJumpKerDim p a b β = Module.rank (ZMod p) (LinearMap.ker (inducedMap g h1 h0)) := by
  rw [tupleJumpKerDim, tupleJumpKer_eq_kerNum g hg h1]
  exact fpDim_eq_rank_ker (jumpNumMap g h1) (inducedMap g h1 h0) (fun _ => rfl)
    (mulP_jumpNum_le_jumpDen _ β) (mulP_jumpNum_le_jumpDen _ β)

/-- Height floors for the isomorphism `g` of clause (a), from the tuple form:
if `∑ c • b ∈ B_γ → ∑ c • a ∈ A_γ` for all `c`, then `g` does not lower heights at `γ`. -/
theorem QFEquiv.htFloorAt {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b) {γ : Ordinal.{u}}
    (hγ : ∀ c, tupleComb b c ∈ ulmSubgroup p B γ → tupleComb a c ∈ ulmSubgroup p A γ) :
    HtFloorAt p h.addEquiv.toAddMonoidHom γ := by
  rintro ⟨y, hy⟩ hyγ
  obtain ⟨c, rfl⟩ := mem_tupleSpan.1 hy
  change ((h.addEquiv ⟨tupleComb b c, hy⟩ : tupleSpan a) : A) ∈ _
  rw [congrArg Subtype.val (h.addEquiv_tupleComb c)]
  exact hγ c hyγ

/-- **Height floors from clause (e), odd levels.** Under `OddCore` (level `2α + 1`,
`θ = ω * α`), the isomorphism `g` of clause (a) does not lower heights at any `γ < θ + ω`. This is
what `QFEquiv.tupleJumpKerDim_eq_rank_ker` needs in the window (remark after
[BF, Theorem 1.1]: "(a) and (e) make `g` height nondecreasing below `θ + ω`"). -/
theorem OddCore.htFloorAt {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : OddCore p α a b) {γ : Ordinal.{u}} (hγ : γ < ω * α + ω) :
    HtFloorAt p h.a_iso.addEquiv.toAddMonoidHom γ := by
  refine h.a_iso.htFloorAt (fun c hc => ?_)
  rw [← coe_le_ulmHeight_iff] at hc ⊢
  rcases h.e_height c with ⟨heq, -⟩ | ⟨-, hmin⟩
  · exact heq ▸ hc
  · exact le_trans (le_min hc (WithTop.coe_le_coe.2 hγ.le)) hmin

/-- **Clause (e), even levels, in membership form.** Under `EvenCore` (level `2α + 2`), for
`γ < θ + ω`, `∑ c • b ∈ B_γ ↔ ∑ c • a ∈ A_γ`. -/
theorem EvenCore.tupleComb_mem_ulmSubgroup_iff {α : Ordinal.{u}} {a : Fin n → A}
    {b : Fin n → B} (h : EvenCore p α a b) {γ : Ordinal.{u}} (hγ : γ < ω * α + ω)
    (c : Fin n → ℤ) :
    tupleComb b c ∈ ulmSubgroup p B γ ↔ tupleComb a c ∈ ulmSubgroup p A γ := by
  rw [← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff]
  rcases h.e_height c with ⟨heq, -⟩ | ⟨hb, ha⟩
  · rw [heq]
  · exact ⟨fun _ => le_trans (WithTop.coe_le_coe.2 hγ.le) ha,
      fun _ => le_trans (WithTop.coe_le_coe.2 hγ.le) hb⟩

/-- **Height floors from clause (e), even levels**: under `EvenCore`, `g` does not
lower heights at any `γ < θ + ω`. -/
theorem EvenCore.htFloorAt {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B}
    (h : EvenCore p α a b) {γ : Ordinal.{u}} (hγ : γ < ω * α + ω) :
    HtFloorAt p h.a_iso.addEquiv.toAddMonoidHom γ :=
  h.a_iso.htFloorAt fun c => (h.tupleComb_mem_ulmSubgroup_iff hγ c).1

/-- **`tupleJumpKerDim_eq_rank_ker` for the isomorphism of clause (a).** Under `QFEquiv a b`, with
`g = QFEquiv.addEquiv` not lowering heights at `β + 1` and `β`, the clause's kernel term is
`dim ker ḡ_β`. -/
theorem QFEquiv.tupleJumpKerDim_eq_rank_ker {a : Fin n → A} {b : Fin n → B} (h : QFEquiv a b)
    {β : Ordinal.{u}} (h1 : HtFloorAt p h.addEquiv.toAddMonoidHom (β + 1))
    (h0 : HtFloorAt p h.addEquiv.toAddMonoidHom β) :
    tupleJumpKerDim p a b β = Module.rank (ZMod p) (LinearMap.ker (inducedMap _ h1 h0)) :=
  AbelianPGroups.tupleJumpKerDim_eq_rank_ker h.addEquiv.toAddMonoidHom
    (fun c => congrArg Subtype.val (h.addEquiv_tupleComb c)) h1 h0

/-- **The injectivity lemma for `ḡ_β`** ([M]). If `φ : F →+ E` is bijective, does not lower heights
at `β + 1` and `β`, and reflects `A_β` (`φ y ∈ A_β → y ∈ B_β`; together: height preserving below
`β + 1`), then `ḡ_β` is injective. -/
theorem inducedMap_injective {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    (hφ : Function.Bijective φ) {β : Ordinal.{u}} (h1 : HtFloorAt p φ (β + 1))
    (h0 : HtFloorAt p φ β)
    (hr : ∀ y : F, (φ y : A) ∈ ulmSubgroup p A β → (y : B) ∈ ulmSubgroup p B β) :
    Function.Injective (inducedMap φ h1 h0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨y, rfl⟩ := FpQuot.mk_surjective _ _ q
  rw [inducedMap_mk, FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le (mulP_jumpNum_le_jumpDen E β),
    jumpNumMap_coe] at hq
  rw [FpQuot.mk_eq_zero_iff, mem_fpDen_of_mulP_le (mulP_jumpNum_le_jumpDen F β)]
  obtain ⟨w, ⟨hwE, hwβ⟩, hwy⟩ := mem_mulP.1 hq
  obtain ⟨z, hz⟩ := hφ.2 ⟨w, hwE⟩
  have hzβ : (z : B) ∈ ulmSubgroup p B β := hr z (by rw [hz]; exact hwβ)
  have hzy : p • z = ⟨y, jumpNum_le_self F β y.2⟩ :=
    hφ.1 (Subtype.ext (by rw [map_nsmul, AddSubgroup.coe_nsmul, hz]; exact hwy))
  exact mem_mulP.2 ⟨z, AddSubgroup.mem_inf.2 ⟨z.2, hzβ⟩, congrArg Subtype.val hzy⟩

/-- The injectivity lemma, kernel form: under the same hypotheses `dim ker ḡ_β = 0`. -/
theorem rank_ker_inducedMap_eq_zero [Fact p.Prime] {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) (hφ : Function.Bijective φ) {β : Ordinal.{u}} (h1 : HtFloorAt p φ (β + 1))
    (h0 : HtFloorAt p φ β)
    (hr : ∀ y : F, (φ y : A) ∈ ulmSubgroup p A β → (y : B) ∈ ulmSubgroup p B β) :
    Module.rank (ZMod p) (LinearMap.ker (inducedMap φ h1 h0)) = 0 := by
  rw [LinearMap.ker_eq_bot.2 (inducedMap_injective φ hφ h1 h0 hr)]
  exact rank_bot _ _

/-- **The injectivity lemma read on `tupleJumpKerDim`, with no map.** Under (a), if
`∑ c • a ∈ A_β → ∑ c • b ∈ B_β` for all `c` (the converse half of height preservation at `β`),
the kernel term vanishes. This checks the definition of `tupleJumpKer` independently of
`inducedMap`. -/
theorem tupleJumpKerDim_eq_zero_of_reflect [Fact p.Prime] {a : Fin n → A} {b : Fin n → B}
    (h : QFEquiv a b) {β : Ordinal.{u}}
    (hr : ∀ c, tupleComb a c ∈ ulmSubgroup p A β → tupleComb b c ∈ ulmSubgroup p B β) :
    tupleJumpKerDim p a b β = 0 := by
  refine fpDim_of_le fun y hy => ?_
  obtain ⟨c, -, hc2, rfl⟩ := mem_tupleJumpKer.1 hy
  obtain ⟨w, ⟨hwE, hwβ⟩, hwc⟩ := mem_mulP.1 hc2
  obtain ⟨d, rfl⟩ := mem_tupleSpan.1 hwE
  have hpd : tupleComb b (p • d) = tupleComb b c :=
    h.symm.comb_eq_comb (by rw [map_nsmul, hwc])
  exact mem_mulP.2 ⟨tupleComb b d, AddSubgroup.mem_inf.2 ⟨tupleComb_mem_tupleSpan b d, hr d hwβ⟩,
    by rw [← map_nsmul, hpd]⟩

/-- `dim ker ḡ_β ≤ dim S_β(B, ⟨b̄⟩)`. -/
theorem tupleJumpKerDim_le_jumpDim [Fact p.Prime] (a : Fin n → A) (b : Fin n → B)
    (β : Ordinal.{u}) : tupleJumpKerDim p a b β ≤ jumpDim p (tupleSpan b) β :=
  fpDim_mono_left _ (tupleJumpKer_le_jumpNum a b β) (mulP_jumpNum_le_jumpDen _ β)

/-- The kernel of `ḡ_β` has dimension `0` iff `ḡ_β` is injective. -/
theorem rank_ker_inducedMap_eq_zero_iff [Fact p.Prime] {F : AddSubgroup B} {E : AddSubgroup A}
    (φ : F →+ E) {β : Ordinal.{u}} (h1 : HtFloorAt p φ (β + 1)) (h0 : HtFloorAt p φ β) :
    Module.rank (ZMod p) (LinearMap.ker (inducedMap φ h1 h0)) = 0 ↔
      Function.Injective (inducedMap φ h1 h0) := by
  rw [Submodule.rank_eq_zero, LinearMap.ker_eq_bot]

/-- With empty tuples the kernel term is `0` (`S_β(B, 0) = 0`). -/
theorem tupleJumpKerDim_elim0 [Fact p.Prime] (a : Fin 0 → A) (b : Fin 0 → B)
    (β : Ordinal.{u}) : tupleJumpKerDim p a b β = 0 := by
  refine fpDim_of_le ((tupleJumpKer_le_jumpNum a b β).trans ?_)
  rw [tupleSpan_elim0, jumpNum_bot]
  exact bot_le

/-- In a `p`-group the kernel term is finite (it is a subquotient of the finite `⟨b̄⟩`). -/
theorem tupleJumpKerDim_lt_aleph0 [IsPPrimary p B] (hp : p ≠ 0) (a : Fin n → A)
    (b : Fin n → B) (β : Ordinal.{u}) : tupleJumpKerDim p a b β < ℵ₀ := by
  have := tupleSpan_finite p hp b
  have hK : tupleJumpKer p a b β ≤ tupleSpan b :=
    (tupleJumpKer_le_jumpNum a b β).trans (jumpNum_le_self _ β)
  have : Finite (tupleJumpKer p a b β) :=
    Finite.of_injective (AddSubgroup.inclusion hK) (AddSubgroup.inclusion_injective hK)
  exact fpDim_lt_aleph0_of_finite _ _

end TupleKernel

/-! ### Restriction to an earlier level, and naturality of `ḡ` -/

section Restriction

variable {p : ℕ} {G : Type u} [AddCommGroup G]

variable (p) in
/-- The restriction `S_γ(G, E) → S_β(G, E)`, `[y] ↦ [y]`, for `β ≤ γ` (a jump numerator at a
later level is one at every earlier level). -/
noncomputable def jumpRestriction (E : AddSubgroup G) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    JumpSpace p E γ →ₗ[ZMod p] JumpSpace p E β :=
  (FpQuot.map (p := p) (AddMonoidHom.id G)
    (by rw [AddSubgroup.map_id]; exact jumpNum_antitone E h)
    (by rw [AddSubgroup.map_id]; exact inf_le_right.trans (jumpDen_antitone E h))).toZModLinearMap p

theorem jumpRestriction_mk (E : AddSubgroup G) {β γ : Ordinal.{u}} (h : β ≤ γ)
    (y : jumpNum p E γ) :
    jumpRestriction p E h (FpQuot.mk p _ _ y) =
      FpQuot.mk p _ _ ⟨(y : G), jumpNum_antitone E h y.2⟩ :=
  rfl

/-- **Sanity lemma.** Restriction from `β` to `β` is the identity. -/
theorem jumpRestriction_self (E : AddSubgroup G) (β : Ordinal.{u}) :
    jumpRestriction p E (le_refl β) = LinearMap.id := by
  ext q
  obtain ⟨y, rfl⟩ := FpQuot.mk_surjective _ _ q
  rfl

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Naturality of the induced map under restriction**: for `β ≤ γ` and `φ : F →+ E` not
lowering heights at `β, β + 1, γ, γ + 1`, restricting then applying `ḡ_β` equals applying `ḡ_γ`
then restricting. -/
theorem jumpRestriction_inducedMap {F : AddSubgroup B} {E : AddSubgroup A} (φ : F →+ E)
    {β γ : Ordinal.{u}} (h : β ≤ γ) (h1γ : HtFloorAt p φ (γ + 1)) (h0γ : HtFloorAt p φ γ)
    (h1β : HtFloorAt p φ (β + 1)) (h0β : HtFloorAt p φ β) (q : JumpSpace p F γ) :
    jumpRestriction p E h (inducedMap φ h1γ h0γ q) =
      inducedMap φ h1β h0β (jumpRestriction p F h q) := by
  obtain ⟨y, rfl⟩ := FpQuot.mk_surjective _ _ q
  rfl

end Restriction

/-! ### Targets: Theorem W with empty tuples is Theorem C ([BF, Corollary 1.2(ii)]) -/

section Elim0

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

theorem roomDim_tupleSpan_elim0 (p : ℕ) (a : Fin 0 → A) (β : Ordinal.{u}) :
    roomDim p (tupleSpan a) β = socleDim p A β := by
  rw [tupleSpan_elim0, roomDim_bot]

theorem hillDim_tupleSpan_elim0 (p : ℕ) (a : Fin 0 → A) (β : Ordinal.{u}) :
    hillDim p (tupleSpan a) β = ulmDim p A β := by
  rw [tupleSpan_elim0, hillDim_bot]

/-- **Target `TheoremC.OddClausesElim0_iff`** ([BF, Corollary 1.2(ii)], odd part): with empty
tuples the clauses of Theorem W part 1 are those of Theorem C part 1
(`R_β(G, 0) = P_β`, `S_β(G, 0) = 0`, `h(0) = ∞`). -/
theorem TheoremC.oddClausesElim0_iff (p : ℕ) [Fact p.Prime] :
    TheoremC.OddClausesElim0_iff.{u} p := by
  intro A B _ _ α
  constructor
  · intro h
    refine ⟨⟨fun β hβ => (h.c_ulm β hβ).symm, h.bstar_socle⟩, fun β h1 h2 => ?_⟩
    have := h.d_room β h1 h2
    rwa [roomDim_tupleSpan_elim0, roomDim_tupleSpan_elim0, tupleJumpKerDim_elim0,
      add_zero] at this
  · intro h
    exact
      { a_iso := qfEquiv_elim0 _ _
        c_ulm := fun β hβ => (h.a_ulm β hβ).symm
        d_room := fun β h1 h2 => by
          rw [roomDim_tupleSpan_elim0, roomDim_tupleSpan_elim0, tupleJumpKerDim_elim0, add_zero]
          exact h.b1_socle β h1 h2
        e_height := fun c => Or.inr (by simp [tupleComb_elim0])
        bstar_socle := h.c_socle }

/-- **Target `TheoremC.EvenClausesElim0_iff`** ([BF, Corollary 1.2(ii)], even part): with empty
tuples the clauses of Theorem W part 2 are those of Theorem C part 2 (`f_β(G, 0) = u_G(β)`,
`R_β(G, 0) = P_β`, `h(0) = ∞`). -/
theorem TheoremC.evenClausesElim0_iff (p : ℕ) [Fact p.Prime] :
    TheoremC.EvenClausesElim0_iff.{u} p := by
  intro A B _ _ α
  constructor
  · intro h
    refine ⟨⟨fun β hβ => (h.c_ulm β hβ).symm, h.bstar_socle⟩, fun β h1 h2 => ?_,
      fun β h1 h2 => ?_⟩
    · have := h.d_hill β h1 h2
      rwa [hillDim_tupleSpan_elim0, hillDim_tupleSpan_elim0] at this
    · have := h.d_room β h1 h2
      rwa [roomDim_tupleSpan_elim0, roomDim_tupleSpan_elim0] at this
  · intro h
    exact
      { a_iso := qfEquiv_elim0 _ _
        c_ulm := fun β hβ => (h.a_ulm β hβ).symm
        d_hill := fun β h1 h2 => by
          rw [hillDim_tupleSpan_elim0, hillDim_tupleSpan_elim0]
          exact h.b2_ulm β h1 h2
        d_room := fun β h1 h2 => by
          rw [roomDim_tupleSpan_elim0, roomDim_tupleSpan_elim0]
          exact h.b2_socle β h1 h2
        e_height := fun c => Or.inr (by simp [tupleComb_elim0])
        bstar_socle := h.c_socle }

end Elim0

end AbelianPGroups
