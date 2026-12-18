/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.RegularLocalRing.Defs
import RAPs.BackForth.JumpSpace

/-!
# The jump map

Let `G` and `H` be abelian groups with Ulm subgroups `G_β = p^β G` and `H_β = p^β H`, let
`F ≤ G` and `E ≤ H` be subgroups, and let `g : F → E` be a homomorphism that is height
nondecreasing at `β` and `β + 1`: `x ∈ G_β` implies `g x ∈ H_β`, and likewise at `β + 1`.
Then `g` carries the numerator `pF ∩ G_{β+1}` of the jump space into `pE ∩ H_{β+1}` and the
denominator `p(F ∩ G_β)` into `p(E ∩ H_β)`, so it induces the **jump map**
`ḡ_β : S_β(G,F) → S_β(H,E)`, `[x] ↦ [g x]`.

The jump map need not be injective. A nonzero class `[y]` in its kernel is represented by some
`y ∈ pF ∩ G_{β+1}` with no `p`-th root of height at least `β` in `F`, while `g y = p e` for some
`e ∈ E ∩ H_β`. In the odd case of the paper's characterization of the back-and-forth relations,
such a class costs one dimension of room on the `H` side. A root `x ∈ G_β` of `y` is not in
`F`; if an injective extension of `g` sends it to some `w` of height at least `β`, then
`w ∉ E` and `p w = p e`, so `w - e` is an element of `H[p] ∩ H_β` outside `E`. This is why the
odd case asks for the room–kernel inequality `dim R_β(G,F) + dim ker ḡ_β ≤ dim R_β(H,E)`. If
`g` is an isomorphism and `x ∈ G_β ↔ g x ∈ H_β` for all `x ∈ F`, the jump map is injective
(`jumpMap_injective_of_equiv_of_reflectsAt`).

## Main definitions

* `IsHeightFloorAt p g γ`, `IsHeightFloorOn p g`: `g` is height nondecreasing at `γ`
  (`x ∈ G_γ → g x ∈ H_γ`), respectively at every `γ`.
* `IsHeightPresBelowOn p g θ`: `g` preserves membership in `G_γ` for every `γ < θ`.
* `jumpNumMap p g h`: the map `pF ∩ G_{β+1} → pE ∩ H_{β+1}` on numerators.
* `jumpMap p g h₁ h₂`: the jump map `ḡ_β : S_β(G,F) → S_β(H,E)`; `jumpLinearMap` is the same
  map as a `ℤ/p`-linear map.
* `jumpKernelInvariant p g h₁ h₂`: the dimension of `ker ḡ_β`.

## Main statements

* `jumpMap_mk`: `ḡ_β [x] = [g x]`.
* `jumpMap_injective_iff`: `ḡ_β` is injective iff `g x ∈ p(E ∩ H_β)` implies
  `x ∈ p(F ∩ G_β)` for every `x ∈ pF ∩ G_{β+1}`.
* `jumpMap_injective_of_equiv_of_reflectsAt`,
  `jumpKernelInvariant_eq_zero_of_equiv_of_heightPresBelow`: an isomorphism that also reflects
  membership in the Ulm subgroup at `β` has an injective jump map.
* `jumpMap_not_injective_of_target_subsingleton`: if `S_β(H,E) = 0` but `S_β(G,F) ≠ 0`, no
  jump map is injective.
* `jumpKernelInvariant_lt_aleph0_of_finite_source`: for finite `F` the kernel is
  finite-dimensional.

## Implementation notes

The jump map takes the two height conditions it uses, at `β` and `β + 1`, as explicit proof
arguments; `jumpKernelInvariant_proof_irrel` records that the kernel dimension does not depend
on them. A concrete map with nonzero kernel is in `RAPsTest/JumpWitness.lean`.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-! ### Height nondecreasing maps -/

/-- A homomorphism `φ : F → E` between subgroups of `G` and `H` is **height nondecreasing at
`γ`** if it sends `F ∩ G_γ` into `H_γ`: `h(a) ≥ γ` implies `h(φ a) ≥ γ`. -/
def IsHeightFloorAt {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    (γ : Ordinal.{0}) : Prop :=
  ∀ a : F, (a : G) ∈ ulmSubgroup p γ (G := G) → (φ a : H) ∈ ulmSubgroup p γ (G := H)

/-- `φ` is **height nondecreasing**: `h(φ a) ≥ h(a)` for every `a ∈ F`, that is, `φ` is height
nondecreasing at every ordinal `γ`. Height preservation (`IsHeightPresOn`) is the two-sided
version. -/
def IsHeightFloorOn {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E) : Prop :=
  ∀ γ : Ordinal.{0}, IsHeightFloorAt p φ γ

/-- `φ` **preserves heights below `θ`**: `a ∈ G_γ ↔ φ a ∈ H_γ` for every `γ < θ`, that is,
`min {h(a), γ} = min {h(φ a), γ}` for every `γ < θ`. For a limit `θ` this says that `φ` is
height preserving below `θ`. This is the map form of the height conditions in the even and
limit cases of the main theorem. -/
def IsHeightPresBelowOn {F : AddSubgroup G} {E : AddSubgroup H}
    (φ : F →+ E) (θ : Ordinal.{0}) : Prop :=
  ∀ γ : Ordinal.{0}, γ < θ → ∀ a : F,
    ((a : G) ∈ ulmSubgroup p γ (G := G) ↔
      (φ a : H) ∈ ulmSubgroup p γ (G := H))

omit hp in
/-- A height-preserving map is height nondecreasing. -/
lemma IsHeightPresOn.isHeightFloorOn {F : AddSubgroup G} {E : AddSubgroup H}
    {φ : F →+ E} (hφ : IsHeightPresOn p φ) : IsHeightFloorOn p φ :=
  fun γ a h => (hφ a γ).mp h

omit hp in
/-- A height-preserving map is height preserving below every `θ`. -/
lemma IsHeightPresOn.isHeightPresBelowOn
    {F : AddSubgroup G} {E : AddSubgroup H} {φ : F →+ E}
    (hφ : IsHeightPresOn p φ) (θ : Ordinal.{0}) :
    IsHeightPresBelowOn p φ θ :=
  fun γ _ a ↦ hφ a γ

/-! ### The map on numerators -/

omit hp in
/-- The numerator of the jump space lies in the subgroup: `pF ∩ G_{β+1} ≤ F`. -/
lemma jumpNum_le_self (F : AddSubgroup G) (β : Ordinal.{0}) :
    jumpNum p F β ≤ F :=
  fun _ hx => pImage_le p F hx.1

/-- The map `pF ∩ G_{β+1} → pE ∩ H_{β+1}`, `c ↦ φ c`, on numerators of jump spaces:
`c = p y` with `y ∈ F` gives `φ c = p (φ y) ∈ pE`, and `φ c ∈ H_{β+1}` because `φ` is height
nondecreasing at `β + 1`. -/
noncomputable def jumpNumMap {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hφ : IsHeightFloorAt p φ (Order.succ β)) :
    jumpNum p F β →+ jumpNum p E β where
  toFun c :=
    ⟨(φ ⟨(c : G), jumpNum_le_self p F β c.2⟩ : H), by
      obtain ⟨⟨y, hyF, hyc⟩, hcU⟩ := c.2
      refine ⟨⟨φ ⟨y, hyF⟩, (φ ⟨y, hyF⟩).2, ?_⟩, hφ _ hcU⟩
      have hy : (⟨c, jumpNum_le_self p F β c.2⟩ : F) = p • ⟨y, hyF⟩ :=
        Subtype.ext (by simpa using hyc.symm)
      rw [hy, map_nsmul]
      simp⟩
  map_zero' := Subtype.ext (congrArg Subtype.val (map_zero φ) :)
  map_add' x y := Subtype.ext (congrArg Subtype.val
    (map_add φ ⟨x, jumpNum_le_self p F β x.2⟩ ⟨y, jumpNum_le_self p F β y.2⟩) :)

omit hp in
@[simp] lemma jumpNumMap_coe {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hφ : IsHeightFloorAt p φ (Order.succ β)) (c : jumpNum p F β) :
    ((jumpNumMap p φ hφ c : jumpNum p E β) : H)
      = (φ ⟨(c : G), jumpNum_le_self p F β c.2⟩ : H) := rfl

/-! ### The jump map -/

omit hp in
/-- `φ` carries the denominator `p(F ∩ G_β)` into `p(E ∩ H_β)`: an element `p y` with
`y ∈ F ∩ G_β` goes to `p (φ y)`, and `φ y ∈ H_β` because `φ` is height nondecreasing at
`β`. -/
lemma jumpDen_maps {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    jumpDenIn p F β ≤ (jumpDenIn p E β).comap (jumpNumMap p φ hsucc) := by
  rintro x ⟨y, ⟨hyF, hyU⟩, hyx⟩
  refine ⟨φ ⟨y, hyF⟩, ⟨(φ ⟨y, hyF⟩).2, hβ _ hyU⟩, ?_⟩
  have hy : (⟨x, jumpNum_le_self p F β x.2⟩ : F) = p • ⟨y, hyF⟩ :=
    Subtype.ext (by simpa using hyx.symm)
  rw [AddSubgroup.coe_subtype, jumpNumMap_coe, hy, map_nsmul]
  simp

/-- The **jump map** `φ̄_β : S_β(G,F) → S_β(H,E)`, `[c] ↦ [φ c]` (the paper's `ḡ_β`), of a
homomorphism `φ : F → E` that is height nondecreasing at `β` and `β + 1`. It need not be
injective even when `φ` is an isomorphism: a nonzero class `[c]` of the kernel is represented
by some `c ∈ pF ∩ G_{β+1}` that has no `p`-th root of height at least `β` in `F`, while `φ c`
has one in `E`. -/
noncomputable def jumpMap {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    jumpSpace p F β →+ jumpSpace p E β :=
  QuotientAddGroup.map (jumpDenIn p F β) (jumpDenIn p E β)
    (jumpNumMap p φ hsucc) (jumpDen_maps p φ hsucc hβ)

/-- The jump map `φ̄_β` as a `ℤ/p`-linear map; every additive map between `ℤ/p`-vector spaces
is linear. -/
noncomputable def jumpLinearMap {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    jumpSpace p F β →ₗ[ZMod p] jumpSpace p E β :=
  (jumpMap p φ hsucc hβ).toZModLinearMap p

/-- The jump maps commute with restriction: for `β ≤ γ`, restricting `S_γ(H,E) → S_β(H,E)`
after `φ̄_γ` is `φ̄_β` after restricting `S_γ(G,F) → S_β(G,F)`. -/
theorem jumpRestriction_jumpLinearMap
    {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    (hfloor : IsHeightFloorOn p φ) {β γ : Ordinal.{0}} (hβγ : β ≤ γ)
    (q : jumpSpace p F γ) :
    jumpRestriction p E hβγ
        (jumpLinearMap p φ (hfloor (Order.succ γ)) (hfloor γ) q) =
      jumpLinearMap p φ (hfloor (Order.succ β)) (hfloor β)
        (jumpRestriction p F hβγ q) :=
  Quotient.inductionOn q fun _ => rfl

/-- The dimension `dim ker φ̄_β` of the kernel of the jump map, a cardinal. -/
noncomputable def jumpKernelInvariant {F : AddSubgroup G} {E : AddSubgroup H}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) : Cardinal :=
  Module.rank (ZMod p) (LinearMap.ker (jumpLinearMap p φ hsucc hβ))

/-- If `F` is finite, `ker φ̄_β` is finite-dimensional. -/
theorem jumpKernelInvariant_lt_aleph0_of_finite_source
    {F : AddSubgroup G} {E : AddSubgroup H}
    (hF : Set.Finite (F : Set G)) (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    jumpKernelInvariant p φ hsucc hβ < Cardinal.aleph0 := by
  have : Finite (jumpNum p F β) := (hF.subset (jumpNum_le_self p F β)).to_subtype
  exact Module.rank_lt_aleph0 _ _

/-- `dim ker φ̄_β` does not depend on the proofs that `φ` is height nondecreasing. -/
theorem jumpKernelInvariant_proof_irrel {F : AddSubgroup G} {E : AddSubgroup H}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc hsucc' : IsHeightFloorAt p φ (Order.succ β))
    (hβ hβ' : IsHeightFloorAt p φ β) :
    jumpKernelInvariant p φ hsucc hβ =
      jumpKernelInvariant p φ hsucc' hβ' := by
  congr

/-- `dim ker φ̄_β = 0` exactly when the jump map is injective. -/
theorem jumpKernelInvariant_eq_zero_iff {F : AddSubgroup G} {E : AddSubgroup H}
    (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    jumpKernelInvariant p φ hsucc hβ = 0 ↔
      Function.Injective (jumpMap p φ hsucc hβ) := by
  rw [jumpKernelInvariant, rank_zero_iff, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot]
  rfl

omit hp in
/-- The jump map sends the class of `c` to the class of `φ c`. -/
@[simp] lemma jumpMap_mk {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) (c : jumpNum p F β) :
    jumpMap p φ hsucc hβ (QuotientAddGroup.mk c)
      = QuotientAddGroup.mk (jumpNumMap p φ hsucc c) := rfl

/-! ### Injectivity of the jump map -/

omit hp in
/-- The jump map is injective exactly when `φ` reflects the denominators: for
`c ∈ pF ∩ G_{β+1}`, `φ c ∈ p(E ∩ H_β)` implies `c ∈ p(F ∩ G_β)`. -/
theorem jumpMap_injective_iff {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β) :
    Function.Injective (jumpMap p φ hsucc hβ) ↔
      ∀ c : jumpNum p F β,
        (φ ⟨(c : G), jumpNum_le_self p F β c.2⟩ : H) ∈ jumpDen p E β →
          (c : G) ∈ jumpDen p F β := by
  rw [injective_iff_map_eq_zero, QuotientAddGroup.mk_surjective.forall]
  simp only [jumpMap_mk, QuotientAddGroup.eq_zero_iff]
  rfl

omit hp in
/-- If `φ : F ≅ E` is an isomorphism that is height nondecreasing at `β` and `β + 1` and
also reflects membership in the Ulm subgroups at `β` (`φ x ∈ H_β → x ∈ G_β`), then the jump map
`φ̄_β` is injective: a root `e ∈ E ∩ H_β` of `φ c` pulls back to a root of `c` in `F ∩ G_β`. -/
theorem jumpMap_injective_of_equiv_of_reflectsAt
    {F : AddSubgroup G} {E : AddSubgroup H} (φ : F ≃+ E)
    {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p φ.toAddMonoidHom β)
    (hreflect : ∀ x : F,
      (φ x : H) ∈ ulmSubgroup p β (G := H) →
        (x : G) ∈ ulmSubgroup p β (G := G)) :
    Function.Injective (jumpMap p φ.toAddMonoidHom hsucc hβ) := by
  refine (jumpMap_injective_iff p φ.toAddMonoidHom hsucc hβ).2 fun c hc => ?_
  obtain ⟨y, ⟨hyE, hyβ⟩, hpy⟩ := hc
  refine ⟨φ.symm ⟨y, hyE⟩, ⟨SetLike.coe_mem _, hreflect _ (by simpa using hyβ)⟩, ?_⟩
  have : p • φ.symm ⟨y, hyE⟩ = ⟨c, jumpNum_le_self p F β c.2⟩ :=
    φ.injective (Subtype.ext (by simpa using hpy))
  exact congrArg Subtype.val this

/-- If an isomorphism `φ : F ≅ E` is height preserving below `θ` and `β + 1 < θ`, then
`ker φ̄_β = 0`. -/
theorem jumpKernelInvariant_eq_zero_of_equiv_of_heightPresBelow
    {F : AddSubgroup G} {E : AddSubgroup H} (φ : F ≃+ E)
    {β θ : Ordinal.{0}} (hβθ : Order.succ β < θ)
    (hpres : IsHeightPresBelowOn p φ.toAddMonoidHom θ) :
    jumpKernelInvariant p φ.toAddMonoidHom
        (fun x hx ↦ (hpres (Order.succ β) hβθ x).mp hx)
        (fun x hx ↦ (hpres β ((Order.lt_succ β).trans hβθ) x).mp hx) = 0 :=
  (jumpKernelInvariant_eq_zero_iff p _ _ _).2 <|
    jumpMap_injective_of_equiv_of_reflectsAt p φ _ _
      fun x => (hpres β ((Order.lt_succ β).trans hβθ) x).mpr

/-! ### Trivial jump spaces -/

omit hp in
/-- If `S_β(H,E) = 0` but `S_β(G,F) ≠ 0`, then no jump map `φ̄_β` is injective, however `φ`
treats heights. So injectivity of the jump map is a genuine condition on `φ`. -/
theorem jumpMap_not_injective_of_target_subsingleton
    {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β)
    (htarget : Subsingleton (jumpSpace p E β))
    (hsource : ¬ Subsingleton (jumpSpace p F β)) :
    ¬ Function.Injective (jumpMap p φ hsucc hβ) :=
  fun hinj => hsource ⟨fun _ _ => hinj (Subsingleton.elim _ _)⟩

omit hp in
/-- The zero homomorphism is height nondecreasing, since `0` lies in every `H_γ`. -/
lemma isHeightFloorOn_zero {F : AddSubgroup G} {E : AddSubgroup H} :
    IsHeightFloorOn p (0 : F →+ E) :=
  fun _ _ _ => by simp

omit hp in
/-- If `S_β(G,F) = 0`, every jump map `φ̄_β` out of it is injective. -/
theorem jumpMap_injective_of_source_subsingleton
    {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E)
    {β : Ordinal.{0}} (hsucc : IsHeightFloorAt p φ (Order.succ β))
    (hβ : IsHeightFloorAt p φ β)
    (hsource : Subsingleton (jumpSpace p F β)) :
    Function.Injective (jumpMap p φ hsucc hβ) :=
  fun x y _ => Subsingleton.elim x y
