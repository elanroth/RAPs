/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Data.Nat.Prime.Int
import RAPs.BackForth.JumpMap

/-!
# Matching order-`p` elements one at a time in the odd case

In the middle case of the odd sufficiency argument, an isomorphism `g : F → E` between finite
subgroups `F ≤ B` and `E ≤ A` must be extended so that its domain contains a prescribed finite
set of elements of order `p`, without lowering heights and keeping the room–kernel inequality on
the window `[ωα, ωα + ω)`. This file studies the most direct approach: adjoin one element of
order `p` (one "line" of the socle) at a time, keeping the four invariants (I1)–(I4) of `Stage`:

* (I1) `g` is an isomorphism from a subgroup of `B` onto a subgroup of `A`;
* (I2) `g` does not lower heights, `h(g z) ≥ h(z)`, so the jump maps `ḡ_β` are defined;
* (I3) `dim R_β(B, src) ≤ dim R_β(A, tgt)` on the window;
* (I4) `ḡ_β` is injective at every level `β` of the window where the target room is zero.

If one could always capture one more socle element while keeping (I1)–(I4)
(`OneLineSurvival`), the whole socle would be captured after finitely many steps
(`socleCaptured_of_survival`). But one-line survival fails in general: a one-element step can
be forced to break (I4) (see `OneLineSurvival`). The library therefore matches all the order-`p`
elements at once with Rado's theorem, as the paper does (`RAPs.BackForth.HeightCell`,
`RAPs.BackForth.KernelRoom`), and the stage invariant used there is the room–kernel inequality
itself (`Survival.KernelRoomStage`).

What does hold for one-element steps is proved here: a fresh response of the right height
always exists (`exists_response`); adjoining a proper element of order `p` and sending it to an
element of order `p` of at least the same height does not lower heights (`line_height_legal`);
and adjoining a proper element of order `p` does not change the jump spaces
(`jumpSpace_unchanged_of_proper`).

## Main definitions

* `Survival.Stage`: a partial isomorphism with the invariants (I1)–(I4).
* `Survival.Stage.Extends`: one stage extends another.
* `Survival.OneLineSurvival`: every stage can be extended to capture any given element of the
  socle. This fails in general.
* `Survival.SocleCaptured`: the domain of a stage contains the whole socle `B[p]`.
* `Survival.ImproperChallengeCollapses`: a statement about adjoining an improper element of
  order `p`, recorded together with counterexamples to its stronger forms.

## Main statements

* `Survival.socleCaptured_of_survival`: for finite `B`, one-line survival would capture the
  whole socle.
* `Survival.exists_response`: by (I3), a fresh target element of order `p` and of the required
  height exists.
* `Survival.line_height_legal`: the extension by a proper element of order `p` does not lower
  heights.
* `Survival.jumpSpace_unchanged_of_proper`: adjoining a proper element of order `p` leaves every
  jump space unchanged.
* `Survival.improperness_witness_not_socle`: an element of `E` witnessing that a socle element
  is improper does not lie in the socle.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

namespace Survival

/-- `β` lies in the window `[ωα, ωα + ω)` on which the odd condition at `α` compares rooms. -/
def InWindow (α β : Ordinal.{0}) : Prop :=
  ω * α ≤ β ∧ β < ω * α + ω

/-- A stage of the one-element-at-a-time extension: an isomorphism `g` from a subgroup of `B`
onto a subgroup of `A` that does not lower heights, with `dim R_β(B, src) ≤ dim R_β(A, tgt)` on
the window `[ωα, ωα + ω)` and the jump map `ḡ_β` injective wherever the target room is zero. -/
structure Stage (α : Ordinal.{0}) where
  /-- (I1) the domain of `g`. -/
  src : AddSubgroup B
  /-- (I1) the image of `g`. -/
  tgt : AddSubgroup A
  /-- (I1) the isomorphism `g`. -/
  iso : src ≃+ tgt
  /-- (I2) `g` does not lower heights: `h(g z) ≥ h(z)`. -/
  floor : IsHeightFloorOn p (iso.toAddMonoidHom)
  /-- (I3) room domination `dim R_β(B, src) ≤ dim R_β(A, tgt)` on the window. -/
  room_dom : ∀ β : Ordinal.{0}, InWindow α β →
    roomInvariant p src β ≤ roomInvariant p tgt β
  /-- (I4) at every level `β` of the window where the target room `R_β(A, tgt)` is zero, the
  jump map `ḡ_β` is injective. -/
  jump_inj : ∀ β : Ordinal.{0}, InWindow α β →
    roomInvariant p tgt β = 0 →
    Function.Injective (jumpMap p (iso.toAddMonoidHom)
      (floor (Order.succ β)) (floor β))

/-- `T` extends `S`: the domain of `T` contains that of `S`, and the two isomorphisms agree on
the domain of `S`. -/
def Stage.Extends {α : Ordinal.{0}} (S T : Stage p (A := A) (B := B) α) : Prop :=
  ∃ hsrc : S.src ≤ T.src,
    ∀ x : S.src, (T.iso ⟨(x : B), hsrc x.2⟩ : A) = (S.iso x : A)

/-- Every stage extends itself. -/
lemma Stage.Extends.rfl' {α : Ordinal.{0}} (S : Stage p (A := A) (B := B) α) :
    Stage.Extends p S S :=
  ⟨le_rfl, fun _ => by simp⟩

/-! ### One-line survival -/

/-- **One-line survival**: for every stage and every element `x` of the socle `B[p]` outside
its domain, some extension of the stage has `x` in its domain.

This fails in general. There are groups `A`, `B` of order `64` and a stage between them with an
element of the socle left to capture, such that each of its two possible proper responses uses
up the last line of target room at some level of the window; at that level (I4) would then
require the jump map of the given stage, which is not injective, to be injective. -/
def OneLineSurvival (α : Ordinal.{0}) : Prop :=
  ∀ (S : Stage p (A := A) (B := B) α) (x : B),
    x ∈ pSocle p (G := B) → x ∉ S.src →
      ∃ T : Stage p (A := A) (B := B) α, Stage.Extends p S T ∧ x ∈ T.src

/-- The domain of the stage contains the whole socle `B[p]`. -/
def SocleCaptured {α : Ordinal.{0}} (S : Stage p (A := A) (B := B) α) : Prop :=
  pSocle p (G := B) ≤ S.src

/-- A stage whose domain contains every socle element has captured the socle. -/
lemma socleCaptured_of_forall {α : Ordinal.{0}} (S : Stage p (A := A) (B := B) α)
    (h : ∀ x : B, x ∈ pSocle p (G := B) → x ∈ S.src) :
    SocleCaptured p S := h

/-! ### One-line survival would capture the socle

For finite `B`, applying one-line survival once for each socle element outside the domain
captures the whole socle. -/

/-- Extension of stages is transitive. -/
lemma Stage.Extends.trans {α : Ordinal.{0}} {S T U : Stage p (A := A) (B := B) α}
    (hST : Stage.Extends p S T) (hTU : Stage.Extends p T U) :
    Stage.Extends p S U :=
  ⟨hST.1.trans hTU.1, fun x => (hTU.2 ⟨x, hST.1 x.2⟩).trans (hST.2 x)⟩

section FiniteSource

variable [Fintype B] [DecidableEq B]

open scoped Classical in
/-- The socle elements not yet inside the domain. -/
private noncomputable def uncaptured {α : Ordinal.{0}}
    (S : Stage p (A := A) (B := B) α) : Finset B :=
  Finset.univ.filter (fun x : B => x ∈ pSocle p (G := B) ∧ x ∉ S.src)

open scoped Classical in
private lemma uncaptured_empty_iff {α : Ordinal.{0}}
    (S : Stage p (A := A) (B := B) α) :
    uncaptured p S = ∅ ↔ SocleCaptured p S := by
  simp [uncaptured, SocleCaptured, Finset.eq_empty_iff_forall_notMem, IsConcreteLE.le_iff]

open scoped Classical in
/-- For finite `B`, one-line survival implies that every stage extends to a stage whose domain
contains the whole socle `B[p]`. The proof is by induction on the number of socle elements
outside the domain, which drops at each step. (One-line survival itself is false; see
`OneLineSurvival`.) -/
theorem socleCaptured_of_survival {α : Ordinal.{0}}
    (hsurv : OneLineSurvival p (A := A) (B := B) α) :
    ∀ (S : Stage p (A := A) (B := B) α),
      ∃ T : Stage p (A := A) (B := B) α,
        Stage.Extends p S T ∧ SocleCaptured p T := by
  intro S
  induction h : (uncaptured p S).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hall : SocleCaptured p S
    · exact ⟨S, Stage.Extends.rfl' p S, hall⟩
    -- some socle element is still outside the domain
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (mt (uncaptured_empty_iff p S).1 hall)
    obtain ⟨hxs, hxn⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨T, hST, hxT⟩ := hsurv S x hxs hxn
    -- the uncaptured set strictly shrinks: it loses `x` and gains nothing
    have hsub : uncaptured p T ⊆ (uncaptured p S).erase x := fun y hy => by
      simp only [uncaptured, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hy ⊢
      exact ⟨fun h => hy.2 (h ▸ hxT), hy.1, fun h => hy.2 (hST.1 h)⟩
    have := Finset.card_lt_card (hsub.trans_ssubset (Finset.erase_ssubset hx))
    obtain ⟨U, hTU, hU⟩ := ih _ (h ▸ this) T rfl
    exact ⟨U, Stage.Extends.trans p hST hTU, hU⟩

end FiniteSource

/-! ### A response always exists

If an element of `P_β(B)` lies outside the domain, then `R_β(B, src) ≠ 0`; by (I3),
`R_β(A, tgt) ≠ 0`, which means that some element of `P_β(A)` lies outside the image. So a fresh
response of height at least `β` always exists; what can fail is that the extended stage keeps
(I3) and (I4). -/

/-- The room `R_β(G, E) = P_β / (E ∩ P_β)` is nonzero exactly when `P_β ⊄ E`. -/
lemma roomInvariant_ne_zero_iff {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) (β : Ordinal.{0}) :
    roomInvariant p E β ≠ 0 ↔ ¬ (pSocleAt p β (G := G) ≤ E) := by
  rw [← room_nontrivial_iff, ← not_subsingleton_iff_nontrivial, ← rank_zero_iff (R := ZMod p)]
  rfl

/-- If an element of `P_β(B)`, for `β` in the window, lies outside the domain of a stage, then
some element of `P_β(A)` lies outside its image. This follows from (I3) alone. -/
theorem exists_response {α : Ordinal.{0}} (S : Stage p (A := A) (B := B) α)
    (β : Ordinal.{0}) (hw : InWindow α β)
    (x : B) (hx : x ∈ pSocleAt p β (G := B)) (hxn : x ∉ S.src) :
    ∃ w : A, w ∈ pSocleAt p β (G := A) ∧ w ∉ S.tgt := by
  have h1 := (roomInvariant_ne_zero_iff p S.src β).2 fun h => hxn (h hx)
  exact IsConcreteLE.not_le_iff_exists.1 <| (roomInvariant_ne_zero_iff p S.tgt β).1
    fun hz => h1 (nonpos_iff_eq_zero.1 (hz ▸ S.room_dom β hw))

/-! ### Adjoining a proper element of order `p` does not lower heights

Let `x ∈ P_β(B)` be proper with respect to the domain (no element of `x + src` has height
above `β`), and let `w ∈ P_β(A)`. Then `b + r x ↦ g b + r w` does not lower heights on all of
`src + ⟨x⟩`: properness gives `h(b + r x) ≤ β` whenever `p ∤ r`, and up to `β` the response is
high enough. -/

omit hp in
private lemma zsmul_eq_zero_of_dvd {G : Type u} [AddCommGroup G] {x : G} (hx : p • x = 0)
    {r : ℤ} (hr : (p : ℤ) ∣ r) : r • x = 0 :=
  addOrderOf_dvd_iff_zsmul_eq_zero.1
    ((Int.natCast_dvd_natCast.2 (addOrderOf_dvd_of_nsmul_eq_zero hx)).trans hr)

private lemma exists_zsmul_zsmul_eq {G : Type u} [AddCommGroup G] {x : G} (hx : p • x = 0)
    {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) : ∃ a : ℤ, a • r • x = x := by
  obtain ⟨c, a, h⟩ := (Nat.prime_iff_prime_int.mp hp.out).irreducible.coprime_iff_not_dvd.2 hr
  exact ⟨a, by simpa [add_zsmul, mul_zsmul, hx] using congrArg (· • x) h⟩

/-- Let `x ∈ P_β(B)` be such that no element of `x + src` lies in `B_{β+1}`, and let
`w ∈ P_β(A)`. If `b + r x ∈ B_γ` for `b` in the domain and `r ∈ ℤ`, then `g b + r w ∈ A_γ`.
For `γ ≤ β` this uses (I2) and `h(w) ≥ β`; for `γ > β` and `p ∤ r` the hypothesis cannot hold. -/
theorem line_height_legal {α : Ordinal.{0}} (S : Stage p (A := A) (B := B) α)
    {β : Ordinal.{0}} {x : B}
    (hxsoc : p • x = 0)
    (hxβ : x ∈ ulmSubgroup p β (G := B))
    (hxprop : ∀ s ∈ S.src, x + s ∉ ulmSubgroup p (Order.succ β) (G := B))
    {w : A} (hwsoc : p • w = 0) (hwβ : w ∈ ulmSubgroup p β (G := A))
    (b : S.src) (r : ℤ) (γ : Ordinal.{0})
    (hmem : (b : B) + r • x ∈ ulmSubgroup p γ (G := B)) :
    (S.iso b : A) + r • w ∈ ulmSubgroup p γ (G := A) := by
  by_cases hdvd : (p : ℤ) ∣ r
  · -- `r` kills both socle elements, so this is just `(I2)`
    rw [zsmul_eq_zero_of_dvd p hxsoc hdvd, add_zero] at hmem
    simpa [zsmul_eq_zero_of_dvd p hwsoc hdvd] using S.floor γ b hmem
  by_cases hγ : γ ≤ β
  · -- low levels: the response is already high enough, and `(I2)` covers `b`
    have hb : (b : B) ∈ ulmSubgroup p γ (G := B) := by
      simpa using (ulmSubgroup p γ).sub_mem hmem
        ((ulmSubgroup p γ).zsmul_mem (ulmSubgroup_antitone p hγ hxβ) r)
    exact (ulmSubgroup p γ).add_mem (S.floor γ b hb)
      ((ulmSubgroup p γ).zsmul_mem (ulmSubgroup_antitone p hγ hwβ) r)
  -- high levels: properness makes the hypothesis impossible;
  -- rescale by the inverse of `r` to land on `x + s`
  obtain ⟨a, ha⟩ := exists_zsmul_zsmul_eq p hxsoc hdvd
  have := (ulmSubgroup p (Order.succ β)).zsmul_mem
    (ulmSubgroup_antitone p (Order.succ_le_of_lt (not_le.1 hγ)) hmem) a
  rw [zsmul_add, ha, add_comm] at this
  exact (hxprop _ (S.src.zsmul_mem b.2 a) this).elim

/-! ### Adjoining a proper element of order `p` does not change the jump spaces

Adjoining a proper element of order `p` changes neither the numerator `pE ∩ G_{γ+1}` nor the
denominator `p(E ∩ G_γ)` of the jump space `S_γ(G, E)`, at any level `γ`; so the jump maps are
unchanged. This does not mean that (I4) is preserved: the response may lower the target room
at some level from one to zero, after which (I4) asks the unchanged jump map at that level to
be injective. This is how the counterexample to `OneLineSurvival` fails. -/

omit hp in
/-- Adjoining an element `w` of order dividing `p` does not change the jump-space numerator
`pE ∩ G_{γ+1}`, since `p (E + ⟨w⟩) = pE`. -/
theorem jumpNum_sup_zmultiples {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) {w : G} (hwsoc : p • w = 0) (γ : Ordinal.{0}) :
    jumpNum p (E ⊔ AddSubgroup.zmultiples w) γ = jumpNum p E γ := by
  unfold jumpNum
  congr 1
  ext y
  simp only [mem_pImage]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨e, he, z, ⟨r, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hu
    exact ⟨e, he, by simp [smul_comm p r w, hwsoc]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, AddSubgroup.mem_sup_left he, rfl⟩

/-- Let `w ∈ P_β` be proper with respect to `E` in the sense that `w + E` misses `G_{β+1}`.
Adjoining `w` does not change the jump-space denominator `p(E ∩ G_γ)`. For `γ ≤ β` the
intersection grows only by multiples of `w`, which `p` kills; for `γ > β` an element `e + r w`
with `p ∤ r` is never in `G_γ`, since rescaling turns it into an element of `w + E`. -/
theorem jumpDen_sup_zmultiples {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) {w : G} {β : Ordinal.{0}}
    (hwsoc : p • w = 0) (hwβ : w ∈ ulmSubgroup p β (G := G))
    (hwprop : ∀ e ∈ E, w + e ∉ ulmSubgroup p (Order.succ β) (G := G))
    (γ : Ordinal.{0}) :
    jumpDen p (E ⊔ AddSubgroup.zmultiples w) γ = jumpDen p E γ := by
  apply le_antisymm
  · rintro y ⟨u, ⟨hu, huγ⟩, rfl⟩
    obtain ⟨e, he, z, ⟨r, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hu
    -- the `w` part is killed by `p`, so it suffices that `e` is high enough
    refine ⟨e, ⟨he, ?_⟩, by simp [smul_comm p r w, hwsoc]⟩
    by_cases hdvd : (p : ℤ) ∣ r
    · simpa [zsmul_eq_zero_of_dvd p hwsoc hdvd] using huγ
    by_cases hγ : γ ≤ β
    · simpa using (ulmSubgroup p γ).sub_mem huγ
        ((ulmSubgroup p γ).zsmul_mem (ulmSubgroup_antitone p hγ hwβ) r)
    obtain ⟨a, ha⟩ := exists_zsmul_zsmul_eq p hwsoc hdvd
    have := (ulmSubgroup p (Order.succ β)).zsmul_mem
      (ulmSubgroup_antitone p (Order.succ_le_of_lt (not_le.1 hγ)) huγ) a
    rw [zsmul_add, ha, add_comm] at this
    exact (hwprop _ (E.zsmul_mem he a) this).elim
  · rintro y ⟨u, ⟨hu, huγ⟩, rfl⟩
    exact ⟨u, ⟨AddSubgroup.mem_sup_left hu, huγ⟩, rfl⟩

/-- Adjoining an element `w ∈ P_β` with `w + E` disjoint from `G_{β+1}` leaves both the
numerator and the denominator of the jump space `S_γ(G, E)` unchanged, at every level `γ`. -/
theorem jumpSpace_unchanged_of_proper {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) {w : G} {β : Ordinal.{0}}
    (hwsoc : p • w = 0) (hwβ : w ∈ ulmSubgroup p β (G := G))
    (hwprop : ∀ e ∈ E, w + e ∉ ulmSubgroup p (Order.succ β) (G := G))
    (γ : Ordinal.{0}) :
    jumpNum p (E ⊔ AddSubgroup.zmultiples w) γ = jumpNum p E γ ∧
      jumpDen p (E ⊔ AddSubgroup.zmultiples w) γ = jumpDen p E γ :=
  ⟨jumpNum_sup_zmultiples p E hwsoc γ,
   jumpDen_sup_zmultiples p E hwsoc hwβ hwprop γ⟩

/-! ### Adjoining an improper element of order `p`

When the challenge `x` is not proper with respect to the domain `E`, one would like the source
jump space to become trivial after adjoining `x`, so that the jump maps become injective
(`jumpMap_injective_of_source_subsingleton`) and (I4) holds. -/

/-- The proposition that, for every subgroup `E ≤ G`, adjoining an improper element `x` of
order `p` kills the jump space `S_γ(G, E ⊔ ⟨x⟩)` at every level `γ` with `P_γ ⊆ E`. Here
`x ∈ P_β \ E` is improper when some `x + e` with `e ∈ E` lies in `G_{β+1}`, and two further
hypotheses are imposed: `P_γ ⊆ E` for every `γ > β`, and `dim S_{β+1}(G, E) ≤ 1`. This
proposition is stated for reference; it is neither proved nor used in the library.

Both extra hypotheses are needed. For `p = 2`, let `G = ℤ/2 ⊕ ℤ/2 ⊕ ℤ/8 ⊕ ℤ/8`, `β = 0`,
`x = (1,0,0,0)` and `E = ⟨(1,0,2,0), (0,1,0,2), (0,0,4,0), (0,0,0,4)⟩`: all hypotheses but the
last hold, `dim S_1(G, E) = 2` and `dim S_1(G, E ⊔ ⟨x⟩) = 1`. For `p = 2`, let
`G = ℤ/2 ⊕ ℤ/4 ⊕ ℤ/16`, `E = {0, (0,0,8), (1,0,4), (1,0,12)}`, `x = (1,2,0)` and `β = 0`: all
hypotheses but `P_1 ⊆ E` hold, and `dim S_2(G, E ⊔ ⟨x⟩) = 1`.

This proposition would not give `OneLineSurvival` either: in the counterexample to the latter,
the obstruction is the jump map of the given stage at a level where the response lowers the
target room to zero. -/
def ImproperChallengeCollapses (G : Type u) [AddCommGroup G] : Prop :=
  ∀ (E : AddSubgroup G) (x : G) (β : Ordinal.{0}),
    p • x = 0 →
    x ∈ ulmSubgroup p β (G := G) →
    x ∉ E →
    (∃ e ∈ E, x + e ∈ ulmSubgroup p (Order.succ β) (G := G)) →   -- `x` is improper
    (∀ γ : Ordinal.{0}, β < γ → pSocleAt p γ (G := G) ≤ E) →      -- `P_γ ⊆ E` for `γ > β`
    Module.rank (ZMod p) (jumpSpace p E (Order.succ β)) ≤ 1 →     -- `dim S_{β+1} ≤ 1`
    ∀ γ : Ordinal.{0}, pSocleAt p γ (G := G) ≤ E →
      Subsingleton (jumpSpace p (E ⊔ AddSubgroup.zmultiples x) γ)

omit hp in
/-- Let `x ∈ G[p] \ E` and suppose `P_γ ⊆ E` for every `γ > β`. If `b ∈ E` and
`x + b ∈ G_{β+1}`, then `p b ≠ 0`: otherwise `x + b ∈ P_{β+1} ⊆ E`, so `x ∈ E`. Thus an element
of `E` witnessing that `x` is improper contributes to `pE`, and `x + b` is a root of `p b` of
height above `β`. -/
theorem improperness_witness_not_socle {G : Type u} [AddCommGroup G]
    (E : AddSubgroup G) {x : G} {β : Ordinal.{0}}
    (hxsoc : p • x = 0)
    (hxnot : x ∉ E)
    (htop : ∀ γ : Ordinal.{0}, β < γ → pSocleAt p γ (G := G) ≤ E)
    {b : G} (hb : b ∈ E)
    (hlift : x + b ∈ ulmSubgroup p (Order.succ β) (G := G)) :
    p • b ≠ 0 := by
  intro hbsoc
  have : x + b ∈ E := htop _ (Order.lt_succ β)
    ⟨show p • (x + b) = 0 by rw [smul_add, hxsoc, hbsoc, add_zero], hlift⟩
  exact hxnot (by simpa using E.sub_mem this hb)

end Survival
