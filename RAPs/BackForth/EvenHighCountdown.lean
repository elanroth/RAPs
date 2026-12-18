/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenToOdd
import RAPs.BackForth.ExactStageTransfer
import RAPs.BackForth.FiniteEmbedding

/-!
# The finite countdown in the even case

In the even case `γ = 2α + 2` of the main theorem, write `H` for the source group with tuple `b̄`
and `G` for the target group with tuple `ā`, and let `g : ⟨b̄⟩ → ⟨ā⟩` be the marked
isomorphism. To show that the even condition implies the back-and-forth relation, every finite
challenge subgroup `D ≥ ⟨b̄⟩` of `H` must embed in `G` by an extension `f` of `g` that preserves
heights below `ω * α` and, for `x ∈ D`, satisfies `h(x) ≥ min(h(f x), ω * α + ω)`: the height
condition that the odd condition at `2α + 1`, with `G` and `H` exchanged, puts on the inverse map.
This file builds that extension, one element of `D` at a time, as in Kaplansky's proof of Ulm's
theorem.

The extension cannot in general preserve heights up to `ω * α + ω`. Instead it counts down: a
stage with fuel `N` preserves heights below `ω * α + N` and sends every element of height at least
`ω * α + ω` to height at least `ω * α + N`. Since `D` is finite, there is an `M` such that every
element of `D` of height at least `ω * α + M` has height at least `ω * α + ω`
(`exists_finite_tail_cutoff`). To adjoin a Kaplansky-normalized element `x` (with `p x` already in
the domain and `x` proper):

* if `h(x) < ω * α + ω`, then `h(x) < ω * α + M`, and an image of the same height exists by the
  Kaplansky selection (`Context.select_low`);
* if `h(x) ≥ ω * α + ω`, the image is a root of the image of `p x` of height at least
  `ω * α + N`, chosen outside the old range, using that `P_{ω * α + N}(G)` is infinite; this costs
  one unit of fuel.

Starting with fuel `M + 3 + k |D|`, where `p^k` kills `D`, every element of `D` is adjoined before
the fuel drops below `M + 3`.

The same countdown covers both length cases of the even condition: when both lengths are below
`ω * α + ω`, the second branch never occurs.

## Main definitions

* `EvenHighCountdown.Context`: the data the countdown uses, supplied both by the even condition
  `AlgBFEvenCondData` and by its strengthening `AlgBFEvenStrongCondData`.
* `EvenHighCountdown.Stage`: a stage of the countdown with fuel `N`.

## Main statements

* `EvenHighCountdown.exists_finite_tail_cutoff`: for a finite `D ≤ H` and an ordinal `β`,
  `D ∩ H_{β + M} ⊆ H_{β + ω}` for some `M < ω`.
* `EvenHighCountdown.exists_high_target_outside_range`: the root used in the second branch.
* `EvenHighCountdown.Stage.extend_one`: one step of the countdown.
* `EvenHighCountdown.finite_countdown_within`: the embedding of a finite challenge subgroup.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954. Theorem 14 and its
  proof.
* E. J. Barker, *Back and forth relations for reduced abelian `p`-groups*, Ann. Pure Appl. Logic 75
  (1995), 223–249.
* R. Alvir, B. F. Csima and L. MacLean, *Scott complexity of reduced abelian `p`-groups*, Ann. Pure
  Appl. Logic 177 (2026), no. 7, 103727.
-/

noncomputable section

open Ordinal

universe u


variable (p : ℕ) [Fact p.Prime]

namespace EvenHighCountdown

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- The data used by the countdown: the marked isomorphism `g : ⟨b̄⟩ → ⟨ā⟩`, the length
condition, equality of Ulm invariants below `ω * α`, preservation of heights by `g` below
`ω * α + ω`, and a selection principle `select_low` for images of the same height.

Both the even condition and its strengthening supply this data; they differ only in how they
prove `select_low`. -/
structure Context
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Type u where
  /-- The marked isomorphism `⟨b̄⟩ → ⟨ā⟩`. -/
  iso : TupleIsoMap a b
  /-- The lengths are equal and below `ω * α + ω`, or both are at least `ω * α + ω`. -/
  lengths :
    ((ulmLength p (G := G) hG : Ordinal.{0}) =
        (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * α + ω) ∨
    (ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * α + ω ≤ (ulmLength p (G := H) hH : Ordinal.{0}))
  /-- The Ulm invariants of `G` and `H` agree below `ω * α`. -/
  ulm_below : ∀ β : Ordinal.{0}, β < ω * α →
    ulmInvariant p β (G := H) = ulmInvariant p β (G := G)
  /-- The marked isomorphism preserves heights below `ω * α + ω`. -/
  presBelowCap :
    IsHeightPresBelowOn p iso.equiv.toAddMonoidHom (ω * α + ω)
  /-- Selection of an image of the same height: if an injective map `φ` on a finite `S ≤ H`
  preserves heights below `θ ≤ ω * α + ω`, and `x` has height `γ` with `γ + 2 < θ`, `p x ∈ S`, `x`
  proper over `S` and `p x` of maximal height among proper representatives of `x + S`, then some
  `w ∈ G` of height `γ`, proper over the range of `φ`, has `p w = φ (p x)`. -/
  select_low : ∀ {S : AddSubgroup H},
    Set.Finite (S : Set H) →
    (φ : S →+ (⊤ : AddSubgroup G)) → Function.Injective φ →
    ∀ {θ γ : Ordinal.{0}},
    IsHeightPresBelowOn p φ θ →
    θ ≤ ω * α + ω →
    γ < θ →
    Order.succ γ < θ →
    Order.succ (Order.succ γ) < θ →
    ∀ {x : H}, (hpx : p • x ∈ S) →
    x ∈ ulmSubgroup p γ (G := H) →
    x ∉ ulmSubgroup p (Order.succ γ) (G := H) →
    IsProper p S x →
    (∀ y : H, y - x ∈ S → IsProper p S y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x)) →
    ∃ w : G,
      p • w = (φ ⟨p • x, hpx⟩ : G) ∧
      w ∈ ulmSubgroup p γ (G := G) ∧
      w ∉ ulmSubgroup p (Order.succ γ) (G := G) ∧
      IsProper p
        (AddMonoidHom.range ((⊤ : AddSubgroup G).subtype.comp φ)) w

namespace Context

/-- The countdown data from the strengthened even condition. Its Ulm invariants agree below
`ω * α + ω`, so `select_low` is Kaplansky's selection of an image of the same height. -/
noncomputable def ofStrong
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    Context p hG hH α a b where
  iso := C.iso
  lengths := C.lengths
  ulm_below := C.ulm_below
  presBelowCap := C.isHeightPresBelowOn_cap p hG hH
  select_low := by
    intro S hSfinite φ hφinj θ γ hpres hθcap hγ hγsucc hγsuccSucc x hpx
      hxγ hxSucc hxProper hpxMax
    exact FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow
      p hSfinite φ hφinj hpres hγ hγsucc hγsuccSucc
      (C.ulm_eq_belowCap p hG hH γ (hγ.trans_le hθcap))
      hpx hxγ hxSucc hxProper hpxMax

/-- The countdown data from the even condition. Below `ω * α`, `select_low` uses equality of Ulm
invariants. At a height `γ` in `[ω * α, ω * α + ω)` it uses Hill domination at `γ`, which passes
from the marked tuples to the current finite stage because both maps preserve heights below
`γ + 2`. -/
noncomputable def ofEvenData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b) :
    Context p hG hH α a b where
  iso := C.iso
  lengths := C.lengths
  ulm_below := C.ulm_below
  presBelowCap := C.isHeightPresBelowOn_cap p hG hH
  select_low := by
    intro S hSfinite φ hφinj θ γ hpres hθcap hγ hγsucc hγsuccSucc x hpx
      hxγ hxSucc hxProper hpxMax
    have hγcap : γ < ω * α + ω := hγ.trans_le hθcap
    have hγsuccCap : Order.succ γ < ω * α + ω := hγsucc.trans_le hθcap
    have hγsuccSuccCap : Order.succ (Order.succ γ) < ω * α + ω :=
      hγsuccSucc.trans_le hθcap
    by_cases hbelow : γ < ω * α
    · exact FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow
        p hSfinite φ hφinj hpres hγ hγsucc hγsuccSucc
        (C.ulm_below γ hbelow) hpx hxγ hxSucc hxProper hpxMax
    · let initial : UlmStageAt p (G := H) (H := G) γ :=
        { A := tupleSubgroup b
          B := tupleSubgroup a
          hAfinite := tupleSubgroup_finite p hH.primary b
          hBfinite := tupleSubgroup_finite p hG.primary a
          e := C.iso.equiv
          hφ_at := fun z ↦ C.isHeightPresBelowOn_cap p hG hH γ hγcap z
          hφ_succ := fun z ↦
            C.isHeightPresBelowOn_cap p hG hH (Order.succ γ) hγsuccCap z
          hφ_succSucc := fun z ↦
            C.isHeightPresBelowOn_cap p hG hH
              (Order.succ (Order.succ γ)) hγsuccSuccCap z }
      let current := FiniteEmbedding.ulmStageAtOfInjectiveMap
        p hSfinite φ hφinj hpres hγ hγsucc hγsuccSucc
      have hinitial : hillInvariant p initial.A γ ≤
          hillInvariant p initial.B γ := by
        simpa [initial] using
          C.window.hill_forward γ (le_of_not_gt hbelow) hγcap
      have hcurrent : hillInvariant p current.A γ ≤
          hillInvariant p current.B γ :=
        ExactStageTransfer.hillInvariant_le_of_initial
          p initial current hinitial
      exact FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow_of_hill
        p hSfinite φ hφinj hpres hγ hγsucc hγsuccSucc
        hcurrent
        hpx hxγ hxSucc hxProper hpxMax

end Context

/-- The strengthened even condition gives the countdown data (`Context.ofStrong`). -/
noncomputable instance instCoeEvenStrongCondDataContext
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H} :
    Coe (AlgBFEvenStrongCondData p hG hH alpha a b)
      (Context p hG hH alpha a b) where
  coe := Context.ofStrong p hG hH

/-- The even condition gives the countdown data (`Context.ofEvenData`). -/
noncomputable instance instCoeEvenCondDataContext
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H} :
    Coe (AlgBFEvenCondData p hG hH alpha a b)
      (Context p hG hH alpha a b) where
  coe := Context.ofEvenData p hG hH

/-- A stage of the countdown inside the challenge subgroup `D`, with fuel `N`: an injective
homomorphism from a finite subgroup of `D` containing `⟨b̄⟩` into `G`, extending the marked
isomorphism, that preserves heights below `ω * α + N` and sends elements of height at least
`ω * α + ω` to elements of height at least `ω * α + N`. Each extension step spends one unit of
fuel. -/
structure Stage
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ) : Type u where
  /-- The domain of the current map. -/
  source : AddSubgroup H
  source_le : source ≤ D
  source_finite : Set.Finite (source : Set H)
  /-- The current map into `G`. -/
  map : source →+ (⊤ : AddSubgroup G)
  map_injective : Function.Injective map
  /-- Heights are preserved below `ω * α + N`. -/
  presBelow : IsHeightPresBelowOn p map (ω * α + N)
  /-- Elements of height at least `ω * α + ω` go to height at least `ω * α + N`. -/
  cap_floor : ∀ x : source,
    (x : H) ∈ ulmSubgroup p (ω * α + ω) (G := H) →
      (map x : G) ∈ ulmSubgroup p (ω * α + N) (G := G)
  mark_le : tupleSubgroup b ≤ source
  /-- The map extends the marked isomorphism. -/
  mark : ∀ x : tupleSubgroup b,
    (map ⟨(x : H), mark_le x.property⟩ : G) =
      (C.iso.equiv x : G)

/-- The stage `t` extends the stage `s`: its domain contains that of `s` and its map agrees with
that of `s` there. The fuel of the two stages may differ. -/
structure Stage.Extends
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : Context p hG hH α a b}
    {D : AddSubgroup H} {N N' : ℕ}
    (s : Stage p hG hH C D N) (t : Stage p hG hH C D N') : Prop where
  source_le : s.source ≤ t.source
  map_eq : ∀ x : s.source,
    (t.map ⟨(x : H), source_le x.property⟩ : G) = (s.map x : G)

namespace Stage.Extends

/-- Every stage extends itself. -/
theorem refl
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : Context p hG hH α a b}
    {D : AddSubgroup H} {N : ℕ}
    (s : Stage p hG hH C D N) : Stage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- Extension of stages is transitive. -/
theorem trans
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : Context p hG hH α a b}
    {D : AddSubgroup H} {N₁ N₂ N₃ : ℕ}
    {s : Stage p hG hH C D N₁}
    {t : Stage p hG hH C D N₂}
    {u : Stage p hG hH C D N₃}
    (hst : Stage.Extends p s t) (htu : Stage.Extends p t u) :
    Stage.Extends p s u :=
  ⟨hst.source_le.trans htu.source_le, fun x ↦ (htu.map_eq ⟨x, _⟩).trans (hst.map_eq x)⟩

/-- Rewriting the fuel index along an equality gives an extension. -/
theorem cast
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : Context p hG hH α a b}
    {D : AddSubgroup H} {N N' : ℕ}
    (s : Stage p hG hH C D N) (h : N = N') :
    Stage.Extends p s (h ▸ s) := by
  subst N'
  exact refl p s

end Stage.Extends

/-- The initial stage: the marked isomorphism on `⟨b̄⟩`, with any fuel `N`. -/
noncomputable def Stage.initial
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (hmarkD : tupleSubgroup b ≤ D)
    (N : ℕ) (hNcap : ω * α + N < ω * α + ω) :
    Stage p hG hH C D N := by
  let raw : tupleSubgroup b →+ G :=
    (tupleSubgroup a).subtype.comp C.iso.equiv.toAddMonoidHom
  let f : tupleSubgroup b →+ (⊤ : AddSubgroup G) :=
    raw.codRestrict ⊤ (fun _ ↦ by simp)
  refine
    { source := tupleSubgroup b
      source_le := hmarkD
      source_finite := tupleSubgroup_finite p hH.primary b
      map := f
      map_injective := ?_
      presBelow := ?_
      cap_floor := ?_
      mark_le := le_rfl
      mark := ?_ }
  · exact fun x y hxy ↦ C.iso.equiv.injective
      (Subtype.ext (congrArg (fun z : (⊤ : AddSubgroup G) ↦ (z : G)) hxy))
  · intro β hβ x
    simpa [f, raw] using C.presBelowCap β (hβ.trans hNcap) x
  · intro x hxcap
    simpa [f, raw] using
      (C.presBelowCap _ hNcap x).mp (ulmSubgroup_antitone p hNcap.le hxcap)
  · exact fun _ ↦ rfl

omit [Fact p.Prime] in
/-- For a finite subgroup `D` of `H` and an ordinal `β`, there is `M < ω` such that every element
of `D` of height at least `β + M` has height at least `β + ω`. -/
theorem exists_finite_tail_cutoff
    (D : AddSubgroup H) (hD : Set.Finite (D : Set H))
    (base : Ordinal.{0}) :
    ∃ M : ℕ,
      D ⊓ ulmSubgroup p (base + M) (G := H) ≤
        ulmSubgroup p (base + ω) (G := H) := by
  classical
  let : Finite D := hD.to_subtype
  let : Fintype D := Fintype.ofFinite D
  have hlim : Order.IsSuccLimit (base + ω) :=
    Ordinal.isSuccLimit_add base Ordinal.isSuccLimit_omega0
  have hwitness : ∀ x : D,
      (x : H) ∉ ulmSubgroup p (base + ω) (G := H) →
        ∃ n : ℕ, (x : H) ∉ ulmSubgroup p (base + n) (G := H) := by
    intro x hxcap
    rw [mem_ulmSubgroup_limit_iff (p := p) (G := H) hlim] at hxcap
    push Not at hxcap
    obtain ⟨β, hβcap, hxβ⟩ := hxcap
    obtain ⟨n, hβn⟩ :=
      Ordinal.lt_iSup_iff.mp (by simpa using hβcap : β < ⨆ n : ℕ, base + n)
    exact ⟨n, fun hxn ↦ hxβ (ulmSubgroup_antitone p hβn.le hxn)⟩
  let reach : D → ℕ := fun x ↦
    if hx : (x : H) ∈ ulmSubgroup p (base + ω) (G := H) then 0
    else Classical.choose (hwitness x hx)
  refine ⟨∑ x : D, reach x, fun x hx ↦ ?_⟩
  let xD : D := ⟨x, hx.1⟩
  by_contra hxcap
  have hxreach : (x : H) ∉ ulmSubgroup p (base + reach xD) (G := H) := by
    dsimp only [reach]
    rw [dite_eq_right hxcap]
    exact Classical.choose_spec (hwitness xD hxcap)
  have hle : reach xD ≤ ∑ x : D, reach x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ xD)
  exact hxreach
    (ulmSubgroup_antitone p ((add_le_add_iff_left base).2 (by exact_mod_cast hle)) hx.2)

/-- If `G` has length at least `ω * α + ω` and `y ∈ G_{ω * α + N + 1}`, then for every finite
subgroup `R` of `G` (here the range of `φ`) some root `w` of `y` (`p w = y`) has height at least
`ω * α + N` and lies outside `R`.

Take any root `w₁` of `y` in `G_{ω * α + N}`; since `P_{ω * α + N}(G)` is infinite, it has an
element `w₂` outside the finite group `R + ⟨w₁⟩`, and `w = w₁ + w₂` works. -/
theorem exists_high_target_outside_range
    (hG : IsReducedPGroup p G)
    {α : Ordinal.{0}} {N : ℕ}
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    {S : AddSubgroup H} (hSfinite : Set.Finite (S : Set H))
    (φ : S →+ (⊤ : AddSubgroup G))
    (y : G)
    (hy : y ∈ ulmSubgroup p (ω * α + (N + 1)) (G := G)) :
    ∃ w : G,
      p • w = y ∧
      w ∈ ulmSubgroup p (ω * α + N) (G := G) ∧
      w ∉ AddMonoidHom.range ((⊤ : AddSubgroup G).subtype.comp φ) := by
  classical
  let raw : S →+ G := (⊤ : AddSubgroup G).subtype.comp φ
  let R : AddSubgroup G := AddMonoidHom.range raw
  have hySucc : y ∈
      ulmSubgroup p (Order.succ (ω * α + N)) (G := G) := by
    simpa [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      ← add_assoc] using hy
  rw [mem_ulmSubgroup_succ_iff] at hySucc
  obtain ⟨w₁, hw₁, hpw₁⟩ := hySucc
  have hPinf : Set.Infinite (pSocleAt p (ω * α + N) (G := G) : Set G) :=
    AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow p hG hlong le_self_add
      ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 N))
  have hRfinite : Set.Finite (R : Set G) := by
    let : Finite S := hSfinite.to_subtype
    exact Set.finite_range raw
  obtain ⟨w₂, hw₂P, hw₂out⟩ :=
    (hPinf.sdiff (adjoinElem_finite (p := p) hG.primary hRfinite w₁)).nonempty
  obtain ⟨hpw₂, hw₂⟩ := (mem_pSocleAt p _ w₂).1 hw₂P
  refine ⟨w₁ + w₂, by simp [smul_add, hpw₁, hpw₂], add_mem hw₁ hw₂,
    fun hwR ↦ hw₂out ?_⟩
  simpa using sub_mem (le_adjoinElem R w₁ hwR) (mem_adjoinElem_right R w₁)

/-- A one-generator extension of the map of a stage, with the stage properties at fuel `N`, is a
stage extending it. -/
private theorem Stage.exists_adjoin
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : Context p hG hH α a b} {D : AddSubgroup H} {N N' : ℕ}
    (s : Stage p hG hH C D N') {x : H} (hxD : x ∈ D)
    (φ' : adjoinElem s.source x →+ (⊤ : AddSubgroup G))
    (hφS : ∀ y : s.source,
      (φ' ⟨y, le_adjoinElem s.source x y.property⟩ : G) = (s.map y : G))
    (hinj : Function.Injective φ') (hpres : IsHeightPresBelowOn p φ' (ω * α + N))
    (hcap : ∀ z : adjoinElem s.source x, (z : H) ∈ ulmSubgroup p (ω * α + ω) (G := H) →
      (φ' z : G) ∈ ulmSubgroup p (ω * α + N) (G := G)) :
    ∃ t : Stage p hG hH C D N, Stage.Extends p s t ∧ x ∈ t.source :=
  ⟨{ source := adjoinElem s.source x
     source_le := sup_le s.source_le
       ((AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hxD))
     source_finite := adjoinElem_finite (p := p) hH.primary s.source_finite x
     map := φ'
     map_injective := hinj
     presBelow := hpres
     cap_floor := hcap
     mark_le := s.mark_le.trans (le_adjoinElem s.source x)
     mark := fun z ↦ (hφS ⟨z, s.mark_le z.property⟩).trans (s.mark z) },
    ⟨le_adjoinElem s.source x, hφS⟩, mem_adjoinElem_right s.source x⟩

/-- The first branch of a countdown step. Let `x ∈ D` be outside the domain `S` of the stage, with
`p x ∈ S`, `x` proper over `S` and `p x` of maximal height among proper representatives of
`x + S`. If
`h(x) < ω * α + ω`, then `h(x) < ω * α + M` by the choice of `M`, and `x` is sent to an image of
the same height given by `Context.select_low`. -/
theorem Stage.extend_low
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (M N : ℕ)
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := H) ≤
      ulmSubgroup p (ω * α + ω) (G := H))
    (hMN : M + 3 ≤ N)
    (s : Stage p hG hH C D (N + 1))
    {x : H} (hxD : x ∈ D) (hx : x ∉ s.source)
    (hxcap : x ∉ ulmSubgroup p (ω * α + ω) (G := H))
    (hpx : p • x ∈ s.source)
    (hxProper : IsProper p s.source x)
    (hpxMax : ∀ y : H, y - x ∈ s.source → IsProper p s.source y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x)) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ x ∈ t.source := by
  -- Step 1: `x` has an exact height `γ < ω * α + M`.
  obtain ⟨γ, hxγ, hxSucc⟩ :=
    exists_ulmHeight_eq_of_ne_zero (p := p) hH fun h : x = 0 ↦ hx (h ▸ zero_mem _)
  have hγM : γ < ω * α + M :=
    lt_of_not_ge fun h ↦ hxcap (hstab ⟨hxD, ulmSubgroup_antitone p h hxγ⟩)
  have hMold : ω * α + M < ω * α + (N + 1) :=
    (add_lt_add_iff_left _).2 (by exact_mod_cast (by omega : M < N + 1))
  have hsuccγM : Order.succ γ ≤ ω * α + M := Order.succ_le_iff.mpr hγM
  have hsuccγold : Order.succ γ < ω * α + (N + 1) := hsuccγM.trans_lt hMold
  have hsuccMold : Order.succ (ω * α + M) < ω * α + (N + 1) := by
    rw [Order.succ_eq_add_one, add_assoc]
    exact (add_lt_add_iff_left _).2 (by exact_mod_cast (by omega : M + 1 < N + 1))
  -- Step 2: choose an image `w` of height `γ`, proper over the old range, and extend the map.
  obtain ⟨w, hpw, hwγ, hwSucc, hwProper⟩ :=
    C.select_low s.source_finite s.map s.map_injective s.presBelow
      ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 (N + 1))).le (hγM.trans hMold)
      hsuccγold ((Order.succ_le_succ hsuccγM).trans_lt hsuccMold) hpx hxγ hxSucc hxProper
      hpxMax
  obtain ⟨φ', hφS, -, hφpresOld⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightPresBelow
      p s.map s.presBelow hx hpx hpw hxγ hxSucc hwγ hwSucc hxProper hwProper
  have hnewOld : ω * α + N < ω * α + (N + 1) := (add_lt_add_iff_left _).2 (lt_add_one _)
  refine Stage.exists_adjoin p s hxD φ' hφS
    (FiniteEmbedding.socle_extend_build_map_injective_of_heightPresBelow
      p s.map s.map_injective hxγ hxSucc hxProper hpx φ' hφS hφpresOld hsuccγold)
    (fun β hβ ↦ hφpresOld β (hβ.trans hnewOld)) fun z hzcap ↦ ?_
  -- Step 3: the new map still sends height `≥ ω * α + ω` to height `≥ ω * α + N`. Write
  -- `z = y + k x`. If `p ∣ k` then `z` lies in the old domain; otherwise `x` proper gives
  -- `h(z) ≤ γ < ω * α + ω`.
  obtain ⟨y, hy, k, hrepr⟩ := (mem_adjoinElem_iff (A := s.source) (g := x)).mp z.property
  by_cases hk : (p : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hk
    let y' : s.source :=
      ⟨y + q • (p • x), s.source.add_mem hy (s.source.zsmul_mem hpx q)⟩
    have hzold : (z : H) = (y' : H) := by
      rw [← hrepr]
      change y + ((p : ℤ) * q) • x = y + q • (p • x)
      simp [mul_zsmul, Int.mul_comm]
    rw [show z = ⟨(y' : H), le_adjoinElem s.source x y'.property⟩ from Subtype.ext hzold,
      hφS y']
    exact ulmSubgroup_antitone p hnewOld.le (s.cap_floor y' (by rwa [← hzold]))
  · have hMcap : ω * α + M < ω * α + ω :=
      (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 M)
    refine absurd (ulmSubgroup_antitone p (hsuccγM.trans hMcap.le) hzcap) ?_
    rw [← hrepr]
    exact not_mem_succ_add_zsmul_of_proper p hxγ hxSucc hxProper hpx ⟨y, hy⟩ k hk

/-- The second branch of a countdown step. If `x ∈ D` is outside the domain, `p x` is in it and
`h(x) ≥ ω * α + ω`, then `x` is sent to a root of the image of `p x` of height at least
`ω * α + N` outside the old range (`exists_high_target_outside_range`). The extension is injective
because the image is outside the old range. -/
theorem Stage.extend_high
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1))
    {x : H} (hxD : x ∈ D) (hx : x ∉ s.source)
    (hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := H))
    (hpx : p • x ∈ s.source) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ x ∈ t.source := by
  have hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}) := by
    rcases C.lengths with hshort | hlong
    · have hHlen : (ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω :=
        hshort.1 ▸ hshort.2
      refine absurd ?_ fun h : x = 0 ↦ hx (h ▸ zero_mem _)
      simpa [ulmLength.at_ulmLength (p := p) (hred := hH)] using
        ulmSubgroup_antitone p hHlen.le hxcap
    · exact hlong.1
  obtain ⟨w, hpw, hwN, hwout⟩ :=
    exists_high_target_outside_range p hG hlong s.source_finite s.map _
      (s.cap_floor ⟨p • x, hpx⟩ (nsmul_mem hxcap p))
  have hnewOld : ω * α + N < ω * α + (N + 1) := (add_lt_add_iff_left _).2 (lt_add_one _)
  obtain ⟨φ', hφS, hφx, hφpres⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightPresBelow_of_mem
      p s.map (fun β hβ ↦ s.presBelow β (hβ.trans hnewOld)) hx hpx hpw
      (ulmSubgroup_antitone p
        ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 N)).le hxcap) hwN
  refine Stage.exists_adjoin p s hxD φ' hφS
    (FiniteEmbedding.socle_extend_build_map_injective_of_not_mem_range
      p s.map s.map_injective hpx hpw hwout φ' hφS hφx) hφpres fun z hzcap ↦ ?_
  obtain ⟨y, hyS, k, hrepr⟩ := (mem_adjoinElem_iff (A := s.source) (g := x)).mp z.property
  have hycap : y ∈ ulmSubgroup p (ω * α + ω) (G := H) := by
    simpa [← hrepr] using sub_mem hzcap (zsmul_mem hxcap k)
  have hzrepr : z = ⟨y, le_adjoinElem s.source x hyS⟩ +
      k • ⟨x, mem_adjoinElem_right s.source x⟩ := Subtype.ext (by simpa using hrepr.symm)
  rw [hzrepr, map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    hφS ⟨y, hyS⟩, hφx]
  exact add_mem (ulmSubgroup_antitone p hnewOld.le (s.cap_floor ⟨y, hyS⟩ hycap))
    (zsmul_mem hwN k)

/-- The same map, as a stage with one unit of fuel less. -/
noncomputable def Stage.lower
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1)) :
    Stage p hG hH C D N := by
  have hnewOld : ω * α + N < ω * α + (N + 1) := (add_lt_add_iff_left _).2 (lt_add_one _)
  exact
    { source := s.source
      source_le := s.source_le
      source_finite := s.source_finite
      map := s.map
      map_injective := s.map_injective
      presBelow := fun β hβ ↦ s.presBelow β (hβ.trans hnewOld)
      cap_floor := fun x hx ↦
        ulmSubgroup_antitone p (le_of_lt hnewOld) (s.cap_floor x hx)
      mark_le := s.mark_le
      mark := s.mark }

/-- **One step of the countdown.** If `g ∈ D` and `p g` lies in the domain `S` of a stage with
fuel `N + 1`, then there is an extending stage with fuel `N` whose domain contains `g`. Replace
`g` by a Kaplansky-normalized representative `x` of `g + S`, then take the first or second branch
according as `h(x) < ω * α + ω` or not. -/
theorem Stage.extend_one
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (M N : ℕ)
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := H) ≤
      ulmSubgroup p (ω * α + ω) (G := H))
    (hMN : M + 3 ≤ N)
    (s : Stage p hG hH C D (N + 1)) (g : D)
    (hpg : p • (g : H) ∈ s.source) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ (g : H) ∈ t.source := by
  by_cases hg : (g : H) ∈ s.source
  · exact ⟨s.lower p hG hH C D N, ⟨le_rfl, fun _ ↦ rfl⟩, hg⟩
  obtain ⟨x, hxg, hxProper, hpxMax⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite (g : H)
  have hxD : x ∈ D := by simpa using D.add_mem g.property (s.source_le hxg)
  have hx : x ∉ s.source := fun hxS ↦ hg (by simpa using s.source.sub_mem hxS hxg)
  have hpx : p • x ∈ s.source := by
    simpa [smul_sub] using s.source.add_mem hpg (s.source.nsmul_mem hxg p)
  have finish : ∀ (t : Stage p hG hH C D N),
      Stage.Extends p s t → x ∈ t.source →
      ∃ u : Stage p hG hH C D N,
        Stage.Extends p s u ∧ (g : H) ∈ u.source := fun t hst hxt ↦
    ⟨t, hst, by simpa using t.source.sub_mem hxt (hst.source_le hxg)⟩
  by_cases hxcap : x ∈ ulmSubgroup p (ω * α + ω) (G := H)
  · obtain ⟨t, hst, hxt⟩ := s.extend_high p hG hH C D N hxD hx hxcap hpx
    exact finish t hst hxt
  · obtain ⟨t, hst, hxt⟩ := s.extend_low p hG hH C D M N hstab hMN hxD hx hxcap hpx
      hxProper fun y hyx ↦ hpxMax y (by simpa using s.source.add_mem hyx hxg)
    exact finish t hst hxt

/-- If `p^k g` lies in the domain of a stage with fuel `N + k`, then `k` countdown steps, adjoining
`p^{k-1} g, …, p g, g` in turn, give an extending stage with fuel `N` whose domain contains `g`. -/
theorem Stage.extend_pow_to_mem
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (M N : ℕ)
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := H) ≤
      ulmSubgroup p (ω * α + ω) (G := H))
    (hMN : M + 3 ≤ N) (k : ℕ)
    (s : Stage p hG hH C D (N + k)) (g : D)
    (hpow : p ^ k • (g : H) ∈ s.source) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ (g : H) ∈ t.source := by
  induction k with
  | zero => exact ⟨s, Stage.Extends.refl p s, by simpa using hpow⟩
  | succ k ih =>
      let y : D :=
        ⟨p ^ k • (g : H), D.nsmul_mem g.property (p ^ k)⟩
      have hpy : p • (y : H) ∈ s.source := by
        simpa [y, pow_succ', mul_smul] using hpow
      let s' : Stage p hG hH C D ((N + k) + 1) := by
        simpa only [Nat.add_succ] using s
      obtain ⟨t₁, hst₁, hy₁⟩ :=
        s'.extend_one p hG hH C D M (N + k) hstab (hMN.trans (Nat.le_add_right N k)) y
          (by simpa [s'] using hpy)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      have hst₁' : Stage.Extends p s t₁ := by simpa [s', Nat.add_assoc] using hst₁
      exact ⟨t₂, hst₁'.trans p ht₁t₂, hg₂⟩

/-- If `p^k` kills `D`, then from a stage with fuel `N + k · |l|` the elements of a list `l` of
elements of `D` can be adjoined in turn, giving an extending stage with fuel `N` whose domain
contains all of them. Every step is taken with fuel at least `M + 3`, as the first branch
requires. -/
theorem Stage.extend_list
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (M N k : ℕ)
    (hstab : D ⊓ ulmSubgroup p (ω * α + M) (G := H) ≤
      ulmSubgroup p (ω * α + ω) (G := H))
    (hMN : M + 3 ≤ N)
    (hkill : ∀ g : D, p ^ k • (g : H) = 0)
    (l : List D) (s : Stage p hG hH C D (N + k * l.length)) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ ∀ g ∈ l, (g : H) ∈ t.source := by
  induction l with
  | nil =>
      exact ⟨s, Stage.Extends.refl p s, by simp⟩
  | cons g l ih =>
      have hsFuel : N + k * (g :: l).length =
          (N + k * l.length) + k := by simp [Nat.mul_add, Nat.add_assoc]
      let s' : Stage p hG hH C D ((N + k * l.length) + k) := hsFuel ▸ s
      have hss' : Stage.Extends p s s' :=
        Stage.Extends.cast p s hsFuel
      obtain ⟨t₁, hst₁, hg₁⟩ :=
        s'.extend_pow_to_mem p hG hH C D M (N + k * l.length)
          hstab (hMN.trans (Nat.le_add_right N (k * l.length))) k g
          (by simp [hkill g])
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      refine ⟨t₂, (hss'.trans p hst₁).trans p ht₁t₂, fun z hz ↦ ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [ht₁t₂.source_le hg₁, hlt₂ z hz]

/-- **The even countdown.** Every finite subgroup `D` of `H` containing `⟨b̄⟩` embeds in `G` by
an injective homomorphism `f` extending the marked isomorphism such that `f` preserves heights
below `ω * α` (and below `ω * α + ω` when `H` has length less than `ω * α + ω`), and
`h(x) ≥ min(h(f x), ω * α + ω)` for every `x ∈ D`. -/
theorem finite_countdown_within
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : Context p hG hH α a b)
    (D : AddSubgroup H) (hD : Set.Finite (D : Set H))
    (hmarkD : tupleSubgroup b ≤ D) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      ((ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω →
        IsHeightPresBelowOn p f (ω * α + ω)) ∧
      (∀ x : D,
        min (ulmHeight p (f x : G))
            ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (x : H)) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hmarkD x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  classical
  -- Step 1: choose the cutoff `M`, an exponent `k` with `p^k D = 0`, and the initial fuel.
  obtain ⟨M, hstab⟩ := exists_finite_tail_cutoff p D hD (ω * α)
  let : Fintype D := hD.fintype
  obtain ⟨k, hkill⟩ := finite_primary_bounded_exponent p (K := D)
    fun x ↦ (hH.primary (x : H)).imp fun _ hk ↦ Subtype.ext hk
  let l : List D := Finset.univ.toList
  let fuel : ℕ := M + 3 + k * l.length
  let s₀ : Stage p hG hH C D fuel := Stage.initial p hG hH C D hmarkD fuel
    ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 fuel))
  -- Step 2: adjoin every element of `D`, ending with fuel `M + 3`.
  obtain ⟨t, hs₀t, hall⟩ :=
    s₀.extend_list p hG hH C D M (M + 3) k hstab le_rfl
      (fun g ↦ congrArg Subtype.val (hkill g)) l
  let ι : D →+ t.source := AddSubgroup.inclusion fun x hx ↦ hall ⟨x, hx⟩ (by simp [l])
  let f : D →+ (⊤ : AddSubgroup G) := t.map.comp ι
  have hMfinal : ω * α + M < ω * α + ((M + 3 : ℕ) : Ordinal.{0}) :=
    (add_lt_add_iff_left _).2 (by exact_mod_cast (by omega : M < M + 3))
  -- Step 3: elements of height below `ω * α + ω` keep their height, since it is below
  -- `ω * α + M`; this gives the height conditions.
  have hexact : ∀ x : D,
      (x : H) ∉ ulmSubgroup p (ω * α + ω) (G := H) →
        ulmHeight p (f x : G) = ulmHeight p (x : H) := by
    intro x hxcap
    obtain ⟨γ, hxγ, hxSucc⟩ :=
      exists_ulmHeight_eq_of_ne_zero (p := p) hH fun h : (x : H) = 0 ↦ hxcap (h ▸ zero_mem _)
    have hγM : γ < ω * α + M :=
      lt_of_not_ge fun h ↦ hxcap (hstab ⟨x.property, ulmSubgroup_antitone p h hxγ⟩)
    rw [ulmHeight_eq_of_mem_not_mem_succ p (x : H) γ hxγ hxSucc]
    exact ulmHeight_eq_of_mem_not_mem_succ p (f x : G) γ
      ((t.presBelow γ (hγM.trans hMfinal) (ι x)).mp hxγ) fun hf ↦ hxSucc
        ((t.presBelow _ ((Order.succ_le_iff.mpr hγM).trans_lt hMfinal) (ι x)).mpr hf)
  refine ⟨f, t.map_injective.comp (AddSubgroup.inclusion_injective _),
    fun β hβ x ↦ t.presBelow β (hβ.trans (le_self_add.trans_lt hMfinal)) (ι x),
    fun hlen β _ x ↦ ?_, fun x ↦ ?_, fun x ↦ (hs₀t.map_eq x).trans (s₀.mark x)⟩
  · by_cases hx0 : (x : H) = 0
    · obtain rfl : x = 0 := Subtype.ext hx0
      simp
    rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight, hexact x
      fun hxcap ↦ hx0 (by simpa [ulmLength.at_ulmLength (p := p) (hred := hH)] using
        ulmSubgroup_antitone p hlen.le hxcap)]
  · by_cases hxcap : (x : H) ∈ ulmSubgroup p (ω * α + ω) (G := H)
    · exact (min_le_right _ _).trans ((mem_ulmSubgroup_iff_le_ulmHeight p _ _).mp hxcap)
    · exact (min_le_left _ _).trans (hexact x hxcap).le

end EvenHighCountdown
