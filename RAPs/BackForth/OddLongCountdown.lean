/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenToOdd
import RAPs.BackForth.FiniteEmbedding

/-!
# The finite countdown in the odd long case

In the odd case `γ = 2α + 1` of the main theorem, write `H` for the source group with tuple `b̄`
and `G` for the target group with tuple `ā`, and let `g : ⟨b̄⟩ → ⟨ā⟩` be the marked
isomorphism. To show that the odd condition implies the back-and-forth relation, every finite
challenge subgroup `D ≥ ⟨b̄⟩` of `H` must embed in `G` by an extension of `g` that preserves
heights below `ω * α`. This file does this in the odd long case, where `G` has length at least
`ω * α + ω`, one element of `D` at a time, as in Kaplansky's proof of Ulm's theorem.

The odd condition says only that `g` does not lower heights up to `ω * α + ω`, so the target
cannot in general follow the source heights above `ω * α`. The extension counts down instead: a
stage with fuel `N` preserves heights below `ω * α` and does not lower heights up to
`ω * α + N`. To adjoin a Kaplansky-normalized element `x` of height `ρ` (with `p x` already in the
domain and `x` proper):

* if `ρ < ω * α`, the image has height `ρ`, by Kaplansky's selection using equality of the Ulm
  invariants below `ω * α`;
* if `ρ ≥ ω * α`, the image is a root of the image of `p x` of height at least
  `min(ρ, ω * α + N)`, chosen outside the old range, using that `P_β(G)` is infinite for
  `ω * α ≤ β < ω * α + ω`; this costs one unit of fuel.

Starting with fuel `k |D|`, where `p^k` kills `D`, every element of `D` is adjoined, and the
final map preserves heights below `ω * α` and does not lower them at `ω * α`.

## Main definitions

* `AlgebraicBFConditions.OddLongCountdown.Stage`: a stage of the countdown with fuel `N`.

## Main statements

* `AlgebraicBFConditions.OddLongCountdown.exists_target_root_outside_range`: the root used in the
  second branch.
* `AlgebraicBFConditions.OddLongCountdown.Stage.extend_one`: one step of the countdown.
* `AlgebraicBFConditions.OddLongCountdown.finite_countdown_within`: the embedding of a finite
  challenge subgroup.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954. Theorem 14 and its
  proof.
* E. J. Barker, *Back and forth relations for reduced abelian `p`-groups*, Ann. Pure Appl. Logic 75
  (1995), 223–249.
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]

namespace AlgebraicBFConditions.OddLongCountdown

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- A stage of the countdown inside the challenge subgroup `D`, with fuel `N`: an injective
homomorphism from a finite subgroup of `D` containing `⟨b̄⟩` into `G`, extending the marked
isomorphism, that preserves heights below `ω * α` and maps `H_β` into `G_β` for every
`β ≤ ω * α + N`. -/
structure Stage
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ) : Type u where
  /-- The domain of the current map. -/
  source : AddSubgroup H
  source_le : source ≤ D
  source_finite : Set.Finite (source : Set H)
  /-- The current map into `G`. -/
  map : source →+ (⊤ : AddSubgroup G)
  map_injective : Function.Injective map
  /-- Heights are preserved below `ω * α`. -/
  presBelow : IsHeightPresBelowOn p map (ω * α)
  /-- Heights are not lowered up to `ω * α + N`. -/
  floorThrough : ∀ β : Ordinal.{0}, β ≤ ω * α + N →
    IsHeightFloorAt p map β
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
    {C : AlgBFOddCondData p hG hH α a b}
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
    {C : AlgBFOddCondData p hG hH α a b}
    {D : AddSubgroup H} {N : ℕ}
    (s : Stage p hG hH C D N) : Stage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- Extension of stages is transitive. -/
theorem trans
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : AlgBFOddCondData p hG hH α a b}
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
    {C : AlgBFOddCondData p hG hH α a b}
    {D : AddSubgroup H} {N N' : ℕ}
    (s : Stage p hG hH C D N) (h : N = N') :
    Stage.Extends p s (h ▸ s) := by
  subst h
  exact refl p s

end Stage.Extends

/-- The initial stage: the marked isomorphism on `⟨b̄⟩`, with any fuel `N`. -/
noncomputable def Stage.initial
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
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
      floorThrough := ?_
      mark_le := le_rfl
      mark := ?_ }
  · intro x y hxy
    apply C.iso.equiv.injective
    apply Subtype.ext
    exact congrArg (fun z : (⊤ : AddSubgroup G) ↦ (z : G)) hxy
  · intro β hβ x
    simpa [f, raw] using
      (heightPresBelowOn_of_heights p C.iso C.heights β hβ x)
  · intro β hβ x hx
    have hβcap : β ≤ ω * α + ω := hβ.trans (le_of_lt hNcap)
    simpa [f, raw] using
      (heightFloorAt_of_heights p C.iso C.heights β hβcap x hx)
  · intro x
    rfl

/-- The same map, as a stage with one unit of fuel less. -/
noncomputable def Stage.lower
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1)) :
    Stage p hG hH C D N := by
  have hnewOld : ω * α + N < ω * α + (N + 1) := by
    rw [add_lt_add_iff_left]
    exact_mod_cast Nat.lt_succ_self N
  exact
    { source := s.source
      source_le := s.source_le
      source_finite := s.source_finite
      map := s.map
      map_injective := s.map_injective
      presBelow := s.presBelow
      floorThrough := fun β hβ ↦ s.floorThrough β (hβ.trans (le_of_lt hnewOld))
      mark_le := s.mark_le
      mark := s.mark }

/-- If `G` has length at least `ω * α + ω`, `ω * α ≤ ρ < ω * α + ω` and `y ∈ G_{ρ+1}`, then for
every finite subgroup `R` of `G` (here the range of `φ`) some root `w` of `y` (`p w = y`) has
height at least `ρ` and lies outside `R`.

Take any root `w₁` of `y` in `G_ρ`; since `P_ρ(G)` is infinite, it has an element `w₂` outside the
finite group `R + ⟨w₁⟩`, and `w = w₁ + w₂` works. -/
theorem exists_target_root_outside_range
    (hG : IsReducedPGroup p G)
    {α ρ : Ordinal.{0}}
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (hbase : ω * α ≤ ρ) (hcap : ρ < ω * α + ω)
    {S : AddSubgroup H} (hSfinite : Set.Finite (S : Set H))
    (φ : S →+ (⊤ : AddSubgroup G))
    (y : G) (hy : y ∈ ulmSubgroup p (Order.succ ρ) (G := G)) :
    ∃ w : G,
      p • w = y ∧ w ∈ ulmSubgroup p ρ (G := G) ∧
      w ∉ AddMonoidHom.range ((⊤ : AddSubgroup G).subtype.comp φ) := by
  classical
  let raw : S →+ G := (⊤ : AddSubgroup G).subtype.comp φ
  let R : AddSubgroup G := AddMonoidHom.range raw
  obtain ⟨w₁, hw₁, hpw₁⟩ := (mem_ulmSubgroup_succ_iff p ρ y).1 hy
  have hPinf : Set.Infinite (pSocleAt p ρ (G := G) : Set G) :=
    AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow
      p hG hlong hbase hcap
  have hRfinite : Set.Finite (R : Set G) := by
    let : Finite S := hSfinite.to_subtype
    exact Set.finite_range raw
  obtain ⟨w₂, hw₂P, hw₂out⟩ :=
    (hPinf.sdiff (adjoinElem_finite (p := p) hG.primary hRfinite w₁)).nonempty
  obtain ⟨hpw₂, hw₂⟩ := (mem_pSocleAt p _ w₂).1 hw₂P
  refine ⟨w₁ + w₂, by simp [smul_add, hpw₁, hpw₂], add_mem hw₁ hw₂,
    fun hwR ↦ hw₂out ?_⟩
  simpa using (adjoinElem R w₁).sub_mem (le_adjoinElem R w₁ hwR) (mem_adjoinElem_right R w₁)

private theorem map_adjoin_repr
    {S : AddSubgroup H} (φ : S →+ (⊤ : AddSubgroup G)) {x : H} {w : G}
    (φ' : adjoinElem S x →+ (⊤ : AddSubgroup G))
    (hφS : ∀ z : S,
      (φ' ⟨(z : H), le_adjoinElem S x z.property⟩ : G) = (φ z : G))
    (hφx : (φ' ⟨x, mem_adjoinElem_right S x⟩ : G) = w)
    (z : adjoinElem S x) {a : H} (ha : a ∈ S) {k : ℤ} (hrepr : a + k • x = z) :
    (φ' z : G) = (φ ⟨a, ha⟩ : G) + k • w := by
  obtain rfl : z = ⟨a, le_adjoinElem S x ha⟩ + k • ⟨x, mem_adjoinElem_right S x⟩ :=
    Subtype.ext (by simpa using hrepr.symm)
  rw [map_add, map_zsmul, ← hφx]
  exact congrArg (· + _) (hφS ⟨a, ha⟩)

private theorem Stage.floorPrev
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : AlgBFOddCondData p hG hH α a b} {D : AddSubgroup H} {N : ℕ}
    (s : Stage p hG hH C D (N + 1)) :
    ∀ β : Ordinal.{0}, β ≤ ω * α + N → IsHeightFloorAt p s.map β :=
  fun β hβ ↦ s.floorThrough β (hβ.trans (by simp))

private theorem Stage.exists_extend_of_adjoin
    {hG : IsReducedPGroup p G} {hH : IsReducedPGroup p H}
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : AlgBFOddCondData p hG hH α a b} {D : AddSubgroup H} {M N : ℕ}
    (s : Stage p hG hH C D M) {x : H} (hxD : x ∈ D)
    (φ' : adjoinElem s.source x →+ (⊤ : AddSubgroup G)) (hφinj : Function.Injective φ')
    (hφpres : IsHeightPresBelowOn p φ' (ω * α))
    (hφfloor : ∀ β : Ordinal.{0}, β ≤ ω * α + N → IsHeightFloorAt p φ' β)
    (hφS : ∀ z : s.source,
      (φ' ⟨(z : H), le_adjoinElem s.source x z.property⟩ : G) = (s.map z : G)) :
    ∃ t : Stage p hG hH C D N, Stage.Extends p s t ∧ x ∈ t.source :=
  ⟨{ source := adjoinElem s.source x
     source_le := fun z hz ↦ by
       obtain ⟨y, hy, k, rfl⟩ := (mem_adjoinElem_iff (A := s.source) (g := x)).mp hz
       exact D.add_mem (s.source_le hy) (D.zsmul_mem hxD k)
     source_finite := adjoinElem_finite (p := p) hH.primary s.source_finite x
     map := φ'
     map_injective := hφinj
     presBelow := hφpres
     floorThrough := hφfloor
     mark_le := s.mark_le.trans (le_adjoinElem s.source x)
     mark := fun z ↦ by
       simpa using (hφS ⟨(z : H), s.mark_le z.property⟩).trans (s.mark z) },
    ⟨le_adjoinElem s.source x, hφS⟩, mem_adjoinElem_right s.source x⟩

/-- Let `x` be proper over `S` with `p x ∈ S` and height exactly `ρ`, and let `w` have height at
least `ρ` with `p w = φ (p x)`. If `φ` maps `H_β` into `G_β` for every `β ≤ θ`, then so does its
extension `φ'` to `S + ⟨x⟩` sending `x` to `w`. -/
theorem floorThrough_of_exact_extension
    {S : AddSubgroup H} (φ : S →+ (⊤ : AddSubgroup G))
    {x : H} {w : G} {ρ θ : Ordinal.{0}}
    (hfloor : ∀ β : Ordinal.{0}, β ≤ θ → IsHeightFloorAt p φ β)
    (hxρ : x ∈ ulmSubgroup p ρ (G := H))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ ρ) (G := H))
    (hwρ : w ∈ ulmSubgroup p ρ (G := G))
    (hxProper : IsProper p S x) (hpx : p • x ∈ S)
    (hpw : p • w = (φ ⟨p • x, hpx⟩ : G))
    (φ' : adjoinElem S x →+ (⊤ : AddSubgroup G))
    (hφS : ∀ z : S,
      (φ' ⟨(z : H), le_adjoinElem S x z.property⟩ : G) = (φ z : G))
    (hφx : (φ' ⟨x, mem_adjoinElem_right S x⟩ : G) = w) :
    ∀ β : Ordinal.{0}, β ≤ θ → IsHeightFloorAt p φ' β := by
  intro β hβ z hz
  obtain ⟨a, ha, k, hrepr⟩ := (mem_adjoinElem_iff (A := S) (g := x)).mp z.property
  rw [map_adjoin_repr φ φ' hφS hφx z ha hrepr]
  exact FiniteEmbedding.proper_adjoin_rep_mem_imp_at p φ
    (hfloor β hβ) hxρ hxSucc hwρ hxProper hpx hpw ⟨a, ha⟩ k (hrepr ▸ hz)

omit [Fact p.Prime] in
/-- If `x ∈ H_θ` and `w ∈ G_θ`, and `φ` maps `H_β` into `G_β` for every `β ≤ θ`, then so does its
extension `φ'` to `S + ⟨x⟩` sending `x` to `w`. -/
theorem floorThrough_of_mem_extension
    {S : AddSubgroup H} (φ : S →+ (⊤ : AddSubgroup G))
    {x : H} {w : G} {θ : Ordinal.{0}}
    (hfloor : ∀ β : Ordinal.{0}, β ≤ θ → IsHeightFloorAt p φ β)
    (hxθ : x ∈ ulmSubgroup p θ (G := H))
    (hwθ : w ∈ ulmSubgroup p θ (G := G))
    (φ' : adjoinElem S x →+ (⊤ : AddSubgroup G))
    (hφS : ∀ z : S,
      (φ' ⟨(z : H), le_adjoinElem S x z.property⟩ : G) = (φ z : G))
    (hφx : (φ' ⟨x, mem_adjoinElem_right S x⟩ : G) = w) :
    ∀ β : Ordinal.{0}, β ≤ θ → IsHeightFloorAt p φ' β := by
  intro β hβ z hz
  obtain ⟨a, ha, k, hrepr⟩ := (mem_adjoinElem_iff (A := S) (g := x)).mp z.property
  have haβ : a ∈ ulmSubgroup p β (G := H) := by
    simpa [← hrepr] using sub_mem hz (zsmul_mem (ulmSubgroup_antitone p hβ hxθ) k)
  rw [map_adjoin_repr φ φ' hφS hφx z ha hrepr]
  exact add_mem (hfloor β hβ ⟨a, ha⟩ haβ) (zsmul_mem (ulmSubgroup_antitone p hβ hwθ) k)

/-- The first branch of a countdown step. Let `x ∈ D` be outside the domain `S` of the stage, with
`p x ∈ S`, `x` proper over `S` and `p x` of maximal height among proper representatives of
`x + S`. If `x` has height `ρ < ω * α`, then `x` is sent to an image of height `ρ`, proper over the
old range, which exists because the Ulm invariants of `G` and `H` agree at `ρ`. -/
theorem Stage.extend_low
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1))
    {x : H} (hxD : x ∈ D) (hx : x ∉ s.source)
    (hpx : p • x ∈ s.source)
    (hxProper : IsProper p s.source x)
    (hpxMax : ∀ y : H, y - x ∈ s.source → IsProper p s.source y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x))
    {ρ : Ordinal.{0}}
    (hxρ : x ∈ ulmSubgroup p ρ (G := H))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ ρ) (G := H))
    (hρbase : ρ < ω * α) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ x ∈ t.source := by
  have hbasePre : Order.IsSuccPrelimit (ω * α) :=
    Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  have hρsucc : Order.succ ρ < ω * α := hbasePre.succ_lt hρbase
  obtain ⟨w, hpw, hwρ, hwSucc, hwProper⟩ :=
    FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow
      p s.source_finite s.map s.map_injective s.presBelow
      hρbase hρsucc (hbasePre.succ_lt hρsucc) (C.ulm_below ρ hρbase)
      hpx hxρ hxSucc hxProper hpxMax
  obtain ⟨φ', hφS, hφx, hφpres⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightPresBelow
      p s.map s.presBelow hx hpx hpw hxρ hxSucc hwρ hwSucc
      hxProper hwProper
  exact s.exists_extend_of_adjoin p hxD φ'
    (FiniteEmbedding.socle_extend_build_map_injective_of_heightPresBelow
      p s.map s.map_injective hxρ hxSucc hxProper hpx φ' hφS hφpres hρsucc) hφpres
    (floorThrough_of_exact_extension p s.map s.floorPrev
      hxρ hxSucc hwρ hxProper hpx hpw φ' hφS hφx) hφS

/-- The second branch of a countdown step. If `x ∈ D` is outside the domain, `p x` is in it, `x`
is proper and `x` has height `ρ ≥ ω * α`, then `x` is sent to a root of the image of `p x` of
height at least `min(ρ, ω * α + N)` outside the old range (`exists_target_root_outside_range`).
The extension is injective because the image is outside the old range. -/
theorem Stage.extend_high
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1))
    {x : H} (hxD : x ∈ D) (hx : x ∉ s.source)
    (hpx : p • x ∈ s.source)
    (hxProper : IsProper p s.source x)
    {ρ : Ordinal.{0}}
    (hxρ : x ∈ ulmSubgroup p ρ (G := H))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ ρ) (G := H))
    (hbaseρ : ω * α ≤ ρ) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ x ∈ t.source := by
  have hcutCap : ω * α + N < ω * α + ω := by
    rw [add_lt_add_iff_left]
    exact Ordinal.natCast_lt_omega0 N
  have hsucc : Order.succ (ω * α + N) = ω * α + ((N + 1 : ℕ) : Ordinal.{0}) := by
    simp [Order.succ_eq_add_one, add_assoc]
  by_cases hρcut : ρ ≤ ω * α + N
  · obtain ⟨w, hpw, hwρ, hwout⟩ :=
      exists_target_root_outside_range p hG hlong hbaseρ (hρcut.trans_lt hcutCap)
        s.source_finite s.map _
        (s.floorThrough _ ((Order.succ_le_succ hρcut).trans_eq hsucc) ⟨p • x, hpx⟩
          ((mem_ulmSubgroup_succ_iff p _ _).2 ⟨x, hxρ, rfl⟩))
    obtain ⟨φ', hφS, hφx, hφpres⟩ :=
      FiniteEmbedding.socle_extend_build_map_heightPresBelow_of_mem
        p s.map s.presBelow hx hpx hpw
        (ulmSubgroup_antitone p hbaseρ hxρ)
        (ulmSubgroup_antitone p hbaseρ hwρ)
    exact s.exists_extend_of_adjoin p hxD φ'
      (FiniteEmbedding.socle_extend_build_map_injective_of_not_mem_range
        p s.map s.map_injective hpx hpw hwout φ' hφS hφx) hφpres
      (floorThrough_of_exact_extension p s.map s.floorPrev
        hxρ hxSucc hwρ hxProper hpx hpw φ' hφS hφx) hφS
  · have hxCut : x ∈ ulmSubgroup p (ω * α + N) (G := H) :=
      ulmSubgroup_antitone p (le_of_not_ge hρcut) hxρ
    obtain ⟨w, hpw, hwCut, hwout⟩ :=
      exists_target_root_outside_range p hG hlong le_self_add hcutCap
        s.source_finite s.map _ (by
          rw [hsucc]
          exact s.floorThrough _ le_rfl ⟨p • x, hpx⟩
            (hsucc ▸ (mem_ulmSubgroup_succ_iff p _ _).2 ⟨x, hxCut, rfl⟩))
    obtain ⟨φ', hφS, hφx, hφpres⟩ :=
      FiniteEmbedding.socle_extend_build_map_heightPresBelow_of_mem
        p s.map s.presBelow hx hpx hpw
        (ulmSubgroup_antitone p le_self_add hxCut)
        (ulmSubgroup_antitone p le_self_add hwCut)
    exact s.exists_extend_of_adjoin p hxD φ'
      (FiniteEmbedding.socle_extend_build_map_injective_of_not_mem_range
        p s.map s.map_injective hpx hpw hwout φ' hφS hφx) hφpres
      (floorThrough_of_mem_extension p s.map s.floorPrev hxCut hwCut φ' hφS hφx) hφS

/-- **One step of the countdown.** If `g ∈ D` and `p g` lies in the domain `S` of a stage with
fuel `N + 1`, then there is an extending stage with fuel `N` whose domain contains `g`. Replace
`g` by a Kaplansky-normalized representative `x` of `g + S`, then take the first or second branch
according as `h(x) < ω * α` or not. -/
theorem Stage.extend_one
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (N : ℕ)
    (s : Stage p hG hH C D (N + 1)) (g : D)
    (hpg : p • (g : H) ∈ s.source) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ (g : H) ∈ t.source := by
  by_cases hg : (g : H) ∈ s.source
  · exact ⟨s.lower p hG hH C D N, ⟨le_rfl, fun _ ↦ rfl⟩, hg⟩
  obtain ⟨x, hxg, hxProper, hpxMax'⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite (g : H)
  have hxD : x ∈ D := by simpa using D.add_mem g.property (s.source_le hxg)
  have hx : x ∉ s.source := fun hxS ↦ hg (by simpa using s.source.sub_mem hxS hxg)
  have hpx : p • x ∈ s.source := by
    simpa [smul_sub] using s.source.add_mem hpg (s.source.nsmul_mem hxg p)
  obtain ⟨ρ, hxρ, hxSucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hH
    fun h : x = 0 ↦ hx (h ▸ s.source.zero_mem)
  have hpxMax : ∀ y : H, y - x ∈ s.source → IsProper p s.source y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x) :=
    fun y hyx ↦ hpxMax' y (by simpa using s.source.add_mem hyx hxg)
  obtain ⟨t, hst, hxt⟩ := (lt_or_ge ρ (ω * α)).elim
    (s.extend_low p hG hH C D N hxD hx hpx hxProper hpxMax hxρ hxSucc)
    (s.extend_high p hG hH C hlong D N hxD hx hpx hxProper hxρ hxSucc)
  exact ⟨t, hst, by simpa using t.source.sub_mem hxt (hst.source_le hxg)⟩

/-- If `p^k g` lies in the domain of a stage with fuel `N + k`, then `k` countdown steps, adjoining
`p^{k-1} g, …, p g, g` in turn, give an extending stage with fuel `N` whose domain contains `g`. -/
theorem Stage.extend_pow_to_mem
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (N k : ℕ)
    (s : Stage p hG hH C D (N + k)) (g : D)
    (hpow : p ^ k • (g : H) ∈ s.source) :
    ∃ t : Stage p hG hH C D N,
      Stage.Extends p s t ∧ (g : H) ∈ t.source := by
  induction k with
  | zero => exact ⟨s, Stage.Extends.refl p s, by simpa using hpow⟩
  | succ k ih =>
      let y : D := ⟨p ^ k • (g : H), D.nsmul_mem g.property (p ^ k)⟩
      have hpy : p • (y : H) ∈ s.source := by
        simpa [y, pow_succ', mul_smul] using hpow
      let s' : Stage p hG hH C D ((N + k) + 1) := by
        simpa only [Nat.add_succ] using s
      obtain ⟨t₁, hst₁, hy₁⟩ :=
        s'.extend_one p hG hH C hlong D (N + k) y
          (by simpa [s'] using hpy)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      have hst₁' : Stage.Extends p s t₁ := by simpa [s', Nat.add_assoc] using hst₁
      exact ⟨t₂, hst₁'.trans p ht₁t₂, hg₂⟩

/-- If `p^k` kills `D`, then from a stage with fuel `N + k · |l|` the elements of a list `l` of
elements of `D` can be adjoined in turn, giving an extending stage with fuel `N` whose domain
contains all of them. -/
theorem Stage.extend_list
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (N k : ℕ)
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
      have hss' : Stage.Extends p s s' := Stage.Extends.cast p s hsFuel
      obtain ⟨t₁, hst₁, hg₁⟩ :=
        s'.extend_pow_to_mem p hG hH C hlong D
          (N + k * l.length) k g (by simp [hkill g])
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      refine ⟨t₂, (hss'.trans p hst₁).trans p ht₁t₂, ?_⟩
      rintro z (_ | ⟨_, hz⟩)
      · exact ht₁t₂.source_le hg₁
      · exact hlt₂ z hz

/-- **The odd long countdown.** If `G` has length at least `ω * α + ω`, then every finite subgroup
`D` of `H` containing `⟨b̄⟩` embeds in `G` by an injective homomorphism `f` extending the marked
isomorphism that preserves heights below `ω * α` and maps `H_{ω * α}` into `G_{ω * α}`. -/
theorem finite_countdown_within
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH α a b)
    (hlong : ω * α + ω ≤ (ulmLength p (G := G) hG : Ordinal.{0}))
    (D : AddSubgroup H) (hD : Set.Finite (D : Set H))
    (hmarkD : tupleSubgroup b ≤ D) :
    ∃ f : D →+ (⊤ : AddSubgroup G),
      Function.Injective f ∧
      IsHeightPresBelowOn p f (ω * α) ∧
      IsHeightFloorAt p f (ω * α) ∧
      ∀ x : tupleSubgroup b,
        (f ⟨(x : H), hmarkD x.property⟩ : G) =
          (C.iso.equiv x : G) := by
  classical
  let : Fintype D := hD.fintype
  obtain ⟨k, hkill⟩ := finite_primary_bounded_exponent p (K := D)
    fun x ↦ (hH.primary x).imp fun _ hk ↦ Subtype.ext hk
  let l : List D := Finset.univ.toList
  let s₀ : Stage p hG hH C D (0 + k * l.length) :=
    Stage.initial p hG hH C D hmarkD (0 + k * l.length) (by
      simpa using Ordinal.natCast_lt_omega0 (k * l.length))
  obtain ⟨t, hs₀t, hall⟩ :=
    s₀.extend_list p hG hH C hlong D 0 k
      (fun g ↦ congrArg Subtype.val (hkill g)) l
  let ι : D →+ t.source := AddSubgroup.inclusion fun x hx ↦ hall ⟨x, hx⟩ (by simp [l])
  exact ⟨t.map.comp ι, t.map_injective.comp (AddSubgroup.inclusion_injective _),
    fun β hβ x ↦ t.presBelow β hβ (ι x),
    fun x ↦ t.floorThrough (ω * α) (by simp) (ι x),
    fun x ↦ (hs₀t.map_eq ⟨x, s₀.mark_le x.property⟩).trans (s₀.mark x)⟩

end AlgebraicBFConditions.OddLongCountdown
