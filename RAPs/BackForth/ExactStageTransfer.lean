import RAPs.BackForth.MarkedCorrection
import RAPs.BackForth.JumpSpace
import RAPs.BackForth.JumpMap
import Ulm.Extension

/-!
# Exact finite-stage transfer of Hill and room inequalities

An exact-even response grows a finite height-equivalent partial isomorphism.
The two candidate inequalities must therefore be available relative to the
current finite marks, not only relative to the original tuple marks.

This file isolates the fixed-level rank calculation.  A finite
height-equivalent stage contributes the same finite occupied rank to the
ordinary Ulm layer on both sides, and the same finite marked-socle rank to the
ambient filtered socle.  Consequently:

* a Hill inequality at one stage is equivalent to the corresponding ambient
  Ulm inequality, and hence transfers to every other stage between the same
  ambient groups;
* a reverse room inequality at one stage is equivalent to the corresponding
  ambient filtered-socle inequality, and transfers in the same way.

All cancellation is by an explicitly finite rank.
-/

noncomputable section

open Cardinal Module Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

namespace ExactStageTransfer

/-- Filtration equivalence below a cutoff is symmetric for an additive
equivalence. -/
theorem heightPresBelowOn_symm
    {F : AddSubgroup G} {E : AddSubgroup H} (e : F ≃+ E)
    {θ : Ordinal.{0}}
    (h : IsHeightPresBelowOn p e.toAddMonoidHom θ) :
    IsHeightPresBelowOn p e.symm.toAddMonoidHom θ :=
  fun β hβ y => by simpa using (h β hβ (e.symm y)).symm

/-- The stage equivalence restricted to the marked order-`p` part at its
distinguished height. -/
noncomputable def markedPartMapAt {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    markedPartSubmodule p s.A α →ₗ[ZMod p]
      markedPartSubmodule p s.B α :=
  ({
    toFun := fun x ↦ by
      have hx := x.property
      change (x : G) ∈ s.A ⊓ pSocleAt p α at hx
      let xA : s.A := ⟨(x : G), hx.1⟩
      have hxP := (mem_pSocleAt p α (x : G)).1 hx.2
      have hfil : (s.e xA : H) ∈ ulmSubgroup p α (G := H) :=
        (s.hφ_at xA).mp hxP.2
      have htor : p • (s.e xA : H) = 0 := by
        change ((p • s.e xA : s.B) : H) = 0
        rw [← map_nsmul]
        have hxzero : p • xA = 0 := Subtype.ext hxP.1
        rw [hxzero, map_zero]
        rfl
      have hsoc : (s.e xA : H) ∈ pSocleAt p α :=
        (mem_pSocleAt p α (s.e xA : H)).2 ⟨htor, hfil⟩
      exact ⟨⟨(s.e xA : H), hsoc⟩, ⟨(s.e xA).property, hsoc⟩⟩
    map_zero' := by
      apply Subtype.ext
      apply Subtype.ext
      change (s.e ⟨(0 : G), s.A.zero_mem⟩ : H) = 0
      rw [show (⟨(0 : G), s.A.zero_mem⟩ : s.A) = 0 from rfl, map_zero]
      rfl
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      change (s.e ⟨(x : G) + (y : G), _⟩ : H) =
        (s.e ⟨(x : G), _⟩ : H) + (s.e ⟨(y : G), _⟩ : H)
      have hx := x.property
      change (x : G) ∈ s.A ⊓ pSocleAt p α at hx
      have hy := y.property
      change (y : G) ∈ s.A ⊓ pSocleAt p α at hy
      have hxy :
          (⟨(x : G) + (y : G), s.A.add_mem hx.1 hy.1⟩ : s.A) =
            (⟨(x : G), hx.1⟩ : s.A) + ⟨(y : G), hy.1⟩ := rfl
      rw [hxy, map_add]
      rfl
  } : markedPartSubmodule p s.A α →+
      markedPartSubmodule p s.B α).toZModLinearMap p

theorem markedPartMapAt_bijective {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    Function.Bijective (markedPartMapAt p s) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h : s.e ⟨x, x.2.1⟩ = s.e ⟨y, y.2.1⟩ :=
      Subtype.ext (congrArg (fun z : markedPartSubmodule p s.B α ↦ (z : H)) hxy)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : s.A ↦ (z : G)) (s.e.injective h)))
  · have hyP := (mem_pSocleAt p α (y : H)).1 y.2.2
    obtain ⟨xA, hxA⟩ := s.e.surjective ⟨y, y.2.1⟩
    have hxP : (xA : G) ∈ pSocleAt p α := (mem_pSocleAt p α _).2
      ⟨congrArg Subtype.val (s.e.injective (Subtype.ext (by simpa [hxA] using hyP.1) :
          s.e (p • xA) = s.e 0)), (s.hφ_at xA).2 (by simpa [hxA] using hyP.2)⟩
    exact ⟨⟨⟨xA, hxP⟩, xA.2, hxP⟩, Subtype.ext (Subtype.ext (congrArg (fun z : s.B ↦ (z : H)) hxA))⟩

noncomputable def markedPartEquivAt {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    markedPartSubmodule p s.A α ≃ₗ[ZMod p]
      markedPartSubmodule p s.B α :=
  LinearEquiv.ofBijective (markedPartMapAt p s)
    (markedPartMapAt_bijective p s)

/-- A fixed-height stage has equal marked-socle denominator ranks. -/
theorem roomSubmodule_rank_eq {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    Module.rank (ZMod p) (roomSubmodule p s.A α) =
      Module.rank (ZMod p) (roomSubmodule p s.B α) := by
  exact (markedPartEquivAt p s).rank_eq

/-- The common room denominator rank of a finite stage is finite. -/
theorem roomSubmodule_rank_lt_aleph0 {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    Module.rank (ZMod p) (roomSubmodule p s.A α) < ℵ₀ := by
  letI : Finite s.A := s.hAfinite.to_subtype
  have : Finite (roomSubmodule p s.A α) :=
    .of_injective (fun x ↦ (⟨x, x.2.1⟩ : s.A)) fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : s.A ↦ (z : G)) h))
  exact Module.rank_lt_aleph0 _ _

/-- Kaplansky's finite domain quotient identifies the occupied part of the
ordinary Ulm layer, so exact finite stages have equal occupied ranks. -/
theorem relativeOccupied_rank_eq {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    Module.rank (ZMod p) (relativeOccupiedSubmodule p s.A α) =
      Module.rank (ZMod p) (relativeOccupiedSubmodule p s.B α) := by
  rw [← kaplanskyMap_range p s.A α, ← kaplanskyMap_range p s.B α,
    ← (LinearEquiv.ofInjective _ (kaplanskyMap_injective p s.A α)).rank_eq,
    ← (LinearEquiv.ofInjective _ (kaplanskyMap_injective p s.B α)).rank_eq]
  exact kaplanskyDomain_rank_eq p s

/-- The common occupied rank of a finite stage is finite. -/
theorem relativeOccupied_rank_lt_aleph0 {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α) :
    Module.rank (ZMod p) (relativeOccupiedSubmodule p s.A α) < ℵ₀ := by
  letI := kaplanskyDomain_module_finite p s.A s.hAfinite α
  rw [← kaplanskyMap_range p s.A α,
    ← (LinearEquiv.ofInjective _ (kaplanskyMap_injective p s.A α)).rank_eq]
  exact Module.rank_lt_aleph0 _ _

/-- Hill domination at a finite exact stage implies the corresponding ambient
Ulm domination. -/
theorem ulmInvariant_le_of_hillInvariant_le {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α)
    (h : hillInvariant p s.A α ≤ hillInvariant p s.B α) :
    ulmInvariant p α (G := G) ≤ ulmInvariant p α (G := H) := by
  rw [← relativeUlmInvariant_add_occupiedInvariant p s.A α,
    ← relativeUlmInvariant_add_occupiedInvariant p s.B α, relativeOccupied_rank_eq p s]
  exact add_le_add_left h _

/-- Ambient Ulm domination transfers back to Hill domination at any finite
exact stage. -/
theorem hillInvariant_le_of_ulmInvariant_le {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α)
    (h : ulmInvariant p α (G := G) ≤ ulmInvariant p α (G := H)) :
    hillInvariant p s.A α ≤ hillInvariant p s.B α := by
  rwa [← Cardinal.add_le_add_iff_of_lt_aleph0 (relativeOccupied_rank_lt_aleph0 p s),
    relativeUlmInvariant_add_occupiedInvariant, relativeOccupied_rank_eq p s,
    relativeUlmInvariant_add_occupiedInvariant]

/-- Reverse room domination at a finite exact stage implies domination of the
ambient filtered-socle ranks in the same reverse direction. -/
theorem pSocle_rank_le_of_roomInvariant_reverse {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α)
    (h : roomInvariant p s.B α ≤ roomInvariant p s.A α) :
    Module.rank (ZMod p) (pSocleAt p α (G := H)) ≤
      Module.rank (ZMod p) (pSocleAt p α (G := G)) := by
  rw [← Submodule.rank_quotient_add_rank (roomSubmodule p s.B α),
    ← Submodule.rank_quotient_add_rank (roomSubmodule p s.A α), roomSubmodule_rank_eq p s]
  exact add_le_add_left h _

/-- Ambient filtered-socle domination transfers back to reverse room
domination at any finite exact stage. -/
theorem roomInvariant_reverse_of_pSocle_rank_le {α : Ordinal.{0}}
    (s : UlmStageAt p (G := G) (H := H) α)
    (h : Module.rank (ZMod p) (pSocleAt p α (G := H)) ≤
      Module.rank (ZMod p) (pSocleAt p α (G := G))) :
    roomInvariant p s.B α ≤ roomInvariant p s.A α := by
  unfold roomInvariant
  rwa [← Cardinal.add_le_add_iff_of_lt_aleph0 (roomSubmodule_rank_lt_aleph0 p s),
    Submodule.rank_quotient_add_rank (roomSubmodule p s.A α), roomSubmodule_rank_eq p s,
    Submodule.rank_quotient_add_rank]

/-- Hill domination transfers from an initial finite exact stage to every
other finite exact stage between the same ambient groups. -/
theorem hillInvariant_le_of_initial {α : Ordinal.{0}}
    (initial current : UlmStageAt p (G := G) (H := H) α)
    (h : hillInvariant p initial.A α ≤ hillInvariant p initial.B α) :
    hillInvariant p current.A α ≤ hillInvariant p current.B α :=
  hillInvariant_le_of_ulmInvariant_le p current
    (ulmInvariant_le_of_hillInvariant_le p initial h)

/-- Reverse room domination transfers from an initial finite exact stage to
every other finite exact stage between the same ambient groups. -/
theorem roomInvariant_reverse_of_initial {α : Ordinal.{0}}
    (initial current : UlmStageAt p (G := G) (H := H) α)
    (h : roomInvariant p initial.B α ≤ roomInvariant p initial.A α) :
    roomInvariant p current.B α ≤ roomInvariant p current.A α :=
  roomInvariant_reverse_of_pSocle_rank_le p current
    (pSocle_rank_le_of_roomInvariant_reverse p initial h)

end ExactStageTransfer
