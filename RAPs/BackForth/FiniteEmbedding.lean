/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.FilteredBasis
import RAPs.BackForth.SocleLift
import Ulm.Extension

/-!
# Finite marked embeddings and the room–kernel inequality

Let `B` and `A` be abelian `p`-groups, `F ≤ B` and `E ≤ A` subgroups, and `φ : F → E` an
injective homomorphism that does not lower heights (`φ (F ∩ B_β) ⊆ A_β` for every `β`, where
`G_β = p^β G`). When does `φ` extend to an injective height-nondecreasing homomorphism
`B → A`? For finite `B` and `A`, and `E = φ F`, this file proves that the answer is the
**room–kernel inequality**
`dim R_β(B, F) + dim ker ḡ_β ≤ dim R_β(A, E)` for every ordinal `β`,
where `R_β(G, E) = P_β / (E ∩ P_β)` is the room, `P_β = G[p] ∩ G_β`, and
`ḡ_β : S_β(B, F) → S_β(A, E)` is the jump map induced by `φ` on the jump spaces. This
inequality is the room-and-kernel clause of the odd case of the main theorem.

The proof of sufficiency is the finite model of the odd middle case of the paper. First the
whole socle `P(B) = B[p]` is matched at once: a basis of `P(B)/(F ∩ P(B))` adapted to the
reach filtration (`exists_reachable_basis_compatibleWithReach`) and Rado's theorem on
independent transversals, applied in `SocleLift`, give a socle map, which glues with `φ` to an
injective height-nondecreasing map on `F + P(B)`. Then the remaining elements are adjoined one
at a time as in Kaplansky's proof of Ulm's theorem (the *free climb*): once the domain contains
`P(B)`, every one-generator extension is automatically injective. Necessity reads a Rado
transversal off an existing embedding.

The file also collects one-generator extension lemmas in the forms used by the countdown
constructions of the even and odd long cases, where the map preserves heights only below a
cutoff `θ` (`IsHeightPresBelowOn`), and Kaplansky's choice of an image under such weaker
hypotheses, including a form that uses Hill invariants in place of Ulm invariants.

## Main definitions

* `FiniteEmbedding.markedSocleDomain p F`: the subgroup `F + P(B)` on which the socle step
  defines the map.
* `FiniteEmbedding.FreeClimbStage`: an injective height-nondecreasing map on a finite subgroup
  containing `P(B)`, with `FreeClimbStage.Extends` the extension order on such maps.
* `FiniteEmbedding.ulmStageAtOfInjectiveMap`: an injective map preserving heights below `θ`,
  seen as the three-level partial isomorphism used by Kaplansky's choice of an image.
* `FiniteEmbedding.wholeSocleMap`, `FiniteEmbedding.wholeRoomMap`: the socle map and the room
  map induced by a homomorphism defined on all of `B`.

## Main statements

* `FiniteEmbedding.exists_reachable_basis_compatibleWithReach`: for finite `B`, the room
  `P(B)/(F ∩ P(B))` has a finite basis adapted to the reach filtration.
* `FiniteEmbedding.exists_injective_heightFloor_markedSocleExtension`: the socle step.
* `FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow`,
  `FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow_of_hill`: Kaplansky's choice of an
  image when heights are preserved only below a cutoff.
* `FiniteEmbedding.socle_extend_build_map_heightFloor`,
  `FiniteEmbedding.socle_extend_build_map_heightPresBelow` and their variants: the
  one-generator extension `a + n x ↦ φ a + n w` keeps the relevant height condition.
* `FiniteEmbedding.finite_free_climb`: the free climb above the full socle.
* `FiniteEmbedding.finite_embedding_iff_kernelRoomBudget`: **the finite marked-embedding
  criterion**, with its two directions `exists_finite_embedding_of_kernelRoomBudget` and
  `kernelRoomBudget_of_finite_embedding`.

## Implementation notes

Heights are recorded by membership in the Ulm subgroups `G_β`. The finiteness hypotheses are
on the ambient group `B`, because heights are computed there: a finite subgroup of an infinite
group carries the ambient filtration, not its own, and that situation is treated in
`RAPs.BackForth.LocalFiniteEmbedding`. Sufficiency also assumes `A` finite, so that the Rado
selection takes place in the finite-dimensional room `P(A)/(E ∩ P(A))`; the local version
does without this.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954. Theorem 14 (Ulm's
  theorem) and its proof.
-/

noncomputable section

open Module Ordinal

universe u v

variable (p : ℕ) [hp : Fact p.Prime]

namespace FiniteEmbedding

section FiniteFilteredBasis

/-! ### Bases adapted to the reach filtration -/

variable {K : Type u} {V : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A decreasing ordinal-indexed filtration `X` of a finite-dimensional vector space with
`X 0 = V` and `X N = 0` for some natural number `N` has a finite basis `b` with a reach `r`
such that every `X β` is spanned by the basis vectors of reach at least `β`.

The proof applies `FilteredBasis.exists_compatible_basis` to the finite chain
`X N ≤ ⋯ ≤ X 0` and gives each basis vector, as reach, the last natural level containing it. -/
theorem exists_basis_compatibleWithReach
    [FiniteDimensional K V]
    (X : Ordinal.{0} → Submodule K V) (hX : Antitone X)
    (N : ℕ) (hzero : X 0 = ⊤) (hN : X (N : Ordinal) = ⊥) :
    ∃ (s : Set V) (b : Basis s K V),
      Finite s ∧ ∃ r : s → Ordinal.{0},
        HeightRado.CompatibleWithReach b r X := by
  classical
  let Y : ℕ → Submodule K V := fun k ↦ X (N - k : ℕ)
  obtain ⟨s, b, hsfinite, hb⟩ := FilteredBasis.exists_compatible_basis Y
    (fun k l hkl ↦ hX (by exact_mod_cast Nat.sub_le_sub_left hkl N)) N (by simpa [Y] using hzero)
  let reachNat : s → ℕ := fun i ↦ Nat.findGreatest (fun k ↦ b i ∈ X (k : Ordinal)) N
  have hreach_mem (i : s) : b i ∈ X (reachNat i : Ordinal) :=
    Nat.findGreatest_spec (P := fun k ↦ b i ∈ X (k : Ordinal)) (Nat.zero_le N) (by simp [hzero])
  have hnat (k : ℕ) (hkN : k ≤ N) :
      X (k : Ordinal) = Submodule.span K (b '' {i : s | k ≤ reachNat i}) := by
    obtain ⟨I, hI⟩ := hb (N - k) (Nat.sub_le N k)
    have hI' : Submodule.span K (b '' I) = X (k : Ordinal) := by
      simpa only [Y, Nat.sub_sub_self hkN] using hI
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [← hI']
      exact Submodule.span_mono (Set.image_mono fun i hi ↦
        Nat.le_findGreatest hkN (hI' ▸ Submodule.subset_span ⟨i, hi, rfl⟩))
    · rintro x ⟨i, hi, rfl⟩
      exact hX (by exact_mod_cast hi) (hreach_mem i)
  refine ⟨s, b, hsfinite, fun i ↦ (reachNat i : Ordinal), fun β ↦ ?_⟩
  rcases le_total β (N : Ordinal) with hβN | hNβ
  · obtain ⟨k, rfl⟩ := lt_omega0.1 (hβN.trans_lt (natCast_lt_omega0 N))
    simpa using hnat k (by exact_mod_cast hβN)
  · rw [eq_bot_iff.2 ((hX hNβ).trans hN.le)]
    refine (bot_unique (Submodule.span_le.2 ?_)).symm
    rintro x ⟨i, hi, rfl⟩
    have hreach_eq : reachNat i = N := le_antisymm (Nat.findGreatest_le N)
      (by exact_mod_cast (hNβ.trans hi : (N : Ordinal) ≤ reachNat i))
    simpa [hreach_eq, hN] using hreach_mem i

end FiniteFilteredBasis

section FiniteReach

variable {B : Type u} [AddCommGroup B] [Finite B]

omit hp in
/-- A finite `p`-group `B` has finite exponent: `p^n B = 0` for some natural number `n`.

The exponent is produced as a power of `p` directly (the sum of the exponents of the
elements), rather than through the exponent of a finite group. -/
theorem exists_pPow_eq_bot (hB : IsPrimaryPGroup p B) :
    ∃ n : ℕ, pPow p (G := B) n = ⊥ := by
  classical
  let := Fintype.ofFinite B
  choose e he using hB
  refine ⟨∑ x : B, e x, eq_bot_iff.2 ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    (Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y))
  simp [hk, pow_add, mul_smul, he]

omit hp in
/-- The Ulm filtration of a finite `p`-group reaches zero at a finite stage: `B_n = 0` for
some natural number `n`. -/
theorem exists_ulmSubgroup_nat_eq_bot (hB : IsPrimaryPGroup p B) :
    ∃ n : ℕ, ulmSubgroup p (n : Ordinal) (G := B) = ⊥ := by
  obtain ⟨n, hn⟩ := exists_pPow_eq_bot p hB
  exact ⟨n, (ulmSubgroup_nat p n).trans hn⟩

omit [Finite B] in
/-- At level `0` the reach filtration is everything: every class of the room
`P(B)/(F ∩ P(B))` has reach at least `0`. -/
theorem reachableSubspace_zero_eq_top (F : AddSubgroup B) :
    reachableSubspace p F 0 = ⊤ := by
  refine top_unique fun q _ ↦ ?_
  obtain ⟨x, rfl⟩ := (roomSubmodule p F 0).mkQ_surjective q
  refine ⟨(reachableDenSubmodule p F 0 0).mkQ ⟨x, x.2, by simp [ulmSubgroup_zero]⟩, ?_⟩
  rw [reachableToRoomZeroLinearMap_mk]
  rfl

omit [Finite B] in
/-- If `B_β ≤ F`, then no nonzero class of the room `P(B)/(F ∩ P(B))` has reach at least `β`:
the level-`β` reach subspace is zero. -/
theorem reachableSubspace_eq_bot_of_ulmSubgroup_le
    (F : AddSubgroup B) (β : Ordinal.{0})
    (htail : ulmSubgroup p β (G := B) ≤ F) :
    reachableSubspace p F β = ⊥ := by
  refine bot_unique ?_
  rintro q ⟨c, rfl⟩
  obtain ⟨u, rfl⟩ := (reachableDenSubmodule p F 0 β).mkQ_surjective c
  obtain ⟨e, he, z, hz, hez⟩ := AddSubgroup.mem_sup.1 u.property.2
  rw [reachableToRoomZeroLinearMap_mk]
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨show (u : B) ∈ F from hez ▸ F.add_mem he (htail hz), u.property.1⟩

/-- For finite `B`, the room `R_0(B, F) = P(B)/(F ∩ P(B))` is a finite-dimensional
`ℤ/p`-vector space. -/
theorem room_finiteDimensional (F : AddSubgroup B) :
    FiniteDimensional (ZMod p) (room p F 0) := by
  have : Finite (room p F 0) := Finite.of_surjective _ (roomSubmodule p F 0).mkQ_surjective
  exact Module.Finite.of_finite

/-- For a finite `p`-group `B`, the room `P(B)/(F ∩ P(B))` has a finite basis `b` with reaches
`r` such that, for every `β`, the classes of reach at least `β` (those with a representative
in `F + B_β`) are spanned by the basis vectors with `r i ≥ β`. This is the input to the Rado
selection of the socle step. -/
theorem exists_reachable_basis_compatibleWithReach
    (hB : IsPrimaryPGroup p B) (F : AddSubgroup B) :
    ∃ (s : Set (room p F 0)) (b : Basis s (ZMod p) (room p F 0)),
      Finite s ∧ ∃ r : s → Ordinal.{0},
        HeightRado.CompatibleWithReach b r (reachableSubspace p F) := by
  have := room_finiteDimensional p F
  obtain ⟨N, hN⟩ := exists_ulmSubgroup_nat_eq_bot p hB
  exact exists_basis_compatibleWithReach _ (fun _ _ h ↦ reachableSubspace_antitone p F h) N
    (reachableSubspace_zero_eq_top p F)
    (reachableSubspace_eq_bot_of_ulmSubgroup_le p F _ (hN.trans_le bot_le))

end FiniteReach

section MarkedSocleExtension

/-! ### The socle step -/

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A}

/-- The subgroup `F + P(B)` of `B`, where `P(B) = B[p]` is the socle: the domain of the map
built by the socle step, from which the free climb starts. -/
abbrev markedSocleDomain (F : AddSubgroup B) : AddSubgroup B :=
  F ⊔ pSocleAt p (0 : Ordinal.{0})

/-- Gluing: a linear map `Φ : P(B) → P(A)` that agrees with `φ` on `F ∩ P(B)` and `φ` together
define a homomorphism `F + P(B) → A`, given by `e + x ↦ φ e + Φ x`. -/
theorem exists_markedSocleExtension
    (φ : F →+ E)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (hmark : Φ.comp (roomSubmodule p F 0).subtype =
      SocleLift.markedSocleMap p φ) :
    ∃ g₁ : markedSocleDomain p F →+ (⊤ : AddSubgroup A),
      (∀ e : F, (g₁ ⟨(e : B), AddSubgroup.mem_sup_left e.property⟩ : A) =
        (φ e : A)) ∧
      (∀ x : pSocleAt p 0 (G := B),
        (g₁ ⟨(x : B), AddSubgroup.mem_sup_right x.property⟩ : A) =
          (Φ x : A)) := by
  let ψ : F × pSocleAt p 0 (G := B) →+ markedSocleDomain p F :=
    { toFun := fun z ↦
        ⟨(z.1 : B) + (z.2 : B), AddSubgroup.add_mem_sup z.1.property z.2.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' x y := Subtype.ext (add_add_add_comm ..) }
  have hψ : Function.Surjective ψ := fun z ↦ by
    obtain ⟨e, x, hex⟩ := AddSubgroup.mem_sup'.1 z.property
    exact ⟨(e, x), Subtype.ext hex⟩
  let χ : F × pSocleAt p 0 (G := B) →+ A :=
    { toFun := fun z ↦ (φ z.1 : A) + (Φ z.2 : A)
      map_zero' := by simp
      map_add' x y := by simp [add_add_add_comm] }
  have hker : ψ.ker ≤ χ.ker := by
    intro z hz
    have hz0 : (z.1 : B) + (z.2 : B) = 0 := congrArg Subtype.val hz
    have hxF : (z.2 : B) ∈ F := eq_neg_of_add_eq_zero_right hz0 ▸ F.neg_mem z.1.property
    have hΦx : (Φ z.2 : A) = (φ ⟨(z.2 : B), hxF⟩ : A) :=
      congrArg Subtype.val (LinearMap.ext_iff.mp hmark ⟨z.2, hxF, z.2.property⟩)
    change (φ z.1 : A) + (Φ z.2 : A) = 0
    rw [hΦx]
    simpa using congrArg (fun y ↦ (φ y : A)) (Subtype.ext hz0 : z.1 + ⟨(z.2 : B), hxF⟩ = 0)
  let g : markedSocleDomain p F →+ A := ψ.liftOfSurjective hψ ⟨χ, hker⟩
  refine ⟨g.codRestrict ⊤ (by simp), fun e ↦ ?_, fun x ↦ ?_⟩
  · rw [← show ψ (e, 0) = ⟨e, AddSubgroup.mem_sup_left e.2⟩ from Subtype.ext (by simp [ψ])]
    simp [g, χ]
  · rw [← show ψ (0, x) = ⟨x, AddSubgroup.mem_sup_right x.2⟩ from Subtype.ext (by simp [ψ])]
    simp [g, χ]

/-- The socle step: if `φ` and the socle map `Φ : P(B) → P(A)` are injective, agree on
`F ∩ P(B)`, and `Φ` respects the marked height equations (`x - e ∈ B_β` implies
`Φ x - φ e ∈ A_β` for `x ∈ P(B)`, `e ∈ F`), then the glued map `F + P(B) → A` is injective
and height-nondecreasing. -/
theorem exists_injective_heightFloor_markedSocleExtension
    (φ : F →+ E) (hφ : Function.Injective φ)
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (hΦ : Function.Injective Φ)
    (hmark : Φ.comp (roomSubmodule p F 0).subtype =
      SocleLift.markedSocleMap p φ)
    (hheight : SocleLift.IsMarkedHeightFloor p φ Φ) :
    ∃ g₁ : markedSocleDomain p F →+ (⊤ : AddSubgroup A),
      Function.Injective g₁ ∧ IsHeightFloorOn p g₁ ∧
      (∀ e : F,
        (g₁ ⟨(e : B), AddSubgroup.mem_sup_left e.property⟩ : A) =
          (φ e : A)) ∧
      (∀ x : pSocleAt p 0 (G := B),
        (g₁ ⟨(x : B), AddSubgroup.mem_sup_right x.property⟩ : A) =
          (Φ x : A)) := by
  obtain ⟨g₁, hgF, hgP⟩ := exists_markedSocleExtension p φ Φ hmark
  refine ⟨g₁, (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun β z hz ↦ ?_, hgF, hgP⟩
  · obtain ⟨e, x, hex⟩ := AddSubgroup.mem_sup'.1 z.property
    obtain rfl : z = ⟨e, AddSubgroup.mem_sup_left e.2⟩ + ⟨x, AddSubgroup.mem_sup_right x.2⟩ :=
      Subtype.ext hex.symm
    have htarget : (φ e : A) + (Φ x : A) = 0 := by
      rw [← hgF, ← hgP]
      exact congrArg Subtype.val ((map_add g₁ _ _).symm.trans hz)
    have hpΦ : p • (Φ x : A) = 0 := (Φ x).property.1
    have hpe : p • e = 0 :=
      hφ (Subtype.ext (by simpa [smul_add, hpΦ] using congrArg (p • ·) htarget))
    let eP : pSocleAt p 0 (G := B) :=
      ⟨e, (mem_pSocleAt p 0 _).2 ⟨congrArg Subtype.val hpe, by simp [ulmSubgroup_zero]⟩⟩
    have hΦe : (Φ eP : A) = φ e :=
      congrArg Subtype.val (LinearMap.ext_iff.mp hmark ⟨eP, e.2, eP.2⟩)
    have hsrc : eP + x = 0 := hΦ (Subtype.ext (by simpa [hΦe] using htarget))
    exact Subtype.ext (congrArg (fun t : pSocleAt p 0 (G := B) ↦ (t : B)) hsrc)
  · obtain ⟨e, x, hex⟩ := AddSubgroup.mem_sup'.1 z.property
    obtain rfl : z = ⟨e, AddSubgroup.mem_sup_left e.2⟩ + ⟨x, AddSubgroup.mem_sup_right x.2⟩ :=
      Subtype.ext hex.symm
    rw [map_add, AddSubgroup.coe_add, hgF, hgP, add_comm]
    exact SocleLift.IsMarkedHeightFloor.add_mem p hheight β x e (by rwa [add_comm])

end MarkedSocleExtension

section FreeClimb

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-! ### Kaplansky's choice of an image below a cutoff -/

/-- An injective homomorphism `φ` on a finite subgroup `H ≤ B` that preserves heights below `θ`,
viewed as an isomorphism `H ≅ φ H` preserving membership in `G_α`, `G_{α+1}` and `G_{α+2}`
(an `UlmStageAt` at `α`), which is what Kaplansky's choice of an image at height `α` needs.
It requires `α + 2 < θ`. -/
noncomputable def ulmStageAtOfInjectiveMap
    {H : AddSubgroup B} (hHfinite : Set.Finite (H : Set B))
    (φ : H →+ (⊤ : AddSubgroup A)) (hφinj : Function.Injective φ)
    {θ α : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    (hα : α < θ) (hαsucc : Order.succ α < θ)
    (hαsuccSucc : Order.succ (Order.succ α) < θ) :
    UlmStageAt p (G := B) (H := A) α := by
  let raw : H →+ A := (⊤ : AddSubgroup A).subtype.comp φ
  let R : AddSubgroup A := AddMonoidHom.range raw
  have hrawinj : Function.Injective raw := by
    intro x y hxy
    apply hφinj
    apply Subtype.ext
    exact hxy
  have hrangeInj : Function.Injective raw.rangeRestrict := by
    intro x y hxy
    have hraw : raw x = raw y :=
      congrArg (fun z : R ↦ (z : A)) hxy
    apply hφinj
    apply Subtype.ext
    exact hraw
  let e : H ≃+ R := AddEquiv.ofBijective raw.rangeRestrict
    ⟨hrangeInj, AddMonoidHom.rangeRestrict_surjective raw⟩
  letI : Finite H := hHfinite.to_subtype
  have hRfinite : Set.Finite (R : Set A) := by
    change Set.Finite (Set.range raw)
    exact Set.finite_range raw
  refine
    { A := H
      B := R
      hAfinite := hHfinite
      hBfinite := hRfinite
      e := e
      hφ_at := ?_
      hφ_succ := ?_
      hφ_succSucc := ?_ }
  · intro x
    exact hpres α hα x
  · intro x
    exact hpres (Order.succ α) hαsucc x
  · intro x
    exact hpres (Order.succ (Order.succ α)) hαsuccSucc x

/-- Kaplansky's choice of an image, for a map that preserves heights only below a cutoff `θ`.
Let `φ` be injective on a finite `H ≤ B` and preserve heights below `θ`, and let `x` have
height exactly `α` with `α + 2 < θ`, `p x ∈ H`, `x` proper over `H` and `h(p x)` maximal among
proper representatives of `x + H`. If the Ulm invariants of `B` and `A` agree at `α`, there
is `w` of height exactly `α`, proper over `φ H`, with `p w = φ (p x)`. -/
theorem exists_kaplanskyTarget_of_heightPresBelow
    {H : AddSubgroup B} (hHfinite : Set.Finite (H : Set B))
    (φ : H →+ (⊤ : AddSubgroup A)) (hφinj : Function.Injective φ)
    {θ α : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    (hα : α < θ) (hαsucc : Order.succ α < θ)
    (hαsuccSucc : Order.succ (Order.succ α) < θ)
    (hinv : ulmInvariant p α (G := B) = ulmInvariant p α (G := A))
    {x : B} (hpxH : p • x ∈ H)
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hxProper : IsProper p H x)
    (hpxMax : ∀ y : B, y - x ∈ H → IsProper p H y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x)) :
    ∃ w : A,
      p • w = (φ ⟨p • x, hpxH⟩ : A) ∧
      w ∈ ulmSubgroup p α (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ α) (G := A) ∧
      IsProper p
        (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) w := by
  let s := ulmStageAtOfInjectiveMap p hHfinite φ hφinj hpres hα hαsucc hαsuccSucc
  by_cases hcaseII : p • x ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := B)
  · exact exists_kaplanskyTarget_caseII p s hinv hpxH hxα hxSucc hxProper hcaseII
  · exact exists_kaplanskyTarget_caseI p s hpxH hxα hxSucc hxProper hpxMax hcaseII

/-- Kaplansky's choice of an image, as in `exists_kaplanskyTarget_of_heightPresBelow`, with the
hypothesis on Ulm invariants replaced by Hill domination at `α`: the Hill invariant of `H` at
`α` is at most that of `φ H`. Case I (`p x ∉ B_{α+2}`) is unchanged. In Case II, subtracting
a root of `p x` in `B_{α+1}` gives an element of `P_α` proper over `H`, so the Hill invariant
of `H` at `α` is positive; by domination so is that of `φ H`, which yields a proper root of
`φ (p x)` of height exactly `α`. The even countdown uses this form. -/
theorem exists_kaplanskyTarget_of_heightPresBelow_of_hill
    {H : AddSubgroup B} (hHfinite : Set.Finite (H : Set B))
    (φ : H →+ (⊤ : AddSubgroup A)) (hφinj : Function.Injective φ)
    {θ α : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    (hα : α < θ) (hαsucc : Order.succ α < θ)
    (hαsuccSucc : Order.succ (Order.succ α) < θ)
    (hhill : hillInvariant p H α ≤
      hillInvariant p
        (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) α)
    {x : B} (hpxH : p • x ∈ H)
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hxProper : IsProper p H x)
    (hpxMax : ∀ y : B, y - x ∈ H → IsProper p H y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x)) :
    ∃ w : A,
      p • w = (φ ⟨p • x, hpxH⟩ : A) ∧
      w ∈ ulmSubgroup p α (G := A) ∧
      w ∉ ulmSubgroup p (Order.succ α) (G := A) ∧
      IsProper p
        (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) w := by
  let s := ulmStageAtOfInjectiveMap p hHfinite φ hφinj hpres hα hαsucc hαsuccSucc
  by_cases hcaseII : p • x ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := B)
  · have hroot := hcaseII
    rw [ulmSubgroup_succ] at hroot
    obtain ⟨v, hvSucc, hpv⟩ := hroot
    obtain ⟨q, rfl⟩ : ∃ q, x = q + v := ⟨x - v, (sub_add_cancel x v).symm⟩
    have hqα : q ∈ ulmSubgroup p α (G := B) :=
      (add_mem_cancel_right (ulmSubgroup_antitone p (Order.le_succ α) hvSucc)).1 hxα
    have hqSucc : q ∉ ulmSubgroup p (Order.succ α) (G := B) := fun hq ↦
      hxSucc (add_mem hq hvSucc)
    have hqProper : IsProper p H q := by
      intro a
      rw [ulmHeight_eq_of_mem_not_mem_succ p q α hqα hqSucc]
      refine ulmHeight_le_of_not_mem_succ p _ α fun hqa ↦ ?_
      have hbad := (coe_le_ulmHeight_of_mem p _ _
        (add_right_comm q v a ▸ add_mem hqa hvSucc)).trans (hxProper a)
      rw [ulmHeight_eq_of_mem_not_mem_succ p _ α hxα hxSucc] at hbad
      exact not_le_of_gt (Order.lt_succ α) (WithTop.coe_le_coe.1 hbad)
    have hqP : q ∈ pSocleAt p α (G := B) :=
      (mem_pSocleAt p α q).2 ⟨by simpa [smul_add] using hpv, hqα⟩
    have htargetPos : 0 < hillInvariant p s.B α :=
      ((rank_pos_iff_nontrivial (R := ZMod p)).2 ((hillQuotient_nontrivial_iff p H α).2
        fun hle ↦ (isProper_iff_notMem_sup p H q α hqα hqSucc).1 hqProper (hle hqP))).trans_le
        hhill
    exact exists_proper_root_of_hillInvariant_pos p s.B _ α
      (ulmSubgroup_antitone p (Order.le_succ _) ((s.hφ_succSucc ⟨_, hpxH⟩).mp hcaseII))
      htargetPos
  · exact exists_kaplanskyTarget_caseI p s hpxH hxα hxSucc hxProper hpxMax hcaseII

/-! ### One-generator extensions -/

/-- The height calculation for a one-generator extension, one-sided and at a single level `β`.
Let `x` have height exactly `α`, be proper over `H` with `p x ∈ H`, and let `w ∈ A_α` with
`p w = φ (p x)`. If `φ` does not lower heights at level `β`, then `a + n x ∈ B_β` implies
`φ a + n w ∈ A_β`. The countdown constructions use this single-level form. -/
theorem proper_adjoin_rep_mem_imp_at
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    {x : B} {w : A} {α β : Ordinal.{0}}
    (hfloor : IsHeightFloorAt p φ β)
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hxProper : IsProper p H x)
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (a : H) (n : ℤ)
    (hmem : (a : B) + n • x ∈ ulmSubgroup p β (G := B)) :
    (φ a : A) + n • w ∈ ulmSubgroup p β (G := A) := by
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simpa [mul_zsmul', ← hpw] using
      hfloor (a + k • ⟨p • x, hpxH⟩) (by simpa [mul_zsmul'] using hmem)
  · rcases le_or_gt β α with hβα | hαβ
    · exact add_mem (hfloor a ((add_mem_cancel_right
        (zsmul_mem (ulmSubgroup_antitone p hβα hxα) n)).1 hmem))
        (zsmul_mem (ulmSubgroup_antitone p hβα hwα) n)
    · exact (not_mem_succ_add_zsmul_of_proper p hxα hxSucc hxProper hpxH a n hn
        (ulmSubgroup_antitone p (Order.succ_le_of_lt hαβ) hmem)).elim

/-- The one-sided height calculation for a one-generator extension, at every level: if `φ` is
height-nondecreasing, `x` has height exactly `α` and is proper over `H`, and `w ∈ A_α` with
`p w = φ (p x)`, then `a + n x ∈ B_β` implies `φ a + n w ∈ A_β`. The image `w` need not have
height exactly `α` nor be proper. -/
theorem proper_adjoin_rep_mem_imp
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    (hfloor : IsHeightFloorOn p φ)
    {x : B} {w : A} {α β : Ordinal.{0}}
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hxProper : IsProper p H x)
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (a : H) (n : ℤ)
    (hmem : (a : B) + n • x ∈ ulmSubgroup p β (G := B)) :
    (φ a : A) + n • w ∈ ulmSubgroup p β (G := A) :=
  proper_adjoin_rep_mem_imp_at p φ (hfloor β) hxα hxSucc hwα
    hxProper hpxH hpw a n hmem

/-- The two-sided height calculation below a cutoff: if `φ` preserves heights below `θ`, and
`x` and `w` both have height exactly `α`, are proper over `H` and over `φ H`, and
`p w = φ (p x)`, then for `β < θ`, `a + n x ∈ B_β ↔ φ a + n w ∈ A_β`. Only preservation at
the level `β` itself is used. -/
theorem proper_adjoin_rep_mem_iff_of_below
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    {x : B} {w : A} {α β θ : Ordinal.{0}}
    (hpres : IsHeightPresBelowOn p φ θ) (hβ : β < θ)
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := A))
    (hxProper : IsProper p H x)
    (hwProper : IsProper p (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) w)
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (a : H) (n : ℤ) :
    ((a : B) + n • x ∈ ulmSubgroup p β (G := B)) ↔
      ((φ a : A) + n • w ∈ ulmSubgroup p β (G := A)) := by
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simpa [mul_zsmul', ← hpw] using hpres β hβ (a + k • ⟨p • x, hpxH⟩)
  · rcases le_or_gt β α with hβα | hαβ
    · rw [add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hβα hxα) n),
        add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hβα hwα) n)]
      exact hpres β hβ a
    · have hsucc := Order.succ_le_of_lt hαβ
      have hpwR : p • w ∈ AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ) :=
        hpw ▸ ⟨⟨p • x, hpxH⟩, rfl⟩
      exact iff_of_false
        (fun h ↦ not_mem_succ_add_zsmul_of_proper p hxα hxSucc hxProper hpxH a n hn
          (ulmSubgroup_antitone p hsucc h))
        (fun h ↦ not_mem_succ_add_zsmul_of_proper p hwα hwSucc hwProper hpwR ⟨_, a, rfl⟩ n hn
          (ulmSubgroup_antitone p hsucc h))

/-- Every element of a one-generator extension is `a + n • x`, and an extension
agreeing with `φ` on `H` and sending `x` to `w` sends it to `φ a + n • w`. -/
private lemma adjoinElem_apply_eq {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    {x : B} {w : A} (φ' : adjoinElem H x →+ (⊤ : AddSubgroup A))
    (hφH : ∀ a : H, (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A))
    (hφx : (φ' ⟨x, mem_adjoinElem_right H x⟩ : A) = w) (z : adjoinElem H x) :
    ∃ (a : H) (n : ℤ), (z : B) = a + n • x ∧ (φ' z : A) = φ a + n • w := by
  obtain ⟨a, ha, n, hrepr⟩ := mem_adjoinElem_iff.1 z.property
  obtain rfl : z = ⟨a, le_adjoinElem H x ha⟩ + n • ⟨x, mem_adjoinElem_right H x⟩ :=
    Subtype.ext (by simpa using hrepr.symm)
  refine ⟨⟨a, ha⟩, n, rfl, ?_⟩
  rw [map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hφx]
  exact congrArg (· + n • w) (hφH ⟨a, ha⟩)

/-- One-generator extension, height-nondecreasing form: if `φ : H → A` does not lower
heights, `x ∉ H` has height exactly `α`, is proper over `H` and has `p x ∈ H`, and `w ∈ A_α`
with `p w = φ (p x)`, then `a + n x ↦ φ a + n w` is a height-nondecreasing homomorphism on
`H + ⟨x⟩`. -/
theorem socle_extend_build_map_heightFloor
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    (hfloor : IsHeightFloorOn p φ)
    {x : B} (hxH : x ∉ H) {w : A} {α : Ordinal.{0}}
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hxProper : IsProper p H x) :
    ∃ φ' : adjoinElem H x →+ (⊤ : AddSubgroup A),
      (∀ a : H,
        (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) ∧
      (φ' ⟨x, mem_adjoinElem_right H x⟩ : A) = w ∧
      IsHeightFloorOn p φ' := by
  obtain ⟨φ', hφH, hφx⟩ :=
    socle_extend_build_map (p := p) φ hxH hpxH hpw
  refine ⟨φ', hφH, hφx, fun β z hz ↦ ?_⟩
  obtain ⟨a, n, hz', hφz⟩ := adjoinElem_apply_eq φ φ' hφH hφx z
  rw [hφz]
  exact proper_adjoin_rep_mem_imp p φ hfloor hxα hxSucc hwα hxProper hpxH hpw a n (hz' ▸ hz)

/-- One-generator extension, cutoff form: if `φ` preserves heights below `θ`, and `x ∉ H` and
`w` both have height exactly `α`, are proper over `H` and over `φ H`, with `p x ∈ H` and
`p w = φ (p x)`, then `a + n x ↦ φ a + n w` preserves heights below `θ` on `H + ⟨x⟩`.

Nothing is assumed above `θ`: in the even case the map on tuples preserves heights below the
cutoff but need not be height-nondecreasing above it. -/
theorem socle_extend_build_map_heightPresBelow
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    {θ : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    {x : B} (hxH : x ∉ H) {w : A} {α : Ordinal.{0}}
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := A))
    (hxProper : IsProper p H x)
    (hwProper : IsProper p
      (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) w) :
    ∃ φ' : adjoinElem H x →+ (⊤ : AddSubgroup A),
      (∀ a : H,
        (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) ∧
      (φ' ⟨x, mem_adjoinElem_right H x⟩ : A) = w ∧
      IsHeightPresBelowOn p φ' θ := by
  obtain ⟨φ', hφH, hφx⟩ :=
    socle_extend_build_map (p := p) φ hxH hpxH hpw
  refine ⟨φ', hφH, hφx, fun β hβ z ↦ ?_⟩
  obtain ⟨a, n, hz', hφz⟩ := adjoinElem_apply_eq φ φ' hφH hφx z
  rw [hz', hφz]
  exact proper_adjoin_rep_mem_iff_of_below p φ hpres hβ
    hxα hxSucc hwα hwSucc hxProper hwProper hpxH hpw a n

/-- One-generator extension, cutoff form for high elements: if `φ` preserves heights below `θ`
and `x ∈ B_θ`, `w ∈ A_θ` with `p x ∈ H` and `p w = φ (p x)`, then `a + n x ↦ φ a + n w`
preserves heights below `θ` on `H + ⟨x⟩`. Adding a multiple of `x` or `w` does not change
membership in any `G_β` with `β < θ`, so no exact-height or properness hypothesis is needed. -/
theorem socle_extend_build_map_heightPresBelow_of_mem
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    {θ : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    {x : B} (hxH : x ∉ H) {w : A}
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (hxθ : x ∈ ulmSubgroup p θ (G := B))
    (hwθ : w ∈ ulmSubgroup p θ (G := A)) :
    ∃ φ' : adjoinElem H x →+ (⊤ : AddSubgroup A),
      (∀ a : H,
        (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) ∧
      (φ' ⟨x, mem_adjoinElem_right H x⟩ : A) = w ∧
      IsHeightPresBelowOn p φ' θ := by
  obtain ⟨φ', hφH, hφx⟩ := socle_extend_build_map (p := p) φ hxH hpxH hpw
  refine ⟨φ', hφH, hφx, fun β hβ z ↦ ?_⟩
  obtain ⟨a, n, hz, hmap⟩ := adjoinElem_apply_eq φ φ' hφH hφx z
  rw [hz, hmap, add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hβ.le hxθ) n),
    add_mem_cancel_right (zsmul_mem (ulmSubgroup_antitone p hβ.le hwθ) n)]
  exact hpres β hβ a

/-- One-generator extension keeping both conditions: if `φ` is height-nondecreasing and
preserves heights below `θ`, and `x ∉ H`, `w` have height exactly `α`, are proper over `H` and
over `φ H`, with `p w = φ (p x)`, then `a + n x ↦ φ a + n w` is height-nondecreasing and
preserves heights below `θ`. -/
theorem socle_extend_build_map_heightFloor_heightPresBelow
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    (hfloor : IsHeightFloorOn p φ)
    {θ : Ordinal.{0}} (hpres : IsHeightPresBelowOn p φ θ)
    {x : B} (hxH : x ∉ H) {w : A} {α : Ordinal.{0}}
    (hpxH : p • x ∈ H)
    (hpw : p • w = (φ ⟨p • x, hpxH⟩ : A))
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hwα : w ∈ ulmSubgroup p α (G := A))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := A))
    (hxProper : IsProper p H x)
    (hwProper : IsProper p
      (AddMonoidHom.range ((⊤ : AddSubgroup A).subtype.comp φ)) w) :
    ∃ φ' : adjoinElem H x →+ (⊤ : AddSubgroup A),
      (∀ a : H,
        (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) ∧
      (φ' ⟨x, mem_adjoinElem_right H x⟩ : A) = w ∧
      IsHeightFloorOn p φ' ∧ IsHeightPresBelowOn p φ' θ := by
  obtain ⟨φ', hφH, hφx, hφfloor⟩ :=
    socle_extend_build_map_heightFloor p φ hfloor hxH hpxH hpw hxα hxSucc hwα hxProper
  refine ⟨φ', hφH, hφx, hφfloor, fun β hβ z ↦ ?_⟩
  obtain ⟨a, n, hz, hmap⟩ := adjoinElem_apply_eq φ φ' hφH hφx z
  rw [hz, hmap]
  exact proper_adjoin_rep_mem_iff_of_below p φ hpres hβ
    hxα hxSucc hwα hwSucc hxProper hwProper hpxH hpw a n

/-- Injectivity of a one-generator extension below the cutoff: if `φ` is injective, `x` has
height exactly `α` with `α + 1 < θ`, is proper over `H` with `p x ∈ H`, and the extension
`φ'` of `φ` to `H + ⟨x⟩` preserves heights below `θ`, then `φ'` is injective. When `p ∤ n`,
properness puts `a + n x` outside `B_{α+1}`, so its image is not `0 ∈ A_{α+1}`. -/
theorem socle_extend_build_map_injective_of_heightPresBelow
    {H : AddSubgroup B} (φ : H →+ (⊤ : AddSubgroup A))
    (hφinj : Function.Injective φ)
    {θ α : Ordinal.{0}} {x : B}
    (hxα : x ∈ ulmSubgroup p α (G := B))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := B))
    (hxProper : IsProper p H x) (hpxH : p • x ∈ H)
    (φ' : adjoinElem H x →+ (⊤ : AddSubgroup A))
    (hφH : ∀ a : H,
      (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A))
    (hpres' : IsHeightPresBelowOn p φ' θ)
    (hαsucc : Order.succ α < θ) : Function.Injective φ' := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨a, ha, n, hrepr⟩ := mem_adjoinElem_iff.1 z.property
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    let a' : H := ⟨a, ha⟩ + k • ⟨p • x, hpxH⟩
    have hzrepr : z = ⟨a', le_adjoinElem H x a'.property⟩ :=
      Subtype.ext (by simp [a', ← hrepr, mul_zsmul'])
    have ha' : a' = 0 := hφinj (Subtype.ext (by rw [← hφH a', ← hzrepr, hz, map_zero]))
    rw [hzrepr, ha']
    rfl
  · refine absurd ((hpres' _ hαsucc z).mpr (by simp [hz])) ?_
    rw [← hrepr]
    exact not_mem_succ_add_zsmul_of_proper p hxα hxSucc hxProper hpxH ⟨a, ha⟩ n hn

/-- Injectivity of a one-generator extension whose new image avoids the old range: if `φ` is
injective, `p x ∈ S`, `p w = φ (p x)` and `w ∉ φ S`, then the extension of `φ` to `S + ⟨x⟩`
sending `x` to `w` is injective. If `n w ∈ φ S` with `p ∤ n`, then `w ∈ φ S` by Bézout,
since `p w ∈ φ S`.

The high branches of the countdowns use this form, where `x` and `w` need not have the same
height. -/
theorem socle_extend_build_map_injective_of_not_mem_range
    {S : AddSubgroup B} (φ : S →+ (⊤ : AddSubgroup A))
    (hφ : Function.Injective φ)
    {x : B} (hpxS : p • x ∈ S)
    {w : A}
    (hpw : p • w = (φ ⟨p • x, hpxS⟩ : A))
    (hw : w ∉ AddMonoidHom.range
      ((⊤ : AddSubgroup A).subtype.comp φ))
    (φ' : adjoinElem S x →+ (⊤ : AddSubgroup A))
    (hφS : ∀ a : S,
      (φ' ⟨a, le_adjoinElem S x a.property⟩ : A) = (φ a : A))
    (hφx : (φ' ⟨x, mem_adjoinElem_right S x⟩ : A) = w) :
    Function.Injective φ' := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨a, n, hzrepr, hmap⟩ := adjoinElem_apply_eq φ φ' hφS hφx z
  rw [hz, ZeroMemClass.coe_zero, eq_comm, add_eq_zero_iff_neg_eq] at hmap
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    let b : S := a + k • ⟨p • x, hpxS⟩
    have hzold : z = ⟨b, le_adjoinElem S x b.property⟩ :=
      Subtype.ext (by simp [b, hzrepr, mul_zsmul'])
    have hb : b = 0 := hφ (Subtype.ext (by rw [← hφS b, ← hzold, hz, map_zero]))
    rw [hzold, hb]
    rfl
  · exact absurd (dvd_of_zsmul_mem_of_not_mem (p := p) hw ⟨⟨p • x, hpxS⟩, hpw.symm⟩ n
      ⟨-a, by simp [hmap]⟩) hn

omit hp in
/-- Injectivity above the full socle: if `P(B) ≤ H` and `φ` is injective on `H`, then every
extension of `φ` to `H + ⟨x⟩` with `p x ∈ H` is injective. If `z` is in the kernel then
`p z ∈ H` lies in the kernel of `φ`, so `p z = 0`, hence `z ∈ P(B) ≤ H` and `z = 0`. -/
theorem socle_extend_build_map_injective
    {H : AddSubgroup B} (hSocle : pSocleAt p 0 (G := B) ≤ H)
    (φ : H →+ (⊤ : AddSubgroup A)) (hφ : Function.Injective φ)
    {x : B} (hpxH : p • x ∈ H)
    (φ' : adjoinElem H x →+ (⊤ : AddSubgroup A))
    (hφH : ∀ a : H,
      (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) :
    Function.Injective φ' := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨a, ha, n, hrepr⟩ := mem_adjoinElem_iff.1 z.property
  have hpzH : p • (z : B) ∈ H := by
    rw [← hrepr, nsmul_add, smul_comm p n x]
    exact H.add_mem (H.nsmul_mem ha p) (H.zsmul_mem hpxH n)
  have hpz : (⟨_, hpzH⟩ : H) = 0 := hφ (Subtype.ext (by
    rw [← hφH ⟨_, hpzH⟩, show (⟨p • (z : B), _⟩ : adjoinElem H x) = p • z from rfl,
      map_nsmul, hz]
    simp))
  have hzH : (z : B) ∈ H :=
    hSocle ((mem_pSocleAt p 0 _).2 ⟨congrArg Subtype.val hpz, by simp [ulmSubgroup_zero]⟩)
  have hz0 : (⟨_, hzH⟩ : H) = 0 := hφ (Subtype.ext (by
    rw [map_zero, ← hφH ⟨_, hzH⟩]
    exact congrArg Subtype.val hz))
  exact Subtype.ext (by simpa using congrArg Subtype.val hz0)

/-! ### The free climb -/

/-- A stage of the free climb: an injective height-nondecreasing homomorphism from a finite
subgroup of `B` containing the socle `P(B)` into `A`. -/
structure FreeClimbStage (p : ℕ) [Fact p.Prime]
    (B A : Type u) [AddCommGroup B] [AddCommGroup A] where
  source : AddSubgroup B
  source_finite : Set.Finite (source : Set B)
  map : source →+ (⊤ : AddSubgroup A)
  map_injective : Function.Injective map
  floor : IsHeightFloorOn p map
  socle_le : pSocleAt p (0 : Ordinal.{0}) (G := B) ≤ source

/-- The stage `t` extends the stage `s`: its domain contains that of `s` and its map restricts
to the map of `s`. -/
structure FreeClimbStage.Extends
    (s t : FreeClimbStage p B A) : Prop where
  source_le : s.source ≤ t.source
  map_eq : ∀ x : s.source,
    (t.map ⟨(x : B), source_le x.property⟩ : A) = (s.map x : A)

namespace FreeClimbStage.Extends

theorem refl (s : FreeClimbStage p B A) : FreeClimbStage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

theorem trans {s t u : FreeClimbStage p B A}
    (hst : FreeClimbStage.Extends p s t)
    (htu : FreeClimbStage.Extends p t u) :
    FreeClimbStage.Extends p s u :=
  ⟨hst.source_le.trans htu.source_le, fun x ↦ (htu.map_eq _).trans (hst.map_eq x)⟩

end FreeClimbStage.Extends

/-- One step of the free climb: if `p g` lies in the domain of a stage `s`, then `s` extends to a
stage whose domain contains `g`. Following Kaplansky, `g` is replaced by a proper
representative `x` of `g + H` of height `α`, and `x` is sent to a root `w ∈ A_α` of `φ (p x)`. -/
theorem FreeClimbStage.extend_one
    (hB : IsReducedPGroup p B)
    (s : FreeClimbStage p B A) (g : B)
    (hpg : p • g ∈ s.source) :
    ∃ t : FreeClimbStage p B A,
      FreeClimbStage.Extends p s t ∧ g ∈ t.source := by
  by_cases hg : g ∈ s.source
  · exact ⟨s, FreeClimbStage.Extends.refl p s, hg⟩
  obtain ⟨x, hxg, hxProper, -⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite g
  have hx : x ∉ s.source := fun hxH ↦ hg (by simpa using s.source.sub_mem hxH hxg)
  have hpx : p • x ∈ s.source := by
    simpa [smul_sub] using s.source.add_mem hpg (s.source.nsmul_mem hxg p)
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  obtain ⟨α, hxα, hxSucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hB hx0
  have hySucc := s.floor (Order.succ α) ⟨p • x, hpx⟩ (by
    rw [ulmSubgroup_succ]
    exact ⟨x, hxα, rfl⟩)
  rw [ulmSubgroup_succ] at hySucc
  obtain ⟨w, hwα, hpw⟩ := hySucc
  obtain ⟨φ', hφH, -, hφfloor⟩ :=
    socle_extend_build_map_heightFloor p s.map s.floor hx hpx hpw hxα hxSucc hwα hxProper
  refine ⟨⟨adjoinElem s.source x, adjoinElem_finite (p := p) hB.primary s.source_finite x, φ',
    socle_extend_build_map_injective p s.socle_le s.map s.map_injective hpx φ' hφH, hφfloor,
    s.socle_le.trans (le_adjoinElem s.source x)⟩, ⟨le_adjoinElem s.source x, hφH⟩, ?_⟩
  simpa using sub_mem (mem_adjoinElem_right s.source x) (le_adjoinElem s.source x hxg)

/-- Every stage extends to one whose domain contains a prescribed `g ∈ B`, by adjoining
`p^{n-1} g, …, p g, g` in turn, where `p^n g = 0`. -/
theorem FreeClimbStage.extend_to_mem
    (hB : IsReducedPGroup p B)
    (s : FreeClimbStage p B A) (g : B) :
    ∃ t : FreeClimbStage p B A,
      FreeClimbStage.Extends p s t ∧ g ∈ t.source := by
  suffices ∀ n : ℕ, ∀ t : FreeClimbStage p B A, p ^ n • g ∈ t.source →
      ∃ u : FreeClimbStage p B A, FreeClimbStage.Extends p t u ∧ g ∈ u.source by
    obtain ⟨n, hn⟩ := hB.primary g
    exact this n s (by simp [hn])
  intro n
  induction n with
  | zero => exact fun t hg ↦ ⟨t, FreeClimbStage.Extends.refl p t, by simpa using hg⟩
  | succ n ih =>
      intro t hpow
      obtain ⟨t₁, htt₁, hy₁⟩ := t.extend_one p hB (p ^ n • g) (by
        simpa [pow_succ, mul_smul, Nat.mul_comm] using hpow)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      exact ⟨t₂, htt₁.trans p ht₁t₂, hg₂⟩

/-- Every stage extends to one whose domain contains every element of a given finite list. -/
theorem FreeClimbStage.extend_list
    (hB : IsReducedPGroup p B)
    (s : FreeClimbStage p B A) (l : List B) :
    ∃ t : FreeClimbStage p B A,
      FreeClimbStage.Extends p s t ∧
      ∀ g ∈ l, g ∈ t.source := by
  induction l generalizing s with
  | nil => exact ⟨s, FreeClimbStage.Extends.refl p s, by simp⟩
  | cons g l ih =>
      obtain ⟨t₁, hst₁, hg₁⟩ := s.extend_to_mem p hB g
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      refine ⟨t₂, hst₁.trans p ht₁t₂, ?_⟩
      simpa using ⟨ht₁t₂.source_le hg₁, hlt₂⟩

/-- The free climb: for a finite `p`-group `B`, an injective height-nondecreasing
homomorphism `H → A` whose domain contains the socle `P(B)` extends to an injective
height-nondecreasing homomorphism `B → A`. -/
theorem finite_free_climb
    [Finite B] (hB : IsReducedPGroup p B)
    (H : AddSubgroup B)
    (hSocle : pSocleAt p (0 : Ordinal.{0}) (G := B) ≤ H)
    (φ : H →+ (⊤ : AddSubgroup A))
    (hφ : Function.Injective φ) (hfloor : IsHeightFloorOn p φ) :
    ∃ f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : H, (f ⟨(x : B), trivial⟩ : A) = (φ x : A) := by
  let := Fintype.ofFinite B
  obtain ⟨t, hst, hall⟩ := FreeClimbStage.extend_list p hB
    ⟨H, Set.toFinite _, φ, hφ, hfloor, hSocle⟩ Finset.univ.toList
  let ι : (⊤ : AddSubgroup B) →+ t.source :=
    { toFun := fun x ↦ ⟨x, hall x (by simp)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨t.map.comp ι, t.map_injective.comp fun _ _ hxy ↦ Subtype.ext congr($hxy.1),
    fun β x ↦ t.floor β (ι x), hst.map_eq⟩

end FreeClimb

section ReverseSocleSelector

/-! ### The socle and room maps of an embedding, for necessity -/

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {F : AddSubgroup B} {E : AddSubgroup A}

/-- A socle map `Φ : P(B) → P(A)` that respects the marked height equations and induces `L` on
the rooms `P(B)/(F ∩ P(B)) → P(A)/(E ∩ P(A))` sends each basis vector `b i` of reach `r i`
into its admissible affine set: `L (b i)` differs from the base map at `b i` by an element of
the image of `R_{r i}(A, E)`. This is the converse of the Rado selection and is used for
necessity: an existing embedding yields a transversal of the admissible sets. -/
theorem affineAccess_of_heightCompatible_socle_map
    (φ : F →+ E) (hfloor : IsHeightFloorOn p φ)
    {I : Type v}
    (b : Basis I (ZMod p) (room p F 0)) (r : I → Ordinal.{0})
    (hcompat : HeightRado.CompatibleWithReach b r (reachableSubspace p F))
    (Φ : pSocleAt p 0 (G := B) →ₗ[ZMod p] pSocleAt p 0 (G := A))
    (L : room p F 0 →ₗ[ZMod p] room p E 0)
    (hquot : (roomSubmodule p E 0).mkQ.comp Φ =
      L.comp (roomSubmodule p F 0).mkQ)
    (hheight : SocleLift.IsMarkedHeightFloor p φ Φ) :
    ∀ i, L (b i) ∈ HeightRado.affineAccess
      (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
      (roomSubspace p E) b r i := by
  intro i
  let x := SocleLift.sourceBasisSocle p b r hcompat i
  let e := SocleLift.sourceBasisAnchor p b r hcompat i
  have hxe : (x : B) - (e : B) ∈ ulmSubgroup p (r i) :=
    SocleLift.sourceBasisSocle_sub_anchor_mem p b r hcompat i
  have hy : (Φ x : A) - (φ e : A) ∈ ulmSubgroup p (r i) :=
    hheight (r i) x e hxe
  let y : reachableNum p E 0 (r i) :=
    ⟨(Φ x : A), ⟨(Φ x).property,
      (AddSubgroup.mem_sup).2
        ⟨(φ e : A), (φ e).property,
          (Φ x : A) - (φ e : A), hy, by abel⟩⟩⟩
  let q : reachableSpace p E 0 (r i) :=
    (reachableDenSubmodule p E 0 (r i)).mkQ y
  have hqroom : reachableToRoomZeroLinearMap p E (r i) q = L (b i) := by
    rw [← SocleLift.sourceBasisSocle_mkQ p b r hcompat]
    exact LinearMap.ext_iff.mp hquot x
  have hqjump : reachableToJumpLinearMap p E (r i) q =
      HeightCell.basisJumpTarget p φ hfloor b r hcompat i := by
    rw [reachableToJumpLinearMap_mk_of_anchor p E (r i) y (φ e : A) (φ e).property hy,
      HeightCell.basisJumpTarget, ← SocleLift.sourceBasisNum_mk p b r hcompat i,
      reachableToJumpLinearMap_mk_of_anchor p F (r i) (SocleLift.sourceBasisNum p b r hcompat i)
        (e : B) e.property hxe]
    exact congrArg QuotientAddGroup.mk (Subtype.ext congr($(map_nsmul φ p e).1).symm)
  let q₀ := HeightCell.targetAtReach p φ hfloor b r hcompat i
  have hdiffroom := (reachableToRoomZero_mem_roomSubspace_iff p E (r i) (q - q₀)).2 (by
    simp [hqjump, q₀, HeightCell.targetAtReach_residue p φ hfloor b r hcompat])
  change L (b i) -
      HeightCell.heightCellBaseMap p φ hfloor b r hcompat (b i) ∈
        roomSubspace p E (r i)
  simpa [map_sub, hqroom, q₀, HeightCell.heightCellBaseMap_basis] using
    hdiffroom

/-- The restriction `P(B) → P(A)` of a homomorphism `f : B → A` to the socles, as a
`ℤ/p`-linear map. -/
noncomputable def wholeSocleMap
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A)) :
    pSocleAt p (0 : Ordinal.{0}) (G := B) →ₗ[ZMod p]
      pSocleAt p (0 : Ordinal.{0}) (G := A) :=
  ({
    toFun := fun x ↦ ⟨(f ⟨(x : B), trivial⟩ : A), by
      rw [mem_pSocleAt]
      constructor
      · have hx0 : p • (x : B) = 0 :=
          (mem_pSocleAt p 0 (x : B)).1 x.property |>.1
        have hxTop : p • (⟨(x : B), trivial⟩ : (⊤ : AddSubgroup B)) = 0 :=
          Subtype.ext hx0
        have hf0 := congrArg (fun z : (⊤ : AddSubgroup A) ↦ (z : A))
          (congrArg f hxTop)
        simpa using hf0
      · simp [ulmSubgroup_zero]⟩
    map_zero' := by
      apply Subtype.ext
      change (f (0 : (⊤ : AddSubgroup B)) : A) = 0
      rw [map_zero]
      rfl
    map_add' := by
      intro x y
      apply Subtype.ext
      change (f (⟨(x : B), trivial⟩ + ⟨(y : B), trivial⟩) : A) =
        (f ⟨(x : B), trivial⟩ : A) + (f ⟨(y : B), trivial⟩ : A)
      rw [map_add]
      rfl
  } : pSocleAt p (0 : Ordinal.{0}) (G := B) →+
      pSocleAt p (0 : Ordinal.{0}) (G := A)).toZModLinearMap p

@[simp] theorem wholeSocleMap_coe
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (x : pSocleAt p (0 : Ordinal.{0}) (G := B)) :
    (wholeSocleMap p f x : A) = (f ⟨(x : B), trivial⟩ : A) := rfl

/-- The socle restriction of an injective homomorphism is injective. -/
theorem wholeSocleMap_injective
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f) : Function.Injective (wholeSocleMap p f) :=
  fun _ _ hxy ↦ Subtype.ext congr($(hf (Subtype.ext congr($hxy.1))).1)

/-- If `f : B → A` is height-nondecreasing and extends `φ`, its socle restriction respects the
marked height equations: `x - e ∈ B_β` implies `f x - φ e ∈ A_β` for `x ∈ P(B)`, `e ∈ F`. -/
theorem wholeSocleMap_isMarkedHeightFloor
    (φ : F →+ E)
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hffloor : IsHeightFloorOn p f)
    (hext : ∀ e : F, (f ⟨(e : B), trivial⟩ : A) = (φ e : A)) :
    SocleLift.IsMarkedHeightFloor p φ (wholeSocleMap p f) := by
  intro β x e hxe
  rw [wholeSocleMap_coe, ← hext e]
  simpa using hffloor β (⟨x, trivial⟩ - ⟨e, trivial⟩) (by simpa using hxe)

/-- The linear map `P(B)/(F ∩ P(B)) → P(A)/(E ∩ P(A))` induced on the rooms at level `0` by a
homomorphism `f : B → A` extending `φ : F → E`. -/
noncomputable def wholeRoomMap
    (φ : F →+ E)
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hext : ∀ e : F, (f ⟨(e : B), trivial⟩ : A) = (φ e : A)) :
    room p F 0 →ₗ[ZMod p] room p E 0 :=
  (roomSubmodule p F 0).mapQ (roomSubmodule p E 0)
    (wholeSocleMap p f) (by
      intro x hx
      constructor
      · change (wholeSocleMap p f x : A) ∈ E
        let e : F := ⟨(x : B), hx.1⟩
        rw [wholeSocleMap_coe, hext e]
        exact (φ e).property
      · exact (wholeSocleMap p f x).property)

/-- `wholeRoomMap` is induced by `wholeSocleMap`: the square with the two quotient maps
commutes. -/
theorem wholeRoomMap_quotient
    (φ : F →+ E)
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hext : ∀ e : F, (f ⟨(e : B), trivial⟩ : A) = (φ e : A)) :
    (roomSubmodule p E 0).mkQ.comp (wholeSocleMap p f) =
      (wholeRoomMap p φ f hext).comp (roomSubmodule p F 0).mkQ :=
  (Submodule.mapQ_mkQ _ _ _).symm

/-- If `E = φ F`, the room map induced by an injective extension `f : B → A` of `φ` is
injective. The hypothesis `E = φ F` matters: a larger `E` makes the target room smaller. -/
theorem wholeRoomMap_injective
    (φ : F →+ E) (hφsurj : Function.Surjective φ)
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f)
    (hext : ∀ e : F, (f ⟨(e : B), trivial⟩ : A) = (φ e : A)) :
    Function.Injective (wholeRoomMap p φ f hext) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
  change wholeRoomMap p φ f hext ((roomSubmodule p F 0).mkQ x) = 0 at hx
  rw [← LinearMap.comp_apply, ← wholeRoomMap_quotient, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he⟩ := hφsurj ⟨_, hx.1⟩
  have hxe : (x : B) = e := congr($(hf (Subtype.ext ((hext e).trans congr($he.1)).symm :
      f ⟨(x : B), trivial⟩ = f ⟨(e : B), trivial⟩)).1)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨by simp [hxe], x.property⟩

end ReverseSocleSelector

section FiniteSufficiency

/-! ### The criterion -/

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- Sufficiency of the room–kernel inequality: let `B` be a finite `p`-group and `A` a finite
abelian group. If `φ : F → E` is injective and height-nondecreasing and
`dim R_β(B, F) + dim ker ḡ_β ≤ dim R_β(A, E)` for every `β`, then `φ` extends to an injective
height-nondecreasing homomorphism `B → A`.

The proof is the socle step followed by the free climb. Finiteness of `A` makes the target
room finite-dimensional, as the Rado selection used here requires; see
`LocalFiniteEmbedding.exists_finiteChallenge_embedding_of_reachableKernelRoomBudget` for a
version with arbitrary `A`. -/
theorem exists_finite_embedding_of_kernelRoomBudget
    [Finite A] [Finite B]
    (hB : IsReducedPGroup p B)
    (F : AddSubgroup B) (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (hbudget : ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F, (f ⟨(x : B), trivial⟩ : A) = (φ x : A) := by
  have := room_finiteDimensional p F
  have := room_finiteDimensional p E
  obtain ⟨s, b, hs, r, hcompat⟩ := exists_reachable_basis_compatibleWithReach p hB.primary F
  let : Fintype s := @Fintype.ofFinite s hs
  obtain ⟨L, Φ, hL, haccess, hΦ, hmark, hquot, hheight⟩ :=
    SocleLift.exists_injective_heightCompatible_socle_lift_of_budget
      p φ hφ hfloor b r hcompat hbudget
  obtain ⟨g₁, hg₁inj, hg₁floor, hgF, hgP⟩ :=
    exists_injective_heightFloor_markedSocleExtension p φ hφ Φ hΦ hmark hheight
  obtain ⟨f, hfinj, hffloor, hfD⟩ := finite_free_climb p hB (markedSocleDomain p F)
    (fun _ ↦ AddSubgroup.mem_sup_right) g₁ hg₁inj hg₁floor
  exact ⟨f, hfinj, hffloor,
    fun x ↦ (hfD ⟨x, AddSubgroup.mem_sup_left x.property⟩).trans (hgF x)⟩

/-- Necessity of the room–kernel inequality: for finite `B` and `A` and `E = φ F`, if `φ`
extends to an injective height-nondecreasing homomorphism `B → A`, then
`dim R_β(B, F) + dim ker ḡ_β ≤ dim R_β(A, E)` for every `β`. -/
theorem kernelRoomBudget_of_finite_embedding
    [Finite A] [Finite B]
    (hB : IsReducedPGroup p B)
    (F : AddSubgroup B) (E : AddSubgroup A)
    (φ : F →+ E) (hφsurj : Function.Surjective φ)
    (hfloor : IsHeightFloorOn p φ)
    (f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A))
    (hf : Function.Injective f) (hffloor : IsHeightFloorOn p f)
    (hext : ∀ x : F, (f ⟨(x : B), trivial⟩ : A) = (φ x : A)) :
    ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β) := by
  have := room_finiteDimensional p F
  have := room_finiteDimensional p E
  obtain ⟨s, b, hs, r, hcompat⟩ := exists_reachable_basis_compatibleWithReach p hB.primary F
  let : Fintype s := @Fintype.ofFinite s hs
  have hfin := HeightRado.kernel_budget_of_hasInjectiveRealization
    (HeightCell.heightCellBaseMap p φ hfloor b r hcompat)
    (reachableSubspace p F) (roomSubspace p E) b r hcompat
    (fun _ _ h ↦ roomSubspace_antitone p E h)
    ⟨_, wholeRoomMap_injective p φ hφsurj f hf hext,
      affineAccess_of_heightCompatible_socle_map p φ hfloor b r hcompat _ _
        (wholeRoomMap_quotient p φ f hext)
        (wholeSocleMap_isMarkedHeightFloor p φ f hffloor hext)⟩
  intro β
  rw [KernelRoom.KernelRoomBudgetAt.iff_selectorKernelRank_le,
    ← HeightCell.heightCellBaseMap_residueKernel_rank p φ hfloor b r hcompat β,
    ← roomSubspace_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank]
  exact_mod_cast hfin β

/-- The finite marked-embedding criterion: for a finite `p`-group `B`, a finite abelian group
`A`, and an injective
height-nondecreasing `φ : F → E` with `E = φ F`, `φ` extends to an injective
height-nondecreasing homomorphism `B → A` if and only if the room–kernel inequality
`dim R_β(B, F) + dim ker ḡ_β ≤ dim R_β(A, E)` holds at every ordinal `β`. -/
theorem finite_embedding_iff_kernelRoomBudget
    [Finite A] [Finite B]
    (hB : IsReducedPGroup p B)
    (F : AddSubgroup B) (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hφsurj : Function.Surjective φ)
    (hfloor : IsHeightFloorOn p φ) :
    (∃ f : (⊤ : AddSubgroup B) →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F, (f ⟨(x : B), trivial⟩ : A) = (φ x : A)) ↔
    ∀ β : Ordinal.{0},
      KernelRoom.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β) :=
  ⟨fun ⟨f, hf, hffloor, hext⟩ ↦
    kernelRoomBudget_of_finite_embedding p hB F E φ hφsurj hfloor f hf hffloor hext,
    exists_finite_embedding_of_kernelRoomBudget p hB F E φ hφ hfloor⟩

end FiniteSufficiency

end FiniteEmbedding
