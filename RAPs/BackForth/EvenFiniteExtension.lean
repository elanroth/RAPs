/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.EvenHighCountdown
import RAPs.BackForth.LocalFiniteEmbedding

/-!
# The even case of sufficiency: answering a finite challenge

Let `G` and `H` be reduced abelian `p`-groups with tuples `ā` in `G` and `b̄` in `H`, and let
`g : ⟨b̄⟩ → ⟨ā⟩` be the isomorphism of the even algebraic condition at `α`. By definition,
`(G, ā) ≤_{2α+2} (H, b̄)` holds when every finite tuple `c̄` in `H` has an answer `d̄` in `G` with
`(H, b̄c̄) ≤_{2α+1} (G, ād̄)`: the challenge is posed in the right-hand group, and at the
predecessor level the two groups exchange places. This file proves the even case of the
sufficiency direction of the main theorem: for countable groups, the even algebraic condition
provides for every challenge `c̄` an answer `d̄` together with the odd algebraic condition at `α`
for `(H, b̄c̄)` and `(G, ād̄)`. With the odd case at the same `α` this gives `≤_{2α+2}`.

The answer is built by extending `g` to `D = ⟨b̄c̄⟩`, as in the even case of the paper.

1. The high part `D_hi = ⟨b̄⟩ + (D ∩ H_{ωα})` is embedded into `G` by the finite countdown of
   `RAPs.BackForth.EvenHighCountdown`. The embedding `f` preserves heights below `ωα` and
   satisfies `min (h(f x), ωα + ω) ≤ h(x)`.
2. The rest of `D` lies below height `ωα`. It is added by the cutoff climb of
   `RAPs.BackForth.LocalFiniteEmbedding`, which keeps heights below `ωα`.
3. The inverse of the resulting isomorphism `D ≅ ⟨ād̄⟩` satisfies the odd height clause. Its
   room–kernel inequality is checked on the two branches of the even length clause. If the
   lengths are below `ωα + ω`, the map preserves heights below `ωα + ω`, so its jump kernels
   vanish and the room inequality passes from `⟨ā⟩, ⟨b̄⟩` to the enlarged subgroups. Otherwise
   both rooms are `ℵ₀` and the jump kernel is finite.

## Main definitions

* `EvenFiniteTupleOddResponses`: every challenge `c̄` in `H` has an answer `d̄` in `G` such that
  the odd condition holds for `(H, b̄c̄)` and `(G, ād̄)`.
* `EvenFiniteTupleOddCoreData`, `EvenFiniteTupleOddMapData`: an answer together with the
  isomorphism `⟨ād̄⟩ → ⟨b̄c̄⟩`, its height clause and (for the second) its room–kernel inequality.
* `EvenFiniteTupleHighMapData`: the embedding of the high part `D_hi` produced in step 1.
* `EvenFiniteTupleOddMapData.toOddData`: the odd condition data for the enlarged tuples.

## Main statements

* `exists_evenFiniteTupleHighMapData`, `exists_evenFiniteTupleOddCoreData`: steps 1 and 2.
* `EvenFiniteTupleOddCoreData.kernel_room_of_countable`: step 3.
* `evenFiniteTupleOddResponses_of_strongEvenData`, `evenFiniteTupleOddResponses_of_evenData`:
  the even condition, in either of its two forms, answers every challenge.
* `bf_even_of_evenFiniteTupleOddResponses_of_oddSufficiency`: answers to every challenge plus
  the odd case at `α` give `≤_{2α+2}`.
* `bf_even_of_evenData_of_oddSufficiency`: the even case of sufficiency, given the odd case.
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]

namespace AlgebraicBFConditions

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

/-- An answer `d̄` in `G` to the challenge `c̄` in `H`, with an isomorphism
`⟨ād̄⟩ → ⟨b̄c̄⟩` matching the tuples that satisfies the height clause of the odd condition at `α`
(with `G` and `H` exchanged). It is all of the odd data for `(H, b̄c̄)` and `(G, ād̄)` except the
room–kernel inequality, which is added in `EvenFiniteTupleOddMapData`. -/
structure EvenFiniteTupleOddCoreData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H) : Type u where
  /-- The answer `d̄` to the challenge `c̄`. -/
  response : Fin m → G
  /-- The isomorphism `⟨ād̄⟩ → ⟨b̄c̄⟩` sending each entry of `ād̄` to the matching entry
  of `b̄c̄`. -/
  iso : TupleIsoMap (Fin.append b c) (Fin.append a response)
  /-- The odd height clause at `α`: `h(x) = h(iso x) < ωα`, or `h(x) ≥ ωα` and
  `h(iso x) ≥ min (h(x), ωα + ω)`. -/
  heights : ∀ x : tupleSubgroup (Fin.append a response),
    (ulmHeight p (x : G) = ulmHeight p (iso.equiv x : H) ∧
      ulmHeight p (x : G) < ω * α) ∨
    (ω * α ≤ ulmHeight p (x : G) ∧
      min (ulmHeight p (x : G))
          ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
        ulmHeight p (iso.equiv x : H))
  /-- If `λ_H < ωα + ω`, the isomorphism preserves heights below `ωα + ω`. -/
  short_presBelowCap :
    (ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω →
      IsHeightPresBelowOn p iso.equiv.toAddMonoidHom (ω * α + ω)

/-- An answer `d̄` to the challenge `c̄` together with the parts of the odd condition for
`(H, b̄c̄)` and `(G, ād̄)` that involve the enlarged subgroups: the isomorphism
`⟨ād̄⟩ → ⟨b̄c̄⟩`, its height clause, and the room–kernel inequality on `[ωα, ωα + ω)`. The length
and Ulm clauses do not mention the tuples and are inherited from the even data
(`EvenFiniteTupleOddMapData.toOddData`). -/
structure EvenFiniteTupleOddMapData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H) : Type u
    extends EvenFiniteTupleOddCoreData p hG hH C c where
  /-- The room–kernel inequality of the odd condition, for every `β ∈ [ωα, ωα + ω)`:
  `dim R_β(G, ⟨ād̄⟩) + dim ker ḡ_β ≤ dim R_β(H, ⟨b̄c̄⟩)`. -/
  kernel_room :
    ∀ (β : Ordinal.{0}) (_hβ : ω * α ≤ β) (hβ' : β < ω * α + ω),
      roomInvariant p (tupleSubgroup (Fin.append a response)) β +
        jumpKernelInvariant p (iso.equiv.toAddMonoidHom)
          (heightFloorAt_of_heights p iso heights (Order.succ β)
            (Order.succ_le_of_lt hβ'))
          (heightFloorAt_of_heights p iso heights β (le_of_lt hβ')) ≤
        roomInvariant p (tupleSubgroup (Fin.append b c)) β

/-- The subgroup `D = ⟨b̄c̄⟩` of `H` generated by the tuple and the challenge. -/
abbrev evenFiniteTupleChallengeSubgroup
    (b : Fin n → H) {m : ℕ} (c : Fin m → H) : AddSubgroup H :=
  tupleSubgroup (Fin.append b c)

/-- The high part `D_hi = ⟨b̄⟩ + (D ∩ H_{ωα})` of `D = ⟨b̄c̄⟩`. It is embedded first, by the
finite countdown; the elements of `D` outside `D_hi` all have height below `ωα`. -/
abbrev evenFiniteTupleHighSubgroup
    (α : Ordinal.{0}) (b : Fin n → H)
    {m : ℕ} (c : Fin m → H) : AddSubgroup H :=
  tupleSubgroup b ⊔
    (evenFiniteTupleChallengeSubgroup b c ⊓
      ulmSubgroup p (ω * α) (G := H))

/-- An injective homomorphism `f : D_hi → G` extending `g` on `⟨b̄⟩` that preserves heights
below `ωα` (below `ωα + ω` when `λ_H < ωα + ω`) and satisfies
`min (h(f x), ωα + ω) ≤ h(x)`. It need not be height nondecreasing: this is the invariant of the
countdown in the even long case of the paper. -/
structure EvenFiniteTupleHighMapData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H) : Type u where
  /-- The embedding `f : D_hi → G`. -/
  map : evenFiniteTupleHighSubgroup p α b c →+ (⊤ : AddSubgroup G)
  /-- `f` is injective. -/
  map_injective : Function.Injective map
  /-- `f` preserves heights below `ωα`. -/
  presBelow : IsHeightPresBelowOn p map (ω * α)
  /-- If `λ_H < ωα + ω`, then `f` preserves heights below `ωα + ω`. -/
  short_presBelowCap :
    (ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω →
      IsHeightPresBelowOn p map (ω * α + ω)
  /-- `min (h(f x), ωα + ω) ≤ h(x)` for every `x ∈ D_hi`. -/
  reverse_floor : ∀ x : evenFiniteTupleHighSubgroup p α b c,
    min (ulmHeight p (map x : G))
        ((ω * α + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ulmHeight p (x : H)
  /-- `f` agrees with `g` on `⟨b̄⟩`. -/
  mark : ∀ x : tupleSubgroup b,
    (map ⟨(x : H), AddSubgroup.mem_sup_left x.property⟩ : G) =
      (C.iso.equiv x : G)

/-- Step 1 of the even construction: the finite countdown embeds the high part `D_hi` of every
challenge. Only the finiteness of `D = ⟨b̄c̄⟩` is used, not any property of `G` or `H` beyond
the even data. -/
theorem exists_evenFiniteTupleHighMapData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleHighMapData p hG hH C c) := by
  obtain ⟨f, hfinj, hpres, hshortPres, hreverse, hmark⟩ :=
    EvenHighCountdown.finite_countdown_within p hG hH C (evenFiniteTupleHighSubgroup p α b c)
      ((tupleSubgroup_finite p hH.primary (Fin.append b c)).subset
        (sup_le (tupleSubgroup_le_append_left b c) inf_le_left)) le_sup_left
  exact ⟨⟨f, hfinj, hpres, hshortPres, hreverse, hmark⟩⟩

/-- Step 2 of the even construction: an embedding of the high part `D_hi` extends to all of
`D = ⟨b̄c̄⟩`, giving an answer `d̄` and an isomorphism `⟨ād̄⟩ → ⟨b̄c̄⟩` with the odd height
clause. The remaining elements of `D` have height below `ωα` and are added by the cutoff climb,
which preserves heights below `ωα`; the odd clause is then read off for the inverse map. -/
theorem exists_evenFiniteTupleOddCoreData_of_highMap
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H)
    (M : EvenFiniteTupleHighMapData p hG hH C c) :
    Nonempty (EvenFiniteTupleOddCoreData p hG hH C c) := by
  let D : AddSubgroup H := evenFiniteTupleChallengeSubgroup b c
  let Dhi : AddSubgroup H := evenFiniteTupleHighSubgroup p α b c
  have hD : Set.Finite (D : Set H) :=
    tupleSubgroup_finite p hH.primary (Fin.append b c)
  have hDhiD : Dhi ≤ D := sup_le (tupleSubgroup_le_append_left b c) inf_le_left
  -- Step 1: extend `M.map` from `D_hi` to an embedding `f : D → G` that preserves heights
  -- below `ωα`; this is possible since every element of `D` of height `≥ ωα` lies in `D_hi`.
  let s : LocalFiniteEmbedding.LocalCutoffPresStage p (A := G) D (ω * α) :=
    { source := Dhi
      source_le := hDhiD
      source_finite := hD.subset hDhiD
      map := M.map
      map_injective := M.map_injective
      presBelow := M.presBelow
      tail_le := fun x hx ↦ AddSubgroup.mem_sup_right hx }
  have hbase : Order.IsSuccPrelimit (ω * α) :=
    Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  obtain ⟨f, hfinj, hfpres, hfhi⟩ :=
    LocalFiniteEmbedding.finite_cutoff_pres_climb_within p hH hD hbase C.ulm_below s
  -- Step 2: the answer is `d̄ = f(c̄)`, and `f` is an isomorphism `⟨b̄c̄⟩ ≅ ⟨ād̄⟩` of tuples.
  let fG : D →+ G := (AddSubgroup.subtype (⊤ : AddSubgroup G)).comp f
  have hfGinj : Function.Injective fG := fun x y hxy ↦ hfinj (Subtype.ext hxy)
  have hmemD (i : Fin (n + m)) : (Fin.append b c : Fin (n + m) → H) i ∈ D :=
    AddSubgroup.subset_closure (Set.mem_range_self i)
  let d : Fin m → G := fun j ↦ fG ⟨c j, by simpa using hmemD (Fin.natAdd n j)⟩
  have hgen : ∀ i : Fin (n + m),
      fG (⟨(Fin.append b c : Fin (n + m) → H) i, hmemD i⟩ : D) =
          (Fin.append a d : Fin (n + m) → G) i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)
    · simp only [Fin.append_left]
      have hb : b j ∈ tupleSubgroup b := AddSubgroup.subset_closure (Set.mem_range_self j)
      exact (hfhi ⟨b j, AddSubgroup.mem_sup_left hb⟩).trans
        ((M.mark ⟨b j, hb⟩).trans (congrArg Subtype.val (C.iso.map_gen j)))
    · simp only [Fin.append_right]
      rfl
  let forward : TupleIsoMap (Fin.append a d) (Fin.append b c) :=
    TupleIsoMap.ofInjectiveOnGenerators fG hfGinj hgen
  -- Step 3: if `λ_H < ωα + ω`, then `f` preserves heights below `ωα + ω`: on `D_hi` this is a
  -- property of `M.map`, and elsewhere heights are below `ωα`, where `f` preserves them.
  have hfPresCap (hshort : (ulmLength p (G := H) hH : Ordinal.{0}) < ω * α + ω) :
      IsHeightPresBelowOn p f (ω * α + ω) := by
    intro β hβ y
    by_cases hybase : (y : H) ∈ ulmSubgroup p (ω * α) (G := H)
    · let yhi : Dhi := ⟨y, AddSubgroup.mem_sup_right ⟨y.property, hybase⟩⟩
      rw [show (f y : G) = M.map yhi from hfhi yhi]
      exact M.short_presBelowCap hshort β hβ yhi
    · obtain ⟨γ, hyγ, hySucc⟩ := exists_ulmHeight_eq_of_ne_zero (p := p) hH
        fun hy0 : (y : H) = 0 ↦ hybase (by simp [hy0])
      have hγ : γ < ω * α := lt_of_not_ge fun h ↦ hybase (ulmSubgroup_antitone p h hyγ)
      rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight,
        ulmHeight_eq_of_mem_not_mem_succ p _ γ hyγ hySucc,
        ulmHeight_eq_of_mem_not_mem_succ p _ γ ((hfpres γ hγ y).mp hyγ)
          fun hf ↦ hySucc ((hfpres _ (hbase.succ_lt hγ) y).mpr hf)]
  -- Step 4: the odd height clause for `f⁻¹`. Below `ωα` heights match; if `h(x) ≥ ωα` for
  -- `x ∈ ⟨ād̄⟩`, then `f⁻¹ x` lies in `D_hi`, where `min (h(x), ωα + ω) ≤ h(f⁻¹ x)`.
  let reverse : TupleIsoMap (Fin.append b c) (Fin.append a d) := forward.symm
  have hmatch := heightsMatchBelow_of_heightPresBelowOn p hH hG hbase reverse
    (ExactStageTransfer.heightPresBelowOn_symm p forward.equiv hfpres)
  refine ⟨⟨d, reverse, fun x ↦ (hmatch x).imp_right fun hhigh ↦ ⟨hhigh.1, ?_⟩,
    fun h ↦ ExactStageTransfer.heightPresBelowOn_symm p forward.equiv (hfPresCap h)⟩⟩
  let y : D := forward.equiv.symm x
  have hybase : (y : H) ∈ ulmSubgroup p (ω * α) (G := H) := by
    rw [mem_ulmSubgroup_iff_le_ulmHeight]
    simpa [reverse, y] using hhigh.2
  let yhi : Dhi := ⟨y, AddSubgroup.mem_sup_right ⟨y.property, hybase⟩⟩
  have hmap : (M.map yhi : G) = x :=
    (hfhi yhi).symm.trans (congrArg Subtype.val (forward.equiv.apply_symm_apply x))
  simpa [hmap, reverse, yhi, y] using M.reverse_floor yhi

/-- Steps 1 and 2 together: every challenge `c̄` has an answer `d̄` and an isomorphism
`⟨ād̄⟩ → ⟨b̄c̄⟩` satisfying the odd height clause. -/
theorem exists_evenFiniteTupleOddCoreData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleOddCoreData p hG hH C c) :=
  (exists_evenFiniteTupleHighMapData p hG hH C c).elim
    (exists_evenFiniteTupleOddCoreData_of_highMap p hG hH C c)

/-- Step 3 of the even construction: for countable groups, if
`dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` on `[ωα, ωα + ω)`, then every answer satisfies the
room–kernel inequality `dim R_β(G, ⟨ād̄⟩) + dim ker ḡ_β ≤ dim R_β(H, ⟨b̄c̄⟩)` there. When the
lengths are below `ωα + ω`, the isomorphism preserves heights below `ωα + ω`, so the jump map is
injective and the room inequality passes to the enlarged subgroups; otherwise both rooms are
`ℵ₀` and the jump kernel is finite. -/
theorem EvenFiniteTupleOddCoreData.kernel_room_of_countable
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : EvenHighCountdown.Context p hG hH α a b}
    {m : ℕ} {c : Fin m → H}
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β ≤
        roomInvariant p (tupleSubgroup b) β)
    (R : EvenFiniteTupleOddCoreData p hG hH C c) :
    ∀ (β : Ordinal.{0}) (_hβ : ω * α ≤ β) (hβ' : β < ω * α + ω),
      roomInvariant p (tupleSubgroup (Fin.append a R.response)) β +
        jumpKernelInvariant p (R.iso.equiv.toAddMonoidHom)
          (heightFloorAt_of_heights p R.iso R.heights (Order.succ β)
            (Order.succ_le_of_lt hβ'))
          (heightFloorAt_of_heights p R.iso R.heights β (le_of_lt hβ')) ≤
        roomInvariant p (tupleSubgroup (Fin.append b c)) β := by
  intro β hbase hcap
  let F : AddSubgroup G := tupleSubgroup (Fin.append a R.response)
  let E : AddSubgroup H := tupleSubgroup (Fin.append b c)
  let φ : F →+ E := R.iso.equiv.toAddMonoidHom
  let hsucc : IsHeightFloorAt p φ (Order.succ β) :=
    heightFloorAt_of_heights p R.iso R.heights (Order.succ β)
      (Order.succ_le_of_lt hcap)
  let hβfloor : IsHeightFloorAt p φ β :=
    heightFloorAt_of_heights p R.iso R.heights β (le_of_lt hcap)
  have hFfinite : Set.Finite (F : Set G) :=
    tupleSubgroup_finite p hG.primary (Fin.append a R.response)
  have hEfinite : Set.Finite (E : Set H) :=
    tupleSubgroup_finite p hH.primary (Fin.append b c)
  change roomInvariant p F β + jumpKernelInvariant p φ hsucc hβfloor ≤
    roomInvariant p E β
  rcases C.lengths with hshort | hlong
  -- Short lengths: both isomorphisms preserve heights up to `β + 2`, so the jump kernel is
  -- zero and the room inequality transfers from `⟨ā⟩, ⟨b̄⟩` to the enlarged subgroups.
  · have hpres := R.short_presBelowCap (by simpa [← hshort.1] using hshort.2)
    have hlim := Ordinal.isSuccLimit_add (ω * α) Ordinal.isSuccLimit_omega0
    have hsuccCap : Order.succ β < ω * α + ω := hlim.succ_lt hcap
    let initial : UlmStageAt p (G := H) (H := G) β :=
      { A := tupleSubgroup b
        B := tupleSubgroup a
        hAfinite := tupleSubgroup_finite p hH.primary b
        hBfinite := tupleSubgroup_finite p hG.primary a
        e := C.iso.equiv
        hφ_at := C.presBelowCap β hcap
        hφ_succ := C.presBelowCap (Order.succ β) hsuccCap
        hφ_succSucc := C.presBelowCap _ (hlim.succ_lt hsuccCap) }
    have hforwardPres := ExactStageTransfer.heightPresBelowOn_symm p R.iso.equiv hpres
    let current : UlmStageAt p (G := H) (H := G) β :=
      { A := E
        B := F
        hAfinite := hEfinite
        hBfinite := hFfinite
        e := R.iso.equiv.symm
        hφ_at := hforwardPres β hcap
        hφ_succ := hforwardPres (Order.succ β) hsuccCap
        hφ_succSucc := hforwardPres _ (hlim.succ_lt hsuccCap) }
    rw [(jumpKernelInvariant_eq_zero_iff p φ hsucc hβfloor).2
      (jumpMap_injective_of_equiv_of_reflectsAt p R.iso.equiv hsucc hβfloor
        fun x hx ↦ (hpres β hcap x).mpr hx), add_zero]
    exact ExactStageTransfer.roomInvariant_reverse_of_initial
      p initial current (by simpa [initial] using hroom β hbase hcap)
  -- Long lengths: both rooms are `ℵ₀`, and the jump kernel of a finite subgroup is finite.
  · rw [roomInvariant_eq_aleph0_of_infinite p F hFfinite β
        (AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow p hG hlong.1 hbase hcap),
      roomInvariant_eq_aleph0_of_infinite p E hEfinite β
        (AlgBFEvenStrongCondData.infinite_pSocleAt_of_longWindow p hH hlong.2 hbase hcap)]
    exact Cardinal.add_le_aleph0.2 ⟨le_rfl,
      (jumpKernelInvariant_lt_aleph0_of_finite_source p hFfinite φ hsucc hβfloor).le⟩

/-- For countable groups, if `dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` on `[ωα, ωα + ω)`, every
challenge `c̄` has an answer with all the tuple-dependent parts of the odd condition. -/
theorem exists_evenFiniteTupleOddMapData_of_context
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β ≤
        roomInvariant p (tupleSubgroup b) β)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleOddMapData p hG hH C c) :=
  (exists_evenFiniteTupleOddCoreData p hG hH C c).elim fun R ↦
    ⟨⟨R, R.kernel_room_of_countable p hG hH hroom⟩⟩

/-- For countable groups, the strong even data answers every challenge `c̄` with all the
tuple-dependent parts of the odd condition. -/
theorem exists_evenFiniteTupleOddMapData_of_strongEvenData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    {m : ℕ} (c : Fin m → H) :
    Nonempty (EvenFiniteTupleOddMapData p hG hH
      (EvenHighCountdown.Context.ofStrong p hG hH C) c) :=
  exists_evenFiniteTupleOddMapData_of_context p hG hH _
    (C.toEvenCondData p hG hH).window.room_reverse c

/-- The odd condition data at `α` for `(H, b̄c̄)` and `(G, ād̄)`: the tuple-dependent parts come
from the answer, and the length and Ulm clauses from the even data (the even length clause
implies the odd one with the groups exchanged). -/
noncomputable def EvenFiniteTupleOddMapData.toOddData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    {C : EvenHighCountdown.Context p hG hH α a b}
    {m : ℕ} {c : Fin m → H}
    (R : EvenFiniteTupleOddMapData p hG hH C c) :
    AlgBFOddCondData p hH hG α
      (Fin.append b c) (Fin.append a R.response) := by
  exact {
    iso := R.iso
    lengths := by
      rcases C.lengths with hshort | hlong
      · rcases lt_or_ge (ulmLength p (G := H) hH : Ordinal.{0}) (ω * α) with hlt | hge
        · exact Or.inl ⟨hshort.1.symm, hlt⟩
        · exact Or.inr ⟨by simpa [hshort.1] using hge, by
            rw [← hshort.1]
            exact min_le_left _ _⟩
      · exact Or.inr ⟨le_self_add.trans hlong.1,
          (min_le_right _ _).trans hlong.2⟩
    ulm_below := fun β hβ ↦ (C.ulm_below β hβ).symm
    heights := R.heights
    kernel_room := R.kernel_room }

/-- Every finite tuple `c̄` in `H` has an answer `d̄` in `G` such that the odd algebraic
condition at `α` holds for `(H, b̄c̄)` and `(G, ād̄)`. This is the algebraic counterpart of the
definition of `(G, ā) ≤_{2α+2} (H, b̄)`, in which the challenge is posed in `H` and the groups
exchange places at the predecessor level. -/
def EvenFiniteTupleOddResponses
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (α : Ordinal.{0}) (a : Fin n → G) (b : Fin n → H) : Prop :=
  ∀ (m : ℕ) (c : Fin m → H), ∃ d : Fin m → G,
    AlgBFOddCond p hH hG α (Fin.append b c) (Fin.append a d)

/-- For countable groups, answers with the tuple-dependent parts of the odd condition for every
challenge give `EvenFiniteTupleOddResponses`. -/
theorem evenFiniteTupleOddResponses_of_mapData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    (hmap : ∀ (m : ℕ) (c : Fin m → H),
      Nonempty (EvenFiniteTupleOddMapData p hG hH C c)) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  fun m c ↦ (hmap m c).elim fun R ↦ ⟨R.response, ⟨R.toOddData p hG hH⟩⟩

/-- For countable groups, if `dim R_β(G, ⟨ā⟩) ≤ dim R_β(H, ⟨b̄⟩)` on `[ωα, ωα + ω)`, every
challenge has an answer satisfying the odd condition with the groups exchanged. -/
theorem evenFiniteTupleOddResponses_of_context
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : EvenHighCountdown.Context p hG hH α a b)
    (hroom : ∀ β : Ordinal.{0}, ω * α ≤ β → β < ω * α + ω →
      roomInvariant p (tupleSubgroup a) β ≤
        roomInvariant p (tupleSubgroup b) β) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  evenFiniteTupleOddResponses_of_mapData p hG hH C
    (fun _m c ↦ exists_evenFiniteTupleOddMapData_of_context
      p hG hH C hroom c)

/-- For countable groups, the strong even condition at `α` answers every challenge with the odd
condition at `α`, the groups exchanged. -/
theorem evenFiniteTupleOddResponses_of_strongEvenData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  evenFiniteTupleOddResponses_of_context p hG hH
    (EvenHighCountdown.Context.ofStrong p hG hH C)
    (C.toEvenCondData p hG hH).window.room_reverse

/-- For countable groups, the even condition at `α` (Hill and room form) answers every challenge
with the odd condition at `α`, the groups exchanged. -/
theorem evenFiniteTupleOddResponses_of_evenData
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b) :
    EvenFiniteTupleOddResponses p hG hH α a b :=
  evenFiniteTupleOddResponses_of_context p hG hH
    (EvenHighCountdown.Context.ofEvenData p hG hH C)
    C.window.room_reverse

/-- If every challenge has an answer satisfying the odd condition at `α`, and the odd condition
at `α` implies `≤_{2α+1}` (for all tuples, with `H` on the left), then
`(G, ā) ≤_{2α+2} (H, b̄)`. This is the unfolding of the successor step of the definition. -/
theorem bf_even_of_evenFiniteTupleOddResponses_of_oddSufficiency
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (hresponse : EvenFiniteTupleOddResponses p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v →
        BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b := by
  rw [show 2 * α + 2 = Order.succ (2 * α + 1) by
    rw [Order.succ_eq_add_one, ← one_add_one_eq_two, ← add_assoc],
    bfRel_succ]
  exact fun m c ↦ (hresponse m c).imp fun d hd ↦
    (bfRelReverse_iff_bfRel_swap _ _ _ _).2 (hOdd _ _ hd)

/-- The even case of sufficiency from the strong even condition: for countable groups, the
strong even condition at `α` implies `(G, ā) ≤_{2α+2} (H, b̄)`, given that the odd condition at
`α` implies `≤_{2α+1}`. -/
theorem bf_even_of_strongEvenData_of_oddSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenStrongCondData p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v →
        BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b :=
  bf_even_of_evenFiniteTupleOddResponses_of_oddSufficiency
    p hG hH (evenFiniteTupleOddResponses_of_strongEvenData p hG hH C) hOdd

/-- **The even case of sufficiency.** For countable groups, the even condition at `α` implies
`(G, ā) ≤_{2α+2} (H, b̄)`, given that the odd condition at `α` implies `≤_{2α+1}`. -/
theorem bf_even_of_evenData_of_oddSufficiency
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFEvenCondData p hG hH α a b)
    (hOdd : ∀ {k : ℕ} (u : Fin k → H) (v : Fin k → G),
      AlgBFOddCond p hH hG α u v →
        BFRel (2 * α + 1) k u v) :
    BFRel (2 * α + 2) n a b :=
  bf_even_of_evenFiniteTupleOddResponses_of_oddSufficiency
    p hG hH (evenFiniteTupleOddResponses_of_evenData p hG hH C) hOdd

end AlgebraicBFConditions
