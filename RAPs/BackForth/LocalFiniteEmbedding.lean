import RAPs.BackForth.LocalSocleLift

/-!
# Finite marked embeddings inside an ambient source group

The challenge subgroup `D` is finite, but all Ulm heights are computed in the
possibly infinite ambient group `B`.  The initial domain contains precisely
`F + (D ∩ P₀(B))`; the subsequent free climb is constrained to remain inside
`D`.
-/

noncomputable section

open Module Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

namespace LocalFiniteEmbedding

/-- The actual additive subgroup `D ∩ P₀(B)` corresponding to the local
challenge socle. -/
abbrev challengeSocleSubgroup (D : AddSubgroup B) : AddSubgroup B :=
  D ⊓ pSocleAt p (0 : Ordinal.{0}) (G := B)

/-- The initial local climb domain. -/
abbrev challengeSocleDomain (F D : AddSubgroup B) : AddSubgroup B :=
  F ⊔ challengeSocleSubgroup p D

variable {F D : AddSubgroup B} {E : AddSubgroup A}

/-- Convert an element of `D ∩ P₀(B)` to the linear challenge-socle type. -/
noncomputable def toChallengeSocle
    (x : challengeSocleSubgroup p D) :
    FiniteChallenge.challengeSocle p D :=
  ⟨⟨(x : B), x.property.2⟩, x.property.1⟩

@[simp] theorem toChallengeSocle_coe
    (x : challengeSocleSubgroup p D) :
    (toChallengeSocle p x : B) = (x : B) := rfl

/-- Glue the marked map on `F` to a compatible map on `D ∩ P₀(B)`. -/
theorem exists_challengeSocleExtension
    (φ : F →+ E)
    (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
      pSocleAt p 0 (G := A))
    (hmark : Φ.comp
      (LocalSocleLift.challengeDenominator p (F := F) (D := D)).subtype =
        LocalSocleLift.challengeMarkedSocleMap p φ) :
    ∃ g₁ : challengeSocleDomain p F D →+ (⊤ : AddSubgroup A),
      (∀ e : F,
        (g₁ ⟨(e : B), AddSubgroup.mem_sup_left e.property⟩ : A) =
          (φ e : A)) ∧
      (∀ x : challengeSocleSubgroup p D,
        (g₁ ⟨(x : B), AddSubgroup.mem_sup_right x.property⟩ : A) =
          (Φ (toChallengeSocle p x) : A)) := by
  let ψ : F × FiniteChallenge.challengeSocle p D →+
      challengeSocleDomain p F D :=
    { toFun := fun z ↦
        ⟨(z.1 : B) + (z.2 : B), AddSubgroup.add_mem_sup z.1.property
          ⟨z.2.property, (z.2 : pSocleAt p 0 (G := B)).property⟩⟩
      map_zero' := Subtype.ext (add_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (add_add_add_comm ..) }
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨e, he, x, hx, hex⟩ := AddSubgroup.mem_sup.mp z.property
    exact ⟨(⟨e, he⟩, ⟨⟨x, hx.2⟩, hx.1⟩), Subtype.ext hex⟩
  let χ : F × FiniteChallenge.challengeSocle p D →+ A :=
    { toFun := fun z ↦ (φ z.1 : A) + (Φ z.2 : A)
      map_zero' := by simp
      map_add' := by intro x y; simp; abel }
  have hker : ψ.ker ≤ χ.ker := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    have hz0 : (z.1 : B) + (z.2 : B) = 0 := congrArg Subtype.val hz
    have hxF : (z.2 : B) ∈ F := neg_eq_of_add_eq_zero_right hz0 ▸ F.neg_mem z.1.property
    have hΦx : (Φ z.2 : A) = (φ ⟨(z.2 : B), hxF⟩ : A) := congrArg Subtype.val
      (LinearMap.ext_iff.mp hmark ⟨z.2, hxF, (z.2 : pSocleAt p 0 (G := B)).property⟩)
    change (φ z.1 : A) + (Φ z.2 : A) = 0
    simpa [hΦx] using
      congrArg (fun y ↦ (φ y : A)) (show z.1 + ⟨(z.2 : B), hxF⟩ = 0 from Subtype.ext hz0)
  let g : challengeSocleDomain p F D →+ A :=
    ψ.liftOfSurjective hψ ⟨χ, hker⟩
  have hg : ∀ z, g (ψ z) = χ z := ψ.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv hψ) ⟨χ, hker⟩
  refine ⟨g.codRestrict ⊤ (by simp), fun e ↦ ?_, fun x ↦ ?_⟩
  · simpa [ψ, χ] using hg (e, 0)
  · simpa [ψ, χ] using hg (0, toChallengeSocle p x)

/-- The glued local socle map is injective and height-nondecreasing. -/
theorem exists_injective_heightFloor_challengeSocleExtension
    (hFD : F ≤ D)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (Φ : FiniteChallenge.challengeSocle p D →ₗ[ZMod p]
      pSocleAt p 0 (G := A))
    (hΦ : Function.Injective Φ)
    (hmark : Φ.comp
      (LocalSocleLift.challengeDenominator p (F := F) (D := D)).subtype =
        LocalSocleLift.challengeMarkedSocleMap p φ)
    (hheight : LocalSocleLift.IsChallengeMarkedHeightFloor p φ Φ) :
    ∃ g₁ : challengeSocleDomain p F D →+ (⊤ : AddSubgroup A),
      Function.Injective g₁ ∧ IsHeightFloorOn p g₁ ∧
      (∀ e : F,
        (g₁ ⟨(e : B), AddSubgroup.mem_sup_left e.property⟩ : A) =
          (φ e : A)) ∧
      (∀ x : challengeSocleSubgroup p D,
        (g₁ ⟨(x : B), AddSubgroup.mem_sup_right x.property⟩ : A) =
          (Φ (toChallengeSocle p x) : A)) := by
  obtain ⟨g₁, hgF, hgP⟩ :=
    exists_challengeSocleExtension p φ Φ hmark
  have hsplit : ∀ e (he : e ∈ F) x (hx : x ∈ challengeSocleSubgroup p D) h,
      (g₁ ⟨e + x, h⟩ : A) = φ ⟨e, he⟩ + Φ (toChallengeSocle p ⟨x, hx⟩) := by
    intro e he x hx h
    rw [← hgF, ← hgP, ← AddSubgroup.coe_add, ← map_add]
    rfl
  refine ⟨g₁, ?_, ?_, hgF, hgP⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, hz'⟩ hz
    obtain ⟨e, he, x, hx, rfl⟩ := AddSubgroup.mem_sup.mp hz'
    let eF : F := ⟨e, he⟩
    let xP := toChallengeSocle p ⟨x, hx⟩
    have htarget : (φ eF : A) + (Φ xP : A) = 0 :=
      (hsplit e he x hx hz').symm.trans (congrArg Subtype.val hz)
    have hpe : p • e = 0 := by
      have hpeF : p • eF = 0 := hφ <| by
        rw [map_nsmul, map_zero]
        apply Subtype.ext
        simpa [smul_add, show p • (Φ xP : A) = 0 from (Φ xP).property.1] using
          congrArg (p • ·) htarget
      exact congrArg Subtype.val hpeF
    let eP := toChallengeSocle p ⟨e, hFD he, hpe, by simp⟩
    have hΦe : (Φ eP : A) = (φ eF : A) := congrArg Subtype.val
      (LinearMap.ext_iff.mp hmark ⟨eP, he, (eP : pSocleAt p 0 (G := B)).property⟩)
    have hsource : eP + xP = 0 := hΦ <| by
      rw [map_add, map_zero]
      exact Subtype.ext (by simpa [hΦe] using htarget)
    exact Subtype.ext
      (congrArg (fun t : FiniteChallenge.challengeSocle p D ↦ (t : B)) hsource)
  · rintro β ⟨_, hz'⟩ hz
    obtain ⟨e, he, x, hx, rfl⟩ := AddSubgroup.mem_sup.mp hz'
    rw [hsplit e he x hx hz']
    simpa [add_comm] using
      hheight β (toChallengeSocle p ⟨x, hx⟩) (-⟨e, he⟩) (by simpa [add_comm] using hz)

/-! ### Free climb constrained to the finite challenge -/

omit hp in
/-- Local-socle containment suffices for injectivity when both the old domain
and the adjoined generator remain inside `D`. -/
theorem socle_extend_build_map_injective_within
    {H : AddSubgroup B} (hHD : H ≤ D)
    (hSocle : challengeSocleSubgroup p D ≤ H)
    (φ : H →+ (⊤ : AddSubgroup A)) (hφ : Function.Injective φ)
    {x : B} (hxD : x ∈ D) (hpxH : p • x ∈ H)
    (φ' : adjoinElem H x →+ (⊤ : AddSubgroup A))
    (hφH : ∀ a : H,
      (φ' ⟨a, le_adjoinElem H x a.property⟩ : A) = (φ a : A)) :
    Function.Injective φ' := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, ha, n, hrepr⟩ :=
    (mem_adjoinElem_iff (A := H) (g := x)).mp z.property
  have key : ∀ y : H, (φ' ⟨y, le_adjoinElem H x y.property⟩ : A) = 0 → y = 0 :=
    fun y h ↦ hφ <| by
      rw [map_zero]
      exact Subtype.ext ((hφH y).symm.trans h)
  have hpzH : p • (z : B) ∈ H := by
    rw [← hrepr, nsmul_add, smul_comm p n x]
    exact H.add_mem (H.nsmul_mem ha p) (H.zsmul_mem hpxH n)
  have hpz : p • (z : B) = 0 := congrArg Subtype.val <| key ⟨_, hpzH⟩ <|
    (congrArg Subtype.val (map_nsmul φ' p z)).trans (by simp [hz])
  have hzD : (z : B) ∈ D := by
    rw [← hrepr]
    exact D.add_mem (hHD ha) (D.zsmul_mem hxD n)
  exact Subtype.ext
    (congrArg Subtype.val (key ⟨z, hSocle ⟨hzD, hpz, by simp⟩⟩ (congrArg Subtype.val hz)) :)

/-- State carried by the climb inside one finite challenge subgroup. -/
structure LocalFreeClimbStage (D : AddSubgroup B) where
  source : AddSubgroup B
  source_le : source ≤ D
  source_finite : Set.Finite (source : Set B)
  map : source →+ (⊤ : AddSubgroup A)
  map_injective : Function.Injective map
  floor : IsHeightFloorOn p map
  challengeSocle_le : challengeSocleSubgroup p D ≤ source

/-- Literal extension relation between local climb stages. -/
structure LocalFreeClimbStage.Extends
    (s t : LocalFreeClimbStage p (A := A) D) : Prop where
  source_le : s.source ≤ t.source
  map_eq : ∀ x : s.source,
    (t.map ⟨(x : B), source_le x.property⟩ : A) = (s.map x : A)

namespace LocalFreeClimbStage.Extends

omit hp in
theorem refl (s : LocalFreeClimbStage p (A := A) D) :
    LocalFreeClimbStage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

omit hp in
theorem trans {s t u : LocalFreeClimbStage p (A := A) D}
    (hst : LocalFreeClimbStage.Extends p s t)
    (htu : LocalFreeClimbStage.Extends p t u) :
    LocalFreeClimbStage.Extends p s u :=
  ⟨hst.source_le.trans htu.source_le, fun x ↦ (htu.map_eq _).trans (hst.map_eq x)⟩

end LocalFreeClimbStage.Extends

omit hp in
/-- The bookkeeping shared by every one-step Kaplansky extension inside `D`. -/
private lemma kaplansky_step {S D : AddSubgroup B} (hSD : S ≤ D) {g : D}
    (hg : (g : B) ∉ S) (hpg : p • (g : B) ∈ S) {x : B} (hxg : x - g ∈ S) :
    x ∈ D ∧ x ∉ S ∧ p • x ∈ S ∧ x ≠ 0 ∧ adjoinElem S x ≤ D ∧
      (g : B) ∈ adjoinElem S x := by
  have hxD : x ∈ D := by simpa using D.add_mem g.property (hSD hxg)
  have hx : x ∉ S := fun h ↦ hg (by simpa using S.sub_mem h hxg)
  refine ⟨hxD, hx, by simpa [smul_sub] using S.add_mem hpg (S.nsmul_mem hxg p),
    fun h ↦ hx (h ▸ S.zero_mem), fun z hz ↦ ?_, by
      simpa using (adjoinElem S x).sub_mem (mem_adjoinElem_right S x) (le_adjoinElem S x hxg)⟩
  obtain ⟨a, ha, n, rfl⟩ := mem_adjoinElem_iff.mp hz
  exact D.add_mem (hSD ha) (D.zsmul_mem hxD n)

/-- One Kaplansky-normalized extension step, with the new source proved to
remain a subgroup of `D`. -/
theorem LocalFreeClimbStage.extend_one
    (hB : IsReducedPGroup p B)
    (s : LocalFreeClimbStage p (A := A) D) (g : D)
    (hpg : p • (g : B) ∈ s.source) :
    ∃ t : LocalFreeClimbStage p (A := A) D,
      LocalFreeClimbStage.Extends p s t ∧ (g : B) ∈ t.source := by
  by_cases hg : (g : B) ∈ s.source
  · exact ⟨s, .refl p s, hg⟩
  obtain ⟨x, hxg, hxProper, -⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite (g : B)
  obtain ⟨hxD, hx, hpx, hx0, hH'D, hgx⟩ := kaplansky_step p s.source_le hg hpg hxg
  obtain ⟨α, hxα, hxSucc⟩ :=
    exists_ulmHeight_eq_of_ne_zero (p := p) hB hx0
  have hySucc : (s.map ⟨p • x, hpx⟩ : A) ∈
      ulmSubgroup p (Order.succ α) (G := A) := s.floor _ _ <| by
    rw [ulmSubgroup_succ]
    exact ⟨x, hxα, rfl⟩
  rw [ulmSubgroup_succ] at hySucc
  obtain ⟨w, hwα, hpw⟩ := hySucc
  obtain ⟨φ', hφH, -, hφfloor⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightFloor
      p s.map s.floor hx hpx hpw hxα hxSucc hwα hxProper
  exact ⟨{ source := adjoinElem s.source x
           source_le := hH'D
           source_finite := adjoinElem_finite (p := p) hB.primary s.source_finite x
           map := φ'
           map_injective := socle_extend_build_map_injective_within p s.source_le
             s.challengeSocle_le s.map s.map_injective hxD hpx φ' hφH
           floor := hφfloor
           challengeSocle_le := s.challengeSocle_le.trans (le_adjoinElem s.source x) },
    ⟨le_adjoinElem s.source x, hφH⟩, hgx⟩

/-- Primaryness reduces one prescribed element of `D` to finitely many local
one-step extensions. -/
theorem LocalFreeClimbStage.extend_to_mem
    (hB : IsReducedPGroup p B)
    (s : LocalFreeClimbStage p (A := A) D) (g : D) :
    ∃ t : LocalFreeClimbStage p (A := A) D,
      LocalFreeClimbStage.Extends p s t ∧ (g : B) ∈ t.source := by
  obtain ⟨n, hn⟩ := hB.primary (g : B)
  suffices ∀ n : ℕ, ∀ t : LocalFreeClimbStage p (A := A) D, p ^ n • (g : B) ∈ t.source →
      ∃ u : LocalFreeClimbStage p (A := A) D,
        LocalFreeClimbStage.Extends p t u ∧ (g : B) ∈ u.source from this n s (by simp [hn])
  intro n
  induction n with
  | zero => exact fun t hg ↦ ⟨t, .refl p t, by simpa using hg⟩
  | succ n ih =>
      intro t hpow
      obtain ⟨t₁, htt₁, hy₁⟩ := t.extend_one p hB ⟨_, D.nsmul_mem g.property (p ^ n)⟩
        (by simpa [pow_succ, mul_smul, Nat.mul_comm] using hpow)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      exact ⟨t₂, htt₁.trans p ht₁t₂, hg₂⟩

/-- Absorb a finite list of elements of `D` while retaining literal agreement
with the initial map. -/
theorem LocalFreeClimbStage.extend_list
    (hB : IsReducedPGroup p B)
    (s : LocalFreeClimbStage p (A := A) D) (l : List D) :
    ∃ t : LocalFreeClimbStage p (A := A) D,
      LocalFreeClimbStage.Extends p s t ∧
      ∀ g ∈ l, (g : B) ∈ t.source := by
  induction l generalizing s with
  | nil => exact ⟨s, .refl p s, by simp⟩
  | cons g l ih =>
      obtain ⟨t₁, hst₁, hg₁⟩ := s.extend_to_mem p hB g
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      exact ⟨t₂, hst₁.trans p ht₁t₂, List.forall_mem_cons.2 ⟨ht₁t₂.source_le hg₁, hlt₂⟩⟩

/-- **Finite free climb inside `D`.**  The initial domain need contain only
`D ∩ P₀(B)`, not the full ambient socle. -/
theorem finite_free_climb_within
    (hB : IsReducedPGroup p B) (hD : Set.Finite (D : Set B))
    (H : AddSubgroup B) (hHD : H ≤ D)
    (hSocle : challengeSocleSubgroup p D ≤ H)
    (φ : H →+ (⊤ : AddSubgroup A))
    (hφ : Function.Injective φ) (hfloor : IsHeightFloorOn p φ) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : H, (f ⟨(x : B), hHD x.property⟩ : A) = (φ x : A) := by
  letI : Fintype D := hD.fintype
  obtain ⟨t, hst, hall⟩ :=
    (⟨H, hHD, hD.subset hHD, φ, hφ, hfloor, hSocle⟩ : LocalFreeClimbStage p (A := A) D).extend_list
      p hB Finset.univ.toList
  let ι : D →+ t.source :=
    { toFun := fun x ↦ ⟨(x : B), hall x (by simp)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨t.map.comp ι, t.map_injective.comp fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :),
    fun β x ↦ t.floor β (ι x), hst.map_eq⟩

/-! ### End-to-end local sufficiency -/

/-- Finite challenge sufficiency when `K_β` is available only at nonzero
levels of the actual finite challenge reach filtration.  This is the precise
finite-range interface needed after the ACM high-tail reordering. -/
theorem exists_finiteChallenge_embedding_of_reachableKernelRoomBudget
    (hB : IsReducedPGroup p B)
    (F D : AddSubgroup B) (hFD : F ≤ D)
    (hD : Set.Finite (D : Set B))
    (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (hbudget : ∀ β : Ordinal.{0},
      (∃ q : FiniteChallenge.challengeRoom p F D,
        q ≠ 0 ∧ q ∈ FiniteChallenge.challengeReach p F D β ∧
          q ∉ FiniteChallenge.challengeReach p F D (Order.succ β)) →
      Survival.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F,
        (f ⟨(x : B), hFD x.property⟩ : A) = (φ x : A) := by
  letI : FiniteDimensional (ZMod p)
      (FiniteChallenge.challengeRoom p F D) :=
    FiniteChallenge.challengeRoom_finiteDimensional p hD
  obtain ⟨s, b, hs, r, hcompat⟩ :=
    FiniteChallenge.exists_challenge_basis_compatibleWithReach
      p hB hD hFD
  letI : Finite s := hs
  letI : Fintype s := Fintype.ofFinite s
  have hreachBudget : ∀ i : s,
      Survival.KernelRoomBudgetAt p φ (r i)
        (hfloor (Order.succ (r i))) (hfloor (r i)) := fun i ↦
    hbudget (r i) ⟨b i, b.ne_zero i,
      FiniteChallenge.challengeBasis_mem_reach p b r hcompat i, fun hsucc ↦
        not_le_of_gt (Order.lt_succ (r i))
          (b.self_mem_span_image.mp (by rwa [hcompat] at hsucc))⟩
  obtain ⟨-, Φ, -, -, hΦ, hmark, -, hheight⟩ :=
    LocalSocleLift.exists_injective_heightCompatible_challengeSocle_lift_of_reach_budget
      p φ hφ hfloor b r hcompat hreachBudget
  obtain ⟨g₁, hg₁inj, hg₁floor, hgF, -⟩ :=
    exists_injective_heightFloor_challengeSocleExtension
      p hFD φ hφ Φ hΦ hmark hheight
  obtain ⟨f, hfinj, hffloor, hfdom⟩ :=
    finite_free_climb_within p hB hD (challengeSocleDomain p F D)
      (sup_le hFD inf_le_left) le_sup_right g₁ hg₁inj hg₁floor
  exact ⟨f, hfinj, hffloor,
    fun x ↦ (hfdom ⟨x, AddSubgroup.mem_sup_left x.property⟩).trans (hgF x)⟩

/-- **Finite challenge sufficiency from the ambient room--kernel budget.**

Let `F ≤ D ≤ B`, with `D` finite but ambient `B` arbitrary and reduced
`p`-primary.  An injective marked map `φ : F → E` satisfying the ambient
height floor extends injectively and height-nondecreasingly to `D` whenever
the global `K_β` budget holds at every ordinal.  The target ambient group is
arbitrary; in particular it need not be finite or reduced.
-/
theorem exists_finiteChallenge_embedding_of_kernelRoomBudget
    (hB : IsReducedPGroup p B)
    (F D : AddSubgroup B) (hFD : F ≤ D)
    (hD : Set.Finite (D : Set B))
    (E : AddSubgroup A)
    (φ : F →+ E) (hφ : Function.Injective φ)
    (hfloor : IsHeightFloorOn p φ)
    (hbudget : ∀ β : Ordinal.{0},
      Survival.KernelRoomBudgetAt p φ β
        (hfloor (Order.succ β)) (hfloor β)) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      ∀ x : F,
        (f ⟨(x : B), hFD x.property⟩ : A) = (φ x : A) := by
  letI : FiniteDimensional (ZMod p)
      (FiniteChallenge.challengeRoom p F D) :=
    FiniteChallenge.challengeRoom_finiteDimensional p hD
  obtain ⟨s, b, hs, r, hcompat⟩ :=
    FiniteChallenge.exists_challenge_basis_compatibleWithReach
      p hB hD hFD
  letI : Finite s := hs
  letI : Fintype s := Fintype.ofFinite s
  obtain ⟨-, Φ, -, -, hΦ, hmark, -, hheight⟩ :=
    LocalSocleLift.exists_injective_heightCompatible_challengeSocle_lift_of_budget
      p φ hφ hfloor b r hcompat hbudget
  obtain ⟨g₁, hg₁inj, hg₁floor, hgF, -⟩ :=
    exists_injective_heightFloor_challengeSocleExtension
      p hFD φ hφ Φ hΦ hmark hheight
  obtain ⟨f, hfinj, hffloor, hfdom⟩ :=
    finite_free_climb_within p hB hD (challengeSocleDomain p F D)
      (sup_le hFD inf_le_left) le_sup_right g₁ hg₁inj hg₁floor
  exact ⟨f, hfinj, hffloor,
    fun x ↦ (hfdom ⟨x, AddSubgroup.mem_sup_left x.property⟩).trans (hgF x)⟩

/-! ### Exact-below-cutoff climb without a global floor -/

/-- A finite local stage which preserves filtration membership exactly below
`θ`, without imposing any condition above `θ`.

The tail-containment hypothesis is used only to ensure that every genuinely
new normalized representative has height below `θ`.  This is the low-part
extension package needed by the even ACM response, whose current tuple map
need not have a global height floor. -/
structure LocalCutoffPresStage (D : AddSubgroup B) (θ : Ordinal.{0}) where
  source : AddSubgroup B
  source_le : source ≤ D
  source_finite : Set.Finite (source : Set B)
  map : source →+ (⊤ : AddSubgroup A)
  map_injective : Function.Injective map
  presBelow : IsHeightPresBelowOn p map θ
  tail_le : D ⊓ ulmSubgroup p θ (G := B) ≤ source

/-- Literal extension of cutoff-preservation stages. -/
structure LocalCutoffPresStage.Extends
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (s t : LocalCutoffPresStage p (A := A) D θ) : Prop where
  source_le : s.source ≤ t.source
  map_eq : ∀ x : s.source,
    (t.map ⟨(x : B), source_le x.property⟩ : A) = (s.map x : A)

namespace LocalCutoffPresStage.Extends

omit hp in
theorem refl {D : AddSubgroup B} {θ : Ordinal.{0}}
    (s : LocalCutoffPresStage p (A := A) D θ) :
    LocalCutoffPresStage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

omit hp in
theorem trans {D : AddSubgroup B} {θ : Ordinal.{0}}
    {s t u : LocalCutoffPresStage p (A := A) D θ}
    (hst : LocalCutoffPresStage.Extends p s t)
    (htu : LocalCutoffPresStage.Extends p t u) :
    LocalCutoffPresStage.Extends p s u :=
  ⟨hst.source_le.trans htu.source_le, fun x ↦ (htu.map_eq _).trans (hst.map_eq x)⟩

end LocalCutoffPresStage.Extends

/-- Adjoin one prescribed element while retaining exact filtration membership
below `θ`.  No global height-floor hypothesis is used or produced. -/
theorem LocalCutoffPresStage.extend_one
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffPresStage p (A := A) D θ) (g : D)
    (hpg : p • (g : B) ∈ s.source) :
    ∃ t : LocalCutoffPresStage p (A := A) D θ,
      LocalCutoffPresStage.Extends p s t ∧ (g : B) ∈ t.source := by
  by_cases hg : (g : B) ∈ s.source
  · exact ⟨s, .refl p s, hg⟩
  obtain ⟨x, hxg, hxProper, hpxMax'⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite (g : B)
  obtain ⟨hxD, hx, hpx, hx0, hH'D, hgx⟩ := kaplansky_step p s.source_le hg hpg hxg
  obtain ⟨α, hxα, hxSucc⟩ :=
    exists_ulmHeight_eq_of_ne_zero (p := p) hB hx0
  have hα : α < θ :=
    not_le.mp fun h ↦ hx (s.tail_le ⟨hxD, ulmSubgroup_antitone p h hxα⟩)
  have hαsucc : Order.succ α < θ := hθ.succ_lt hα
  obtain ⟨w, hpw, hwα, hwSucc, hwProper⟩ :=
    FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow
      p s.source_finite s.map s.map_injective s.presBelow
      hα hαsucc (hθ.succ_lt hαsucc) (hinv α hα) hpx
      hxα hxSucc hxProper fun y hyx ↦ hpxMax' y (by simpa using s.source.add_mem hyx hxg)
  obtain ⟨φ', hφH, -, hφpres⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightPresBelow
      p s.map s.presBelow hx hpx hpw hxα hxSucc hwα hwSucc
      hxProper hwProper
  exact ⟨{ source := adjoinElem s.source x
           source_le := hH'D
           source_finite := adjoinElem_finite (p := p) hB.primary s.source_finite x
           map := φ'
           map_injective :=
             FiniteEmbedding.socle_extend_build_map_injective_of_heightPresBelow
               p s.map s.map_injective hxα hxSucc hxProper hpx φ' hφH hφpres hαsucc
           presBelow := hφpres
           tail_le := s.tail_le.trans (le_adjoinElem s.source x) },
    ⟨le_adjoinElem s.source x, hφH⟩, hgx⟩

/-- Absorb one prescribed element by descending its finite `p`-power tower. -/
theorem LocalCutoffPresStage.extend_to_mem
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffPresStage p (A := A) D θ) (g : D) :
    ∃ t : LocalCutoffPresStage p (A := A) D θ,
      LocalCutoffPresStage.Extends p s t ∧ (g : B) ∈ t.source := by
  obtain ⟨n, hn⟩ := hB.primary (g : B)
  suffices ∀ n : ℕ, ∀ t : LocalCutoffPresStage p (A := A) D θ, p ^ n • (g : B) ∈ t.source →
      ∃ u : LocalCutoffPresStage p (A := A) D θ,
        LocalCutoffPresStage.Extends p t u ∧ (g : B) ∈ u.source from this n s (by simp [hn])
  intro n
  induction n with
  | zero => exact fun t hg ↦ ⟨t, .refl p t, by simpa using hg⟩
  | succ n ih =>
      intro t hpow
      obtain ⟨t₁, htt₁, hy₁⟩ := t.extend_one p hB hθ hinv
        ⟨_, D.nsmul_mem g.property (p ^ n)⟩
        (by simpa [pow_succ, mul_smul, Nat.mul_comm] using hpow)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      exact ⟨t₂, htt₁.trans p ht₁t₂, hg₂⟩

/-- Iterate the cutoff-preserving climb over a finite list. -/
theorem LocalCutoffPresStage.extend_list
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffPresStage p (A := A) D θ) (l : List D) :
    ∃ t : LocalCutoffPresStage p (A := A) D θ,
      LocalCutoffPresStage.Extends p s t ∧
      ∀ g ∈ l, (g : B) ∈ t.source := by
  induction l generalizing s with
  | nil => exact ⟨s, .refl p s, by simp⟩
  | cons g l ih =>
      obtain ⟨t₁, hst₁, hg₁⟩ := s.extend_to_mem p hB hθ hinv g
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      exact ⟨t₂, hst₁.trans p ht₁t₂, List.forall_mem_cons.2 ⟨ht₁t₂.source_le hg₁, hlt₂⟩⟩

/-- Complete a finite challenge from a stage containing its cutoff tail,
retaining injectivity and exact filtration membership below `θ` only. -/
theorem finite_cutoff_pres_climb_within
    (hB : IsReducedPGroup p B) {D : AddSubgroup B}
    (hD : Set.Finite (D : Set B)) {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffPresStage p (A := A) D θ) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightPresBelowOn p f θ ∧
      ∀ x : s.source,
        (f ⟨(x : B), s.source_le x.property⟩ : A) = (s.map x : A) := by
  letI : Fintype D := hD.fintype
  obtain ⟨t, hst, hall⟩ :=
    s.extend_list p hB hθ hinv Finset.univ.toList
  let ι : D →+ t.source :=
    { toFun := fun x ↦ ⟨(x : B), hall x (by simp)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨t.map.comp ι, t.map_injective.comp fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :),
    fun β hβ x ↦ t.presBelow β hβ (ι x), hst.map_eq⟩

/-! ### Exact-below-cutoff climb after the high tail -/

/-- A finite local stage for the second half of the ACM reordering argument.
The whole challenge tail at `θ` has already been absorbed, the map has a
global height floor, and it preserves filtration membership exactly below
`θ`. -/
structure LocalCutoffClimbStage (D : AddSubgroup B) (θ : Ordinal.{0}) where
  source : AddSubgroup B
  source_le : source ≤ D
  source_finite : Set.Finite (source : Set B)
  map : source →+ (⊤ : AddSubgroup A)
  map_injective : Function.Injective map
  floor : IsHeightFloorOn p map
  presBelow : IsHeightPresBelowOn p map θ
  tail_le : D ⊓ ulmSubgroup p θ (G := B) ≤ source

/-- Literal extension of cutoff-climb stages. -/
structure LocalCutoffClimbStage.Extends
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (s t : LocalCutoffClimbStage p (A := A) D θ) : Prop where
  source_le : s.source ≤ t.source
  map_eq : ∀ x : s.source,
    (t.map ⟨(x : B), source_le x.property⟩ : A) = (s.map x : A)

namespace LocalCutoffClimbStage.Extends

omit hp in
theorem refl {D : AddSubgroup B} {θ : Ordinal.{0}}
    (s : LocalCutoffClimbStage p (A := A) D θ) :
    LocalCutoffClimbStage.Extends p s s :=
  ⟨le_rfl, fun _ ↦ rfl⟩

omit hp in
theorem trans {D : AddSubgroup B} {θ : Ordinal.{0}}
    {s t u : LocalCutoffClimbStage p (A := A) D θ}
    (hst : LocalCutoffClimbStage.Extends p s t)
    (htu : LocalCutoffClimbStage.Extends p t u) :
    LocalCutoffClimbStage.Extends p s u :=
  ⟨hst.source_le.trans htu.source_le, fun x ↦ (htu.map_eq _).trans (hst.map_eq x)⟩

end LocalCutoffClimbStage.Extends

/-- One normalized low-height Kaplansky extension.  The tail-containment field
forces every genuinely new normalized representative below `θ`; successor
pre-limitness keeps the three levels used by target selection below the same
cutoff. -/
theorem LocalCutoffClimbStage.extend_one
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffClimbStage p (A := A) D θ) (g : D)
    (hpg : p • (g : B) ∈ s.source) :
    ∃ t : LocalCutoffClimbStage p (A := A) D θ,
      LocalCutoffClimbStage.Extends p s t ∧ (g : B) ∈ t.source := by
  by_cases hg : (g : B) ∈ s.source
  · exact ⟨s, .refl p s, hg⟩
  obtain ⟨x, hxg, hxProper, hpxMax'⟩ :=
    exists_kaplanskyNormalized (p := p) s.source_finite (g : B)
  obtain ⟨hxD, hx, hpx, hx0, hH'D, hgx⟩ := kaplansky_step p s.source_le hg hpg hxg
  obtain ⟨α, hxα, hxSucc⟩ :=
    exists_ulmHeight_eq_of_ne_zero (p := p) hB hx0
  have hα : α < θ :=
    not_le.mp fun h ↦ hx (s.tail_le ⟨hxD, ulmSubgroup_antitone p h hxα⟩)
  have hαsucc : Order.succ α < θ := hθ.succ_lt hα
  obtain ⟨w, hpw, hwα, hwSucc, hwProper⟩ :=
    FiniteEmbedding.exists_kaplanskyTarget_of_heightPresBelow
      p s.source_finite s.map s.map_injective s.presBelow
      hα hαsucc (hθ.succ_lt hαsucc) (hinv α hα) hpx
      hxα hxSucc hxProper fun y hyx ↦ hpxMax' y (by simpa using s.source.add_mem hyx hxg)
  obtain ⟨φ', hφH, -, hφfloor, hφpres⟩ :=
    FiniteEmbedding.socle_extend_build_map_heightFloor_heightPresBelow
      p s.map s.floor s.presBelow hx hpx hpw hxα hxSucc hwα hwSucc
      hxProper hwProper
  exact ⟨{ source := adjoinElem s.source x
           source_le := hH'D
           source_finite := adjoinElem_finite (p := p) hB.primary s.source_finite x
           map := φ'
           map_injective :=
             FiniteEmbedding.socle_extend_build_map_injective_of_heightPresBelow
               p s.map s.map_injective hxα hxSucc hxProper hpx φ' hφH hφpres hαsucc
           floor := hφfloor
           presBelow := hφpres
           tail_le := s.tail_le.trans (le_adjoinElem s.source x) },
    ⟨le_adjoinElem s.source x, hφH⟩, hgx⟩

/-- Absorb one prescribed element by descending a finite `p`-power tower. -/
theorem LocalCutoffClimbStage.extend_to_mem
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffClimbStage p (A := A) D θ) (g : D) :
    ∃ t : LocalCutoffClimbStage p (A := A) D θ,
      LocalCutoffClimbStage.Extends p s t ∧ (g : B) ∈ t.source := by
  obtain ⟨n, hn⟩ := hB.primary (g : B)
  suffices ∀ n : ℕ, ∀ t : LocalCutoffClimbStage p (A := A) D θ, p ^ n • (g : B) ∈ t.source →
      ∃ u : LocalCutoffClimbStage p (A := A) D θ,
        LocalCutoffClimbStage.Extends p t u ∧ (g : B) ∈ u.source from this n s (by simp [hn])
  intro n
  induction n with
  | zero => exact fun t hg ↦ ⟨t, .refl p t, by simpa using hg⟩
  | succ n ih =>
      intro t hpow
      obtain ⟨t₁, htt₁, hy₁⟩ := t.extend_one p hB hθ hinv
        ⟨_, D.nsmul_mem g.property (p ^ n)⟩
        (by simpa [pow_succ, mul_smul, Nat.mul_comm] using hpow)
      obtain ⟨t₂, ht₁t₂, hg₂⟩ := ih t₁ hy₁
      exact ⟨t₂, htt₁.trans p ht₁t₂, hg₂⟩

/-- Iterate the cutoff climb over a finite list. -/
theorem LocalCutoffClimbStage.extend_list
    (hB : IsReducedPGroup p B)
    {D : AddSubgroup B} {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffClimbStage p (A := A) D θ) (l : List D) :
    ∃ t : LocalCutoffClimbStage p (A := A) D θ,
      LocalCutoffClimbStage.Extends p s t ∧
      ∀ g ∈ l, (g : B) ∈ t.source := by
  induction l generalizing s with
  | nil => exact ⟨s, .refl p s, by simp⟩
  | cons g l ih =>
      obtain ⟨t₁, hst₁, hg₁⟩ := s.extend_to_mem p hB hθ hinv g
      obtain ⟨t₂, ht₁t₂, hlt₂⟩ := ih t₁
      exact ⟨t₂, hst₁.trans p ht₁t₂, List.forall_mem_cons.2 ⟨ht₁t₂.source_le hg₁, hlt₂⟩⟩

/-- Complete a finite challenge from any stage that already contains the
entire cutoff tail. -/
theorem finite_cutoff_climb_within
    (hB : IsReducedPGroup p B) {D : AddSubgroup B}
    (hD : Set.Finite (D : Set B)) {θ : Ordinal.{0}}
    (hθ : Order.IsSuccPrelimit θ)
    (hinv : ∀ β : Ordinal.{0}, β < θ →
      ulmInvariant p β (G := B) = ulmInvariant p β (G := A))
    (s : LocalCutoffClimbStage p (A := A) D θ) :
    ∃ f : D →+ (⊤ : AddSubgroup A),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
      IsHeightPresBelowOn p f θ ∧
      ∀ x : s.source,
        (f ⟨(x : B), s.source_le x.property⟩ : A) = (s.map x : A) := by
  letI : Fintype D := hD.fintype
  obtain ⟨t, hst, hall⟩ :=
    s.extend_list p hB hθ hinv Finset.univ.toList
  let ι : D →+ t.source :=
    { toFun := fun x ↦ ⟨(x : B), hall x (by simp)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨t.map.comp ι, t.map_injective.comp fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :),
    fun β x ↦ t.floor β (ι x), fun β hβ x ↦ t.presBelow β hβ (ι x), hst.map_eq⟩

end LocalFiniteEmbedding
