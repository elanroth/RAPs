import RAPs.BackForth.Algebraic
import RAPs.BackForth.ExactStageTransfer
import RAPs.BackForth.FiniteEmbedding
import RAPs.BackForth.RoomTail

/-!
# Necessity lemmas for the ACM algebraic characterization

This module runs the back-and-forth relation in the direction opposite to the
finite-extension construction.  Its first job is deliberately local: a
rank-one response to a tuple enumerating an entire finite source group yields
an injective height-nondecreasing homomorphism of that whole source into the
target.  This is the bridge from ACM's finite-tuple quantifier to the finite
room--kernel necessity theorem.
-/

noncomputable section

open Ordinal

universe u

variable (p : ℕ) [Fact p.Prime]

namespace AlgBFNecessity

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- An additive homomorphism restricts linearly to the height-zero
`p`-socles.  This small adapter is useful for reading an atomic tuple
isomorphism as a linear map on a finite family of order-`p` witnesses. -/
noncomputable def pSocleZeroMap
    {K L : Type u} [AddCommGroup K] [AddCommGroup L] (f : K →+ L) :
    pSocleAt p (0 : Ordinal.{0}) (G := K) →ₗ[ZMod p]
      pSocleAt p (0 : Ordinal.{0}) (G := L) :=
  ({
    toFun := fun x ↦ ⟨f x, by
      rw [mem_pSocleAt]
      constructor
      · simpa [map_nsmul] using congrArg f
          ((mem_pSocleAt p 0 (x : K)).1 x.property |>.1)
      · simp [ulmSubgroup_zero]⟩
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp
  } : pSocleAt p (0 : Ordinal.{0}) (G := K) →+
      pSocleAt p (0 : Ordinal.{0}) (G := L)).toZModLinearMap p

@[simp] theorem pSocleZeroMap_coe
    {K L : Type u} [AddCommGroup K] [AddCommGroup L] (f : K →+ L)
    (x : pSocleAt p (0 : Ordinal.{0}) (G := K)) :
    (pSocleZeroMap p f x : L) = f x := rfl

/-- Atomicity of an enlarged tuple response preserves linear independence
modulo the old marked subgroup.

The source witnesses are selected coordinates of the challenge and are
assumed independent in the height-zero source room.  The enlarged tuple
isomorphism sends them to the corresponding response coordinates.  If a
linear combination of those responses fell back into the old target mark,
restriction to the old tuple map and injectivity of the enlarged isomorphism
would put the source combination back into the old source mark. -/
theorem exists_roomZero_linearIndependent_response
    {n r m : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : TupleIsoMap a b)
    (d : Fin r → H) (c : Fin r → G)
    (C' : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (j : Fin m → Fin r)
    (x : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := H))
    (hxcoord : ∀ i, d (j i) = (x i : H))
    (hlin : LinearIndependent (ZMod p) (fun i ↦
      (roomSubmodule p (tupleSubgroup b) 0).mkQ (x i))) :
    ∃ y : Fin m → pSocleAt p (0 : Ordinal.{0}) (G := G),
      (∀ i, (y i : G) = c (j i)) ∧
      LinearIndependent (ZMod p) (fun i ↦
        (roomSubmodule p (tupleSubgroup a) 0).mkQ (y i)) := by
  let src (i : Fin m) : pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append b d)) :=
    ⟨⟨d (j i), AddSubgroup.subset_closure ⟨Fin.natAdd n (j i), by simp⟩⟩, by
      rw [mem_pSocleAt]
      constructor
      · apply Subtype.ext
        change p • d (j i) = 0
        rw [hxcoord i]
        exact ((mem_pSocleAt p 0 (x i : H)).1 (x i).2).1
      · simp [ulmSubgroup_zero]⟩
  let toG := pSocleZeroMap p ((tupleSubgroup (Fin.append a c)).subtype.comp
    C'.equiv.toAddMonoidHom)
  let y i := toG (src i)
  refine ⟨y, fun i ↦ ?_, Fintype.linearIndependent_iff.mpr fun g hg ↦
    Fintype.linearIndependent_iff.mp hlin g ?_⟩
  · have hm := congrArg Subtype.val (C'.map_gen (Fin.natAdd n (j i)))
    simp at hm
    exact hm
  have hT : ((∑ k, g k • y k : pSocleAt p 0 (G := G)) : G) ∈ tupleSubgroup a := by
    have : (roomSubmodule p (tupleSubgroup a) 0).mkQ (∑ k, g k • y k) = 0 := by
      simpa only [map_sum, map_smul] using hg
    exact ((Submodule.Quotient.mk_eq_zero _).1 this).1
  obtain ⟨o, ho⟩ := C.equiv.surjective ⟨_, hT⟩
  have hsrc : ((∑ k, g k • src k : pSocleAt p 0 (G := tupleSubgroup (Fin.append b d))) :
      tupleSubgroup (Fin.append b d)) =
        AddSubgroup.inclusion (tupleSubgroup_le_append_left b d) o := by
    refine C'.equiv.injective (Subtype.ext ?_)
    rw [← C.append_left_equiv_apply_eq, ho]
    exact congrArg Subtype.val (show toG (∑ k, g k • src k) = ∑ k, g k • y k by simp [y])
  have hS : pSocleZeroMap p (tupleSubgroup (Fin.append b d)).subtype (∑ k, g k • src k) =
      ∑ k, g k • x k := by
    simp only [map_sum, map_smul]
    congr! with k
    exact Subtype.ext (hxcoord k)
  have hmem : ((∑ k, g k • x k : pSocleAt p 0 (G := H)) : H) ∈ tupleSubgroup b := by
    rw [← hS, pSocleZeroMap_coe, AddSubgroup.coe_subtype, hsrc]
    exact o.2
  have : (roomSubmodule p (tupleSubgroup b) 0).mkQ (∑ k, g k • x k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨hmem, (∑ k, g k • x k).2⟩
  simpa only [map_sum, map_smul] using this

/-- Shared core of the two selector-kernel transfers: a level `lvl` at which
every residual decomposes as `p^k z` with `z ∈ S`, and a response principle
for challenges whose roots lie in `S` keeping `p^k` times the response roots
at height `lvl`. -/
private theorem exists_room_linearIndependent_response_core
    {lvl : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H} (S : AddSubgroup H)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ lvl))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom lvl)
    (hdecomp : ∀ w ∈ ulmSubgroup p lvl, ∃ z ∈ S, p ^ k • z = w)
    (hresp : ∀ d : Fin (m + m) → H, (∀ i, d (Fin.natAdd m i) ∈ S) →
      ∃ (c : Fin (m + m) → G) (_ : TupleIsoMap (Fin.append a c) (Fin.append b d)),
        ∀ i, p ^ k • c (Fin.natAdd m i) ∈ ulmSubgroup p lvl)
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) lvl, LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (reachableDenSubmodule p (tupleSubgroup b) 0 lvl).mkQ_surjective (v i).1
  let e i := reachableAnchor p (tupleSubgroup b) lvl (x i)
  have he i : e i ∈ tupleSubgroup b := reachableAnchor_mem p _ lvl (x i)
  have hres i : (x i : H) - e i ∈ ulmSubgroup p lvl := reachableResidual_mem p _ lvl (x i)
  choose z hzS hz using fun i ↦ hdecomp _ (hres i)
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, C', hroot⟩ := hresp d fun i ↦ by simpa only [d, Fin.append_right] using hzS i
  have hsource : LinearIndependent (ZMod p) fun i ↦ (roomSubmodule p (tupleSubgroup b) 0).mkQ
      (reachableNumToSocle p (tupleSubgroup b) lvl (x i)) := by
    simpa only [Function.comp_def, Submodule.subtype_apply, ← hx,
      reachableToRoomZeroLinearMap_mk] using
      (hv.map' _ (Submodule.ker_subtype _)).map_injOn _
        (reachableToRoomZeroLinearMap_injective p (tupleSubgroup b) lvl).injOn
  obtain ⟨y, hycoord, hyind⟩ := exists_roomZero_linearIndependent_response p C d c C'
    (Fin.castAdd m) _ (fun i ↦ Fin.append_left _ _ i) hsource
  let gen (j : Fin (n + (m + m))) : tupleSubgroup (Fin.append b d) :=
    ⟨_, AddSubgroup.subset_closure (Set.mem_range_self j)⟩
  have hresponseEquation i :
      (y i : G) - C.equiv ⟨e i, he i⟩ = p ^ k • c (Fin.natAdd m i) := by
    have h := congrArg (fun g ↦ (C'.equiv g : G))
      (show gen (Fin.natAdd n (Fin.castAdd m i)) =
        AddSubgroup.inclusion (tupleSubgroup_le_append_left b d) ⟨e i, he i⟩ +
          p ^ k • gen (Fin.natAdd n (Fin.natAdd m i)) from
        Subtype.ext <| by
          simp only [gen, d, Fin.append_right, Fin.append_left, AddSubgroup.coe_add,
            AddSubgroup.coe_nsmul, AddSubgroup.coe_inclusion, hz i]
          abel)
    simp only [map_add, map_nsmul, gen, C'.map_gen] at h
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, ← C.append_left_equiv_apply_eq,
      Fin.append_right] at h
    rw [hycoord i, h]
    abel
  have hcorrection i : ∃ t : G, t ∈ tupleSubgroup a ∧ t ∈ ulmSubgroup p lvl ∧
      p • t = (C.equiv ⟨p • e i, (tupleSubgroup b).nsmul_mem (he i) p⟩ : G) := by
    have hker : jumpMap p C.equiv.toAddMonoidHom hsucc hk
        (reachableToJumpLinearMap p (tupleSubgroup b) lvl (v i).1) = 0 := (v i).2
    rw [← hx i, reachableToJumpLinearMap_mk_of_anchor p _ lvl (x i) (e i) (he i) (hres i),
      jumpMap_mk] at hker
    obtain ⟨t, ht, hpt⟩ := (QuotientAddGroup.eq_zero_iff _).mp hker
    exact ⟨t, ht.1, ht.2, hpt⟩
  choose t htE htk hpt using hcorrection
  let s i : pSocleAt p lvl (G := G) :=
    ⟨(y i : G) - C.equiv ⟨e i, he i⟩ + t i, by
      rw [mem_pSocleAt]
      constructor
      · have hCmul : p • (C.equiv ⟨e i, he i⟩ : G) =
            C.equiv ⟨p • e i, (tupleSubgroup b).nsmul_mem (he i) p⟩ := by
          simpa using congrArg Subtype.val (C.equiv.toAddMonoidHom.map_nsmul p ⟨e i, he i⟩).symm
        rw [smul_add, smul_sub, ((mem_pSocleAt p 0 _).1 (y i).2).1, hCmul, hpt i]
        abel
      · exact add_mem (hresponseEquation i ▸ hroot i) (htk i)⟩
  refine ⟨fun i ↦ (roomSubmodule p (tupleSubgroup a) lvl).mkQ (s i),
    LinearIndependent.of_comp (roomRestriction p (tupleSubgroup a) (zero_le (a := lvl))) ?_⟩
  convert hyind using 2 with i
  refine (Submodule.Quotient.eq _).mpr ⟨?_, (pSocleAt p 0).sub_mem
    (pSocleAt_antitone p zero_le (s i).2) (y i).2⟩
  show _ ∈ tupleSubgroup a
  convert add_mem (neg_mem (C.equiv ⟨e i, he i⟩).2) (htE i) using 1
  change (y i : G) - _ + t i - y i = _
  abel

/-- A finite independent family in the selector kernel at a natural level can
be realized as an independent family in the target room at that level.

Choose reachable socle representatives `xᵢ = eᵢ + p^k zᵢ` and challenge with
both `xᵢ` and the roots `zᵢ`.  Atomicity preserves the displayed equations and
independence modulo the old mark.  The selector-kernel equation says that
`p C(eᵢ)` has a preimage in the marked part of the target `k`-th Ulm subgroup;
adding that correction to `yᵢ - C(eᵢ)` produces an order-`p` target element at
height `k` without changing its class modulo the old target mark. -/
theorem exists_room_linearIndependent_response_of_selectorKernel_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (k : Ordinal.{0})))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}))
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) (k : Ordinal.{0}),
      LinearIndependent (ZMod p) w := by
  refine exists_room_linearIndependent_response_core p (k := k) ⊤ C hsucc hk
    (fun w hw ↦ ?_) (fun d _ ↦ ?_) v hv
  · obtain ⟨z, hz⟩ := (mem_ulmSubgroup_nat_iff p k w).1 hw
    exact ⟨z, AddSubgroup.mem_top z, hz⟩
  · obtain ⟨c, ⟨C'⟩⟩ := exists_finiteTuple_baseResponse_of_BFRel p one_ne_zero h d
    exact ⟨c, C', fun i ↦ (mem_ulmSubgroup_nat_iff p k _).2 ⟨_, rfl⟩⟩

/-- The selector-kernel finite-family transfer at an arbitrary level of the
active block.  The challenge includes roots in `H_(omega·alpha)`; the even
boundary relation left after the challenge keeps the response roots in
`G_(omega·alpha)`, after which the rank-one room argument is unchanged. -/
theorem exists_room_linearIndependent_response_of_selectorKernel_block
    {alpha : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b)
    (boundary : ∀ {r : ℕ} (d : Fin r → H) (c : Fin r → G),
      BFRelReverse p (2 * alpha) (n + r) (Fin.append b d) (Fin.append a c) →
        ∃ C' : TupleIsoMap (Fin.append a c) (Fin.append b d),
          ∀ gamma : Ordinal.{0}, gamma < ω * alpha →
            IsHeightFloorAt p C'.equiv.toAddMonoidHom gamma)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * alpha + k)))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (ω * alpha + k))
    (v : Fin m → LinearMap.ker
      (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → room p (tupleSubgroup a) (ω * alpha + k),
      LinearIndependent (ZMod p) w := by
  have hstep : BFRel p (Order.succ (2 * alpha)) n a b := by
    simpa [Order.succ_eq_add_one] using h
  refine exists_room_linearIndependent_response_core p (k := k) (ulmSubgroup p (ω * alpha)) C
    hsucc hk (fun w ↦ (mem_ulmSubgroup_add_nat_iff p (ω * alpha) k w).1) (fun d hd ↦ ?_) v hv
  obtain ⟨c, hc⟩ := (BFRel_succ p (2 * alpha) n a b).mp hstep (m + m) d
  obtain ⟨C', hbaseFloor⟩ := boundary d c hc
  refine ⟨c, C', fun i ↦ (mem_ulmSubgroup_add_nat_iff p (ω * alpha) k _).2 ⟨_, ?_, rfl⟩⟩
  rcases eq_or_ne alpha 0 with rfl | halpha
  · simp
  rw [mem_ulmSubgroup_limit_iff p (Ordinal.isSuccLimit_iff.2
    ⟨mul_ne_zero omega0_ne_zero halpha, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩⟩)]
  intro gamma hgamma
  have hm := congrArg Subtype.val (C'.map_gen (Fin.natAdd n (Fin.natAdd m i)))
  simp only [Fin.append_right] at hm
  rw [← hm]
  exact hbaseFloor gamma hgamma _ (ulmSubgroup_antitone p hgamma.le (hd i))

/-- At a natural level with finite target filtered socle, rank-one
back-and-forth forces the complete selector-kernel budget.

If the selector kernel had larger rank than the target room, it would contain
an independent family of size `finrank(target room) + 1`.  The preceding
finite challenge transfers that family to the target room, contradicting its
finite dimension. -/
theorem kernelRoomBudgetAt_of_finite_targetSocle_nat
    {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (k : Ordinal.{0})))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}))
    (hfinite : Set.Finite
      (pSocleAt p (k : Ordinal.{0}) (G := G) : Set G)) :
    Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom
      (k : Ordinal.{0}) hsucc hk := by
  rw [Survival.KernelRoomBudgetAt.iff_selectorKernelRank_le]
  have : Finite (pSocleAt p (k : Ordinal.{0}) (G := G)) := hfinite.to_subtype
  have : Finite (room p (tupleSubgroup a) (k : Ordinal.{0})) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have : Module.Finite (ZMod p) (room p (tupleSubgroup a) (k : Ordinal.{0})) := .of_finite
  by_contra hle
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ZMod p)
    (n := Module.finrank (ZMod p) (room p (tupleSubgroup a) (k : Ordinal.{0})) + 1) <| by
      rw [Nat.cast_succ, Cardinal.natCast_add_one_le_iff, Module.finrank_eq_rank]
      exact not_le.1 hle
  obtain ⟨w, hw⟩ :=
    exists_room_linearIndependent_response_of_selectorKernel_nat p h C hsucc hk v hv
  simpa using hw.fintype_card_le_finrank

omit [Fact p.Prime] in
/-- Rank-one back-and-forth forces the marked tuple map to preserve every
finite level of the ambient Ulm filtration.

For `x = p^k y` in the source marked subgroup, challenge with the one-element
tuple `(y)`.  The atomic response preserves the equation
`p^k y = x`; uniqueness of tuple-induced maps identifies the restriction of
that enlarged response with the original marked map.
-/
theorem exists_tupleIsoMap_natFloor_of_BFRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    ∃ C : TupleIsoMap a b,
      ∀ k : ℕ, IsHeightFloorAt p C.equiv.toAddMonoidHom (k : Ordinal.{0}) := by
  obtain ⟨C⟩ := tupleIsoMap_of_BFRel p 1 h
  refine ⟨C, fun k x hx ↦ ?_⟩
  rw [mem_ulmSubgroup_nat_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  let d : Fin 1 → H := fun _ ↦ y
  obtain ⟨c, ⟨C'⟩⟩ := exists_finiteTuple_baseResponse_of_BFRel p one_ne_zero h d
  let y' : tupleSubgroup (Fin.append b d) :=
    ⟨y, AddSubgroup.subset_closure ⟨Fin.natAdd n 0, by simp [d]⟩⟩
  have hC'y : (C'.equiv y' : G) = c 0 := by
    simpa [y', d] using congrArg Subtype.val (C'.map_gen (Fin.natAdd n 0))
  refine ⟨c 0, ?_⟩
  change _ = (C.equiv x : G)
  rw [C.append_left_equiv_apply_eq C', show AddSubgroup.inclusion _ x = p ^ k • y' from
    Subtype.ext hy.symm, map_nsmul, AddSubgroup.coe_nsmul, hC'y]

/-- The finite-level floor forced by rank one is exactly the directional
height clause at odd parameter `0`, whose cap is `ω`.

If the source height is below `ω`, it is a natural level and the preceding
root-chain argument applies there.  If it reaches `ω`, applying that argument
at every natural level puts the image in the limit subgroup `G_ω`.
-/
theorem generatedHeightsDirectional_zero_of_BFRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    GeneratedHeightsDirectional p 0 ω a b := by
  obtain ⟨C, hnat⟩ := exists_tupleIsoMap_natFloor_of_BFRel_one p h
  refine ⟨C, fun x ↦ .inr ⟨by simp, ?_⟩⟩
  rcases lt_or_ge (ulmHeight p (x : H)) ω with hsmall | hlarge
  · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp hsmall.ne_top
    obtain ⟨k, rfl⟩ := lt_omega0.1
      (WithTop.coe_lt_coe.mp (by simpa [hγ] using hsmall) : γ < ω)
    rw [min_eq_left hsmall.le, ← hγ]
    exact coe_le_ulmHeight_of_mem p _ _
      (hnat k x (mem_ulmSubgroup_of_le_ulmHeight p _ _ (by simp [hγ])))
  rw [min_eq_right hlarge]
  apply coe_le_ulmHeight_of_mem p (C.equiv x : G) ω
  rw [mem_ulmSubgroup_limit_iff p Ordinal.isSuccLimit_omega0]
  intro β hβ
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβ
  exact hnat k x (mem_ulmSubgroup_of_le_ulmHeight p _ _
    ((WithTop.coe_le_coe.mpr (natCast_lt_omega0 k).le).trans hlarge))

omit [Fact p.Prime] in
private theorem BFRel_swap_of_succ {r : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (Order.succ r) n a b) : BFRel (G := H) (H := G) p r n b a := by
  obtain ⟨e, he⟩ := (BFRel_succ p r n a b).mp h 0 Fin.elim0
  obtain rfl := Subsingleton.elim e Fin.elim0
  exact (BFRelReverse_iff_BFRel_swap p r n b a).mp (by simpa using he)

private theorem two_mul_add_one_lt {d a : Ordinal.{0}} (h : d < a) : 2 * d + 1 < 2 * a :=
  calc 2 * d + 1 < 2 * d + 2 := by simp
    _ = 2 * Order.succ d := by rw [Ordinal.mul_succ]
    _ ≤ 2 * a := mul_le_mul_right (Order.succ_le_of_lt h) 2

private theorem exists_lt_add_omega_of_lt_mul {g a : Ordinal.{0}} (h : g < ω * a) :
    ∃ d < a, g < ω * d + ω := by
  obtain ⟨d, hd, r, hr, rfl⟩ := lt_mul_iff.mp h
  exact ⟨d, hd, (add_lt_add_iff_left _).2 hr⟩

private theorem exists_nat_eq_add_of_lt_add_omega {b g : Ordinal.{0}} (hb : b ≤ g)
    (hg : g < b + ω) : ∃ k : ℕ, g = b + k := by
  rw [← Ordinal.add_sub_cancel_of_le hb, add_lt_add_iff_left] at hg
  obtain ⟨k, hk⟩ := lt_omega0.1 hg
  exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hb]⟩

omit [Fact p.Prime] in
private theorem heightFloorAt_of_tupleIsoMap {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    {D C : TupleIsoMap a b} {gamma : Ordinal.{0}}
    (hD : IsHeightFloorAt p D.equiv.toAddMonoidHom gamma) :
    IsHeightFloorAt p C.equiv.toAddMonoidHom gamma :=
  fun x hx ↦ D.equiv_apply_eq C x ▸ hD x hx

private theorem tupleIsoMap_append_apply {n m : ℕ} {a : Fin n → G} {b : Fin n → H}
    {c : Fin m → G} {d : Fin m → H} (D : TupleIsoMap (Fin.append a c) (Fin.append b d))
    (j : Fin m) :
    (D.equiv ⟨d j, AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right b d j⟩⟩ :
      G) = c j := by
  simpa using congrArg Subtype.val (D.map_gen (Fin.natAdd n j))

omit [Fact p.Prime] in
private theorem mem_ulmSubgroup_add_nat_of_appendRoot {base : Ordinal.{0}} {n k : ℕ}
    {a : Fin n → G} {b : Fin n → H} {c : Fin 1 → G} {d : Fin 1 → H} (C : TupleIsoMap a b)
    (D : TupleIsoMap (Fin.append a c) (Fin.append b d)) (hc : c 0 ∈ ulmSubgroup p base)
    (x : tupleSubgroup b) (hpy : p ^ k • d 0 = x) :
    (C.equiv x : G) ∈ ulmSubgroup p (base + k) := by
  refine (mem_ulmSubgroup_add_nat_iff p base k _).2 ⟨c 0, hc, ?_⟩
  rw [C.append_left_equiv_apply_eq D x, ← tupleIsoMap_append_apply D 0,
    ← AddSubgroup.coe_nsmul, ← map_nsmul]
  congr 2
  exact Subtype.ext hpy

omit [Fact p.Prime] in
/-- An odd-rank relation carries one tuple map which preserves every source
filtration level below the end of its active omega window.

The proof follows the rank recursion.  At a successor parameter, one outer
challenge chooses a finite root and an empty second challenge restores the
original orientation at the preceding odd rank.  At a limit parameter, the
limit relation is symmetric, so the same argument is available at every
smaller odd rank. -/
theorem exists_tupleIsoMap_oddFloorBelowCap_of_BFRel
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b) :
    ∃ C : TupleIsoMap a b, ∀ gamma : Ordinal.{0},
      gamma < ω * alpha + ω →
        IsHeightFloorAt p C.equiv.toAddMonoidHom gamma := by
  induction alpha using Ordinal.limitRecOn generalizing G H n with
  | zero =>
      obtain ⟨C, hnat⟩ := exists_tupleIsoMap_natFloor_of_BFRel_one p (by simpa using h)
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      obtain ⟨k, rfl⟩ := lt_omega0.1 (by simpa using hgamma)
      exact hnat k
  | add_one alpha ih =>
      rw [← Order.succ_eq_add_one alpha] at h ⊢
      obtain ⟨C⟩ := tupleIsoMap_of_BFRel p (2 * (Order.succ alpha) + 1) h
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      rw [Ordinal.mul_succ] at hgamma h
      by_cases hlow : gamma < ω * alpha + ω
      · obtain ⟨D, hD⟩ := ih (BFRel_antitone p (Order.succ_le_succ le_self_add) a b h)
        exact heightFloorAt_of_tupleIsoMap p (hD gamma hlow)
      obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
      intro x hx
      obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k (x : H)).1 hx
      obtain ⟨c, hc⟩ := (BFRel_succ p (2 * alpha + 2) n a b).mp h 1 fun _ ↦ y
      have hsame : BFRel p (2 * alpha + 1) (n + 1) (Fin.append a c) (Fin.append b fun _ ↦ y) :=
        BFRel_swap_of_succ p (by
          simpa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using
            (BFRelReverse_iff_BFRel_swap p _ _ _ _).mp hc)
      obtain ⟨D, hD⟩ := ih hsame
      refine mem_ulmSubgroup_add_nat_of_appendRoot p C D ?_ x hpy
      rw [← tupleIsoMap_append_apply D 0, mem_ulmSubgroup_limit_iff p
        (Ordinal.isSuccLimit_add (ω * alpha) Ordinal.isSuccLimit_omega0)]
      exact fun delta hdelta ↦ hD delta hdelta _ (ulmSubgroup_antitone p hdelta.le hybase)
  | limit alpha halpha ih =>
      obtain ⟨C⟩ := tupleIsoMap_of_BFRel p (2 * alpha + 1) h
      have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      by_cases hlow : gamma < ω * alpha
      · obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hlow
        obtain ⟨D, hD⟩ := ih delta hdelta
          (BFRel_antitone p ((two_mul_add_one_lt hdelta).trans_le le_self_add).le a b h)
        exact heightFloorAt_of_tupleIsoMap p (hD gamma hgamma')
      obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
      intro x hx
      obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k (x : H)).1 hx
      have hstep : BFRel p (Order.succ alpha) n a b := h2 ▸ h
      obtain ⟨c, hc⟩ := (BFRel_succ p alpha n a b).mp hstep 1 fun _ ↦ y
      have hsame := BFRel_symm_of_isSuccLimit p halpha _ _
        ((BFRelReverse_iff_BFRel_swap p _ _ _ _).mp hc)
      obtain ⟨D⟩ := tupleIsoMap_of_BFRel p alpha hsame
      refine mem_ulmSubgroup_add_nat_of_appendRoot p C D ?_ x hpy
      rw [← tupleIsoMap_append_apply D 0, mem_ulmSubgroup_limit_iff p
        (Ordinal.isSuccLimit_mul_right omega0_pos halpha)]
      intro eta heta
      obtain ⟨delta, hdelta, heta'⟩ := exists_lt_add_omega_of_lt_mul heta
      obtain ⟨E, hE⟩ := ih delta hdelta
        (BFRel_antitone p ((two_mul_add_one_lt hdelta).trans_eq h2).le _ _ hsame)
      exact heightFloorAt_of_tupleIsoMap p (hE eta heta') _
        (ulmSubgroup_antitone p heta.le hybase)

omit [Fact p.Prime] in
/-- An even boundary relation, read in the opposite orientation, carries a
tuple map preserving every filtration level strictly below its omega base.

At a successor boundary, the empty challenge exposes the preceding odd
relation.  At a limit boundary, symmetry of the limit relation and cofinal
lower odd ranks provide the same floors. -/
theorem exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha) n a b) :
    ∃ C : TupleIsoMap b a, ∀ gamma : Ordinal.{0},
      gamma < ω * alpha → IsHeightFloorAt p C.equiv.toAddMonoidHom gamma := by
  induction alpha using Ordinal.limitRecOn with
  | zero =>
      obtain ⟨D⟩ := tupleIsoMap_of_BFRel p 0 (by simpa using h)
      exact ⟨D.symm, by simp⟩
  | add_one alpha _ih =>
      rw [← Order.succ_eq_add_one alpha] at h ⊢
      have hswap : BFRel (G := H) (H := G) p (2 * alpha + 1) n b a := by
        apply BFRel_swap_of_succ p
        rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two, ← Ordinal.mul_succ]
      obtain ⟨C, hC⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_BFRel p hswap
      exact ⟨C, fun gamma hgamma ↦ hC gamma (by simpa only [Ordinal.mul_succ] using hgamma)⟩
  | limit alpha halpha _ih =>
      have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
      have hswap := BFRel_symm_of_isSuccLimit p halpha a b (h2 ▸ h)
      obtain ⟨C⟩ := tupleIsoMap_of_BFRel p alpha hswap
      refine ⟨C, fun gamma hgamma ↦ ?_⟩
      obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hgamma
      obtain ⟨D, hD⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_BFRel p
        (BFRel_antitone p ((two_mul_add_one_lt hdelta).trans_eq h2).le b a hswap)
      exact heightFloorAt_of_tupleIsoMap p (hD gamma hgamma')

/-- Filtration floors strictly below a successor-limit cap give the truncated
height inequality at that cap. -/
theorem min_ulmHeight_le_of_floorBelow
    {F : AddSubgroup H} {E : AddSubgroup G} (f : F →+ E)
    {theta : Ordinal.{0}} (htheta : Order.IsSuccLimit theta)
    (hfloor : ∀ gamma : Ordinal.{0}, gamma < theta →
      IsHeightFloorAt p f gamma) (x : F) :
    min (ulmHeight p (x : H)) (theta : WithTop Ordinal.{0}) ≤
      ulmHeight p (f x : G) := by
  by_cases hsmall : ulmHeight p (x : H) < (theta : WithTop Ordinal.{0})
  · obtain ⟨beta, hbeta⟩ := WithTop.ne_top_iff_exists.mp hsmall.ne_top
    rw [min_eq_left hsmall.le, ← hbeta]
    rw [← hbeta] at hsmall
    exact coe_le_ulmHeight_of_mem p _ beta (hfloor beta (WithTop.coe_lt_coe.mp hsmall) x
      (mem_ulmSubgroup_of_le_ulmHeight p _ beta hbeta.le))
  · rw [min_eq_right (not_lt.1 hsmall)]
    refine coe_le_ulmHeight_of_mem p _ theta
      ((mem_ulmSubgroup_limit_iff p htheta _).2 fun gamma hgamma ↦ ?_)
    exact hfloor gamma hgamma x (mem_ulmSubgroup_of_le_ulmHeight p _ gamma
      ((WithTop.coe_le_coe.mpr hgamma.le).trans (not_lt.1 hsmall)))

/-- General odd rank forces the directional marked-height clause, with one
chosen tuple map shared by all later odd fields. -/
theorem generatedHeightsDirectional_of_BFRel_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b) :
    GeneratedHeightsDirectional p (ω * alpha) (ω * alpha + ω) a b := by
  obtain ⟨C, hforward⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_BFRel p h
  have hswap : BFRel (G := H) (H := G) p (2 * alpha) n b a := BFRel_swap_of_succ p h
  have hpres : IsHeightPresBelowOn p C.equiv.toAddMonoidHom (ω * alpha) := by
    intro gamma hgamma x
    refine ⟨hforward gamma (hgamma.trans_le le_self_add) x, fun hx ↦ ?_⟩
    obtain ⟨delta, hdelta, hgamma'⟩ := exists_lt_add_omega_of_lt_mul hgamma
    obtain ⟨D, hD⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_BFRel p
      (BFRel_antitone p (two_mul_add_one_lt hdelta).le b a hswap)
    simpa using heightFloorAt_of_tupleIsoMap p (C := C.symm) (hD gamma hgamma') (C.equiv x) hx
  refine ⟨C, fun x ↦ (heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩) C hpres x).imp id fun hhigh ↦
      ⟨hhigh.1, min_ulmHeight_le_of_floorBelow p C.equiv.toAddMonoidHom
        (Ordinal.isSuccLimit_add (ω * alpha) Ordinal.isSuccLimit_omega0) hforward x⟩⟩

/-- At a finite target filtered socle, the relativized selector challenge
forces the exact room--kernel budget at `omega·alpha+k`. -/
theorem kernelRoomBudgetAt_of_finite_targetSocle_block
    {alpha : Ordinal.{0}} {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b)
    (C : TupleIsoMap a b)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * alpha + k)))
    (hk : IsHeightFloorAt p C.equiv.toAddMonoidHom (ω * alpha + k))
    (hfinite : Set.Finite
      (pSocleAt p (ω * alpha + k) (G := G) : Set G)) :
    Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom
      (ω * alpha + k) hsucc hk := by
  rw [Survival.KernelRoomBudgetAt.iff_selectorKernelRank_le]
  letI : Finite (pSocleAt p (ω * alpha + k) (G := G)) :=
    Set.finite_coe_iff.mpr hfinite
  letI : Finite (room p (tupleSubgroup a) (ω * alpha + k)) :=
    Finite.of_surjective
      (roomSubmodule p (tupleSubgroup a) (ω * alpha + k)).mkQ
      (roomSubmodule p (tupleSubgroup a) (ω * alpha + k)).mkQ_surjective
  letI : Module.Finite (ZMod p)
      (room p (tupleSubgroup a) (ω * alpha + k)) :=
    Module.Finite.of_finite
  by_contra hle
  have hlarge : (Module.finrank (ZMod p)
          (room p (tupleSubgroup a) (ω * alpha + k)) + 1 : ℕ) ≤
      Module.rank (ZMod p)
        (LinearMap.ker
          (KernelRoom.selectorResidueMap p C.equiv.toAddMonoidHom hsucc hk)) := by
    rw [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff, Module.finrank_eq_rank]
    exact lt_of_not_ge hle
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hlarge
  obtain ⟨w, hw⟩ :=
    exists_room_linearIndependent_response_of_selectorKernel_block p h
      (fun d c hc ↦
        exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary p
          ((BFRelReverse_iff_BFRel_swap p (2 * alpha) _
            (Fin.append b d) (Fin.append a c)).mp hc))
      C hsucc hk v hv
  simpa using hw.fintype_card_le_finrank

omit [Fact p.Prime] in
/-- At every natural level, rank-one back-and-forth transfers nonvanishing of
the source Ulm subgroup to nonvanishing of the target Ulm subgroup.

Choose a nonzero `x = p^k y` at that level and challenge with `y`.  Atomicity
of the response preserves the nonzero equation `p^k y = x`.
-/
theorem ulmSubgroup_nat_ne_bot_of_BFRel_one
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) (k : ℕ)
    (hne : ulmSubgroup p (k : Ordinal.{0}) (G := H) ≠ ⊥) :
    ulmSubgroup p (k : Ordinal.{0}) (G := G) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  obtain ⟨y, rfl⟩ := (mem_ulmSubgroup_nat_iff p k x).1 hx
  rw [AddSubgroup.mem_bot] at hx0
  obtain ⟨c, ⟨C⟩⟩ :=
    exists_finiteTuple_baseResponse_of_BFRel p one_ne_zero h fun _ : Fin 1 ↦ y
  intro hbot
  have hz := (mem_ulmSubgroup_nat_iff p k (p ^ k • c 0)).2 ⟨c 0, rfl⟩
  rw [hbot, AddSubgroup.mem_bot, ← tupleIsoMap_append_apply C 0, ← AddSubgroup.coe_nsmul,
    ← map_nsmul, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff] at hz
  exact hx0 (congrArg Subtype.val hz)

omit [Fact p.Prime] in
/-- Below the Ulm length the filtration has not yet vanished. -/
theorem ulmSubgroup_ne_bot_of_lt_ulmLength
    (hH : IsReducedPGroup p H) {β : Ordinal.{0}}
    (hβ : β < ulmLength p (G := H) hH) :
    ulmSubgroup p β (G := H) ≠ ⊥ :=
  fun hbot ↦ hβ.not_ge (csInf_le' hbot)

omit [Fact p.Prime] in
/-- General odd rank transfers nonvanishing of every source Ulm subgroup
strictly below the end of its active omega window.

Below the base, the even-boundary response map directly preserves the
filtration.  In the active block, challenge a base-tail root as well; the same
map keeps that root in the target base and atomicity preserves the finite
power equation. -/
theorem ulmSubgroup_ne_bot_of_BFRel_odd
    {alpha gamma : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b)
    (hgamma : gamma < ω * alpha + ω)
    (hne : ulmSubgroup p gamma (G := H) ≠ ⊥) :
    ulmSubgroup p gamma (G := G) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  rw [AddSubgroup.mem_bot] at hx0
  intro hbot
  have hstep : BFRel p (Order.succ (2 * alpha)) n a b := h
  by_cases hlow : gamma < ω * alpha
  · obtain ⟨c, hc⟩ := (BFRel_succ p (2 * alpha) n a b).mp hstep 1 fun _ ↦ x
    obtain ⟨C, hfloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary p
      ((BFRelReverse_iff_BFRel_swap p _ _ _ _).mp hc)
    have hmem := hfloor gamma hlow
      ⟨x, AddSubgroup.subset_closure ⟨Fin.natAdd n 0, Fin.append_right _ _ 0⟩⟩ hx
    rw [hbot, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero, AddEquiv.coe_toAddMonoidHom,
      EmbeddingLike.map_eq_zero_iff] at hmem
    exact hx0 (congrArg Subtype.val hmem)
  obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega (not_lt.1 hlow) hgamma
  obtain ⟨y, hybase, hpy⟩ := (mem_ulmSubgroup_add_nat_iff p _ k x).1 hx
  obtain ⟨c, hc⟩ := (BFRel_succ p (2 * alpha) n a b).mp hstep 2 ![x, y]
  obtain ⟨C, hfloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary p
    ((BFRelReverse_iff_BFRel_swap p _ _ _ _).mp hc)
  let e (j : Fin 2) : tupleSubgroup (Fin.append b ![x, y]) :=
    ⟨![x, y] j, AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right _ _ j⟩⟩
  have hroot : (C.equiv (e 1) : G) ∈ ulmSubgroup p (ω * alpha) := by
    rcases eq_or_ne alpha 0 with rfl | halpha
    · simp
    rw [mem_ulmSubgroup_limit_iff p (Ordinal.isSuccLimit_iff.2
      ⟨mul_ne_zero omega0_ne_zero halpha, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩⟩)]
    exact fun eta heta ↦ hfloor eta heta (e 1) (ulmSubgroup_antitone p heta.le hybase)
  have hmem : (C.equiv (e 0) : G) ∈ ulmSubgroup p (ω * alpha + k) :=
    (mem_ulmSubgroup_add_nat_iff p _ k _).2 ⟨_, hroot, by
      rw [← AddSubgroup.coe_nsmul, ← map_nsmul,
        show p ^ k • e 1 = e 0 from Subtype.ext hpy]⟩
  rw [hbot, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero,
    EmbeddingLike.map_eq_zero_iff] at hmem
  exact hx0 (congrArg Subtype.val hmem)

omit [Fact p.Prime] in
/-- The odd length alternative at an arbitrary omega block follows from
nonvanishing transfer through the active cap, together with the reversed
lower odd relations below the base. -/
theorem odd_lengths_of_BFRel
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b) :
    ((ulmLength p (G := G) hG : Ordinal.{0}) =
        (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) ∨
    (ω * alpha ≤ (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      min (ulmLength p (G := H) hH : Ordinal.{0}) (ω * alpha + ω) ≤
        (ulmLength p (G := G) hG : Ordinal.{0})) := by
  have hcap : min (ulmLength p (G := H) hH : Ordinal.{0})
        (ω * alpha + ω) ≤ (ulmLength p (G := G) hG : Ordinal.{0}) :=
    le_of_not_gt fun hbad ↦ ulmSubgroup_ne_bot_of_BFRel_odd p h
      (hbad.trans_le (min_le_right _ _))
      (ulmSubgroup_ne_bot_of_lt_ulmLength p hH (hbad.trans_le (min_le_left _ _)))
      (ulmLength.at_ulmLength (p := p) (hred := hG))
  by_cases hHbase : (ulmLength p (G := H) hH : Ordinal.{0}) < ω * alpha
  · have hGH : (ulmLength p (G := G) hG : Ordinal.{0}) ≤
        (ulmLength p (G := H) hH : Ordinal.{0}) := by
      refine le_of_not_gt fun hbad ↦ ?_
      obtain ⟨delta, hdelta, hlevelCap⟩ := exists_lt_add_omega_of_lt_mul hHbase
      exact ulmSubgroup_ne_bot_of_BFRel_odd p (BFRel_swap_of_succ p (BFRel_antitone p
          ((Order.succ_le_of_lt (two_mul_add_one_lt hdelta)).trans le_self_add) a b h))
        hlevelCap (ulmSubgroup_ne_bot_of_lt_ulmLength p hG hbad)
        (ulmLength.at_ulmLength (p := p) (hred := hH))
    exact Or.inl ⟨hGH.antisymm ((min_eq_left (hHbase.le.trans le_self_add)) ▸ hcap),
      hGH.trans_lt hHbase⟩
  · exact Or.inr ⟨le_of_not_gt hHbase, hcap⟩

omit [Fact p.Prime] in
/-- Rank-one back-and-forth forces the odd base length inequality in arbitrary
reduced ambient groups. -/
theorem length_min_omega_le_of_BFRel_one
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    min (ulmLength p (G := H) hH : Ordinal.{0}) ω ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) := by
  refine le_of_not_gt fun hbad ↦ ?_
  obtain ⟨k, hk⟩ := lt_omega0.1 (hbad.trans_le (min_le_right _ _))
  rw [hk] at hbad
  exact ulmSubgroup_nat_ne_bot_of_BFRel_one p h k
    (ulmSubgroup_ne_bot_of_lt_ulmLength p hH (hbad.trans_le (min_le_left _ _)))
    (hk ▸ ulmLength.at_ulmLength (p := p) (hred := hG))

/-- At a level where the target filtered socle is infinite, the room--kernel
budget is automatic for finite marked subgroups in countable ambient groups.

Removing a finite mark from an infinite filtered socle leaves countably
infinite target room.  Source room has dimension at most `ℵ₀`, and the jump
kernel of a finite marked source is finite-dimensional, so their sum still
fits into that target room.  Thus the genuine necessity problem is confined
to levels with finite target filtered socle. -/
theorem kernelRoomBudgetAt_of_infinite_targetSocle
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : TupleIsoMap a b) (β : Ordinal.{0})
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ β))
    (hβ : IsHeightFloorAt p C.equiv.toAddMonoidHom β)
    (hinfinite : Set.Infinite (pSocleAt p β (G := G) : Set G)) :
    Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β hsucc hβ := by
  unfold Survival.KernelRoomBudgetAt
  rw [roomInvariant_eq_aleph0_of_infinite p (tupleSubgroup a)
    (tupleSubgroup_finite p hG.primary a) β hinfinite]
  exact Cardinal.add_le_aleph0.2
    ⟨(rank_le_card (R := ZMod p) (M := room p (tupleSubgroup b) β)).trans
      ((Cardinal.mk_le_of_surjective
        (roomSubmodule p (tupleSubgroup b) β).mkQ_surjective).trans Cardinal.mk_le_aleph0),
    (jumpKernelInvariant_lt_aleph0_of_finite_source p (tupleSubgroup_finite p hH.primary b)
      C.equiv.toAddMonoidHom hsucc hβ).le⟩

/-- Every active-window level satisfies the odd room--kernel budget.  Infinite
target filtered socle is absorbed by countability; finite target filtered
socle is handled by the relativized selector challenge. -/
theorem kernelRoomBudgetAt_of_BFRel_odd
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha beta : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b)
    (C : TupleIsoMap a b)
    (hbase : ω * alpha ≤ beta) (hcap : beta < ω * alpha + ω)
    (hsucc : IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ beta))
    (hbeta : IsHeightFloorAt p C.equiv.toAddMonoidHom beta) :
    Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom beta hsucc hbeta := by
  obtain ⟨k, rfl⟩ := exists_nat_eq_add_of_lt_add_omega hbase hcap
  by_cases htarget : Set.Finite (pSocleAt p (ω * alpha + k) (G := G) : Set G)
  · exact kernelRoomBudgetAt_of_finite_targetSocle_block p h C hsucc hbeta htarget
  · exact kernelRoomBudgetAt_of_infinite_targetSocle p hG hH C _ hsucc hbeta htarget

/-- Assemble the complete odd algebraic package at parameter `0` once the
single remaining global room--kernel obligation is supplied.

Tuple isomorphism, the capped length inequality, and the directional height
clause are all already forced by rank-one finite challenges.  This theorem
makes the unresolved general-ambient necessity seam explicit and map-sensitive
instead of hiding it inside the headline biconditional.
-/
theorem odd_zero_necessity_of_kernelRoom
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b)
    (C : TupleIsoMap a b)
    (heights : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) < ω * 0) ∨
      (ω * 0 ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * 0 + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (C.equiv x : G)))
    (hkernel : ∀ (β : Ordinal.{0}) (hβω : β < ω),
      Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
        (heightFloorAt_of_heights p C heights (Order.succ β)
          (by simpa using Order.succ_le_of_lt hβω))
        (heightFloorAt_of_heights p C heights β
          (by simpa using hβω.le))) :
    AlgBFOddCond p hG hH 0 a b :=
  ⟨{ iso := C
     lengths := Or.inr ⟨by simp, by simpa using length_min_omega_le_of_BFRel_one p hG hH h⟩
     ulm_below := fun β hβ ↦ by simp at hβ
     heights := heights
     kernel_room := fun β _ hβω ↦ hkernel β (by simpa using hβω) }⟩

/-- For countable ambient groups, the odd base necessity theorem only needs
the room--kernel budget to be proved at levels where the target filtered
socle is finite.  Infinite target-socle levels are discharged by
`kernelRoomBudgetAt_of_infinite_targetSocle`.

This is the exact remaining interface for the finite-witness argument: it
retains the same chosen tuple map and the floor proofs derived from its height
clause, so no map-sensitive information is hidden by existential packaging. -/
theorem odd_zero_necessity_of_finiteTargetSocleKernelRoom
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b)
    (C : TupleIsoMap a b)
    (heights : ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) < ω * 0) ∨
      (ω * 0 ≤ ulmHeight p (x : H) ∧
        min (ulmHeight p (x : H))
          (((ω * 0 + ω : Ordinal.{0})) : WithTop Ordinal.{0}) ≤
            ulmHeight p (C.equiv x : G)))
    (hfinite : ∀ (β : Ordinal.{0}) (hβω : β < ω),
      Set.Finite (pSocleAt p β (G := G) : Set G) →
      Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
        (heightFloorAt_of_heights p C heights (Order.succ β)
          (by simpa using Order.succ_le_of_lt hβω))
        (heightFloorAt_of_heights p C heights β
          (by simpa using hβω.le))) :
    AlgBFOddCond p hG hH 0 a b :=
  odd_zero_necessity_of_kernelRoom p hG hH h C heights fun β hβω ↦
    (em _).elim (hfinite β hβω) (kernelRoomBudgetAt_of_infinite_targetSocle p hG hH C β _ _)

/-- **The odd base case of ACM necessity for arbitrary countable ambient
groups.**

Rank-one finite challenges first determine one tuple map with the required
directional heights.  At each `β < ω`, an infinite target filtered socle makes
the room budget automatic; a finite target filtered socle is handled by the
finite selector-kernel challenge above.  Together with the rank-one length
argument, these are exactly all fields of the odd algebraic package at
parameter zero. -/
theorem odd_zero_necessity_of_BFRel_one
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    AlgBFOddCond p hG hH 0 a b := by
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_zero_of_BFRel_one p h
  refine odd_zero_necessity_of_finiteTargetSocleKernelRoom p hG hH h C (by simpa using heights)
    fun β hβω hfinite ↦ ?_
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβω
  exact kernelRoomBudgetAt_of_finite_targetSocle_nat p h C _ _ hfinite

private lemma mem_tupleSubgroup_append {n m : ℕ} (a : Fin n → G) (c : Fin m → G)
    (j : Fin m) : c j ∈ tupleSubgroup (Fin.append a c) :=
  AddSubgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right a c j⟩

private lemma mem_tupleSubgroup_append_append_left {n m : ℕ} (a : Fin n → G)
    (u v : Fin m → G) (j : Fin m) : u j ∈ tupleSubgroup (Fin.append a (Fin.append u v)) := by
  simpa only [Fin.append_left] using mem_tupleSubgroup_append a (Fin.append u v) (j.castAdd m)

private lemma mem_tupleSubgroup_append_append_right {n m : ℕ} (a : Fin n → G)
    (u v : Fin m → G) (j : Fin m) : v j ∈ tupleSubgroup (Fin.append a (Fin.append u v)) := by
  simpa only [Fin.append_right] using mem_tupleSubgroup_append a (Fin.append u v) (.natAdd m j)

/-- The representative-and-root challenge at a natural level: a rank-two relation answers
the representatives `x` by socle elements `y` and an enlarged atomic map with a height floor
at `k+1`, under which every `ZMod p`-combination of the `y` maps to the same combination of
the `x`. -/
private lemma exists_nat_response {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) (x : Fin m → pSocleAt p (k : Ordinal.{0}) (G := H)) :
    ∃ (r : ℕ) (c : Fin r → G) (d : Fin r → H)
      (C : TupleIsoMap (Fin.append b d) (Fin.append a c))
      (y : Fin m → pSocleAt p (k : Ordinal.{0}) (G := G)),
      IsHeightFloorAt p C.equiv.toAddMonoidHom (Order.succ (k : Ordinal.{0})) ∧
      ∀ g : Fin m → ZMod p, ∃ s : tupleSubgroup (Fin.append a c),
        (s : G) = ((∑ j, g j • y j : pSocleAt p (k : Ordinal.{0})) : G) ∧
        (C.equiv s : H) = ((∑ j, g j • x j : pSocleAt p (k : Ordinal.{0})) : H) := by
  choose z hz using fun i ↦ (mem_ulmSubgroup_nat_iff p k (x i : H)).mp (x i).2.2
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, hc⟩ := (BFRel_succ p 1 n a b).mp
    (by rwa [show Order.succ (1 : Ordinal.{0}) = 2 by norm_num]) (m + m) d
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_zero_of_BFRel_one p
    ((BFRelReverse_iff_BFRel_swap p 1 _ _ _).mp hc)
  let first : Fin m → Fin (m + m) := fun i ↦ i.castAdd m
  let root : Fin m → Fin (m + m) := fun i ↦ Fin.natAdd m i
  let responseGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (first i), mem_tupleSubgroup_append a c _⟩
  let responseRootGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (root i), mem_tupleSubgroup_append a c _⟩
  let challengeGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨(x i : H), mem_tupleSubgroup_append_append_left b _ z i⟩
  let challengeRootGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨z i, mem_tupleSubgroup_append_append_right b _ z i⟩
  have hmap i : C.equiv (responseGen i) = challengeGen i := Subtype.ext <| by
    simpa [responseGen, challengeGen, d, first] using
      congrArg Subtype.val (C.map_gen (Fin.natAdd n (first i)))
  have hmapRoot i : C.equiv (responseRootGen i) = challengeRootGen i := Subtype.ext <| by
    simpa only [responseRootGen, challengeRootGen, d, root, Fin.append_right] using
      congrArg Subtype.val (C.map_gen (Fin.natAdd n (root i)))
  have hresponseEq i : responseGen i = p ^ k • responseRootGen i := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, hmapRoot i]
    exact Subtype.ext (hz i).symm
  have hresponseOrder i : p • responseGen i = 0 := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, map_zero]
    exact Subtype.ext (x i).2.1
  let y : Fin m → pSocleAt p (k : Ordinal.{0}) (G := G) := fun i ↦
    ⟨c (first i), congrArg Subtype.val (hresponseOrder i),
      (mem_ulmSubgroup_nat_iff p k _).2 ⟨_, (congrArg Subtype.val (hresponseEq i)).symm⟩⟩
  let responseSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append a c)) :=
    ⟨responseGen i, hresponseOrder i, by simp [ulmSubgroup_zero]⟩
  let challengeSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append b d)) :=
    ⟨challengeGen i, Subtype.ext (x i).2.1, by simp [ulmSubgroup_zero]⟩
  let includeResponse := pSocleZeroMap p (tupleSubgroup (Fin.append a c)).subtype
  let includeChallenge := pSocleZeroMap p (tupleSubgroup (Fin.append b d)).subtype
  let Φ := pSocleZeroMap p C.equiv.toAddMonoidHom
  have hΦ i : Φ (responseSocleGen i) = challengeSocleGen i := Subtype.ext (hmap i)
  have hincludeY i : includeResponse (responseSocleGen i) =
      pSocleRestriction p zero_le (y i) := rfl
  have hincludeX i : includeChallenge (challengeSocleGen i) =
      pSocleRestriction p zero_le (x i) := rfl
  refine ⟨m + m, c, d, C, y, heightFloorAt_of_heights (α := 0) p C (by simpa using heights)
    _ (by simp [Order.succ_eq_add_one]),
    fun g ↦ ⟨(∑ j, g j • responseSocleGen j :), ?_, ?_⟩⟩
  · have : includeResponse (∑ j, g j • responseSocleGen j) =
        pSocleRestriction p zero_le (∑ j, g j • y j) := by
      simp only [map_sum, map_smul, hincludeY]
    exact congrArg Subtype.val this
  · have : includeChallenge (Φ (∑ j, g j • responseSocleGen j)) =
        pSocleRestriction p zero_le (∑ j, g j • x j) := by
      simp only [map_sum, map_smul, hΦ, hincludeX]
    exact congrArg Subtype.val this

/-- A rank-two challenge transfers every finite linearly independent family
in a natural Ulm layer from the right ambient group to the left one.

Representatives of the family are challenged together with `p^k`-roots.
Atomicity puts the responses in the `k`-th filtered socle.  The returned
rank-one relation supplies a height floor at `k+1`; hence a response
combination can fall into the next socle layer only if the corresponding
challenged combination already did. -/
theorem exists_ulmQuotient_linearIndependent_response_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b)
    (v : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := H))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → ulmQuotient p (k : Ordinal.{0}) (G := G),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (ulmDenSubmodule p (k : Ordinal.{0})).mkQ_surjective (v i)
  obtain ⟨_, c, d, C, y, hfloor, hsum⟩ := exists_nat_response p h x
  refine ⟨fun i ↦ (ulmDenSubmodule p (k : Ordinal.{0})).mkQ (y i),
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ Fintype.linearIndependent_iff.mp hv g ?_ i⟩
  obtain ⟨s, hsy, hsx⟩ := hsum g
  have hq : (ulmDenSubmodule p (k : Ordinal.{0})).mkQ (∑ j, g j • y j) = 0 := by
    simpa only [map_sum, map_smul] using hg
  have hy := (Submodule.Quotient.mk_eq_zero (ulmDenSubmodule p (k : Ordinal.{0}))).1 hq
  have hxs : ((∑ j, g j • x j : pSocleAt p _) : H) ∈
      pSocleAt p (Order.succ (k : Ordinal.{0})) :=
    ⟨(∑ j, g j • x j).2.1, hsx ▸ hfloor s (hsy ▸ hy.2)⟩
  have hxq : (ulmDenSubmodule p (k : Ordinal.{0})).mkQ (∑ j, g j • x j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hxs
  simpa only [map_sum, map_smul, hx] using hxq

/-- A rank `2·δ+2` challenge transfers finite independent families in
every ordinary Ulm layer of the block beginning at `ω·δ`.

The representatives are challenged together with roots in the base tail.
The returned odd relation supplies the next-level floor, while its even
boundary supplies the oppositely oriented floors below the base; those floors
keep the response roots inside the target base tail. -/
theorem exists_ulmQuotient_linearIndependent_response_block
    {delta : Ordinal.{0}} {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * delta + 2) n a b)
    (v : Fin m → ulmQuotient p (ω * delta + k) (G := H))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → ulmQuotient p (ω * delta + k) (G := G),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (ulmDenSubmodule p (ω * delta + k)).mkQ_surjective (v i)
  choose z hzbase hz using fun i ↦
    (mem_ulmSubgroup_add_nat_iff p (ω * delta) k (x i : H)).mp (x i).2.2
  let d : Fin (m + m) → H := Fin.append (fun i ↦ (x i : H)) z
  obtain ⟨c, hc⟩ := (BFRel_succ p (2 * delta + 1) n a b).mp
    (by rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]) (m + m) d
  have hrev := (BFRelReverse_iff_BFRel_swap p (2 * delta + 1) _ _ _).mp hc
  obtain ⟨C, hfloor⟩ := exists_tupleIsoMap_oddFloorBelowCap_of_BFRel p hrev
  have hfloorSucc : IsHeightFloorAt p C.equiv.toAddMonoidHom
      (Order.succ (ω * delta + k)) := by
    apply hfloor
    simpa [Order.succ_eq_add_one, add_assoc] using
      (add_lt_add_iff_left (ω * delta)).2 (natCast_lt_omega0 (k + 1))
  obtain ⟨Cbase, hbaseFloor⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary
    p (BFRel_antitone p le_self_add _ _ hrev)
  let first : Fin m → Fin (m + m) := fun i ↦ i.castAdd m
  let root : Fin m → Fin (m + m) := fun i ↦ Fin.natAdd m i
  let responseGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (first i), mem_tupleSubgroup_append a c _⟩
  let responseRootGen (i : Fin m) : tupleSubgroup (Fin.append a c) :=
    ⟨c (root i), mem_tupleSubgroup_append a c _⟩
  let challengeGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨(x i : H), mem_tupleSubgroup_append_append_left b _ z i⟩
  let challengeRootGen (i : Fin m) : tupleSubgroup (Fin.append b d) :=
    ⟨z i, mem_tupleSubgroup_append_append_right b _ z i⟩
  have hmap i : C.equiv (responseGen i) = challengeGen i := Subtype.ext <| by
    simpa [responseGen, challengeGen, d, first] using
      congrArg Subtype.val (C.map_gen (Fin.natAdd n (first i)))
  have hmapRoot i : C.equiv (responseRootGen i) = challengeRootGen i := Subtype.ext <| by
    simpa only [responseRootGen, challengeRootGen, d, root, Fin.append_right] using
      congrArg Subtype.val (C.map_gen (Fin.natAdd n (root i)))
  have hmapRootBase i : Cbase.equiv (challengeRootGen i) = responseRootGen i :=
    Subtype.ext <| by
      simpa only [Fin.append_right, challengeRootGen, d, root]
        using congrArg Subtype.val (Cbase.map_gen (Fin.natAdd n (root i)))
  have hresponseEq i : responseGen i = p ^ k • responseRootGen i := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, hmapRoot i]
    exact Subtype.ext (hz i).symm
  have hresponseOrder i : p • responseGen i = 0 := by
    apply C.equiv.injective
    rw [map_nsmul, hmap i, map_zero]
    exact Subtype.ext (x i).2.1
  have hresponseRootBase i : (responseRootGen i : G) ∈ ulmSubgroup p (ω * delta) := by
    rcases eq_or_ne delta 0 with rfl | hdelta
    · simp
    refine (mem_ulmSubgroup_limit_iff p (isSuccLimit_mul_left isSuccLimit_omega0
      (pos_iff_ne_zero.2 hdelta)) _).2 fun gamma hgamma ↦ ?_
    rw [← hmapRootBase i]
    exact hbaseFloor gamma hgamma (challengeRootGen i)
      (ulmSubgroup_antitone p hgamma.le (hzbase i))
  let y : Fin m → pSocleAt p (ω * delta + k) (G := G) := fun i ↦
    ⟨c (first i), congrArg Subtype.val (hresponseOrder i),
      (mem_ulmSubgroup_add_nat_iff p (ω * delta) k _).2
        ⟨c (root i), hresponseRootBase i, (congrArg Subtype.val (hresponseEq i)).symm⟩⟩
  let responseSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append a c)) :=
    ⟨responseGen i, hresponseOrder i, by simp [ulmSubgroup_zero]⟩
  let challengeSocleGen (i : Fin m) :
      pSocleAt p (0 : Ordinal.{0}) (G := tupleSubgroup (Fin.append b d)) :=
    ⟨challengeGen i, Subtype.ext (x i).2.1, by simp [ulmSubgroup_zero]⟩
  let includeResponse := pSocleZeroMap p (tupleSubgroup (Fin.append a c)).subtype
  let includeChallenge := pSocleZeroMap p (tupleSubgroup (Fin.append b d)).subtype
  let Φ := pSocleZeroMap p C.equiv.toAddMonoidHom
  have hΦ i : Φ (responseSocleGen i) = challengeSocleGen i := Subtype.ext (hmap i)
  have hincludeY i : includeResponse (responseSocleGen i) =
      pSocleRestriction p zero_le (y i) := rfl
  have hincludeX i : includeChallenge (challengeSocleGen i) =
      pSocleRestriction p zero_le (x i) := rfl
  refine ⟨fun i ↦ (ulmDenSubmodule p (ω * delta + k)).mkQ (y i),
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ Fintype.linearIndependent_iff.mp hv g ?_ i⟩
  have hq : (ulmDenSubmodule p (ω * delta + k)).mkQ (∑ j, g j • y j) = 0 := by
    simpa only [map_sum, map_smul] using hg
  have hy := (Submodule.Quotient.mk_eq_zero (ulmDenSubmodule p (ω * delta + k))).1 hq
  have hresponseSum : includeResponse (∑ j, g j • responseSocleGen j) =
      pSocleRestriction p zero_le (∑ j, g j • y j) := by
    simp only [map_sum, map_smul, hincludeY]
  have himage : includeChallenge (Φ (∑ j, g j • responseSocleGen j)) =
      pSocleRestriction p zero_le (∑ j, g j • x j) := by
    simp only [map_sum, map_smul, hΦ, hincludeX]
  have hxs : ((∑ j, g j • x j : pSocleAt p _) : H) ∈
      pSocleAt p (Order.succ (ω * delta + k)) :=
    ⟨(∑ j, g j • x j).2.1, congrArg Subtype.val himage ▸
      hfloorSucc _ (congrArg Subtype.val hresponseSum ▸ hy.2)⟩
  have hxq : (ulmDenSubmodule p (ω * delta + k)).mkQ (∑ j, g j • x j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hxs
  simpa only [map_sum, map_smul, hx] using hxq

/-- A finite-family transfer between modules gives rank domination when the
source module is countable. -/
private lemma rank_le_of_finite_transfer {K : Type*} {M N : Type u} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (hN : Cardinal.mk N ≤ Cardinal.aleph0)
    (hT : ∀ m (v : Fin m → N), LinearIndependent K v →
      ∃ w : Fin m → M, LinearIndependent K w) :
    Module.rank K N ≤ Module.rank K M := by
  rcases le_or_gt Cardinal.aleph0 (Module.rank K M) with hM | hM
  · exact (rank_le_card K N).trans (hN.trans hM)
  have := Module.rank_lt_aleph0_iff.mp hM
  by_contra hle
  rw [not_le, ← Module.finrank_eq_rank, ← Cardinal.natCast_add_one_le_iff] at hle
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (by exact_mod_cast hle)
  obtain ⟨w, hw⟩ := hT _ v hv
  simpa using hw.fintype_card_le_finrank

/-- Finite-family block transfer yields cardinal domination in every layer
`omega·delta+k` for countable ambient groups. -/
theorem ulmInvariant_block_le_of_BFRel
    [Countable G] [Countable H]
    {delta : Ordinal.{0}} {n k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * delta + 2) n a b) :
    ulmInvariant p (ω * delta + k) (G := H) ≤
      ulmInvariant p (ω * delta + k) (G := G) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (ulmDenSubmodule p (ω * delta + k)).mkQ_surjective).trans Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_ulmQuotient_linearIndependent_response_block p h v hv

omit [Fact p.Prime] in
/-- Answering the empty challenge of a successor relation gives the reversed relation on
the unchanged tuples. -/
private lemma swapped_BFRel_of_BFRel_succ {r : Ordinal.{0}} {n : ℕ} {a : Fin n → G}
    {b : Fin n → H} (h : BFRel p (Order.succ r) n a b) :
    BFRel (G := H) (H := G) p r n b a := by
  obtain ⟨d, hd⟩ := (BFRel_succ p r n a b).mp h 0 Fin.elim0
  obtain rfl : d = Fin.elim0 := Subsingleton.elim _ _
  simpa using (BFRelReverse_iff_BFRel_swap p r n _ _).mp hd

/-- General odd rank forces equality of the ordinary Ulm invariants strictly
below its omega base.  Each lower block is visible in both orientations: the
forward comparison uses rank `2·delta+2`, while one empty challenge at rank
`2·delta+3` supplies the reverse comparison. -/
theorem ulmInvariant_eq_belowBase_of_BFRel_odd
    [Countable G] [Countable H]
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b) :
    ∀ beta : Ordinal.{0}, beta < ω * alpha →
      ulmInvariant p beta (G := H) = ulmInvariant p beta (G := G) := by
  intro beta hbeta
  obtain ⟨delta, hdelta, r, hr, rfl⟩ := lt_mul_iff.mp hbeta
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  have htwoSucc : 2 * delta + 2 ≤ 2 * alpha :=
    (Ordinal.mul_succ 2 delta).symm.trans_le
      (mul_le_mul_right (Order.succ_le_of_lt hdelta) 2)
  exact le_antisymm
    (ulmInvariant_block_le_of_BFRel p (BFRel_antitone p (htwoSucc.trans le_self_add) a b h))
    (ulmInvariant_block_le_of_BFRel p
      (swapped_BFRel_of_BFRel_succ p (BFRel_antitone p (Order.succ_le_succ htwoSucc) a b h)))

/-- **General odd necessity.**  A rank `2·alpha+1` relation supplies one
tuple map shared by the length, low-Ulm, directional-height, and active
room--kernel fields of the algebraic package. -/
theorem odd_necessity_of_BFRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 1) n a b) :
    AlgBFOddCond p hG hH alpha a b := by
  obtain ⟨C, heights⟩ := generatedHeightsDirectional_of_BFRel_odd p hG hH h
  exact ⟨{
    iso := C
    lengths := odd_lengths_of_BFRel p hG hH h
    ulm_below := ulmInvariant_eq_belowBase_of_BFRel_odd p h
    heights := heights
    kernel_room := fun _ hbase hcap ↦ kernelRoomBudgetAt_of_BFRel_odd p hG hH h C hbase hcap
      (heightFloorAt_of_heights p C heights _ (Order.succ_le_of_lt hcap))
      (heightFloorAt_of_heights p C heights _ hcap.le) }⟩

/-- A rank-two challenge transfers every finite linearly independent family
of standard-Hill classes at a natural level from the right marked pair to the
left marked pair.

The challenge is the same representative-and-root challenge used for ordinary
Ulm layers.  If a response combination lies in the left Hill denominator,
split it into an old-mark element plus a next-level element.  The enlarged
atomic map agrees with the inverse old tuple map on the mark, while its
rank-one height floor carries the next-level remainder into the right
next-level subgroup.  Thus the challenged combination lies in the right Hill
denominator. -/
theorem exists_hillQuotient_linearIndependent_response_nat
    {n m k : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) (C₀ : TupleIsoMap a b)
    (v : Fin m → hillQuotient p (tupleSubgroup b) (k : Ordinal.{0}))
    (hv : LinearIndependent (ZMod p) v) :
    ∃ w : Fin m → hillQuotient p (tupleSubgroup a) (k : Ordinal.{0}),
      LinearIndependent (ZMod p) w := by
  choose x hx using fun i ↦
    (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ_surjective (v i)
  obtain ⟨_, c, d, C, y, hfloor, hsum⟩ := exists_nat_response p h x
  refine ⟨fun i ↦ (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0})).mkQ (y i),
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ Fintype.linearIndependent_iff.mp hv g ?_ i⟩
  obtain ⟨s, hsy, hsx⟩ := hsum g
  have hq : (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0})).mkQ (∑ j, g j • y j) = 0 := by
    simpa only [map_sum, map_smul] using hg
  obtain ⟨e, he, t, ht, het : e + t = ((∑ j, g j • y j : pSocleAt p _) : G)⟩ :=
    AddSubgroup.mem_sup.mp ((Submodule.Quotient.mk_eq_zero
      (hillSubmodule p (tupleSubgroup a) (k : Ordinal.{0}))).1 hq).2
  let oldResponse : tupleSubgroup a := ⟨e, he⟩
  let oldResponseIn : tupleSubgroup (Fin.append a c) :=
    AddSubgroup.inclusion (tupleSubgroup_le_append_left a c) oldResponse
  have hhighImage : (C.equiv (s - oldResponseIn) : H) ∈
      ulmSubgroup p (Order.succ (k : Ordinal.{0})) := by
    refine hfloor _ ?_
    change (s : G) - e ∈ _
    rwa [hsy, ← het, add_sub_cancel_left]
  have hxsumDecomp : ((∑ j, g j • x j : pSocleAt p _) : H) =
      (C₀.symm.equiv oldResponse : H) + (C.equiv (s - oldResponseIn) : H) := by
    rw [C₀.symm.append_left_equiv_apply_eq C oldResponse, ← AddSubgroup.coe_add, ← map_add,
      _root_.add_sub_cancel, hsx]
  have hxq :
      (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ (∑ j, g j • x j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨(∑ j, g j • x j).2, AddSubgroup.mem_sup.mpr
      ⟨_, (C₀.symm.equiv oldResponse).2, _, hhighImage, hxsumDecomp.symm⟩⟩
  simpa only [map_sum, map_smul, hx] using hxq

/-- The finite-family transfer yields the absolute Ulm comparison at every
natural level in countable ambient groups. -/
theorem ulmInvariant_nat_le_of_BFRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) (k : ℕ) :
    ulmInvariant p (k : Ordinal.{0}) (G := H) ≤
      ulmInvariant p (k : Ordinal.{0}) (G := G) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (ulmDenSubmodule p (k : Ordinal.{0})).mkQ_surjective).trans Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_ulmQuotient_linearIndependent_response_nat p h v hv

/-- The finite standard-Hill family transfer upgrades to the required
cardinal comparison at every natural level in countable ambient groups. -/
theorem hillInvariant_nat_le_of_BFRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) (C : TupleIsoMap a b) (k : ℕ) :
    hillInvariant p (tupleSubgroup b) (k : Ordinal.{0}) ≤
      hillInvariant p (tupleSubgroup a) (k : Ordinal.{0}) :=
  rank_le_of_finite_transfer ((Cardinal.mk_le_of_surjective
    (hillSubmodule p (tupleSubgroup b) (k : Ordinal.{0})).mkQ_surjective).trans
    Cardinal.mk_le_aleph0)
    fun _ v hv ↦ exists_hillQuotient_linearIndependent_response_nat p h C v hv

/-- Rank two supplies the absolute half of the even base window. -/
theorem even_zero_absolute_of_BFRel_two
    [Countable G] [Countable H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) :
    ∀ β : Ordinal.{0}, 0 ≤ β → β < ω →
      ulmInvariant p β (G := H) ≤ ulmInvariant p β (G := G) := by
  intro β _hzero hβ
  obtain ⟨k, rfl⟩ := lt_omega0.1 hβ
  exact ulmInvariant_nat_le_of_BFRel_two p h k

/-!
The oppositely oriented marked comparison does **not** follow in arbitrary
countable ambient groups.  The infinite-reserve example

`B = ⊕_ℕ Z/p²`, `A = B ⊕ Z/p`

with empty tuples satisfies `BFRel p 2`: every finite challenge uses only
finitely many coordinates, and the extra order-`p` direction can be sent to
`p` times a fresh `Z/p²` coordinate.  Nevertheless the height-zero Ulm (and
hence empty-mark marked-graded) invariants are `0` for `B` and `1` for `A`.
Thus the current crossed package is a valid sufficient strengthening, but not
an exact necessity statement for countable ambient groups.  The finite engine
cannot expose this obstruction because a finite target has no fresh-coordinate
reserve.
-/

omit [Fact p.Prime] in
/-- Rank two supplies the reversed rank-one relation on the unchanged marked
tuple by answering the empty challenge. -/
theorem swapped_BFRel_one_of_BFRel_two
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) :
    BFRel (G := H) (H := G) p 1 n b a :=
  swapped_BFRel_of_BFRel_succ p (by rwa [show Order.succ (1 : Ordinal.{0}) = 2 by norm_num])

omit [Fact p.Prime] in
/-- An even successor relation supplies the reversed odd predecessor on the
unchanged marked tuple by answering the empty outer challenge. -/
theorem swapped_BFRel_odd_of_BFRel_even
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 2) n a b) :
    BFRel (G := H) (H := G) p (2 * alpha + 1) n b a :=
  swapped_BFRel_of_BFRel_succ p
    (by rwa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two])

/-- The tuple isomorphism returned by reversed rank-one necessity is the
inverse of the forward tuple isomorphism.  This is forced by the displayed
generators, independently of how either necessity proof chose its witness. -/
theorem reverse_odd_iso_comp_forward_eq
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b)
    (D : AlgBFOddCondData p hH hG alpha b a)
    (x : tupleSubgroup b) :
    (D.iso.equiv (C.iso.equiv x) : H) = (x : H) :=
  (TupleIsoMap.equiv_apply_eq D.iso C.iso.symm _).trans
    (congrArg Subtype.val (C.iso.equiv.symm_apply_apply x))

/-- Reversed odd-zero necessity already contains the exact-even reverse room
comparison: discard the nonnegative inverse jump-kernel summand from its
room--kernel budget. -/
theorem roomInvariant_nat_le_of_reverse_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (D : AlgBFOddCondData p hH hG 0 b a) (k : ℕ) :
    roomInvariant p (tupleSubgroup a) (k : Ordinal.{0}) ≤
      roomInvariant p (tupleSubgroup b) (k : Ordinal.{0}) :=
  le_self_add.trans (D.kernel_room _ (by simp) (by simp))

/-- Reversed odd necessity contains the exact-even reverse-room inequality at
every point of the active block: discard the nonnegative jump-kernel summand
from its room--kernel budget. -/
theorem roomInvariant_le_of_reverse_odd
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha beta : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (D : AlgBFOddCondData p hH hG alpha b a)
    (hbase : ω * alpha ≤ beta) (hcap : beta < ω * alpha + ω) :
    roomInvariant p (tupleSubgroup a) beta ≤
      roomInvariant p (tupleSubgroup b) beta :=
  le_self_add.trans (D.kernel_room beta hbase hcap)

/-- Either branch of odd length necessity implies its directional truncated
length inequality at the end of the active omega block. -/
theorem min_ulmLength_cap_le_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b) :
    min (ulmLength p (G := H) hH : Ordinal.{0}) (ω * alpha + ω) ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) :=
  C.lengths.elim (fun h ↦ (min_le_left _ _).trans_eq h.1.symm) (·.2)

/-- Either branch of odd marked-height necessity implies the directional
truncated height inequality at the end of the active omega block. -/
theorem min_ulmHeight_cap_le_of_oddData
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (C : AlgBFOddCondData p hG hH alpha a b)
    (x : tupleSubgroup b) :
    min (ulmHeight p (x : H))
        ((ω * alpha + ω : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
      ulmHeight p (C.iso.equiv x : G) :=
  (C.heights x).elim (fun h ↦ (min_le_left _ _).trans_eq h.1) (·.2)

private theorem eq_and_lt_or_le_and_le_of_min_le {α : Type*} [LinearOrder α] {u v c : α}
    (hf : min u c ≤ v) (hr : min v c ≤ u) : (u = v ∧ u < c) ∨ (c ≤ u ∧ c ≤ v) := by
  grind

/-- Assemble even parameter-zero data from rank two once the extra marked
window comparison is supplied.

Rank two gives rank one in both orientations: directly by monotonicity and in
the reverse orientation by the empty challenge.  The completed odd base
necessity theorem therefore supplies the two directional length and height
inequalities.  Pairing them yields the even length dichotomy and exact height
matching below `ω`.  Rank two itself supplies the absolute window comparison;
the marked comparison remains an explicit strengthening and is not necessary
in arbitrary countable ambient groups (see the infinite-reserve note above). -/
theorem evenStrong_zero_of_BFRel_two_of_markedWindow
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b)
    (hmarked : ∀ β : Ordinal.{0}, 0 ≤ β → β < ω →
      markedGradedInvariant p (tupleSubgroup a) β ≤
        markedGradedInvariant p (tupleSubgroup b) β) :
    AlgBFEvenStrongCond p hG hH 0 a b := by
  obtain ⟨C⟩ := odd_zero_necessity_of_BFRel_one p hG hH (BFRel_antitone p (by norm_num) a b h)
  obtain ⟨D⟩ := odd_zero_necessity_of_BFRel_one p hH hG (swapped_BFRel_one_of_BFRel_two p h)
  exact ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      absolute := by simpa using even_zero_absolute_of_BFRel_two p h
      marked := by simpa using hmarked }
    heights := fun x ↦ eq_and_lt_or_le_and_le_of_min_le
      (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
        simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
          min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x) }⟩

/-- Rank two implies the exact-even algebraic condition at parameter
zero in arbitrary countable reduced ambient groups.

The forward standard-Hill comparison is the finite-family transfer above.
The reverse room comparison comes from reversed odd-zero necessity after the
inverse tuple map has been identified and its nonnegative jump-kernel summand
discarded.  The two odd directions also supply the common length and marked
height fields. -/
theorem even_zero_of_BFRel_two
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 2 n a b) :
    AlgBFEvenCond p hG hH 0 a b := by
  obtain ⟨C⟩ := odd_zero_necessity_of_BFRel_one p hG hH (BFRel_antitone p (by norm_num) a b h)
  obtain ⟨D⟩ := odd_zero_necessity_of_BFRel_one p hH hG (swapped_BFRel_one_of_BFRel_two p h)
  refine ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      hill_forward := ?_
      room_reverse := ?_ }
    heights := fun x ↦ eq_and_lt_or_le_and_le_of_min_le
      (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
        simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
          min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x) }⟩
  · intro β _ hβ
    obtain ⟨k, rfl⟩ := lt_omega0.1 (show β < ω by simpa using hβ)
    exact hillInvariant_nat_le_of_BFRel_two p h C.iso k
  · intro β _ hβ
    obtain ⟨k, rfl⟩ := lt_omega0.1 (show β < ω by simpa using hβ)
    exact roomInvariant_nat_le_of_reverse_odd p hG hH D k

/-- **General exact-even necessity.**  A rank `2·alpha+2` relation gives odd
necessity in both orientations.  Pairing those directional packages yields
the exact length and marked-height fields.  N1 supplies the ordinary Ulm
comparison in the active block; finite-stage cancellation converts it to the
standard-Hill comparison.  The reversed odd room--kernel budget supplies
reverse room after its nonnegative kernel term is discarded. -/
theorem even_necessity_of_BFRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p (2 * alpha + 2) n a b) :
    AlgBFEvenCond p hG hH alpha a b := by
  obtain ⟨C⟩ := odd_necessity_of_BFRel p hG hH
    (BFRel_antitone p (by simp) a b h : BFRel p (2 * alpha + 1) n a b)
  obtain ⟨D⟩ := odd_necessity_of_BFRel p hH hG (swapped_BFRel_odd_of_BFRel_even p h)
  have hheights := fun x : tupleSubgroup b ↦
    eq_and_lt_or_le_and_le_of_min_le (min_ulmHeight_cap_le_of_oddData p hG hH C x) <| by
      simpa only [reverse_odd_iso_comp_forward_eq p hG hH C D x] using
        min_ulmHeight_cap_le_of_oddData p hH hG D (C.iso.equiv x)
  have hpres : IsHeightPresBelowOn p C.iso.equiv.toAddMonoidHom
      (ω * alpha + ω) := by
    intro gamma hgamma x
    rw [mem_ulmSubgroup_iff_le_ulmHeight, mem_ulmSubgroup_iff_le_ulmHeight]
    rcases hheights x with h | h
    · exact iff_of_eq (congrArg (_ ≤ ·) h.1)
    · have hγ : (gamma : WithTop Ordinal.{0}) ≤ ↑(ω * alpha + ω) :=
        WithTop.coe_le_coe.mpr hgamma.le
      exact iff_of_true (hγ.trans h.1) (hγ.trans h.2)
  refine ⟨{
    iso := C.iso
    lengths := eq_and_lt_or_le_and_le_of_min_le (min_ulmLength_cap_le_of_oddData p hH hG D)
      (min_ulmLength_cap_le_of_oddData p hG hH C)
    ulm_below := C.ulm_below
    window := {
      hill_forward := ?_
      room_reverse := fun _ hbase hcap ↦ roomInvariant_le_of_reverse_odd p hG hH D hbase hcap }
    heights := hheights }⟩
  intro beta hbase hcap
  obtain ⟨d, rfl⟩ := exists_add_of_le hbase
  obtain ⟨k, rfl⟩ := lt_omega0.1 ((add_lt_add_iff_left _).1 hcap)
  have hcapLimit : Order.IsSuccLimit (ω * alpha + ω) :=
    Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  have hsuccCap := hcapLimit.succ_lt hcap
  exact ExactStageTransfer.hillInvariant_le_of_ulmInvariant_le p (G := H) (H := G)
    { A := tupleSubgroup b
      B := tupleSubgroup a
      hAfinite := tupleSubgroup_finite p hH.primary b
      hBfinite := tupleSubgroup_finite p hG.primary a
      e := C.iso.equiv
      hφ_at := hpres _ hcap
      hφ_succ := hpres _ hsuccCap
      hφ_succSucc := hpres _ (hcapLimit.succ_lt hsuccCap) }
    (ulmInvariant_block_le_of_BFRel p h)

private theorem two_mul_add_two_lt {alpha delta : Ordinal.{0}}
    (halpha : Order.IsSuccLimit alpha) (h : delta < alpha) : 2 * delta + 2 < alpha := by
  rw [← Ordinal.two_mul_eq_self_of_isSuccLimit halpha, ← Ordinal.mul_succ]
  exact mul_lt_mul_of_pos_left (halpha.succ_lt h) two_pos

/-- If one ambient Ulm length lies below the base of a nonzero limit
relation, a lower exact-even window already sees that endpoint and forces the
two lengths to be equal. -/
theorem ulmLength_eq_of_lt_limitBase
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b)
    (hshort : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) :
    (ulmLength p (G := G) hG : Ordinal.{0}) =
      (ulmLength p (G := H) hH : Ordinal.{0}) := by
  obtain ⟨delta, hdelta, r, hr, hlength⟩ := lt_mul_iff.mp hshort
  obtain ⟨E⟩ := even_necessity_of_BFRel p hG hH
    (BFRel_antitone p (two_mul_add_two_lt halpha hdelta).le a b h)
  exact (E.lengths.resolve_right fun hl ↦
    hl.1.not_gt (hlength.trans_lt ((add_lt_add_iff_left _).2 hr))).1

/-- A nonzero limit relation forces the exact Ulm-length dichotomy at its
limit base.  Symmetry supplies the same short-endpoint argument in the
opposite orientation. -/
theorem limit_lengths_of_BFRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b) :
    ((ulmLength p (G := G) hG : Ordinal.{0}) =
        (ulmLength p (G := H) hH : Ordinal.{0}) ∧
      (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha) ∨
    (ω * alpha ≤ (ulmLength p (G := G) hG : Ordinal.{0}) ∧
      ω * alpha ≤ (ulmLength p (G := H) hH : Ordinal.{0})) := by
  by_cases hGshort : (ulmLength p (G := G) hG : Ordinal.{0}) < ω * alpha
  · exact .inl ⟨ulmLength_eq_of_lt_limitBase p hG hH halpha h hGshort, hGshort⟩
  refine .inr ⟨le_of_not_gt hGshort, le_of_not_gt fun hHshort ↦ hGshort ?_⟩
  rwa [← ulmLength_eq_of_lt_limitBase p hH hG halpha
    (BFRel_symm_of_isSuccLimit p halpha a b h) hHshort]

/-- Every ordinary Ulm invariant below a nonzero limit base is seen in a
lower even block.  Limit symmetry gives the reverse comparison. -/
theorem ulmInvariant_eq_belowBase_of_BFRel_limit
    [Countable G] [Countable H]
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b) :
    ∀ beta : Ordinal.{0}, beta < ω * alpha →
      ulmInvariant p beta (G := H) = ulmInvariant p beta (G := G) := by
  intro beta hbeta
  obtain ⟨delta, hdelta, r, hr, rfl⟩ := lt_mul_iff.mp hbeta
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  have hrank := (two_mul_add_two_lt halpha hdelta).le
  exact le_antisymm (ulmInvariant_block_le_of_BFRel p (BFRel_antitone p hrank a b h))
    (ulmInvariant_block_le_of_BFRel p
      (BFRel_antitone p hrank b a (BFRel_symm_of_isSuccLimit p halpha a b h)))

omit [Fact p.Prime] in
/-- At a nonzero limit rank, one tuple isomorphism preserves the whole
filtration below `omega·alpha`.  The two directional floors come from the
same even boundary relation read in both orientations; uniqueness of the
tuple-induced map identifies them as inverse maps. -/
theorem exists_tupleIsoMap_heightPresBelow_limit
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b) :
    ∃ C : TupleIsoMap a b,
      IsHeightPresBelowOn p C.equiv.toAddMonoidHom (ω * alpha) := by
  have h2 := Ordinal.two_mul_eq_self_of_isSuccLimit halpha
  have hswap := BFRel_symm_of_isSuccLimit p halpha a b h
  obtain ⟨R, hR⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary p
    (by rwa [h2] : BFRel p (2 * alpha) n a b)
  obtain ⟨C, hC⟩ := exists_swappedTupleIsoMap_floorBelowBase_of_BFRel_evenBoundary p
    (by rwa [h2] : BFRel (G := H) (H := G) p (2 * alpha) n b a)
  refine ⟨C, fun gamma hgamma x ↦ ⟨hC gamma hgamma x, fun hx ↦ ?_⟩⟩
  simpa [TupleIsoMap.equiv_apply_eq R C.symm] using hR gamma hgamma (C.equiv x) hx

/-- The tuple map forced by a nonzero limit relation has exactly matching
marked heights below the limit base and sends the remaining elements above
that base in both directions. -/
theorem limit_heights_of_BFRel
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b) :
    ∃ C : TupleIsoMap a b, ∀ x : tupleSubgroup b,
      (ulmHeight p (x : H) = ulmHeight p (C.equiv x : G) ∧
        ulmHeight p (x : H) <
          ((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0})) ∨
      (((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (x : H) ∧
        ((ω * alpha : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          ulmHeight p (C.equiv x : G)) := by
  obtain ⟨C, hpres⟩ := exists_tupleIsoMap_heightPresBelow_limit p halpha h
  exact ⟨C, heightsMatchBelow_of_heightPresBelowOn p hG hH
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨alpha, rfl⟩) C hpres⟩

/-- **Nonzero-limit necessity.**  The limit relation supplies the four
fields of the algebraic package through lower exact-even blocks and the
limit-boundary filtration equivalence. -/
theorem limit_necessity_of_BFRel
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {alpha : Ordinal.{0}} (halpha : Order.IsSuccLimit alpha)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p alpha n a b) :
    AlgBFLimitCond p hG hH alpha a b := by
  obtain ⟨C, heights⟩ := limit_heights_of_BFRel p hG hH halpha h
  exact ⟨{
    iso := C
    lengths := limit_lengths_of_BFRel p hG hH halpha h
    ulm_below := ulmInvariant_eq_belowBase_of_BFRel_limit p halpha h
    heights := heights }⟩

/-- An enumeration of a finite group generates the whole group. -/
theorem tupleSubgroup_equivFin_symm_eq_top [Fintype H] :
    tupleSubgroup ((Fintype.equivFin H).symm : Fin (Fintype.card H) → H) = ⊤ :=
  top_unique fun x _ ↦ AddSubgroup.subset_closure ⟨Fintype.equivFin H x, by simp⟩

omit [Fact p.Prime] in
/-- A rank-one relation into a finite source contains a whole-source
height-nondecreasing embedding into the target.

The finite challenge is an enumeration of `H`.  Its atomic response is an
isomorphism from the subgroup generated by that enumeration (hence all of
`H`) onto a subgroup of `G`.  The returned marked tuple map is the restriction
of the same embedding, so the extension equation is part of the conclusion.
-/
theorem exists_finiteSource_embedding_of_BFRel_one
    [Fintype H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    ∃ (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
      (C : TupleIsoMap a b),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
        ∀ x : tupleSubgroup b,
          (f ⟨(x : H), trivial⟩ : G) = (C.equiv x : G) := by
  let enumH : Fin (Fintype.card H) → H := (Fintype.equivFin H).symm
  obtain ⟨c, ⟨C'⟩⟩ :=
    exists_finiteTuple_baseResponse_of_BFRel p (by norm_num) h enumH
  have htop_le : (⊤ : AddSubgroup H) ≤ tupleSubgroup (Fin.append b enumH) := fun x _ ↦
    AddSubgroup.subset_closure ⟨Fin.natAdd n (Fintype.equivFin H x), by simp [enumH]⟩
  let toTopH : H →+ (⊤ : AddSubgroup H) := (AddMonoidHom.id H).codRestrict ⊤ fun _ ↦ trivial
  let inclusion : (⊤ : AddSubgroup H) →+
      tupleSubgroup (Fin.append b enumH) :=
    AddSubgroup.inclusion htop_le
  let fAmbient : H →+ G :=
    (tupleSubgroup (Fin.append a c)).subtype.comp
      (C'.equiv.toAddMonoidHom.comp (inclusion.comp toTopH))
  have hfAmbient : Function.Injective fAmbient :=
    Subtype.val_injective.comp <| C'.equiv.injective.comp <|
      (AddSubgroup.inclusion_injective htop_le).comp fun _ _ ↦ congrArg Subtype.val
  let f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G) :=
    (fAmbient.comp (⊤ : AddSubgroup H).subtype).codRestrict
      (⊤ : AddSubgroup G) (fun _ ↦ trivial)
  let fMarked : tupleSubgroup b →+ G :=
    fAmbient.comp (tupleSubgroup b).subtype
  have hfMarked : Function.Injective fMarked := fun _ _ hxy ↦ Subtype.ext (hfAmbient hxy)
  have hgen : ∀ i : Fin n,
      fMarked ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ = a i := fun i ↦ by
    have hm := congrArg Subtype.val (C'.map_gen (i.castAdd (Fintype.card H)))
    simp at hm
    exact hm
  exact ⟨f, TupleIsoMap.ofInjectiveOnGenerators fMarked hfMarked hgen,
    fun _ _ hxy ↦ Subtype.ext <| hfAmbient <| by
      have h := congrArg Subtype.val hxy
      exact h,
    fun γ x hx ↦ map_ulmSubgroup_le p fAmbient γ ⟨(x : H), hx, rfl⟩,
    fun x ↦ (TupleIsoMap.ofInjectiveOnGenerators_apply fMarked hfMarked hgen x).symm⟩

omit [Fact p.Prime] in
/-- The whole-source embedding is available from every positive relation rank,
by monotonicity down to rank one. -/
theorem exists_finiteSource_embedding_of_BFRel
    [Fintype H]
    {α : Ordinal.{0}} (hα : 1 ≤ α)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p α n a b) :
    ∃ (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
      (C : TupleIsoMap a b),
      Function.Injective f ∧ IsHeightFloorOn p f ∧
        ∀ x : tupleSubgroup b,
          (f ⟨(x : H), trivial⟩ : G) = (C.equiv x : G) :=
  exists_finiteSource_embedding_of_BFRel_one p (BFRel_antitone p hα a b h)

omit [Fact p.Prime] in
/-- An injective whole-source height floor bounds the source Ulm length by the
target Ulm length. -/
theorem ulmLength_le_of_wholeSource_embedding
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    (f : (⊤ : AddSubgroup H) →+ (⊤ : AddSubgroup G))
    (hf : Function.Injective f) (hfloor : IsHeightFloorOn p f) :
    (ulmLength p (G := H) hH : Ordinal.{0}) ≤
      (ulmLength p (G := G) hG : Ordinal.{0}) := by
  apply csInf_le'
  refine le_bot_iff.mp fun x hx ↦ AddSubgroup.mem_bot.2 <| congrArg Subtype.val <|
    hf (a₁ := ⟨x, trivial⟩) (a₂ := 0) (Subtype.ext ?_)
  simpa [ulmLength.at_ulmLength (p := p) (hred := hG)] using
    hfloor (ulmLength p (G := G) hG) ⟨x, trivial⟩ hx

omit [Fact p.Prime] in
/-- A finite reduced primary group has Ulm length below `ω`. -/
theorem ulmLength_lt_omega_of_finite
    [Finite H] (hH : IsReducedPGroup p H) :
    (ulmLength p (G := H) hH : Ordinal.{0}) < ω := by
  obtain ⟨N, hN⟩ := FiniteEmbedding.exists_ulmSubgroup_nat_eq_bot p hH.primary
  have hlenN : (ulmLength p (G := H) hH : Ordinal.{0}) ≤ N := by
    unfold ulmLength
    exact csInf_le' hN
  exact hlenN.trans_lt (natCast_lt_omega0 N)

/-- **Finite rank-one room--kernel necessity.**

For finite ambient groups, the whole-source embedding extracted from the
rank-one relation satisfies the hypotheses of
`FiniteEmbedding.kernelRoomBudget_of_finite_embedding`.  Thus the marked tuple
map carried by the relation obeys the exact D-23 budget at every ordinal.
-/
theorem exists_kernelRoomBudget_of_finite_BFRel_one
    [Fintype G] [Fintype H]
    (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    ∃ (C : TupleIsoMap a b) (hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom),
      ∀ β : Ordinal.{0},
        Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
          (hfloor (Order.succ β)) (hfloor β) := by
  obtain ⟨f, C, hf, hffloor, hext⟩ :=
    exists_finiteSource_embedding_of_BFRel_one p h
  have hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom := fun γ x hx ↦ by
    simpa [← hext] using hffloor γ ⟨(x : H), trivial⟩ hx
  exact ⟨C, hfloor, FiniteEmbedding.kernelRoomBudget_of_finite_embedding p hH (tupleSubgroup b)
    (tupleSubgroup a) C.equiv.toAddMonoidHom C.equiv.surjective hfloor f hf hffloor hext⟩

/-- The finite room--kernel necessity conclusion at any positive relation
rank, obtained by monotonicity to rank one. -/
theorem exists_kernelRoomBudget_of_finite_BFRel
    [Fintype G] [Fintype H]
    (hH : IsReducedPGroup p H)
    {α : Ordinal.{0}} (hα : 1 ≤ α)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p α n a b) :
    ∃ (C : TupleIsoMap a b) (hfloor : IsHeightFloorOn p C.equiv.toAddMonoidHom),
      ∀ β : Ordinal.{0},
        Survival.KernelRoomBudgetAt p C.equiv.toAddMonoidHom β
          (hfloor (Order.succ β)) (hfloor β) :=
  exists_kernelRoomBudget_of_finite_BFRel_one p hH (BFRel_antitone p hα a b h)

/-- **The finite odd base case of ACM necessity.**

At parameter `0`, absolute invariants below the base are vacuous.  The
rank-one whole-source embedding gives the length inequality and directional
height floor, while finite height makes the cap `ω` inactive.  The exact
room--kernel clause is the preceding finite necessity theorem.
-/
theorem odd_zero_necessity_of_finite_BFRel_one
    [Fintype G] [Fintype H]
    (hG : IsReducedPGroup p G) (hH : IsReducedPGroup p H)
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel p 1 n a b) :
    AlgBFOddCond p hG hH 0 a b := by
  obtain ⟨f, -, hf, hffloor, -⟩ := exists_finiteSource_embedding_of_BFRel_one p h
  obtain ⟨C, hfloor, hbudget⟩ := exists_kernelRoomBudget_of_finite_BFRel_one p hH h
  exact ⟨{
    iso := C
    lengths := .inr ⟨by simp,
      min_le_of_left_le (ulmLength_le_of_wholeSource_embedding p hG hH f hf hffloor)⟩
    ulm_below := fun β hβ ↦ by simp at hβ
    heights := fun x ↦ .inr ⟨by simp, min_le_of_left_le
      (iSup₂_le fun γ hx ↦ coe_le_ulmHeight_of_mem p _ γ (hfloor γ x hx))⟩
    kernel_room := fun β _ _ ↦ hbudget β }⟩

end AlgBFNecessity
