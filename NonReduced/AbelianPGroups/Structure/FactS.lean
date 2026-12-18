/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Structure.FactF
import AbelianPGroups.Structure.Splitting
import AbelianPGroups.Invariants.Lemmas
import AbelianPGroups.Targets.Classical
import AbelianPGroups.Targets.Extension
import AbelianPGroups.Targets.TheoremC
import AbelianPGroups.ForMathlib.Ordinal

/-!
# Fact S, [M, Prop. 3.4], Lemma 4.2 ("lengths below `θ`"), and the socle clause of Theorem C

References: [BF, Section 6] ("Two facts", Fact S), [BF, Lemma 4.2];
[Sc, Theorem 8.1] (the sentence between the clauses and the parts); [M, Prop. 3.4] (from
Zippin (b)).

The classical theorems enter as explicit hypotheses, never as axioms: `hZ : Targets.ZippinB p`
(Zippin (b)) and `hU : Targets.Ulm p` (Ulm's theorem).

## Main results
* The splitting helpers `exists_isCompl_divisiblePart`, `nonempty_quotient_addEquiv_of_isCompl`
  (`G / D ≃+ R`), `nonempty_prod_addEquiv_of_isCompl` (`D × R ≃+ G`),
  `divisibleRank_divisiblePart` are in `Structure/Splitting.lean`.
* `Ordinal.add_omega0_le_omega0_mul` (`β < ω·α → β + ω ≤ ω·α`) is in `ForMathlib/Ordinal.lean`.
* `socleDim_le_aleph0`, `reducedLength_le_of_ulmDim_eq_zero` (Zippin-free: `λ` is the least
  ordinal above every nonzero Ulm invariant).
* `ulmDim_ne_zero_of_reducedLength_eq_add_one`: the top Ulm invariant of a successor length is
  nonzero.
* `socleDim_eq_zero_iff_of_isReduced`: in a reduced group `P_β = 0` iff `λ ≤ β`.
* `socleDim_eq_of_ulmDim_eq_off`: equal socles at every level from Ulm invariants equal off one
  window point.
* The divisible part `D` as a group:
  `ulmSubgroup_divisiblePart_eq_top`, `socle_divisiblePart`, `socleDim_divisiblePart`
  (`dim P^D_β = d`), `ulmDim_divisiblePart` (`u_D = 0`); `divisibleRank_le_socleDim`
  (`d ≤ dim P_β`), `room_of_divisibleRank` (`d = ℵ₀` gives `Room(G, ζ)` for every `ζ`).
* `socleDim_eq_aleph0_of_isReduced` ([M, Prop. 3.4]), `socleDim_eq_aleph0_of_add_omega0_le` (the
  non-reduced form, through (F)); target `infiniteRoom : Targets.InfiniteRoom p` (from `ZippinB`).
* `divisibleRank_lt_aleph0_of_socleDim_lt`, `reducedLength_lt_of_socleDim_lt`; target
  `factS : Targets.FactS p` (from `ZippinB`).
* `reducedLength_lt_of_ulmDim_eq`, `reducedLength_eq_and_nonempty_addEquiv` (the content of
  Lemma 4.2 for given complements); target `lemmaShort : Targets.LemmaShort p` (from `ZippinB`,
  `Ulm`).
* target `TheoremC.socleClause_iff : TheoremC.SocleClause_iff p` (from `ZippinB`, `Ulm`).
* `nonempty_addEquiv_of_ulmDim_eq` (from `Ulm`): same Ulm invariants and same divisible rank give
  an isomorphism, for groups that are not reduced.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups

variable {p : ℕ}

/-! ### Socle dimensions of countable groups, and the length from the Ulm invariants -/

section Socle

variable {G : Type u} [AddCommGroup G]

/-- In a countable group every `dim P_β` is at most `ℵ₀`. -/
theorem socleDim_le_aleph0 [Countable G] (β : Ordinal.{u}) : socleDim p G β ≤ ℵ₀ :=
  fpDim_le_aleph0 _ _

/-- **The length from the Ulm invariants** (Zippin-free): if every Ulm invariant `u_G(γ)` with
`β ≤ γ < λ_G` vanishes, then `λ_G ≤ β`. So `λ_G` is the least ordinal above every nonzero Ulm
invariant ([BF], proof of Corollary 1.2(i)). Proof: `P_β = P_{λ}` by induction
(successors by `u = 0`, limits by intersection); on a reduced complement `R`, `P^R_λ = 0`, so
`R_β ∩ R[p] = 0`, so `R_β = 0`, so `G_β = D`. -/
theorem reducedLength_le_of_ulmDim_eq_zero [Fact p.Prime] [IsPPrimary p G] {β : Ordinal.{u}}
    (h : ∀ γ, β ≤ γ → γ < reducedLength p G → ulmDim p G γ = 0) : reducedLength p G ≤ β := by
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hlen := reducedLength_eq_of_isCompl hR
  have hred : IsReduced p R := isReduced_of_disjoint hR.disjoint
  by_contra! hlt
  -- `P^R_β ≤ P^R_γ` for `β ≤ γ ≤ λ`.
  have key : ∀ γ : Ordinal.{u}, β ≤ γ → γ ≤ reducedLength p G → socle p R β ≤ socle p R γ := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hβγ hγl
      rcases hβγ.eq_or_lt with rfl | hβγ'
      · exact le_rfl
      rcases zero_or_succ_or_isSuccLimit γ with rfl | ⟨δ, rfl⟩ | hlim
      · exact absurd hβγ' not_lt_zero
      · rw [Order.succ_eq_add_one] at hβγ' hγl ih ⊢
        have hδ : δ < δ + 1 := Order.lt_add_one_iff.2 le_rfl
        have hβδ : β ≤ δ := Order.lt_add_one_iff.1 hβγ'
        have hδl : δ < reducedLength p G := lt_of_lt_of_le hδ hγl
        have hu : ulmDim p R δ = 0 := (ulmDim_eq_of_isCompl hR δ).symm.trans (h δ hβδ hδl)
        exact (ih δ hδ hβδ hδl.le).trans (ulmDim_eq_zero_iff.1 hu)
      · intro x hx
        rw [mem_socle] at hx ⊢
        refine ⟨(mem_ulmSubgroup_of_isSuccLimit hlim).2 fun δ hδ => ?_, hx.2⟩
        rcases lt_or_ge δ β with hδβ | hβδ
        · exact ulmSubgroup_le_of_le hδβ.le hx.1
        · exact socle_le_ulmSubgroup δ (ih δ hδ hβδ (hδ.le.trans hγl) (mem_socle.2 hx))
  have h1 := key (reducedLength p G) hlt.le le_rfl
  rw [← hlen, socle_of_reducedLength_le le_rfl, hred, bot_inf_eq] at h1
  have h2 : ulmSubgroup p R β = ⊥ := eq_bot_iff.2 fun x hx =>
    (AddSubgroup.mem_bot).2 (eq_zero_of_mem_of_forall_nsmul_eq_zero (p := p)
      (K := ulmSubgroup p R β)
      (fun y hy hpy => (AddSubgroup.mem_bot).1 (h1 (mem_socle.2 ⟨hy, hpy⟩))) hx)
  have h3 : reducedLength p R ≤ β := by
    rw [← ulmSubgroup_eq_divisiblePart_iff, hred, h2]
  exact hlt.not_ge (hlen ▸ h3)

/-- If `λ_G = δ + 1` then `u_G(δ) ≠ 0`. -/
theorem ulmDim_ne_zero_of_reducedLength_eq_add_one [Fact p.Prime] [IsPPrimary p G]
    {δ : Ordinal.{u}} (h : reducedLength p G = δ + 1) : ulmDim p G δ ≠ 0 := by
  intro h0
  have hle := reducedLength_le_of_ulmDim_eq_zero (p := p) (G := G) (β := δ) fun γ' h1 h2 => by
    rwa [le_antisymm (Order.lt_add_one_iff.1 (h ▸ h2)) h1]
  exact (Order.lt_add_one_iff.2 le_rfl).not_ge (h ▸ hle)

/-- In a reduced `p`-group, `P_β = 0` iff `β ≥ λ_G`. -/
theorem socleDim_eq_zero_iff_of_isReduced [Fact p.Prime] [IsPPrimary p G] (h : IsReduced p G)
    {β : Ordinal.{u}} : socleDim p G β = 0 ↔ reducedLength p G ≤ β := by
  refine ⟨fun hs => reducedLength_le_of_ulmDim_eq_zero fun γ hβγ _ => ?_, fun hle => ?_⟩
  · have hbot : socle p G γ = ⊥ :=
      le_bot_iff.1 ((socle_antitone hβγ).trans (socleDim_eq_zero_iff.1 hs).le)
    rw [ulmDim_eq_zero_iff, hbot]
    exact bot_le
  · rw [socleDim_of_reducedLength_le hle, divisibleRank_eq_zero_of_isReduced h]

/-- Socle dimensions of two countable groups agree at every level `β` when their Ulm invariants
agree off the point `ω·γ + j`, both have an infinite Ulm invariant at `ω·γ + k` with `j < k`, and
their socles agree from `ω·γ + n` on. -/
theorem socleDim_eq_of_ulmDim_eq_off [Fact p.Prime] {X Y : Type u} [AddCommGroup X]
    [AddCommGroup Y] [Countable X] [Countable Y] {γ : Ordinal.{u}} {j k n : ℕ} (hjk : j < k)
    (hu : ∀ β, β ≠ ω * γ + (j : ℕ) → ulmDim p X β = ulmDim p Y β)
    (hkX : ℵ₀ ≤ ulmDim p X (ω * γ + (k : ℕ))) (hkY : ℵ₀ ≤ ulmDim p Y (ω * γ + (k : ℕ)))
    (htop : ∀ β, ω * γ + (n : ℕ) ≤ β → socleDim p X β = socleDim p Y β) (β : Ordinal.{u}) :
    socleDim p X β = socleDim p Y β := by
  have hjk' : ω * γ + (j : ℕ) < ω * γ + (k : ℕ) :=
    (add_lt_add_iff_left (ω * γ)).2 (Nat.cast_lt.2 hjk)
  rcases le_or_gt β (ω * γ + (k : ℕ)) with hβ | hβ
  · have hinf : ∀ (Z : Type u) [AddCommGroup Z] [Countable Z],
        ℵ₀ ≤ ulmDim p Z (ω * γ + (k : ℕ)) → socleDim p Z β = ℵ₀ := fun Z _ _ hZ =>
      le_antisymm (socleDim_le_aleph0 β)
        (hZ.trans ((ulmDim_le_socleDim _).trans (socleDim_antitone hβ)))
    rw [hinf X hkX, hinf Y hkY]
  · rw [socleDim_eq_sum_add (G := X) β n, socleDim_eq_sum_add (G := Y) β n]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => hu _ (hjk'.trans (hβ.trans_le le_self_add)).ne'
    · exact htop _ (add_le_add (le_self_add.trans hβ.le) le_rfl)

end Socle

/-! ### The divisible part as a group -/

section DivisiblePart

variable {G : Type u} [AddCommGroup G]

/-- The divisible part, as a group, is its own divisible part. -/
theorem ulmSubgroup_divisiblePart_eq_top (β : Ordinal.{u}) :
    ulmSubgroup p (divisiblePart p G) β = ⊤ :=
  top_le_iff.1 (divisiblePart_divisiblePart (p := p) (G := G) ▸ divisiblePart_le_ulmSubgroup β)

theorem socle_divisiblePart (β : Ordinal.{u}) :
    socle p (divisiblePart p G) β = AddSubgroup.torsionBy (divisiblePart p G) (p : ℤ) := by
  rw [socle, ulmSubgroup_divisiblePart_eq_top, top_inf_eq]

/-- A divisible group has `dim P_β = d` at every `β`. -/
theorem socleDim_divisiblePart (β : Ordinal.{u}) :
    socleDim p (divisiblePart p G) β = divisibleRank p G := by
  rw [← divisibleRank_divisiblePart (p := p) (G := G), socleDim, socle_divisiblePart,
    divisibleRank, divisiblePart_divisiblePart, top_inf_eq]

variable [Fact p.Prime]

/-- A divisible group has no Ulm invariants. -/
theorem ulmDim_divisiblePart (β : Ordinal.{u}) : ulmDim p (divisiblePart p G) β = 0 := by
  rw [ulmDim, socle_divisiblePart, socle_divisiblePart]
  exact fpDim_of_le le_rfl

/-- `d ≤ dim P_β` at every `β`: `D[p] ⊆ P_β`. -/
theorem divisibleRank_le_socleDim (β : Ordinal.{u}) : divisibleRank p G ≤ socleDim p G β := by
  refine fpDim_mono_left ⊥ ?_ (mulP_socle_le β ⊥)
  exact inf_le_inf_right _ (divisiblePart_le_ulmSubgroup β)

/-- With `d = ℵ₀` (and `G` countable) every socle has dimension `ℵ₀`. -/
theorem room_of_divisibleRank [Countable G] (hd : ℵ₀ ≤ divisibleRank p G) (ζ : Ordinal.{u}) :
    Room p G ζ :=
  fun β _ => le_antisymm (socleDim_le_aleph0 β) (hd.trans (divisibleRank_le_socleDim β))

end DivisiblePart

/-! ### [M, Prop. 3.4] and Fact S -/

section FactS

variable [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- **[M, Prop. 3.4]** (from Zippin (b)): in a countable reduced `p`-group, `β + ω ≤ λ_G` gives
`dim P_β = ℵ₀`. -/
theorem socleDim_eq_aleph0_of_isReduced (hZ : Targets.ZippinB.{u} p) [IsPPrimary p G]
    [Countable G] (hG : IsReduced p G) {β : Ordinal.{u}} (hβ : β + ω ≤ reducedLength p G) :
    socleDim p G β = ℵ₀ :=
  le_antisymm (socleDim_le_aleph0 β) (aleph0_le_socleDim_of_infinite (hZ hG β hβ))

/-- **Target `InfiniteRoom`** ([M, Prop. 3.4]), from Zippin (b). -/
theorem infiniteRoom (hZ : Targets.ZippinB.{u} p) : Targets.InfiniteRoom.{u} p :=
  fun _ _ _ _ hG _ hβ => socleDim_eq_aleph0_of_isReduced hZ hG hβ

/-- [M, Prop. 3.4] without reducedness, through (F): in a countable `p`-group,
`β + ω ≤ λ_G` gives `dim P_β = ℵ₀` (whatever `d_G` is). -/
theorem socleDim_eq_aleph0_of_add_omega0_le (hZ : Targets.ZippinB.{u} p) [IsPPrimary p G]
    [Countable G] {β : Ordinal.{u}} (hβ : β + ω ≤ reducedLength p G) :
    socleDim p G β = ℵ₀ := by
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  have hRβ : socleDim p R β = ℵ₀ := socleDim_eq_aleph0_of_isReduced hZ
    (isReduced_of_disjoint hR.disjoint) (by rwa [reducedLength_eq_of_isCompl hR])
  refine le_antisymm (socleDim_le_aleph0 β) ?_
  rw [socleDim_eq_add_of_isCompl hR β, hRβ]
  exact le_add_self

/-- Fact S, first half: a finite `dim P_β` forces a finite divisible rank (no countability). -/
theorem divisibleRank_lt_aleph0_of_socleDim_lt [IsPPrimary p G] {β : Ordinal.{u}}
    (h : socleDim p G β < ℵ₀) : divisibleRank p G < ℵ₀ := by
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := G)
  rw [socleDim_eq_add_of_isCompl hR β] at h
  exact (add_lt_aleph0_iff.1 h).1

/-- Fact S, second half: a finite `dim P_β` forces `λ_G < β + ω` (Zippin (b)). -/
theorem reducedLength_lt_of_socleDim_lt (hZ : Targets.ZippinB.{u} p) [IsPPrimary p G]
    [Countable G] {β : Ordinal.{u}} (h : socleDim p G β < ℵ₀) : reducedLength p G < β + ω :=
  lt_of_not_ge fun hle => h.ne (socleDim_eq_aleph0_of_add_omega0_le hZ hle)

/-- **Target `FactS`** ([BF, Section 6]), from Zippin (b). -/
theorem factS (hZ : Targets.ZippinB.{u} p) : Targets.FactS.{u} p :=
  fun _ _ _ _ _ h =>
    ⟨divisibleRank_lt_aleph0_of_socleDim_lt h, reducedLength_lt_of_socleDim_lt hZ h⟩

end FactS

/-! ### Lemma 4.2: lengths below `θ` -/

section LemmaShort

variable [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Lemma 4.2, first half, one direction** (Zippin (b)): if `u_A = u_B` below `θ = ω·α` and
`λ_B < θ`, then `λ_A < θ`. If `λ_A ≥ θ`, Zippin (b) on a reduced complement of `D_A` at
`λ_B` (`λ_B + ω ≤ θ ≤ λ_A`) gives `u_A(λ_B + j) ≠ 0` for some `j`, where `u_B = 0`. -/
theorem reducedLength_lt_of_ulmDim_eq (hZ : Targets.ZippinB.{u} p) [IsPPrimary p A]
    [Countable A] {θ : Ordinal.{u}} (hθ : ∃ α : Ordinal.{u}, θ = ω * α)
    (hc : ∀ β < θ, ulmDim p A β = ulmDim p B β) (hB : reducedLength p B < θ) :
    reducedLength p A < θ := by
  obtain ⟨α, rfl⟩ := hθ
  by_contra! hA
  obtain ⟨R, hR⟩ := exists_isCompl_divisiblePart (p := p) (G := A)
  have hω := Ordinal.add_omega0_le_omega0_mul hB
  have hinf := hZ (isReduced_of_disjoint (p := p) hR.disjoint) (reducedLength p B)
    (by rw [reducedLength_eq_of_isCompl hR]; exact hω.trans hA)
  obtain ⟨j, hj⟩ := hinf.nonempty
  apply hj
  have hjθ : reducedLength p B + j < ω * α :=
    lt_of_lt_of_le ((add_lt_add_iff_left _).2 (natCast_lt_omega0 j)) hω
  rw [← ulmDim_eq_of_isCompl hR, hc _ hjθ]
  exact ulmDim_of_reducedLength_le le_self_add

/-- **Lemma 4.2, second half, for given complements** (Zippin (b), Ulm): if `u_A = u_B` below
`θ = ω·α` and `λ_B < θ`, then `λ_A = λ_B` and any complements `R_A`, `R_B` of the divisible
parts are isomorphic. -/
theorem reducedLength_eq_and_nonempty_addEquiv (hZ : Targets.ZippinB.{u} p)
    (hU : Targets.Ulm.{u} p) [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]
    {θ : Ordinal.{u}} (hθ : ∃ α : Ordinal.{u}, θ = ω * α)
    (hc : ∀ β < θ, ulmDim p A β = ulmDim p B β) (hB : reducedLength p B < θ)
    {RA : AddSubgroup A} {RB : AddSubgroup B} (hRA : IsCompl (divisiblePart p A) RA)
    (hRB : IsCompl (divisiblePart p B) RB) :
    reducedLength p A = reducedLength p B ∧ Nonempty (RA ≃+ RB) := by
  have hA := reducedLength_lt_of_ulmDim_eq hZ hθ hc hB
  have hle : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [IsPPrimary p X],
      (∀ β < θ, ulmDim p X β = ulmDim p Y β) → reducedLength p X < θ →
      reducedLength p Y < θ → reducedLength p X ≤ reducedLength p Y := by
    intro X Y _ _ _ hXY hX hY
    refine reducedLength_le_of_ulmDim_eq_zero fun γ hγ hγX => ?_
    rw [hXY γ (hγX.trans hX)]
    exact ulmDim_of_reducedLength_le hγ
  have heq : reducedLength p A = reducedLength p B :=
    le_antisymm (hle hc hA hB) (hle (fun β hβ => (hc β hβ).symm) hB hA)
  refine ⟨heq, ?_⟩
  have hlenA := reducedLength_eq_of_isCompl hRA
  have hlenB := reducedLength_eq_of_isCompl hRB
  refine (hU (isReduced_of_disjoint hRA.disjoint) (isReduced_of_disjoint hRB.disjoint)).2
    fun β => ?_
  rw [← ulmDim_eq_of_isCompl hRA, ← ulmDim_eq_of_isCompl hRB]
  rcases lt_or_ge β (reducedLength p A) with hβ | hβ
  · exact hc β (hβ.trans hA)
  · rw [ulmDim_of_reducedLength_le hβ, ulmDim_of_reducedLength_le (heq ▸ hβ)]

/-- **Target `LemmaShort`** ([BF, Lemma 4.2]), from Zippin (b) and Ulm. -/
theorem lemmaShort (hZ : Targets.ZippinB.{u} p) (hU : Targets.Ulm.{u} p) :
    Targets.LemmaShort.{u} p := by
  intro A B _ _ _ _ _ _ α _ hc
  have hθ : ∃ α' : Ordinal.{u}, ω * α = ω * α' := ⟨α, rfl⟩
  have hc' : ∀ β < ω * α, ulmDim p A β = ulmDim p B β := fun β hβ => (hc β hβ).symm
  refine ⟨⟨fun hA => reducedLength_lt_of_ulmDim_eq hZ hθ hc hA,
    fun hB => reducedLength_lt_of_ulmDim_eq hZ hθ hc' hB⟩, fun hB => ?_⟩
  obtain ⟨RA, hRA⟩ := exists_isCompl_divisiblePart (p := p) (G := A)
  obtain ⟨RB, hRB⟩ := exists_isCompl_divisiblePart (p := p) (G := B)
  obtain ⟨heq, ⟨e⟩⟩ := reducedLength_eq_and_nonempty_addEquiv hZ hU hθ hc' hB hRA hRB
  obtain ⟨eA⟩ := nonempty_quotient_addEquiv_of_isCompl hRA
  obtain ⟨eB⟩ := nonempty_quotient_addEquiv_of_isCompl hRB
  exact ⟨heq, ⟨eA.trans (e.trans eB.symm)⟩⟩

end LemmaShort

/-! ### The socle clause of Theorem C -/

section SocleClause

variable [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **Target `TheoremC.SocleClause_iff`** ([Sc, Theorem 8.1]): given (a)
(`u_A = u_B` below `θ`), clause (c) (`dim P^A_β = dim P^B_β` below `θ`) is equivalent to
"`λ_B < θ → d_A = d_B`". From Zippin (b) and Ulm. -/
theorem TheoremC.socleClause_iff (hZ : Targets.ZippinB.{u} p) (hU : Targets.Ulm.{u} p) :
    TheoremC.SocleClause_iff.{u} p := by
  intro A B _ _ _ _ _ _ α _ hc
  have hθ : ∃ α' : Ordinal.{u}, ω * α = ω * α' := ⟨α, rfl⟩
  have hc' : ∀ β < ω * α, ulmDim p B β = ulmDim p A β := fun β hβ => (hc β hβ).symm
  constructor
  · intro hs hB
    have hA := reducedLength_lt_of_ulmDim_eq hZ hθ hc hB
    have hmax : max (reducedLength p A) (reducedLength p B) < ω * α := max_lt hA hB
    have := hs _ hmax
    rwa [socleDim_of_reducedLength_le (le_max_left _ _),
      socleDim_of_reducedLength_le (le_max_right _ _)] at this
  · intro hd β hβ
    by_cases hB : reducedLength p B < ω * α
    · obtain ⟨RA, hRA⟩ := exists_isCompl_divisiblePart (p := p) (G := A)
      obtain ⟨RB, hRB⟩ := exists_isCompl_divisiblePart (p := p) (G := B)
      obtain ⟨-, ⟨e⟩⟩ := reducedLength_eq_and_nonempty_addEquiv hZ hU hθ hc hB hRA hRB
      rw [socleDim_eq_add_of_isCompl hRA β, socleDim_eq_add_of_isCompl hRB β, hd hB,
        socleDim_map_equiv e]
    · have hA : ¬ reducedLength p A < ω * α := fun hA =>
        hB (reducedLength_lt_of_ulmDim_eq hZ hθ hc' hA)
      rw [not_lt] at hA hB
      have hω := Ordinal.add_omega0_le_omega0_mul hβ
      rw [socleDim_eq_aleph0_of_add_omega0_le hZ (hω.trans hA),
        socleDim_eq_aleph0_of_add_omega0_le hZ (hω.trans hB)]

end SocleClause

/-! ### Ulm's theorem without "reduced" -/

section Ulm

variable [Fact p.Prime]

/-- **Ulm's theorem for groups that are not reduced** ([Sc, Lemma 2.1] and
Steps 4–5 of the proof of Theorem 3.3): two
countable abelian `p`-groups with the same Ulm invariants and the same divisible rank are
isomorphic. From the reduced theorem `hU` on complements of the divisible parts (Fact (F),
[Sc, Lemma 2.2], moves the Ulm invariants to the complements) and the
classification of divisible groups. -/
theorem nonempty_addEquiv_of_ulmDim_eq (hU : Targets.Ulm.{u} p) {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] [IsPPrimary p A] [IsPPrimary p B] [Countable A] [Countable B]
    (hu : ∀ β, ulmDim p A β = ulmDim p B β) (hd : divisibleRank p A = divisibleRank p B) :
    Nonempty (A ≃+ B) := by
  obtain ⟨RA, hRA⟩ := exists_isCompl_divisiblePart (p := p) (G := A)
  obtain ⟨RB, hRB⟩ := exists_isCompl_divisiblePart (p := p) (G := B)
  obtain ⟨eR⟩ := (hU (isReduced_of_disjoint hRA.disjoint) (isReduced_of_disjoint hRB.disjoint)).2
    fun β => by rw [← ulmDim_eq_of_isCompl hRA, ← ulmDim_eq_of_isCompl hRB, hu]
  obtain ⟨eD⟩ := nonempty_addEquiv_of_divisibleRank_eq (p := p) (G := divisiblePart p A)
    (H := divisiblePart p B) divisiblePart_divisiblePart divisiblePart_divisiblePart
    (by rw [divisibleRank_divisiblePart, divisibleRank_divisiblePart, hd])
  obtain ⟨eA⟩ := nonempty_prod_addEquiv_of_isCompl hRA
  obtain ⟨eB⟩ := nonempty_prod_addEquiv_of_isCompl hRB
  exact ⟨eA.symm.trans ((AddEquiv.prodCongr eD eR).trans eB)⟩

end Ulm

end AbelianPGroups
