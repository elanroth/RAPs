/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Assembly.Main
import AbelianPGroups.Scott.Bridge
import AbelianPGroups.Invariants.InducedMapLemmas
import AbelianPGroups.Characterization.Socle
import InfinitaryLogic.MontalbanProof
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Orbits of elements of order `p` that are not `Σ_{2δ+1}`-definable

`G` is a countable abelian `p`-group (not assumed
reduced); heights are Ulm heights in `G`; `P_β = G_β[p]` is the socle at level `β`.

* **Lower bound.** Let `a` have order `p` and height `ω·δ + k` (`δ < ω₁`, `k < ω`), and
  suppose `dim P_{ω·δ+k+1} = ℵ₀`. Then the automorphism orbit of `a` is not definable by a
  `Σ_{2δ+1}` formula of `L_{ω₁ω}` in the language `{0, -, +}`.
* **No `Π_{2δ+2}` Scott sentence.** Under the same hypotheses `G` has no `Π_{2δ+2}` Scott
  sentence (Montalbán's theorem at `η = 2δ + 1`, `Montalban.hasScottSentence_pi_succ_iff`).

Proof of the lower bound: pick `b` of order `p` with `h(a) < h(b)` and every `P_{β'}` infinite
for `h(a) < β' ≤ h(b)` inside the window `[ω·δ, ω·δ + ω)`. Theorem W, part 1, at `α = δ`
(`TheoremW.oddSufficiency`) gives `(G, b) ≤_{2δ+1} (G, a)`: (a) both have order `p`; (b*), (c)
same group; (e) `h(b) ≥ h(a) ≥ ω·δ`; (d) the jump space of `⟨a⟩` is `0`, and the rooms agree
except at `β' ∈ (h(a), h(b)]`, where `P_{β'}` is infinite. Transfer (`BF.piTypeLE`) moves a
`Σ_{2δ+1}` formula true of `a` to `b`; if it defined the orbit of `a`, an automorphism would carry
`a` to `b`, against `h(b) ≠ h(a)`.

## Main results
* `bfRel_odd_of_order_p`: the general back-and-forth step for two elements of order `p`.
* `exists_witness_above`: the choice of `b`.
* `not_orbitDefinable_of_socle_above` (lower bound).
* `not_hasScottSentence_pi_of_socle_above` (no `Π_{2δ+2}` Scott sentence).
-/

universe u

open Ordinal Cardinal
open FirstOrder FirstOrder.Language

namespace AbelianPGroups.Applications.T06

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

/-! ### One-element tuples -/

omit hp in
/-- A one-element tuple combines to a multiple. -/
theorem tupleComb_one (x : G) (c : Fin 1 → ℤ) : tupleComb ![x] c = c 0 • x := by
  rw [tupleComb_apply, Fin.sum_univ_one, Matrix.cons_val_zero]

/-- For `x` of order dividing `p`, `c • x = 0` iff `p ∣ c`, as soon as `x ≠ 0`. -/
theorem zsmul_eq_zero_iff_of_order_p {x : G} (hx : x ≠ 0) (hpx : p • x = 0) (c : ℤ) :
    c • x = 0 ↔ (p : ℤ) ∣ c := by
  have ho : addOrderOf x = p := addOrderOf_eq_prime hpx hx
  rw [← ho, addOrderOf_dvd_iff_zsmul_eq_zero]

/-- A multiple of an element of order `p` that is not divisible by `p` has the same height. -/
theorem ulmHeight_zsmul_of_not_dvd {x : G} (hpx : p • x = 0) {c : ℤ} (hc : ¬(p : ℤ) ∣ c) :
    ulmHeight p G (c • x) = ulmHeight p G x := by
  refine le_antisymm ?_ (ulmHeight_le_ulmHeight_zsmul c x)
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp.out).irreducible
  obtain ⟨u', v, huv⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hc
  have hx : v • (c • x) = x := by
    simpa [add_smul, mul_smul, natCast_zsmul, hpx] using congrArg (· • x) huv
  exact (ulmHeight_le_ulmHeight_zsmul v (c • x)).trans_eq (congrArg _ hx)

/-- For `x ≠ 0` of order `p`, `h(c • x)` is `∞` when `p ∣ c` and `h(x)` otherwise. -/
private theorem ulmHeight_zsmul_of_order_p {x : G} (hx : x ≠ 0) (hpx : p • x = 0) (c : ℤ) :
    ulmHeight p G (c • x) = if (p : ℤ) ∣ c then ⊤ else ulmHeight p G x := by
  split_ifs with hc
  · rw [(zsmul_eq_zero_iff_of_order_p hx hpx c).2 hc, ulmHeight_zero]
  · exact ulmHeight_zsmul_of_not_dvd hpx hc

omit hp in
/-- For `x` of order dividing `p`, the jump space of `⟨x⟩` is `0` at every level (`p⟨x⟩ = 0`). -/
theorem jumpNum_tupleSpan_one {x : G} (hpx : p • x = 0) (β : Ordinal.{u}) :
    jumpNum p (tupleSpan ![x]) β = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hy, -⟩
  obtain ⟨z, hz, rfl⟩ := mem_mulP.1 hy
  obtain ⟨d, rfl⟩ := mem_tupleSpan.1 hz
  rw [tupleComb_one, smul_comm, hpx, smul_zero]
  exact AddSubgroup.zero_mem _

/-! ### The back-and-forth step -/

variable [IsPPrimary p G] [Countable G]

/-- **Two elements of order `p`, one above the other.** Let `a`, `b` be
nonzero of order `p` in a countable `p`-group `G`, let `α < ω₁` and `θ = ω·α`. If
`θ ≤ h(a) ≤ h(b)`, and `dim P_{β'} = ℵ₀` for every `β'` of the window `[θ, θ + ω)` with
`h(a) < β' ≤ h(b)`, then `(G, b) ≤_{2α+1} (G, a)` (challenges at `a`, answers at `b`). -/
theorem bfRel_odd_of_order_p {α : Ordinal.{u}} (hα : α < ω₁) {a b : G} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hpa : p • a = 0) (hpb : p • b = 0)
    (hθ : ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p G a)
    (hab : ulmHeight p G a ≤ ulmHeight p G b)
    (hroom : ∀ β' : Ordinal.{u}, ω * α ≤ β' → β' < ω * α + ω →
      ulmHeight p G a < β' → (β' : WithTop Ordinal.{u}) ≤ ulmHeight p G b →
        socleDim p G β' = ℵ₀) :
    BFRel (2 * α + 1) ![b] ![a] := by
  have hq : QFEquiv ![b] ![a] := fun c => by
    rw [tupleComb_one, tupleComb_one, zsmul_eq_zero_iff_of_order_p hb0 hpb,
      zsmul_eq_zero_iff_of_order_p ha0 hpa]
  refine TheoremW.oddSufficiency p α hα ![b] ![a]
    { a_iso := hq
      c_ulm := fun _ _ => rfl
      d_room := fun β' hθβ hβ => ?_
      e_height := fun c => ?_
      bstar_socle := fun _ _ => rfl }
  · -- (d): the kernel vanishes, and the rooms agree except where the socle is infinite
    have hker : tupleJumpKerDim p ![b] ![a] β' = 0 := by
      refine nonpos_iff_eq_zero.1 ((tupleJumpKerDim_le_jumpDim _ _ β').trans ?_)
      rw [jumpDim, jumpNum_tupleSpan_one hpa]
      exact (fpDim_of_le bot_le).le
    rw [hker, add_zero]
    by_cases hmid : ulmHeight p G a < β' ∧ (β' : WithTop Ordinal.{u}) ≤ ulmHeight p G b
    · have hs := hroom β' hθβ hβ hmid.1 hmid.2
      rw [ReducedChain.roomDim_tupleSpan_eq_aleph0 ![b] hs]
      exact (roomDim_le_socleDim _ β').trans hs.le
    · refine (roomDim_eq_of_socleDim_eq hq (fun c => ?_) rfl).le
      rw [tupleComb_one, tupleComb_one, ← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff,
        ulmHeight_zsmul_of_order_p ha0 hpa, ulmHeight_zsmul_of_order_p hb0 hpb]
      split_ifs
      · rfl
      rw [not_and_or, not_lt, not_le] at hmid
      rcases hmid with h | h
      · exact iff_of_true h (h.trans hab)
      · exact iff_of_false (fun h' => (not_le.2 h) (h'.trans hab)) (not_le.2 h)
  · -- (e): `h(c • b) ≥ h(c • a) ≥ θ`
    right
    rw [tupleComb_one, tupleComb_one, ulmHeight_zsmul_of_order_p ha0 hpa,
      ulmHeight_zsmul_of_order_p hb0 hpb]
    split_ifs
    · exact ⟨le_top, le_top⟩
    · exact ⟨hθ, (min_le_left _ _).trans hab⟩

/-! ### Choosing the element above -/

omit [IsPPrimary p G] [Countable G] in
/-- **The choice of `b`.** Let `a` have height `ω·δ + k` and suppose
`dim P_{ω·δ+k+1} = ℵ₀`. Then there is a nonzero `b` of order `p` with `h(a) < h(b)` such that
`dim P_{β'} = ℵ₀` for every `β'` of the window `[ω·δ, ω·δ + ω)` with `h(a) < β' ≤ h(b)`.
If every `P_{ω·δ+m}` with `m > k` is infinite, `b` is any nonzero element of `P_{ω·δ+k+1}`;
otherwise, with `m₀ > k` least such that `P_{ω·δ+m₀}` is finite (so `m₀ ≥ k + 2`), `b` is an
element of `P_{ω·δ+m₀-1} \ P_{ω·δ+m₀}`, of height exactly `ω·δ + m₀ - 1`. -/
theorem exists_witness_above {δ : Ordinal.{u}} {k : ℕ} {a : G}
    (hh : ulmHeight p G a = ((ω * δ + k : Ordinal.{u}) : WithTop Ordinal.{u}))
    (hP : socleDim p G (ω * δ + k + 1) = ℵ₀) :
    ∃ b : G, b ≠ 0 ∧ p • b = 0 ∧ ulmHeight p G a < ulmHeight p G b ∧
      ∀ β' : Ordinal.{u}, ω * δ ≤ β' → β' < ω * δ + ω →
        ulmHeight p G a < β' → (β' : WithTop Ordinal.{u}) ≤ ulmHeight p G b →
          socleDim p G β' = ℵ₀ := by
  classical
  set θ := ω * δ
  have hlt : ∀ m : ℕ, ulmHeight p G a < ((θ + m : Ordinal.{u}) : WithTop Ordinal.{u}) ↔ k < m :=
    fun m => by rw [hh, WithTop.coe_lt_coe, add_lt_add_iff_left, Nat.cast_lt]
  have hcast : ∀ m : ℕ, θ + ((m + 1 : ℕ) : Ordinal.{u}) = θ + m + 1 := fun m => by
    push_cast; rw [add_assoc]
  by_cases hS : ∃ m : ℕ, k < m ∧ socleDim p G (θ + m) ≠ ℵ₀
  · -- some socle in the window above `a` is finite: take the least one
    have hm0 := Nat.find_spec hS
    set m₀ := Nat.find hS with hm₀def
    have hmin : ∀ m : ℕ, k < m → m < m₀ → socleDim p G (θ + m) = ℵ₀ := fun m hkm hm =>
      not_not.1 fun h => Nat.find_min hS hm ⟨hkm, h⟩
    have hne : m₀ ≠ k + 1 := fun h => hm0.2 (by rw [h, hcast]; exact hP)
    obtain ⟨j, hj⟩ : ∃ j, m₀ = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hkj : k < j := by omega
    have hsj : socleDim p G (θ + j) = ℵ₀ := hmin j hkj (by omega)
    have hsj1 : socleDim p G (θ + j + 1) ≠ ℵ₀ := by
      rw [← hcast, ← hj]
      exact hm0.2
    have hnle : ¬socle p G (θ + j) ≤ socle p G (θ + j + 1) := fun hle => hsj1 (by
      rw [socleDim, ← le_antisymm hle (socle_antitone le_self_add)]
      exact hsj)
    obtain ⟨b, hb, hb1⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
    obtain ⟨hbG, hpb⟩ := mem_socle.1 hb
    have hbG1 : b ∉ ulmSubgroup p G (θ + j + 1) := fun h => hb1 (mem_socle.2 ⟨h, hpb⟩)
    have hhb : ulmHeight p G b = ((θ + j : Ordinal.{u}) : WithTop Ordinal.{u}) :=
      ulmHeight_eq_coe_iff.2 ⟨hbG, hbG1⟩
    refine ⟨b, fun h => hbG1 (h ▸ AddSubgroup.zero_mem _), hpb, by rw [hhb, hlt]; exact hkj,
      fun β' h1 h2 h3 h4 => ?_⟩
    obtain ⟨m, rfl⟩ := exists_natCast_of_le_of_lt h1 h2
    rw [hlt] at h3
    rw [hhb, WithTop.coe_le_coe, add_le_add_iff_left, Nat.cast_le] at h4
    exact hmin m h3 (by omega)
  · -- every socle in the window above `a` is infinite: any `b ∈ P_{β+1} \ 0` will do
    push Not at hS
    have hne : socle p G (θ + k + 1) ≠ ⊥ := fun h =>
      Cardinal.aleph0_ne_zero (hP.symm.trans (socleDim_eq_zero_iff.2 h))
    obtain ⟨⟨b, hb⟩, hb0⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 hne
    obtain ⟨hbG, hpb⟩ := mem_socle.1 hb
    refine ⟨b, fun h => hb0 (Subtype.ext h), hpb, hh ▸ coe_lt_ulmHeight_iff.2 hbG,
      fun β' h1 h2 h3 _ => ?_⟩
    obtain ⟨m, rfl⟩ := exists_natCast_of_le_of_lt h1 h2
    exact hS m ((hlt m).1 h3)

/-! ### The lower bound, and no Scott sentence -/

/-- **Lower bound for orbit definability.** Let `G` be a countable abelian `p`-group, `δ < ω₁`,
`k < ω`, and let `a ∈ G` have order dividing `p` and Ulm height exactly `ω·δ + k`. If the socle one
level up, `P_{ω·δ+k+1} = G_{ω·δ+k+1}[p]`, has dimension `ℵ₀`, then the automorphism orbit of `a` is
not definable in `G` (without parameters) by any `Σ_{2δ+1}` formula of `L_{ω₁ω}` in the language
`{0, -, +}`. (The matching upper bound, `Σ_{2δ+2}`, is not formalized here.) -/
theorem not_orbitDefinable_of_socle_above {δ : Ordinal.{u}} (hδ : δ < ω₁) {k : ℕ} (a : G)
    (ha : p • a = 0)
    (hh : ulmHeight p G a = ((ω * δ + k : Ordinal.{u}) : WithTop Ordinal.{u}))
    (hP : socleDim p G (ω * δ + k + 1) = ℵ₀) :
    ¬Language.addGroup.OrbitDefinable (2 * δ + 1) ![a] := by
  rintro ⟨ψ, hψ, e⟩
  obtain ⟨b, hb0, hpb, hab, hroom⟩ := exists_witness_above hh hP
  have ha0 : a ≠ 0 := fun h => WithTop.top_ne_coe (by rwa [h, ulmHeight_zero] at hh)
  have hθ : ((ω * δ : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p G a :=
    hh ▸ WithTop.coe_le_coe.2 le_self_add
  have hT : Language.addGroup.PiTypeLE (2 * δ + 1) ![b] ![a] :=
    ((bf_iff_bfRel _ _ _).2 (bfRel_odd_of_order_p hδ ha0 hb0 ha hpb hθ hab.le hroom)).piTypeLE
  have hψa : ψ.Realize default ![a] := (e ![a]).2 ⟨Language.Equiv.refl _ _, rfl⟩
  obtain ⟨σ, hσ⟩ := (e ![b]).1 (hT.realize_of_isSigma hψ hψa)
  have hσa : σ.toAddEquiv a = b := congrFun hσ 0
  exact hab.ne' (by rw [← hσa]; exact ulmHeight_map_equiv (p := p) σ.toAddEquiv a)

/-- **No `Π_{2δ+2}` Scott sentence.** If a countable abelian `p`-group `G` has an element of order
dividing `p` and Ulm height `ω·δ + k` (`δ < ω₁`, `k < ω`) with `dim P_{ω·δ+k+1} = ℵ₀`, then `G` has
no `Π_{2δ+2}` Scott sentence. From the lower bound and Montalbán's theorem at `η = 2δ + 1`
(`Montalban.hasScottSentence_pi_succ_iff`): a `Π_{2δ+2}` Scott sentence would make every orbit
`Σ_{2δ+1}`-definable. -/
theorem not_hasScottSentence_pi_of_socle_above {δ : Ordinal.{u}} (hδ : δ < ω₁) {k : ℕ} (a : G)
    (ha : p • a = 0)
    (hh : ulmHeight p G a = ((ω * δ + k : Ordinal.{u}) : WithTop Ordinal.{u}))
    (hP : socleDim p G (ω * δ + k + 1) = ℵ₀) :
    ¬Language.addGroup.HasScottSentenceIn (ComplexityClass.pi (2 * δ + 2)) G := by
  intro hS
  have h2 : 2 * δ + 2 = 2 * δ + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  rw [h2] at hS
  have hne : (2 * δ + 1 : Ordinal.{u}) ≠ 0 := (add_pos_of_right zero_lt_one _).ne'
  exact not_orbitDefinable_of_socle_above hδ a ha hh hP
    ((Montalban.hasScottSentence_pi_succ_iff inferInstance hne).1 hS 1 ![a])

end AbelianPGroups.Applications.T06
