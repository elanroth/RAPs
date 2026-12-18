/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.Statements
import AbelianPGroups.Extension.LemmaX
import AbelianPGroups.Necessity.Limit
import AbelianPGroups.Characterization.Socle
import AbelianPGroups.Structure.FactF

/-!
# Theorem E2 in case (E), from odd sufficiency

[BF, Theorem 6.4], case (E). Countable `p`-groups `A`, `B`, `α < ω₁`,
`θ = ω * α`, the clauses of part 2 (`EvenClauses p α a b`), `d_A = d_B` finite and
`λ_A, λ_B < θ + ω`. Then `(A, ā) ≤_{2α+2} (B, b̄)`, given part 1 sufficiency at the same `α`
(`OddSufficiencyAt p α`), which is applied to the swapped pair `(B, A)`.

## Proof (the outline of [BF], step by step)
1. *Heights are exact* (Fact T): by 2(e), either `h(b') = h(a')`, or both are `≥ θ + ω`; beyond
   `λ_A` and `λ_B` a height `≥ θ + ω` is `⊤` (`coe_le_ulmHeight_iff_eq_top_of_le`). So the
   isomorphism `g : ⟨b̄⟩ ≃+ ⟨ā⟩` of clause (a) preserves all heights, `⊤` included.
2. *Hill domination at every `β`*: below `θ` from (c) ([M, Lemma 2.9], `hillDim_le_of_ulmDim_eq`),
   on the window from 2(d), and above it the Hill invariant of `B` is `0`, since
   `P^B_β = D_B[p] ≤ B_{β+1}` for `β ≥ λ_B`.
3. *Lemma X* (`lemmaX`, from `Targets.FuchsLemma39`) with `d_B ≤ d_A` extends `g` to an injective
   height-preserving `Ψ : B →+ A`.
4. *The answer*: for a challenge `d̄` in `B`, answer `Ψ d̄` in `A`. With `ȳ = b̄d̄`, the tuple
   `āΨ(d̄)` is `Ψ ȳ`. For the swapped pair `(B, ȳ; A, Ψ ȳ)` the clauses of part 1 hold
   (`oddClauses_of_htPresBelow`): (a) as `Ψ` is injective, (b*) and (c) from part 2 by symmetry,
   heights preserved exactly by `Ψ`, and the rooms on the window are equal by finite cancellation
   (`roomDim_eq_of_socleDim_eq`) from `dim P^A_β = dim P^B_β` there (Lemma 3.2(ii),
   `EvenClauses.socleDim_eq_of_lt`); the kernel term vanishes (inside
   `oddClauses_of_htPresBelow`).
5. `OddSufficiencyAt p α` for `(B, A)` gives `(B, ȳ) ≤_{2α+1} (A, Ψ ȳ)`, which is the successor
   form of `(A, ā) ≤_{2α+2} (B, b̄)` (`bfRel_add_one_iff`).

Fuchs's lemma is a hypothesis (it is a `Targets/Classical.lean` statement), so the result is
`Targets.FuchsLemma39 p → Sufficiency.E2OfO2 p`.

## Main results
* `E2.heights_eq` : under case (E), `h(a') = h(b')` for every combination.
* `E2.hillDim_le` : Hill domination at every ordinal.
* `E2.oddClauses_map` : part 1 for `(B, ȳ; A, Ψ ȳ)` for a height-preserving injective `Ψ`.
* `e2OfO2 : Targets.FuchsLemma39 p → Sufficiency.E2OfO2 p`.
-/

universe u

open Ordinal Cardinal

namespace AbelianPGroups.Sufficiency.E2

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  [IsPPrimary p A] [IsPPrimary p B] {n : ℕ} {a : Fin n → A} {b : Fin n → B} {α : Ordinal.{u}}

omit [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] in
/-- Step 1 (Fact T): in case (E) the clause 2(e) makes `g` preserve every height, `⊤` included. -/
theorem heights_eq (hE : EvenClauses p α a b) (hlA : reducedLength p A < ω * α + ω)
    (hlB : reducedLength p B < ω * α + ω) (c : Fin n → ℤ) :
    ulmHeight p A (tupleComb a c) = ulmHeight p B (tupleComb b c) := by
  rcases hE.e_height c with ⟨h, -⟩ | ⟨hb, ha⟩
  · exact h.symm
  · rw [(coe_le_ulmHeight_iff_eq_top_of_le hlA.le _).1 ha,
      (coe_le_ulmHeight_iff_eq_top_of_le hlB.le _).1 hb]

omit [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] in
/-- Membership in every `G_γ` is matched by `g`, once heights are exact. -/
theorem mem_iff_of_heights_eq (hh : ∀ c : Fin n → ℤ,
    ulmHeight p A (tupleComb a c) = ulmHeight p B (tupleComb b c)) (γ : Ordinal.{u})
    (c : Fin n → ℤ) :
    tupleComb b c ∈ ulmSubgroup p B γ ↔ tupleComb a c ∈ ulmSubgroup p A γ := by
  rw [← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff, hh c]

omit [IsPPrimary p B] in
/-- Step 2: Hill domination `dim f_β(B, ⟨b̄⟩) ≤ dim f_β(A, ⟨ā⟩)` at every ordinal `β`. -/
theorem hillDim_le (hE : EvenClauses p α a b) (hlA : reducedLength p A < ω * α + ω)
    (hlB : reducedLength p B < ω * α + ω) (β : Ordinal.{u}) :
    hillDim p (tupleSpan b) β ≤ hillDim p (tupleSpan a) β := by
  have hmem := mem_iff_of_heights_eq (heights_eq hE hlA hlB)
  rcases lt_or_ge β (ω * α) with h1 | h1
  · exact hillDim_le_of_ulmDim_eq hE.a_iso (fun γ _ c => hmem γ c) (hE.c_ulm β h1)
  rcases lt_or_ge β (ω * α + ω) with h2 | h2
  · exact hE.d_hill β h1 h2
  · rw [hillDim_eq_zero_of_reducedLength_le (hlB.le.trans h2)]
    exact zero_le

omit [IsPPrimary p B] in
/-- Step 4: for a height-preserving injective `Ψ : B →+ A` and any tuple `y` of `B`, the clauses
of part 1 hold for the swapped pair `(B, ȳ; A, Ψ ȳ)`, given (c) and (b*) below `θ` and the
socle equality on the window. -/
theorem oddClauses_map (Ψ : B →+ A) (hinj : Function.Injective Ψ)
    (hht : ∀ x : B, ulmHeight p A (Ψ x) = ulmHeight p B x)
    (hu : ∀ β < ω * α, ulmDim p B β = ulmDim p A β)
    (hs : ∀ β < ω * α, socleDim p A β = socleDim p B β)
    (hw : ∀ β, ω * α ≤ β → β < ω * α + ω → socleDim p B β = socleDim p A β)
    {m : ℕ} (y : Fin m → B) :
    OddClauses p α y (fun i => Ψ (y i)) := by
  have hq : QFEquiv y (fun i => Ψ (y i)) := qfEquiv_map_of_injective y Ψ hinj
  have hh : ∀ c : Fin m → ℤ,
      ulmHeight p A (tupleComb (fun i => Ψ (y i)) c) = ulmHeight p B (tupleComb y c) :=
    fun c => by rw [tupleComb_map, hht]
  refine oddClauses_of_htPresBelow hq (fun β hβ => (hu β hβ).symm)
    (fun β hβ => (hs β hβ).symm) (fun c => by rw [hh c]) fun β h1 h2 =>
      roomDim_eq_of_socleDim_eq hq (mem_iff_of_heights_eq (fun c => (hh c).symm) β) (hw β h1 h2)

end AbelianPGroups.Sufficiency.E2

namespace AbelianPGroups.Sufficiency

open E2

/-- **Theorem E2 in case (E) from odd sufficiency** ([BF, Theorem 6.4], case (E)),
with Fuchs's lemma ([M], `Targets.FuchsLemma39`) as a hypothesis, which the
proof uses through Lemma X. Proof in the module docstring. -/
theorem e2OfO2 (p : ℕ) [Fact p.Prime] (hFu : Targets.FuchsLemma39.{u} p) : E2OfO2.{u} p := by
  intro α hO A B _ _ _ _ _ _ hα n a b hE _ hdeq hlA hlB
  -- Steps 1-3: `g` preserves heights, Hill domination, Lemma X.
  have hh := heights_eq hE hlA hlB
  have : Finite (tupleSpan b) := tupleSpan_finite p (Fact.out : p.Prime).ne_zero b
  have hg : ∀ x : tupleSpan b, ulmHeight p A (hE.a_iso.addEquiv x) = ulmHeight p B x := by
    intro x
    obtain ⟨c, hc⟩ := mem_tupleSpan.1 x.2
    rw [hE.a_iso.addEquiv_coe_of_eq hc, ← hc, hh c]
  obtain ⟨Ψ, hinj, hext, hht⟩ := lemmaX hFu (tupleSpan b) (tupleSpan a) inferInstance
    hE.a_iso.addEquiv hdeq.symm.le hg (hillDim_le hE hlA hlB)
  have hΨb : (fun i => Ψ (b i)) = a := funext fun i => by
    rw [hext ⟨b i, mem_tupleSpan_self b i⟩, hE.a_iso.addEquiv_apply]
  -- Step 4-5: answer `Ψ d̄`; part 1 for the swapped pair; odd sufficiency.
  rw [show (2 : Ordinal.{u}) * α + 2 = 2 * α + 1 + 1 by rw [add_assoc, one_add_one_eq_two],
    bfRel_add_one_iff]
  intro m d
  refine ⟨fun i => Ψ (d i), ?_⟩
  have hy : Fin.append a (fun i => Ψ (d i)) = fun i => Ψ (Fin.append b d i) := by
    rw [fin_append_map, hΨb]
  rw [hy]
  exact hO hα (Fin.append b d) _ (oddClauses_map Ψ hinj hht hE.c_ulm hE.bstar_socle
    (fun β _ h2 => (hE.socleDim_eq_of_lt h2).symm) (Fin.append b d))

end AbelianPGroups.Sufficiency
