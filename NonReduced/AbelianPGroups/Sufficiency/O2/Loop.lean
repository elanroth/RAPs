/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Sufficiency.O2.Step1
import AbelianPGroups.LemmaM.Main
import AbelianPGroups.Characterization.Clauses

/-!
# Theorem O2, Steps 2 and 3: the one-element loop

[M], odd middle case, Steps 2 and 3; [BF, Theorem 6.2], case (O2), "Step 2: … if `h(x) = ∞`, …
a root is taken in `D_A`" and "Step 3 is unchanged".

After Step 1 (`exists_realization`) the map `g_1` is an isomorphism respecting `I(θ, δ)`, and its
domain contains every order-`p` element of `F ∩ B_θ` (`F = ⟨b̄d̄⟩`). The paper then adjoins the
rest of `D_hi` (Step 2) and the rest of `F` (Step 3) one element at a time. Here the two steps
are one loop (`LemmaM.exists_extension`), split on the height of the adjoined element `x`:

* `h(x) < θ` (Step 3): [M] Lemma 3.12 (`exists_isProper_root`, Ulm equality below `θ`) and
  Lemma 3.13 (1).
* `h(x) ≥ θ`, possibly `⊤` (Step 2): a root `w` of `g(p x)` with `h(w) ≥ h(x)`
  (`exists_root_ulmHeight_le`; in `D_A` when `h(x) > λ_A`), and Lemma 3.13 (2). Injectivity:
  if `w ∈ ⟨ā'⟩`, `w = g(t)`, then `h(t) ≥ θ`, and `x - t` is an order-`p` element of `F ∩ B_θ`,
  which is already in the domain, so `x` is; this is the paper's "every element of order `p` of
  `B_{i+1}` lies in `D_hi ∩ P ⊆ B_i`", stated for the whole loop at once.

The invariant (`LoopInv`) is: isomorphism, `I(θ, δ)`, domain inside `F`, and the cover of the
order-`p` elements of `F ∩ B_θ`.

## Main results
* (`respectsI_of_oddCore`, clause 1(e) gives `I(θ, θ + ω)`, is in `LemmaM/Main.lean`.)
* `exists_answer_htPresBelow`: for the clauses of part 1 with `θ ≤ λ_A < θ + ω` and any challenge
  `d̄`, an answer `c̄` with `(B, b̄d̄) ≅ (A, āc̄)` on the generated subgroups, height preserving
  below `θ`.
-/

universe u

open Ordinal Cardinal Order

namespace AbelianPGroups.Sufficiency.O2

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- The loop invariant: isomorphism, `I(θ, δ)`, domain inside `F`, and every order-`p` element of
`F ∩ B_θ` in the domain. -/
def LoopInv (p : ℕ) (F : AddSubgroup B) (θ δ : Ordinal.{u}) (N : ℕ) (a : Fin N → A)
    (b : Fin N → B) : Prop :=
  QFEquiv a b ∧ RespectsI p a b θ δ ∧ tupleSpan b ≤ F ∧
    ∀ y ∈ F, y ∈ ulmSubgroup p B θ → p • y = 0 → y ∈ tupleSpan b

/-- **One step of the loop** (Steps 2 and 3 of [M]). -/
theorem LoopInv.snoc [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B] {F : AddSubgroup B}
    {α δ : Ordinal.{u}} (hθδ : ω * α ≤ δ) (hlen : reducedLength p A + 1 ≤ δ)
    (hulm : ∀ β < ω * α, ulmDim p B β = ulmDim p A β) {N : ℕ} {a : Fin N → A} {b : Fin N → B}
    (hP : LoopInv p F (ω * α) δ N a b) {x : B} (hxF : x ∈ F) (hxb : x ∉ tupleSpan b)
    (hpx : p • x ∈ tupleSpan b) (hxP : IsProper p (tupleSpan b) x) :
    ∃ w : A, LoopInv p F (ω * α) δ (N + 1) (Fin.snoc a w) (Fin.snoc b x) := by
  obtain ⟨hqf, hR, hbF, hcov⟩ := hP
  obtain ⟨s, hs⟩ := mem_tupleSpan.1 hpx
  have hspan : tupleSpan (Fin.snoc b x : Fin (N + 1) → B) ≤ F := by
    rw [tupleSpan_snoc]
    exact sup_le hbF (AddSubgroup.zmultiples_le.2 hxF)
  have hcov' : ∀ y ∈ F, y ∈ ulmSubgroup p B (ω * α) → p • y = 0 →
      y ∈ tupleSpan (Fin.snoc b x : Fin (N + 1) → B) :=
    fun y h1 h2 h3 => tupleSpan_le_tupleSpan_snoc b x (hcov y h1 h2 h3)
  have hθ : IsSuccPrelimit (ω * α) := isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right ω α)
  rcases lt_or_ge (ulmHeight p B x) ((ω * α : Ordinal.{u}) : WithTop Ordinal.{u}) with hxθ | hxθ
  · -- Step 3: `h(x) = ξ < θ`, [M] Lemmas 3.12 and 3.13 (1)
    obtain ⟨ξ, hξ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hxθ)
    rw [← hξ, WithTop.coe_lt_coe] at hxθ
    have hξ2 : ξ + 2 ≤ ω * α := by simpa using (hθ.add_natCast_lt hxθ 2).le
    obtain ⟨w, hpw, hwξ, hwP⟩ := exists_isProper_root hqf (hR.1.mono hξ2) hxP hξ.symm hs.symm
      (hulm ξ hxθ).le
    have hadj := adjoin_of_isProper hqf hR hs.symm hpw hxP
      (by rw [← hξ]; exact WithTop.coe_ne_top) hwP (by rw [← hξ, hwξ])
    exact ⟨w, hadj.1, hadj.2, hspan, hcov'⟩
  · -- Step 2: `h(x) ≥ θ`, possibly `⊤`: a root not lowering the height, in `D_A` if needed
    obtain ⟨w, hpw, hxw⟩ := exists_root_ulmHeight_le hR.2 hlen hs.symm
    have hwa : w ∉ tupleSpan a := by
      intro hw
      obtain ⟨t, rfl⟩ := mem_tupleSpan.1 hw
      -- `t` has height `≥ θ` on the `B` side
      have htθ : tupleComb b t ∈ ulmSubgroup p B (ω * α) := by
        have h1 := hR.1 t
        rw [min_eq_right (hxθ.trans hxw)] at h1
        exact coe_le_ulmHeight_iff.1 (h1 ▸ min_le_left _ _)
      -- `x - t` has order `p`
      have hord : p • (x - tupleComb b t) = 0 := by
        have hB := (hqf (s - p • t)).1 (by rw [map_sub, map_nsmul, ← hpw, _root_.sub_self])
        rwa [map_sub, map_nsmul, hs, ← smul_sub] at hB
      have hy := hcov (x - tupleComb b t)
        (AddSubgroup.sub_mem _ hxF (hbF (tupleComb_mem_tupleSpan b t)))
        (AddSubgroup.sub_mem _ (coe_le_ulmHeight_iff.1 hxθ) htθ) hord
      exact hxb (by simpa using add_mem hy (tupleComb_mem_tupleSpan b t))
    have hadj := adjoin_of_le hθδ hqf hR hs.symm hpw hxb hxP hxθ hwa
      ((min_le_left _ _).trans hxw)
    exact ⟨w, hadj.1, hadj.2, hspan, hcov'⟩

/-- **Steps 1-3**: the answer. Under the clauses of part 1 with `θ ≤ λ_A < θ + ω`, every
challenge `d̄` has an answer `c̄` such that `b̄d̄ ↦ āc̄` is an isomorphism of the generated
subgroups, height preserving below `θ` (read for the swapped pair `(B, A)`). -/
theorem exists_answer_htPresBelow [Fact p.Prime] [IsPPrimary p A] [IsPPrimary p B]
    {α : Ordinal.{u}} {a : Fin n → A} {b : Fin n → B} (hc : OddCore p α a b)
    (hθ : ω * α ≤ reducedLength p A) (hlt : reducedLength p A < ω * α + ω)
    {m : ℕ} (d : Fin m → B) :
    ∃ c : Fin m → A, QFEquiv (Fin.append b d) (Fin.append a c) ∧
      HtPresBelow p (Fin.append b d) (Fin.append a c) (ω * α) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set F := tupleSpan (Fin.append b d)
  have : Finite F := tupleSpan_finite p hp0 _
  have hbF : tupleSpan b ≤ F := tupleSpan_le_iff.2 fun i => by
    simpa using mem_tupleSpan_self (Fin.append b d) (Fin.castAdd m i)
  have hlen : reducedLength p A + 1 ≤ ω * α + ω := Order.add_one_le_of_lt hlt
  have hR := respectsI_of_oddCore hc
  -- Step 1
  obtain ⟨R⟩ := exists_realization (F := F) hR.2 hlen hθ
    (fun β hθβ hβl => hc.d_room β hθβ (hβl.trans_lt hlt)) hbF
  have hstart : LoopInv p F (ω * α) (ω * α + ω) (n + R.k) (Fin.append a R.w) (Fin.append b R.z) :=
    ⟨R.qfEquiv hc.a_iso, R.respectsI hR, R.tupleSpan_le hbF,
      fun _ h1 h2 h3 => R.cover_mem h1 h2 h3⟩
  -- Steps 2 and 3
  obtain ⟨N', a', b', hP', hF', hrep⟩ := LemmaM.exists_extension
    (fun _ N a' b' => LoopInv p F (ω * α) (ω * α + ω) N a' b') (fun _ _ _ _ h => h) F
    (fun _ _ _ _ _ hP hxF hxb hpx hxP => hP.snoc le_self_add hlen hc.c_ulm hxF hxb hpx hxP)
    (Nat.card F) 0 _ _ _ (R.tupleSpan_le hbF) (by omega) hstart
  have hrep' : ∀ i, ∃ t : Fin N' → ℤ, tupleComb b' t = b i ∧ tupleComb a' t = a i := fun i =>
    (hrep (Fin.castAdd R.k i)).imp fun t ht => by simpa using ht
  obtain ⟨c, T, hT⟩ := LemmaM.exists_answer a b d a' b' hF' hrep'
  refine ⟨c, fun c₀ => ?_, fun c₀ => ?_⟩ <;> rw [(hT c₀).1, (hT c₀).2]
  exacts [(hP'.1 (T c₀)).symm, (hP'.2.1.1 (T c₀)).symm]

end AbelianPGroups.Sufficiency.O2
