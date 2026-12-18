/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.Existence
import AbelianPGroups.Invariants.DirectSum
import AbelianPGroups.ForMathlib.Extension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Prüfer's theorem for bounded countable groups

A countable abelian group killed by `p ^ n` is a direct sum of cyclic groups `ZMod (p ^ (k + 1))`
with `k + 1 ≤ n` (Prüfer 1923, Baer; Fuchs, *Abelian Groups* (2015), Ch. 3, Thm 5.2).

## Proof (no transfinite machinery)

Let `S = G[p]`, an `𝔽_p`-vector space, and `W j = S ∩ p^j G`, a decreasing chain of subspaces with
`W n = 0`. Choose a linearly independent `B ⊆ S` such that `B ∩ W j` spans `W j` for every `j`
(`exists_linearIndepOn_adapted`, built by extending bases from `W n` downwards). For `b ∈ B` let
`h b` be the largest `j` with `b ∈ W j` (so `h b + 1 ≤ n`), and choose `x b` with
`p ^ (h b) • x b = b`. The map `⨁ b, ZMod (p ^ (h b + 1)) → G`, `1_b ↦ x b`, is

* **injective**: by induction on `m` with `p ^ m • z = 0` it suffices to treat `p • z = 0`; then the
  components of `z` are `c_b p ^ (h b)`, so `0 = φ z = ∑ c_b b`, and independence gives `p ∣ c_b`,
  i.e. `z = 0`;
* **surjective**: by induction on `e` with `p ^ e g = 0`: `p ^ (e-1) g ∈ W (e-1)` is a combination
  of `b ∈ B ∩ W (e-1)`, each `b = p ^ (e-1) (p ^ (h b - e + 1) x b)`, so `g` differs from an
  element of the image by an element killed by `p ^ (e-1)`.

The index type is `B`, a subset of `G[p]`, hence countable.

## Main results
* `exists_linearIndepOn_adapted` (general linear algebra) is in `ForMathlib/Extension.lean`.
* `Classical.prufer_bounded` : the decomposition, for any `G` (countability only gives a countable
  index type).
* `Classical.pruferBounded : Targets.PruferBounded p`.
* `Classical.pruferBounded_ulmDim` : the decomposition together with its invariants: the number of
  summands `ZMod (p ^ (j + 1))` is `u_G(j)`, and `u_G(β) = 0` for `β ≥ ω`
  (computed in `Invariants/DirectSum.lean`).
-/

universe u

open DirectSum

namespace AbelianPGroups

namespace Classical

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- In a direct sum of `ZMod (p ^ (k i + 1))` with `k i + 1 ≤ n`, `p ^ n` kills everything. -/
theorem pow_nsmul_directSum_eq_zero {ι : Type*} {k : ι → ℕ} {n : ℕ} (hk : ∀ i, k i + 1 ≤ n)
    (z : ⨁ i, ZMod (p ^ (k i + 1))) : p ^ n • z = 0 := by
  ext i
  rw [DFinsupp.nsmul_apply, nsmul_eq_mul, DirectSum.zero_apply]
  have h0 : ((p ^ n : ℕ) : ZMod (p ^ (k i + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p (hk i))
  rw [h0, zero_mul]

/-- The core of Prüfer's theorem, with the `𝔽_p`-structure on `S = G[p]` as an instance argument
(any `Module (ZMod p) S` will do: they all agree with `nsmul`). -/
theorem prufer_bounded_aux {G : Type u} [AddCommGroup G] (n : ℕ) (hG : ∀ x : G, p ^ n • x = 0)
    (S : AddSubgroup G) (hS : ∀ v : G, v ∈ S ↔ p • v = 0) [Module (ZMod p) S] :
    ∃ (B : Set S) (k : B → ℕ), (∀ i, k i + 1 ≤ n) ∧
      Nonempty (G ≃+ DirectSum B fun i => ZMod (p ^ (k i + 1))) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsmul : ∀ (c : ZMod p) (v : S), ((c • v : S) : G) = c.val • (v : G) := by
    intro c v
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    rfl
  let W : ℕ → Submodule (ZMod p) S := fun j =>
    { carrier := {v | ∃ y : G, p ^ j • y = (v : G)}
      add_mem' := by
        rintro _ _ ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, by rw [nsmul_add, hy, hz]; rfl⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c v ⟨y, hy⟩
        exact ⟨c.val • y, by rw [hsmul, ← hy, smul_comm]⟩ }
  have mem_W : ∀ j (v : S), v ∈ W j ↔ ∃ y : G, p ^ j • y = (v : G) := fun j v => Iff.rfl
  have hWanti : Antitone W := by
    refine antitone_nat_of_succ_le fun j => SetLike.coe_subset_coe.1 fun v hv => ?_
    obtain ⟨y, hy⟩ := (mem_W _ _).1 hv
    exact (mem_W _ _).2 ⟨p • y, by rw [← hy, smul_smul, ← pow_succ]⟩
  have hWn : W n = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨y, hy⟩ := (mem_W _ _).1 hv
    exact Subtype.ext (by rw [← hy, hG]; rfl)
  obtain ⟨B, hBi, hBs⟩ := exists_linearIndepOn_adapted W hWanti n hWn
  have hB0 : ∀ b : B, (b : S) ≠ 0 := fun b => by
    simpa using (show LinearIndependent (ZMod p) (fun x : B => id (x : S)) from hBi).ne_zero b
  have hex : ∀ b : B, ∃ k, (b : S) ∉ W (k + 1) := fun b =>
    ⟨n, fun hb => hB0 b ((Submodule.mem_bot _).1 (hWn ▸ hWanti (Nat.le_succ n) hb))⟩
  let h : B → ℕ := fun b => Nat.find (hex b)
  have h_not : ∀ b, (b : S) ∉ W (h b + 1) := fun b => Nat.find_spec (hex b)
  have h_mem : ∀ b, (b : S) ∈ W (h b) := fun b => by
    rcases hh : h b with _ | k
    · exact (mem_W _ _).2 ⟨b, by simp⟩
    · exact not_not.1 (Nat.find_min (hex b) (by omega : k < h b))
  have h_le : ∀ (b : B) j, (b : S) ∈ W j → j ≤ h b := fun b j hj => by
    by_contra hlt
    exact h_not b (hWanti (by omega) hj)
  have h_lt : ∀ b, h b + 1 ≤ n := fun b => by
    by_contra hlt
    exact hB0 b ((Submodule.mem_bot _).1 (hWn ▸ hWanti (by omega : n ≤ h b) (h_mem b)))
  choose x hx using fun b => (mem_W _ _).1 (h_mem b)
  have hxp : ∀ b : B, ((p ^ (h b + 1) : ℕ) : ℤ) • x b = 0 := by
    intro b
    rw [natCast_zsmul, pow_succ', ← smul_smul, hx b]
    exact (hS _).1 (b : S).2
  let φ : (⨁ b : B, ZMod (p ^ (h b + 1))) →+ G :=
    DirectSum.toAddMonoid fun b =>
      ZMod.lift (p ^ (h b + 1)) ⟨zmultiplesHom G (x b), by simpa using hxp b⟩
  have hφ : ∀ b (m : ℕ), φ (DirectSum.of _ b (m : ZMod (p ^ (h b + 1)))) = m • x b := by
    intro b m
    simp only [φ, DirectSum.toAddMonoid_of]
    rw [← Int.cast_natCast (R := ZMod (p ^ (h b + 1))) m, ZMod.lift_coe]
    simp
  have hx_range : ∀ b, x b ∈ φ.range := fun b =>
    ⟨DirectSum.of _ b 1, by simpa using hφ b 1⟩
  -- surjectivity
  have hrange : ∀ e (g : G), p ^ e • g = 0 → g ∈ φ.range := by
    intro e
    induction e with
    | zero =>
      intro g hg
      rw [pow_zero, one_nsmul] at hg
      exact hg ▸ zero_mem _
    | succ e ih =>
      intro g hg
      have hs : p • (p ^ e • g) = 0 := by rw [smul_smul, ← pow_succ']; exact hg
      let s : S := ⟨p ^ e • g, (hS _).2 hs⟩
      have hsW : s ∈ W e := (mem_W _ _).2 ⟨g, rfl⟩
      obtain ⟨m, f, g', hsum⟩ := Submodule.mem_span_set'.1 (hBs e hsW)
      let bb : Fin m → B := fun i => ⟨g' i, (g' i).2.1⟩
      have hge : ∀ i, e ≤ h (bb i) := fun i => h_le _ e (g' i).2.2
      let y : G := ∑ i, (f i).val • p ^ (h (bb i) - e) • x (bb i)
      have hy : y ∈ φ.range :=
        AddSubgroup.sum_mem _ fun i _ => nsmul_mem (nsmul_mem (hx_range _) _) _
      have hpy : p ^ e • y = p ^ e • g := by
        have hsG : p ^ e • g = ∑ i, (f i).val • ((g' i : S) : G) := by
          change (s : G) = _
          rw [← hsum, AddSubgroup.val_finsetSum]
          exact Finset.sum_congr rfl fun i _ => hsmul _ _
        rw [hsG, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm]
        congr 1
        rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (hge i), hx]
      simpa using add_mem (ih (g - y) (by rw [nsmul_sub, hpy, sub_self])) hy
  have hsurj : Function.Surjective φ := fun g => hrange n g (hG g)
  -- injectivity: first on elements killed by `p`, then by induction on the order
  have hsoc : ∀ w : ⨁ b : B, ZMod (p ^ (h b + 1)), p • w = 0 → φ w = 0 → w = 0 := by
    intro w hpw hφw
    have hdiv : ∀ b, ∃ c, (w b).val = p ^ h b * c := fun b => by
      have h1 : ((p * (w b).val : ℕ) : ZMod (p ^ (h b + 1))) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ← DFinsupp.nsmul_apply, hpw,
          DirectSum.zero_apply]
      have h2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
      exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos (by rw [← pow_succ']; exact h2)
    choose c hc using hdiv
    have hsum0 : ∑ b ∈ w.support, c b • ((b : S) : G) = 0 := by
      rw [← DirectSum.sum_support_of w, map_sum] at hφw
      rw [← hφw]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← ZMod.natCast_zmod_val (w b), hφ, hc, mul_comm, mul_nsmul, smul_comm, hx]
    have hsumS : ∑ b ∈ w.support, (c b : ZMod p) • id (b : S) = 0 := by
      apply Subtype.ext
      rw [AddSubgroup.val_finsetSum, ZeroMemClass.coe_zero, ← hsum0]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [id, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
    have hcz := linearIndependent_iff'.1 hBi w.support (fun b => (c b : ZMod p)) hsumS
    ext b
    rw [DirectSum.zero_apply]
    by_cases hb : b ∈ w.support
    · rw [← ZMod.natCast_zmod_val (w b), hc, ZMod.natCast_eq_zero_iff, pow_succ]
      exact Nat.mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).1 (hcz b hb))
    · exact DFinsupp.notMem_support_iff.1 hb
  have hker : ∀ m (z : ⨁ b : B, ZMod (p ^ (h b + 1))), p ^ m • z = 0 → φ z = 0 → z = 0 := by
    intro m
    induction m with
    | zero => intro z hz _; simpa using hz
    | succ m ih =>
      intro z hz hφz
      refine hsoc z (ih _ ?_ (by rw [map_nsmul, hφz, nsmul_zero])) hφz
      rwa [smul_smul, ← pow_succ]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun z hz =>
    hker n z (pow_nsmul_directSum_eq_zero h_lt z) hz
  exact ⟨B, h, h_lt, ⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩⟩

/-- **Prüfer's theorem for bounded groups.** A group killed by `p ^ n` is isomorphic to
`⨁ i : ι, ZMod (p ^ (k i + 1))` with `k i + 1 ≤ n`, where `ι` is a set of elements of `G[p]`
(so countable when `G` is). -/
theorem prufer_bounded {G : Type u} [AddCommGroup G] (n : ℕ) (hG : ∀ x : G, p ^ n • x = 0) :
    ∃ (B : Set (AddSubgroup.torsionBy G (p : ℤ))) (k : B → ℕ), (∀ i, k i + 1 ≤ n) ∧
      Nonempty (G ≃+ DirectSum B fun i => ZMod (p ^ (k i + 1))) := by
  have hSp : ∀ v : AddSubgroup.torsionBy G (p : ℤ), p • v = 0 := fun v =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact AddSubgroup.torsionBy.nsmul_iff.1 v.2)
  let _ : Module (ZMod p) (AddSubgroup.torsionBy G (p : ℤ)) := AddCommGroup.zmodModule hSp
  exact prufer_bounded_aux n hG _ fun v => AddSubgroup.torsionBy.nsmul_iff

/-- **`Targets.PruferBounded` holds.** -/
theorem pruferBounded : Targets.PruferBounded.{u} p := by
  intro G _ _ n hG
  obtain ⟨B, k, hk, e⟩ := prufer_bounded n hG
  exact ⟨B, inferInstance, k, hk, e⟩

/-- Prüfer's theorem with the invariants read off: a countable group killed by `p ^ n` is
`⨁ i, ZMod (p ^ (k i + 1))` with `k i + 1 ≤ n`, countably many summands, exactly `u_G(j)` of them
with `k i = j`, and `u_G(β) = 0` for `β ≥ ω`. -/
theorem pruferBounded_ulmDim {G : Type u} [AddCommGroup G] [Countable G] (n : ℕ)
    (hG : ∀ x : G, p ^ n • x = 0) :
    ∃ (ι : Type u) (_ : Countable ι) (k : ι → ℕ)
      (_ : G ≃+ DirectSum ι fun i => ZMod (p ^ (k i + 1))),
      (∀ i, k i + 1 ≤ n) ∧ (∀ j : ℕ, ulmDim p G (j : Ordinal.{u}) = Cardinal.mk {i // k i = j}) ∧
        ∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β → ulmDim p G β = 0 := by
  obtain ⟨B, k, hk, ⟨e⟩⟩ := prufer_bounded n hG
  exact ⟨B, inferInstance, k, e, hk, fun j => CyclicSum.ulmDim_natCast_of_addEquiv k e j,
    fun β hβ => CyclicSum.ulmDim_of_omega0_le_of_addEquiv k e hβ⟩

end Classical

end AbelianPGroups
