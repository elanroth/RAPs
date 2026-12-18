/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The Ulm filtration `G_β = p^β G`

For an abelian group `G`, a natural number `p` and an ordinal `β`, the subgroup `G_β` is defined by
`G_0 = G`, `G_{β+1} = p G_β`, and `G_λ = ⋂_{β<λ} G_β` at limits ([M, Section 2];
[Sc, Section 2.2]). We define it as Mathlib's transfinite approximant of the
greatest fixed point of the monotone map `H ↦ pH` on the lattice of subgroups, started at `⊤`:
`ulmSubgroup p G β = OrdinalApprox.gfpApprox (mulP p G) ⊤ β`.

No hypothesis on `G` or `p` is needed for the definition. The universe of the ordinals is the
universe of `G` (forced by `gfpApprox`, which indexes approximants of a lattice in `Type u` by
`Ordinal.{u}`); with this choice the filtration reaches the divisible part for every `G`, not only
for small ones (see `Filtration/Divisible.lean`).

## Main definitions
* `AbelianPGroups.mulP p G` : the monotone map `H ↦ pH` on `AddSubgroup G`.
* `AbelianPGroups.ulmSubgroup p G β` : the subgroup `G_β = p^β G`.

## Main results (the sanity API)
* `ulmSubgroup_zero`, `ulmSubgroup_add_one`, `ulmSubgroup_of_isSuccLimit`, `ulmSubgroup_eq_iInf`
  (the one-clause recursion), `ulmSubgroup_antitone`, `ulmSubgroup_one`, `mem_ulmSubgroup_add_one`.
* `ulmSubgroup_natCast` (`G_n = p^n G`), `mem_ulmSubgroup_of_isSuccLimit`.
* `map_mulP`, `map_ulmSubgroup_le` (homomorphisms do not lower levels), `ulmSubgroup_map_equiv`.

Successor normal form: `β + 1`, never `Order.succ β` (normalize with `Order.succ_eq_add_one`).
Lemmas such as `ulmSubgroup_eq_iInf` take `p` and `G` implicitly; when a goal involves two groups,
write `ulmSubgroup_eq_iInf (G := H)`.
-/

universe u

open Order

namespace AbelianPGroups

variable (p : ℕ) (G : Type u) [AddCommGroup G]

/-- Multiplication by `p` on subgroups, `H ↦ pH = {p • y | y ∈ H}`, as a monotone map. -/
def mulP : AddSubgroup G →o AddSubgroup G where
  toFun H := H.map (nsmulAddMonoidHom p)
  monotone' _ _ h := AddSubgroup.map_mono h

/-- **The Ulm filtration** `G_β = p^β G` ([M, Section 2]; [Sc,
Section 2.2]): `G_0 = G`, `G_{β+1} = p G_β`, `G_λ = ⋂_{β<λ} G_β` for `λ` a limit. It is read in the
whole group `G`, which need not be reduced; it decreases and stabilizes at the divisible part
(`Filtration/Divisible.lean`). Defined as `OrdinalApprox.gfpApprox (mulP p G) ⊤ β`. -/
noncomputable def ulmSubgroup (β : Ordinal.{u}) : AddSubgroup G :=
  OrdinalApprox.gfpApprox (mulP p G) ⊤ β

variable {p G}

/-- Unfolding `mulP`. Deliberately **not** `@[simp]`: the API is stated with `mulP`, and `simp`
must not destroy that head (use `mem_mulP` for membership). -/
theorem mulP_apply (H : AddSubgroup G) : mulP p G H = H.map (nsmulAddMonoidHom p) := rfl

/-- Membership in `pH`; the simp normal form. -/
@[simp]
theorem mem_mulP {H : AddSubgroup G} {x : G} : x ∈ mulP p G H ↔ ∃ y ∈ H, p • y = x := by
  rw [mulP_apply, AddSubgroup.mem_map]
  rfl

theorem mulP_le_self (H : AddSubgroup G) : mulP p G H ≤ H := by
  rintro _ ⟨y, hy, rfl⟩
  exact H.nsmul_mem hy p

/-- `G_0 = G`. -/
@[simp]
theorem ulmSubgroup_zero : ulmSubgroup p G 0 = ⊤ :=
  OrdinalApprox.gfpApprox_zero _

/-- `G_{β+1} = p G_β`. -/
theorem ulmSubgroup_add_one (β : Ordinal.{u}) :
    ulmSubgroup p G (β + 1) = mulP p G (ulmSubgroup p G β) :=
  OrdinalApprox.gfpApprox_add_one _ le_top β

theorem ulmSubgroup_succ (β : Ordinal.{u}) :
    ulmSubgroup p G (succ β) = mulP p G (ulmSubgroup p G β) := by
  rw [Order.succ_eq_add_one, ulmSubgroup_add_one]

theorem mem_ulmSubgroup_add_one {β : Ordinal.{u}} {x : G} :
    x ∈ ulmSubgroup p G (β + 1) ↔ ∃ y ∈ ulmSubgroup p G β, p • y = x := by
  rw [ulmSubgroup_add_one, mem_mulP]

/-- `G_λ = ⋂_{β<λ} G_β` at a limit `λ`. -/
theorem ulmSubgroup_of_isSuccLimit {β : Ordinal.{u}} (hβ : IsSuccLimit β) :
    ulmSubgroup p G β = ⨅ γ : Set.Iio β, ulmSubgroup p G γ :=
  OrdinalApprox.gfpApprox_of_isSuccLimit _ hβ

/-- The filtration decreases: `β ≤ γ → G_γ ≤ G_β`. -/
theorem ulmSubgroup_antitone : Antitone (ulmSubgroup p G) :=
  OrdinalApprox.gfpApprox_anti_right _

theorem ulmSubgroup_le_of_le {β γ : Ordinal.{u}} (h : β ≤ γ) :
    ulmSubgroup p G γ ≤ ulmSubgroup p G β :=
  ulmSubgroup_antitone h

/-- The one-clause recursion: `G_β = ⋂_{γ<β} p G_γ` (the empty intersection being `G`). -/
theorem ulmSubgroup_eq_iInf (β : Ordinal.{u}) :
    ulmSubgroup p G β = ⨅ γ < β, mulP p G (ulmSubgroup p G γ) := by
  rw [ulmSubgroup, OrdinalApprox.gfpApprox, top_inf_eq]
  rfl

theorem mem_ulmSubgroup_iff {β : Ordinal.{u}} {x : G} :
    x ∈ ulmSubgroup p G β ↔ ∀ γ < β, ∃ y ∈ ulmSubgroup p G γ, p • y = x := by
  rw [ulmSubgroup_eq_iInf]
  simp only [AddSubgroup.mem_iInf, mem_mulP]

/-- `G_1 = pG`. -/
theorem ulmSubgroup_one : ulmSubgroup p G 1 = (nsmulAddMonoidHom p : G →+ G).range := by
  rw [← zero_add (1 : Ordinal.{u}), ulmSubgroup_add_one, ulmSubgroup_zero, mulP_apply,
    AddMonoidHom.range_eq_map]

/-- `G_{β+1} ≤ G_β`. -/
theorem ulmSubgroup_add_one_le (β : Ordinal.{u}) : ulmSubgroup p G (β + 1) ≤ ulmSubgroup p G β :=
  (ulmSubgroup_add_one β).trans_le (mulP_le_self _)

/-- `p G_β ≤ G_{β+1}`, elementwise. -/
theorem nsmul_mem_ulmSubgroup_add_one {β : Ordinal.{u}} {x : G} (hx : x ∈ ulmSubgroup p G β) :
    p • x ∈ ulmSubgroup p G (β + 1) :=
  mem_ulmSubgroup_add_one.2 ⟨x, hx, rfl⟩

/-- Membership at a level `γ > β` gives membership in `p G_β`. -/
theorem mem_mulP_ulmSubgroup_of_lt {β γ : Ordinal.{u}} (h : β < γ) {x : G}
    (hx : x ∈ ulmSubgroup p G γ) : x ∈ mulP p G (ulmSubgroup p G β) :=
  (ulmSubgroup_add_one β).le (ulmSubgroup_le_of_le (Order.add_one_le_iff.2 h) hx)

/-- `G_n = p^n G` for finite `n`. -/
theorem ulmSubgroup_natCast (G : Type u) [AddCommGroup G] (n : ℕ) :
    ulmSubgroup p G n = (nsmulAddMonoidHom (p ^ n) : G →+ G).range := by
  induction n with
  | zero => ext x; simpa using ⟨x, one_nsmul x⟩
  | succ n ih =>
    ext x
    simp [Nat.cast_succ, ulmSubgroup_add_one, ih, pow_succ, mul_nsmul]

/-- Membership at a limit `λ`: `x ∈ G_λ ↔ ∀ γ < λ, x ∈ G_γ`. -/
theorem mem_ulmSubgroup_of_isSuccLimit {l : Ordinal.{u}} (hl : IsSuccLimit l) {x : G} :
    x ∈ ulmSubgroup p G l ↔ ∀ γ < l, x ∈ ulmSubgroup p G γ := by
  rw [ulmSubgroup_of_isSuccLimit hl, AddSubgroup.mem_iInf]
  exact ⟨fun h γ hγ => h ⟨γ, hγ⟩, fun h γ => h γ γ.2⟩

/-- `p(A + C) = pA + pC`. -/
theorem mulP_sup (A C : AddSubgroup G) : mulP p G (A ⊔ C) = mulP p G A ⊔ mulP p G C := by
  simp only [mulP_apply, AddSubgroup.map_sup]

/-- `β + 2 = β + 1 + 1` (the successor normal form of `β + 2`). -/
theorem add_two_eq (β : Ordinal.{u}) : β + 2 = β + 1 + 1 := by
  rw [add_assoc, one_add_one_eq_two]

/-- `G_{β+2} = p G_{β+1}`. -/
theorem ulmSubgroup_add_two (β : Ordinal.{u}) :
    ulmSubgroup p G (β + 2) = mulP p G (ulmSubgroup p G (β + 1)) := by
  rw [add_two_eq, ulmSubgroup_add_one]

section Maps

variable {H : Type u} [AddCommGroup H]

/-- `f(pA) = p f(A)`. -/
theorem map_mulP (f : G →+ H) (A : AddSubgroup G) : (mulP p G A).map f = mulP p H (A.map f) := by
  ext; simp

/-- Homomorphisms do not lower levels: `f(G_β) ≤ H_β`. Proved by well-founded induction
through the one-clause recursion `ulmSubgroup_eq_iInf`. -/
theorem map_ulmSubgroup_le (f : G →+ H) (β : Ordinal.{u}) :
    (ulmSubgroup p G β).map f ≤ ulmSubgroup p H β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ulmSubgroup_eq_iInf (G := H) β, ulmSubgroup_eq_iInf (G := G) β]
    refine le_iInf₂ fun γ hγ => ?_
    calc (⨅ δ < β, mulP p G (ulmSubgroup p G δ)).map f
        ≤ (mulP p G (ulmSubgroup p G γ)).map f := AddSubgroup.map_mono (iInf₂_le γ hγ)
      _ = mulP p H ((ulmSubgroup p G γ).map f) := map_mulP f _
      _ ≤ mulP p H (ulmSubgroup p H γ) := (mulP p H).monotone (ih γ hγ)

/-- An additive isomorphism carries `G_β` onto `H_β`. -/
theorem ulmSubgroup_map_equiv (e : G ≃+ H) (β : Ordinal.{u}) :
    (ulmSubgroup p G β).map e.toAddMonoidHom = ulmSubgroup p H β :=
  le_antisymm (map_ulmSubgroup_le _ β) fun y hy =>
    ⟨e.symm y, map_ulmSubgroup_le e.symm.toAddMonoidHom β ⟨y, hy, rfl⟩, by simp⟩

end Maps

end AbelianPGroups
