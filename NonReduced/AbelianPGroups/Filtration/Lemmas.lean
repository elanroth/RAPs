/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Basic.PPrimary
import AbelianPGroups.Filtration.Height
import Mathlib.GroupTheory.Divisible
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Lemmas on the Ulm filtration, the divisible part and heights

This file builds on the core files `Filtration/Basic.lean`,
`Filtration/Divisible.lean`, `Filtration/Height.lean`. Nothing here assumes that the group is
reduced: heights live in `WithTop Ordinal`, the value `⊤` is taken exactly on the divisible part
`D = divisiblePart p G`, and every statement is read with that convention.

## Main results

Filtration `G_β = p^β G`:
* `mem_ulmSubgroup_add_natCast`, `ulmSubgroup_add_natCast` : `G_{β+n} = p^n G_β`.
* `ulmSubgroup_eq_iInf_lt_of_isSuccLimit` : `G_λ = ⋂_{γ<λ} G_γ` (binder form);
  `ulmSubgroup_omega0` : `G_ω = ⋂_n p^n G`.
* `ulmSubgroup_lt_ulmSubgroup_of_lt` : the filtration strictly decreases below `reducedLength`.
* `ulmSubgroup_omega0_directSum_eq_bot` : a direct sum of bounded groups has `G_ω = 0`.
* `ulmSubgroup_prod` : `(G × H)_β = G_β × H_β`.
* `ulmSubgroup_map_subtype_eq_of_retraction` : for a retract `F` (e.g. a direct summand),
  `F_β = F ∩ G_β`.

Divisible part `D`:
* `exists_pow_nsmul_eq_of_mem_divisiblePart` (`mem_divisiblePart_iff_exists_nsmul` is in the
  core, `Filtration/Divisible.lean`),
  `exists_nsmul_eq_of_mem_divisiblePart` : elements of `D` have roots in `D` (for every `n ≠ 0`
  when `G` is `p`-primary and `p` is prime); `map_nsmul_divisiblePart`.
* `divisibleByNat_divisiblePart`, `divisibleByInt_divisiblePart` : `DivisibleBy` structures on
  `↥(divisiblePart p G)` over `ℕ` and `ℤ` (`def`s, to be enabled locally).
* `le_divisiblePart_of_forall_exists_nsmul`, `divisiblePart_eq_top_iff`,
  `divisiblePart_divisiblePart`.
* `map_divisiblePart_le` (homomorphisms map `D` into `D`), `divisiblePart_map_equiv`,
  `divisiblePart_prod`.
* `isReduced_iff_forall_ulmHeight_eq_top`, `IsReduced.ulmHeight_eq_top_iff`,
  `isReduced_of_pow_nsmul_eq_zero` (bounded groups are reduced).

Heights:
* `ulmHeight_lt_top_iff`, `ulmHeight_lt_coe_reducedLength_iff` (the order lemmas
  `le_ulmHeight_iff`, `ulmHeight_le_ulmHeight_iff`, `coe_lt_ulmHeight_iff` are in the core
  file `Filtration/Height.lean`).
* `ulmHeight_sub_eq_of_ne`, `coe_add_natCast_le_ulmHeight_pow_nsmul`.
* the ultrametric family: `le_ulmHeight_add`, `le_ulmHeight_sub`, `le_ulmHeight_sum`,
  `min_ulmHeight_le_ulmHeight_sub`, `min_ulmHeight_add_le`, `ulmHeight_add_eq_left_of_lt`,
  `ulmHeight_add_eq_of_ne` (`h(x+y) = min` when `h x ≠ h y`), `ulmHeight_add_of_eq_top`
  (adding an element of `D` does not change the height).
* `Sufficiency.O2.min_ulmHeight_add_of_le` : adding an element of height `≥ θ` does not change
  the height below `θ`.
* multiples: `ulmHeight_lt_ulmHeight_nsmul` (`h(px) > h x` unless `h x = ⊤`),
  `ulmHeight_add_natCast_le_ulmHeight_pow_nsmul` (`h(p^n x) ≥ h x + n`),
  `ulmHeight_nsmul_of_coprime`, `ulmHeight_zsmul_of_coprime` (multiples prime to `p` keep the
  height in a `p`-primary group).
* (F) ([Sc, Lemma 2.2]) from a complement `IsCompl D R`:
  `ulmSubgroup_eq_sup_of_isCompl` (`G_β = D ⊔ R_β`),
  `ulmHeight_add_of_isCompl` (`h(u + r) = h_R(r)`), via the retraction `projOfIsCompl`.
* maps: `ulmHeight_map_eq_of_leftInverse`, `ulmHeight_coe_eq_of_retraction`, `ulmHeight_prod`;
  subgroups: `ulmSubgroup_map_subtype_le`, `divisiblePart_map_subtype_le`.
-/

universe u v

open Order

namespace AbelianPGroups

variable {p : ℕ} {G : Type u} [AddCommGroup G]

/-! ### The filtration at `β + n`, at limits, and its strict decrease -/

section Filtration

/-- `x ∈ G_{β+n}` iff `x = p^n y` for some `y ∈ G_β`. -/
theorem mem_ulmSubgroup_add_natCast {β : Ordinal.{u}} {n : ℕ} {x : G} :
    x ∈ ulmSubgroup p G (β + n) ↔ ∃ y ∈ ulmSubgroup p G β, p ^ n • y = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp [Nat.cast_succ, ← add_assoc, mem_ulmSubgroup_add_one, ih, pow_succ, mul_nsmul]

/-- `G_{β+n} = p^n G_β`. -/
theorem ulmSubgroup_add_natCast (β : Ordinal.{u}) (n : ℕ) :
    ulmSubgroup p G (β + n) = (ulmSubgroup p G β).map (nsmulAddMonoidHom (p ^ n)) := by
  ext x
  rw [mem_ulmSubgroup_add_natCast, AddSubgroup.mem_map]
  rfl

/-- `p^n G_β ≤ G_{β+n}`, elementwise. -/
theorem pow_nsmul_mem_ulmSubgroup_add_natCast {β : Ordinal.{u}} {x : G}
    (hx : x ∈ ulmSubgroup p G β) (n : ℕ) : p ^ n • x ∈ ulmSubgroup p G (β + n) :=
  mem_ulmSubgroup_add_natCast.2 ⟨x, hx, rfl⟩

/-- `x ∈ G_n` iff `x` is divisible by `p^n` in `G`. -/
theorem mem_ulmSubgroup_natCast {n : ℕ} {x : G} :
    x ∈ ulmSubgroup p G n ↔ ∃ y : G, p ^ n • y = x := by
  rw [← zero_add (n : Ordinal.{u}), mem_ulmSubgroup_add_natCast, ulmSubgroup_zero]
  simp

/-- `G_λ = ⋂_{γ<λ} G_γ` for a limit `λ`, with the bounded-binder `iInf`. -/
theorem ulmSubgroup_eq_iInf_lt_of_isSuccLimit {l : Ordinal.{u}} (hl : IsSuccLimit l) :
    ulmSubgroup p G l = ⨅ γ < l, ulmSubgroup p G γ := by
  ext x
  rw [mem_ulmSubgroup_of_isSuccLimit hl]
  simp only [AddSubgroup.mem_iInf]

/-- `G_ω = ⋂_n G_n = ⋂_n p^n G`. -/
theorem ulmSubgroup_omega0 :
    ulmSubgroup p G Ordinal.omega0.{u} = ⨅ n : ℕ, ulmSubgroup p G n := by
  ext x
  rw [mem_ulmSubgroup_of_isSuccLimit Ordinal.isSuccLimit_omega0, AddSubgroup.mem_iInf]
  refine ⟨fun h n => h n (Ordinal.natCast_lt_omega0 n), fun h γ hγ => ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hγ
  exact h n

/-- `x ∈ G_ω` iff `x` is divisible by every power of `p` in `G`. -/
theorem mem_ulmSubgroup_omega0 {x : G} :
    x ∈ ulmSubgroup p G Ordinal.omega0.{u} ↔ ∀ n : ℕ, ∃ y : G, p ^ n • y = x := by
  rw [ulmSubgroup_omega0, AddSubgroup.mem_iInf]
  exact forall_congr' fun _ => mem_ulmSubgroup_natCast

open scoped Ordinal in
/-- A direct sum of groups `β i` each killed by `p ^ N i` has `G_ω = 0`. -/
theorem ulmSubgroup_omega0_directSum_eq_bot {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommGroup (β i)] (N : ι → ℕ) (hN : ∀ i (x : β i), p ^ N i • x = 0) :
    ulmSubgroup p (DirectSum ι β) ω = ⊥ := by
  refine eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 (DFinsupp.ext fun i => ?_)
  obtain ⟨y, rfl⟩ := mem_ulmSubgroup_omega0.1 hx (N i)
  rw [DFinsupp.nsmul_apply, hN, DFinsupp.zero_apply]

/-- Below the length `λ = reducedLength p G` the filtration strictly decreases:
if `β < γ` and `β < λ` then `G_γ < G_β`. -/
theorem ulmSubgroup_lt_ulmSubgroup_of_lt {β γ : Ordinal.{u}} (h : β < γ)
    (hβ : β < reducedLength p G) : ulmSubgroup p G γ < ulmSubgroup p G β :=
  lt_of_le_of_lt (ulmSubgroup_le_of_le (Order.add_one_le_iff.2 h))
    (lt_of_le_of_ne (ulmSubgroup_add_one_le β) (ulmSubgroup_add_one_ne_of_lt hβ))

end Filtration

/-! ### The divisible part: roots, maps, divisibility -/

section Divisible

/-- Elements of `D` have `p^n`-th roots in `D`. -/
theorem exists_pow_nsmul_eq_of_mem_divisiblePart {x : G} (hx : x ∈ divisiblePart p G) (n : ℕ) :
    ∃ y ∈ divisiblePart p G, p ^ n • y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, rfl⟩ := mem_divisiblePart_iff_exists_nsmul.1 hx
    obtain ⟨y, hy, rfl⟩ := ih hz
    exact ⟨y, hy, by rw [pow_succ, mul_nsmul]⟩

/-- A subgroup in which every element is `p` times an element of the subgroup lies in `D`
(`D` is the largest such subgroup). -/
theorem le_divisiblePart_of_forall_exists_nsmul {H : AddSubgroup G}
    (h : ∀ x ∈ H, ∃ y ∈ H, p • y = x) : H ≤ divisiblePart p G :=
  le_divisiblePart_of_le_mulP fun x hx => mem_mulP.2 (h x hx)

/-- `G` is its own divisible part iff `pG = G`. -/
theorem divisiblePart_eq_top_iff :
    divisiblePart p G = ⊤ ↔ ∀ x : G, ∃ y : G, p • y = x := by
  refine ⟨fun h x => ?_, fun h => eq_top_iff.2 <| le_divisiblePart_of_forall_exists_nsmul
    fun x _ => (h x).imp fun y hy => ⟨AddSubgroup.mem_top y, hy⟩⟩
  obtain ⟨y, -, hy⟩ := mem_divisiblePart_iff_exists_nsmul.1 (h ▸ AddSubgroup.mem_top x)
  exact ⟨y, hy⟩

/-- The divisible part of `D`, read inside `D`, is all of `D`. -/
theorem divisiblePart_divisiblePart : divisiblePart p (divisiblePart p G) = ⊤ := by
  refine divisiblePart_eq_top_iff.2 fun x => ?_
  obtain ⟨y, hy, hyx⟩ := mem_divisiblePart_iff_exists_nsmul.1 x.2
  exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using hyx)⟩

/-- Homomorphisms map the divisible part into the divisible part: `f(D_G) ≤ D_H`. (No universe
constraint: the proof goes through `pD = D`, not through the filtration.) -/
theorem map_divisiblePart_le {H : Type v} [AddCommGroup H] (f : G →+ H) :
    (divisiblePart p G).map f ≤ divisiblePart p H := by
  refine le_divisiblePart_of_forall_exists_nsmul ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_divisiblePart_iff_exists_nsmul.1 hx
  exact ⟨f y, ⟨y, hy, rfl⟩, (map_nsmul f p y).symm⟩

/-- `f x ∈ D_H` whenever `x ∈ D_G`. -/
theorem map_mem_divisiblePart {H : Type v} [AddCommGroup H] (f : G →+ H) {x : G}
    (hx : x ∈ divisiblePart p G) : f x ∈ divisiblePart p H :=
  map_divisiblePart_le f ⟨x, hx, rfl⟩

/-- An additive isomorphism carries `D_G` onto `D_H`. -/
theorem divisiblePart_map_equiv {H : Type v} [AddCommGroup H] (e : G ≃+ H) :
    (divisiblePart p G).map e.toAddMonoidHom = divisiblePart p H := by
  refine le_antisymm (map_divisiblePart_le _) fun y hy => ⟨e.symm y, ?_, by simp⟩
  exact map_mem_divisiblePart e.symm.toAddMonoidHom hy

/-- Membership in `D` is invariant under additive isomorphisms. -/
theorem map_mem_divisiblePart_equiv_iff {H : Type v} [AddCommGroup H] (e : G ≃+ H) {x : G} :
    e x ∈ divisiblePart p H ↔ x ∈ divisiblePart p G := by
  refine ⟨fun h => ?_, map_mem_divisiblePart e.toAddMonoidHom⟩
  simpa using map_mem_divisiblePart (p := p) e.symm.toAddMonoidHom h

/-- **Bézout on a `p`-power torsion element.** If `p^k • x = 0` and `n` is prime to `p`, then
`x = m • (n • x)` for some integer `m`. -/
theorem exists_zsmul_nsmul_eq_of_coprime {x : G} {k n : ℕ} (hx : p ^ k • x = 0)
    (hn : n.Coprime p) : ∃ m : ℤ, m • (n • x) = x := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right k hn)
  refine ⟨u, ?_⟩
  calc u • (n • x) = (u * n + v * ((p ^ k : ℕ) : ℤ)) • x := by
        rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hx, zsmul_zero,
          add_zero]
    _ = x := by rw [huv, one_zsmul]

/-- If `p^k • x = 0`, `n` is prime to `p` and `n • x ∈ H`, then `x ∈ H`, for any subgroup
`H`. -/
theorem mem_of_nsmul_mem_of_coprime {H : AddSubgroup G} {x : G} {k n : ℕ} (hx : p ^ k • x = 0)
    (hn : n.Coprime p) (h : n • x ∈ H) : x ∈ H := by
  obtain ⟨m, hm⟩ := exists_zsmul_nsmul_eq_of_coprime hx hn
  rw [← hm]
  exact H.zsmul_mem h m

/-- In a `p`-primary group, multiplication by an `n` prime to `p` neither creates nor destroys
membership in a subgroup. -/
theorem nsmul_mem_iff_of_coprime [IsPPrimary p G] {H : AddSubgroup G} {x : G} {n : ℕ}
    (hn : n.Coprime p) : n • x ∈ H ↔ x ∈ H := by
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  exact ⟨mem_of_nsmul_mem_of_coprime hk hn, fun h => H.nsmul_mem h n⟩

/-- In a `p`-primary group, an element `x` of `D` has an `n`-th root in `D` for every `n` prime
to `p`. -/
theorem exists_nsmul_eq_of_mem_divisiblePart_of_coprime [IsPPrimary p G] {x : G}
    (hx : x ∈ divisiblePart p G) {n : ℕ} (hn : n.Coprime p) :
    ∃ y ∈ divisiblePart p G, n • y = x := by
  obtain ⟨k, hk⟩ := IsPPrimary.exists_pow (p := p) x
  obtain ⟨m, hm⟩ := exists_zsmul_nsmul_eq_of_coprime hk hn
  exact ⟨m • x, (divisiblePart p G).zsmul_mem hx m, by rw [smul_comm, hm]⟩

/-- **Elements of `D` have roots in `D`.** In a `p`-primary group (`p` prime), every element of
the divisible part is `n` times an element of the divisible part, for every `n ≠ 0`.
Primality is not used: `[Fact p.Prime]` is the library convention, and the proof only needs
`p ≠ 1` (for `p = 0` the divisible part is `0`, for `p = 1` the group is `0`). -/
theorem exists_nsmul_eq_of_mem_divisiblePart [IsPPrimary p G] [hp : Fact p.Prime] {x : G}
    (hx : x ∈ divisiblePart p G) {n : ℕ} (hn : n ≠ 0) :
    ∃ y ∈ divisiblePart p G, n • y = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.one_lt.ne'
  obtain ⟨z, hz, rfl⟩ := exists_nsmul_eq_of_mem_divisiblePart_of_coprime hx
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm).symm
  obtain ⟨y, hy, rfl⟩ := exists_pow_nsmul_eq_of_mem_divisiblePart hz e
  exact ⟨y, hy, by rw [mul_nsmul]⟩

/-- In a `p`-primary group (`p` prime), `nD = D` for every `n ≠ 0`. Primality is not used
(library convention; see `exists_nsmul_eq_of_mem_divisiblePart`). -/
theorem map_nsmul_divisiblePart [IsPPrimary p G] [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    (divisiblePart p G).map (nsmulAddMonoidHom n) = divisiblePart p G :=
  le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ hy => (divisiblePart p G).nsmul_mem hy n)
    fun _ hx => exists_nsmul_eq_of_mem_divisiblePart hx hn

/-- The divisible part of a `p`-primary group (`p` prime) is divisible by every nonzero natural
number, as a Mathlib `DivisibleBy` structure (the roots are chosen).

This is a `def`, not an instance: roots in `D` are not unique (in `ℤ(p^∞)` they differ by socle
elements), so a second route to a `DivisibleBy ↥D` structure would be propositionally unequal to
this one. Enable it locally with `letI` or `attribute [local instance]`; the `Prop` content is
`exists_nsmul_eq_of_mem_divisiblePart`. Primality is not used (library convention). -/
@[instance_reducible]
noncomputable def divisibleByNat_divisiblePart [IsPPrimary p G] [Fact p.Prime] :
    DivisibleBy (divisiblePart p G) ℕ :=
  divisibleByOfSMulRightSurj _ _ fun {_} hn y => by
    obtain ⟨z, hz, hzy⟩ := exists_nsmul_eq_of_mem_divisiblePart y.2 hn
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using hzy)⟩

/-- The divisible part of a `p`-primary group (`p` prime) is a divisible group: `DivisibleBy`
over `ℤ`. Not an instance, for
the reason given at `divisibleByNat_divisiblePart`; primality is not used. -/
@[instance_reducible]
noncomputable def divisibleByInt_divisiblePart [IsPPrimary p G] [Fact p.Prime] :
    DivisibleBy (divisiblePart p G) ℤ :=
  letI := divisibleByNat_divisiblePart (p := p) (G := G)
  AddGroup.divisibleByIntOfDivisibleByNat _

/-- `G` is reduced iff its only element of height `⊤` is `0`. -/
theorem isReduced_iff_forall_ulmHeight_eq_top :
    IsReduced p G ↔ ∀ x : G, ulmHeight p G x = ⊤ → x = 0 := by
  rw [IsReduced, AddSubgroup.eq_bot_iff_forall]
  exact forall_congr' fun x => by rw [ulmHeight_eq_top_iff]

/-- In a reduced group, `h x = ⊤ ↔ x = 0`. -/
theorem IsReduced.ulmHeight_eq_top_iff (h : IsReduced p G) {x : G} :
    ulmHeight p G x = ⊤ ↔ x = 0 :=
  ⟨isReduced_iff_forall_ulmHeight_eq_top.1 h x, fun hx => hx ▸ ulmHeight_zero⟩

/-- In a reduced group every nonzero element has an ordinal height. (The reducedness
hypothesis is necessary: nonzero elements of `D` have height `⊤`.) -/
theorem IsReduced.exists_ulmHeight_eq_coe (h : IsReduced p G) {x : G} (hx : x ≠ 0) :
    ∃ β : Ordinal.{u}, ulmHeight p G x = β :=
  WithTop.ne_top_iff_exists.1 (mt h.ulmHeight_eq_top_iff.1 hx) |>.imp fun _ h => h.symm

/-- A group of bounded exponent (`p^k G = 0`) is reduced. -/
theorem isReduced_of_pow_nsmul_eq_zero (k : ℕ) (h : ∀ x : G, p ^ k • x = 0) :
    IsReduced p G := by
  refine isReduced_iff_exists_ulmSubgroup_eq_bot.2 ⟨k, ?_⟩
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := mem_ulmSubgroup_natCast.1 hx
  exact h y

end Divisible

/-! ### Heights -/

section Height

/-- `h x < ⊤` iff `x` is not in the divisible part. -/
theorem ulmHeight_lt_top_iff {x : G} : ulmHeight p G x < ⊤ ↔ x ∉ divisiblePart p G := by
  rw [lt_top_iff_ne_top, Ne, ulmHeight_eq_top_iff]

/-- Every height below `⊤` is below the length `λ = reducedLength p G`:
`h x < λ ↔ x ∉ D`. -/
theorem ulmHeight_lt_coe_reducedLength_iff {x : G} :
    ulmHeight p G x < (reducedLength p G : WithTop Ordinal.{u}) ↔ x ∉ divisiblePart p G := by
  rw [ulmHeight_lt_coe_iff, ulmSubgroup_reducedLength]

/-- `n ≤ h x` iff `x` is divisible by `p^n` in `G`. -/
theorem natCast_le_ulmHeight_iff {n : ℕ} {x : G} :
    ((n : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p G x ↔
      ∃ y : G, p ^ n • y = x := by
  rw [coe_le_ulmHeight_iff, mem_ulmSubgroup_natCast]

/-- `ω ≤ h x` iff `x` is divisible by every power of `p` in `G`. -/
theorem omega0_le_ulmHeight_iff {x : G} :
    (Ordinal.omega0.{u} : WithTop Ordinal.{u}) ≤ ulmHeight p G x ↔
      ∀ n : ℕ, ∃ y : G, p ^ n • y = x := by
  rw [coe_le_ulmHeight_iff, mem_ulmSubgroup_omega0]

/-- A common lower bound of `h x` and `h y` bounds `h (x + y)`. -/
theorem le_ulmHeight_add {a : WithTop Ordinal.{u}} {x y : G} (hx : a ≤ ulmHeight p G x)
    (hy : a ≤ ulmHeight p G y) : a ≤ ulmHeight p G (x + y) :=
  (le_min hx hy).trans (min_ulmHeight_le_ulmHeight_add x y)

/-- A common lower bound of `h x` and `h y` bounds `h (x - y)`. -/
theorem le_ulmHeight_sub {a : WithTop Ordinal.{u}} {x y : G} (hx : a ≤ ulmHeight p G x)
    (hy : a ≤ ulmHeight p G y) : a ≤ ulmHeight p G (x - y) := by
  rw [sub_eq_add_neg]
  exact le_ulmHeight_add hx (by rwa [ulmHeight_neg])

/-- Ultrametric inequality for differences: `min (h x) (h y) ≤ h (x - y)`. -/
theorem min_ulmHeight_le_ulmHeight_sub (x y : G) :
    min (ulmHeight p G x) (ulmHeight p G y) ≤ ulmHeight p G (x - y) :=
  le_ulmHeight_sub (min_le_left _ _) (min_le_right _ _)

/-- `h (x - y) = h (y - x)`. -/
theorem ulmHeight_sub_comm (x y : G) : ulmHeight p G (x - y) = ulmHeight p G (y - x) := by
  rw [← neg_sub, ulmHeight_neg]

/-- The ultrametric inequality read backwards: `min (h (x + y)) (h y) ≤ h x`. -/
theorem min_ulmHeight_add_le (x y : G) :
    min (ulmHeight p G (x + y)) (ulmHeight p G y) ≤ ulmHeight p G x := by
  simpa using min_ulmHeight_le_ulmHeight_sub (p := p) (x + y) y

/-- A common lower bound of the heights of the terms bounds the height of a finite sum. -/
theorem le_ulmHeight_sum {ι : Type*} (s : Finset ι) (f : ι → G) {a : WithTop Ordinal.{u}}
    (h : ∀ i ∈ s, a ≤ ulmHeight p G (f i)) : a ≤ ulmHeight p G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_ulmHeight_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Integer multiples do not lower heights. -/
theorem ulmHeight_le_ulmHeight_zsmul (n : ℤ) (x : G) :
    ulmHeight p G x ≤ ulmHeight p G (n • x) :=
  ulmHeight_le_ulmHeight_iff.2 fun β h => (ulmSubgroup p G β).zsmul_mem h n

/-- **Strict ultrametric law.** If `h x < h y` then `h (x + y) = h x`. -/
theorem ulmHeight_add_eq_left_of_lt {x y : G} (h : ulmHeight p G x < ulmHeight p G y) :
    ulmHeight p G (x + y) = ulmHeight p G x :=
  le_antisymm (not_lt.1 fun hlt => (lt_min hlt h).not_ge (min_ulmHeight_add_le x y))
    ((min_eq_left h.le).symm.trans_le (min_ulmHeight_le_ulmHeight_add x y))

/-- If `h y < h x` then `h (x + y) = h y`. -/
theorem ulmHeight_add_eq_right_of_lt {x y : G} (h : ulmHeight p G y < ulmHeight p G x) :
    ulmHeight p G (x + y) = ulmHeight p G y := by
  rw [add_comm]
  exact ulmHeight_add_eq_left_of_lt h

namespace Sufficiency.O2

/-- Adding an element of height `≥ θ` does not change the height below `θ`. -/
theorem min_ulmHeight_add_of_le {θ : WithTop Ordinal.{u}} {t s : G} (hs : θ ≤ ulmHeight p G s) :
    min (ulmHeight p G (t + s)) θ = min (ulmHeight p G t) θ := by
  rcases lt_or_ge (ulmHeight p G t) θ with ht | ht
  · rw [ulmHeight_add_eq_left_of_lt (ht.trans_le hs)]
  · rw [min_eq_right ht, min_eq_right ((le_min ht hs).trans (min_ulmHeight_le_ulmHeight_add t s))]

end Sufficiency.O2

/-- **`h (x + y) = min (h x) (h y)` when the heights differ** (including when one of them is
`⊤`). -/
theorem ulmHeight_add_eq_of_ne {x y : G} (h : ulmHeight p G x ≠ ulmHeight p G y) :
    ulmHeight p G (x + y) = min (ulmHeight p G x) (ulmHeight p G y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ulmHeight_add_eq_left_of_lt h, min_eq_left h.le]
  · rw [ulmHeight_add_eq_right_of_lt h, min_eq_right h.le]

/-- `h (x - y) = min (h x) (h y)` when the heights differ. -/
theorem ulmHeight_sub_eq_of_ne {x y : G} (h : ulmHeight p G x ≠ ulmHeight p G y) :
    ulmHeight p G (x - y) = min (ulmHeight p G x) (ulmHeight p G y) := by
  rw [sub_eq_add_neg, ulmHeight_add_eq_of_ne (by rwa [ulmHeight_neg]), ulmHeight_neg]

/-- Adding an element of height `⊤` (an element of `D`) does not change the height. -/
theorem ulmHeight_add_of_eq_top {x y : G} (hy : ulmHeight p G y = ⊤) :
    ulmHeight p G (x + y) = ulmHeight p G x := by
  by_cases hx : ulmHeight p G x = ⊤
  · rw [hx]
    exact top_le_iff.1 (le_ulmHeight_add hx.ge hy.ge)
  · exact ulmHeight_add_eq_left_of_lt ((lt_top_iff_ne_top.2 hx).trans_eq hy.symm)

/-- Adding an element of the divisible part does not change the height. -/
theorem ulmHeight_add_of_mem_divisiblePart {x y : G} (hy : y ∈ divisiblePart p G) :
    ulmHeight p G (x + y) = ulmHeight p G x :=
  ulmHeight_add_of_eq_top (ulmHeight_eq_top_iff.2 hy)

/-- **`h (p x) > h x` unless `h x = ⊤`.** -/
theorem ulmHeight_lt_ulmHeight_nsmul {x : G} (hx : ulmHeight p G x ≠ ⊤) :
    ulmHeight p G x < ulmHeight p G (p • x) := by
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 hx
  refine lt_of_lt_of_le ?_ (ulmHeight_add_one_le_ulmHeight_nsmul x)
  rw [← hβ, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe]
  exact Order.lt_add_one_iff.2 le_rfl

/-- `h (p^n x) ≥ h x + n` (read as `⊤` when `h x = ⊤`). -/
theorem ulmHeight_add_natCast_le_ulmHeight_pow_nsmul (n : ℕ) (x : G) :
    ulmHeight p G x + n ≤ ulmHeight p G (p ^ n • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, pow_succ, mul_nsmul]
    exact (add_le_add_left ih 1).trans (ulmHeight_add_one_le_ulmHeight_nsmul _)

/-- `h (p^n x) ≥ β + n` when `h x ≥ β`, in the `Ordinal`-cast form used by
`natCast_le_ulmHeight_iff` and `ulmSubgroup_add_natCast` (companion of
`ulmHeight_add_natCast_le_ulmHeight_pow_nsmul`, which uses `WithTop`'s own cast of `n`). -/
theorem coe_add_natCast_le_ulmHeight_pow_nsmul {β : Ordinal.{u}} {x : G} (n : ℕ)
    (hx : (β : WithTop Ordinal.{u}) ≤ ulmHeight p G x) :
    ((β + n : Ordinal.{u}) : WithTop Ordinal.{u}) ≤ ulmHeight p G (p ^ n • x) := by
  calc ((β + n : Ordinal.{u}) : WithTop Ordinal.{u}) = (β : WithTop Ordinal.{u}) + n := by
        rw [WithTop.coe_add, WithTop.coe_natCast]
    _ ≤ ulmHeight p G x + n := by gcongr
    _ ≤ _ := ulmHeight_add_natCast_le_ulmHeight_pow_nsmul n x

/-- In a `p`-primary group, multiplication by `n` prime to `p` keeps the height. -/
theorem ulmHeight_nsmul_of_coprime [IsPPrimary p G] {n : ℕ} (hn : n.Coprime p) (x : G) :
    ulmHeight p G (n • x) = ulmHeight p G x :=
  le_antisymm (ulmHeight_le_ulmHeight_iff.2 fun _ h => (nsmul_mem_iff_of_coprime hn).1 h)
    (ulmHeight_le_ulmHeight_nsmul n x)

/-- In a `p`-primary group (`p` prime), multiplication by `n` not divisible by `p` keeps the
height. -/
theorem ulmHeight_nsmul_of_not_dvd [IsPPrimary p G] [hp : Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n)
    (x : G) : ulmHeight p G (n • x) = ulmHeight p G x :=
  ulmHeight_nsmul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn).symm x

/-- In a `p`-primary group, multiplication by an integer `n` with `|n|` prime to `p` keeps the
height. -/
theorem ulmHeight_zsmul_of_coprime [IsPPrimary p G] {n : ℤ} (hn : n.natAbs.Coprime p) (x : G) :
    ulmHeight p G (n • x) = ulmHeight p G x := by
  rcases Int.natAbs_eq n with h | h <;> rw [h] <;>
    simp only [neg_zsmul, ulmHeight_neg, natCast_zsmul, ulmHeight_nsmul_of_coprime hn]

/-- In a `p`-primary group, `n • x ∈ D ↔ x ∈ D` for `n` prime to `p`. -/
theorem nsmul_mem_divisiblePart_iff_of_coprime [IsPPrimary p G] {n : ℕ} (hn : n.Coprime p)
    {x : G} : n • x ∈ divisiblePart p G ↔ x ∈ divisiblePart p G :=
  nsmul_mem_iff_of_coprime hn

/-- Inside `D`, every element has height `⊤` (read in `D` itself). -/
theorem ulmHeight_divisiblePart_eq_top (y : divisiblePart p G) :
    ulmHeight p (divisiblePart p G) y = ⊤ := by
  rw [ulmHeight_eq_top_iff, divisiblePart_divisiblePart]
  exact AddSubgroup.mem_top y

end Height

/-! ### Retracts, summands and products -/

section Maps

variable {H : Type u} [AddCommGroup H]

/-- A homomorphism with a left inverse preserves heights: if `g ∘ f = id` then
`h_H (f x) = h_G x`. (So a direct summand, or any retract, carries the heights of the whole
group.) -/
theorem ulmHeight_map_eq_of_leftInverse (f : G →+ H) (g : H →+ G) (hgf : ∀ x, g (f x) = x)
    (x : G) : ulmHeight p H (f x) = ulmHeight p G x := by
  refine le_antisymm ?_ (ulmHeight_le_ulmHeight_map f x)
  simpa [hgf] using ulmHeight_le_ulmHeight_map (p := p) g (f x)

/-- Level form of `ulmHeight_map_eq_of_leftInverse`: `f x ∈ H_β ↔ x ∈ G_β`. -/
theorem map_mem_ulmSubgroup_iff_of_leftInverse (f : G →+ H) (g : H →+ G)
    (hgf : ∀ x, g (f x) = x) {β : Ordinal.{u}} {x : G} :
    f x ∈ ulmSubgroup p H β ↔ x ∈ ulmSubgroup p G β := by
  rw [← coe_le_ulmHeight_iff, ← coe_le_ulmHeight_iff, ulmHeight_map_eq_of_leftInverse f g hgf]

/-- For a retract `F` of `G` (a subgroup with a retraction `r : G →+ F`, e.g. a direct summand),
the height inside `F` equals the height in `G`. -/
theorem ulmHeight_coe_eq_of_retraction {F : AddSubgroup G} (r : G →+ F) (hr : ∀ y : F, r y = y)
    (y : F) : ulmHeight p F y = ulmHeight p G y :=
  (ulmHeight_map_eq_of_leftInverse F.subtype r hr y).symm

/-- For any subgroup `F`, `F_β ≤ F ∩ G_β` (as subgroups of `G`). Equality needs more, e.g. a
retraction (`ulmSubgroup_map_subtype_eq_of_retraction`): `F` sees fewer roots than `G`. -/
theorem ulmSubgroup_map_subtype_le (F : AddSubgroup G) (β : Ordinal.{u}) :
    (ulmSubgroup p F β).map F.subtype ≤ F ⊓ ulmSubgroup p G β :=
  le_inf (fun _ ⟨y, _, hy⟩ => hy ▸ y.2) (map_ulmSubgroup_le F.subtype β)

/-- For any subgroup `F`, `D_F ≤ F ∩ D_G` (as subgroups of `G`). -/
theorem divisiblePart_map_subtype_le (F : AddSubgroup G) :
    (divisiblePart p F).map F.subtype ≤ F ⊓ divisiblePart p G :=
  le_inf (fun _ ⟨y, _, hy⟩ => hy ▸ y.2) (map_divisiblePart_le F.subtype)

/-- For a retract `F` of `G`, `F_β = F ∩ G_β` (as subgroups of `G`). -/
theorem ulmSubgroup_map_subtype_eq_of_retraction {F : AddSubgroup G} (r : G →+ F)
    (hr : ∀ y : F, r y = y) (β : Ordinal.{u}) :
    (ulmSubgroup p F β).map F.subtype = F ⊓ ulmSubgroup p G β := by
  refine le_antisymm (ulmSubgroup_map_subtype_le F β) fun x hx => ?_
  obtain ⟨hxF, hxβ⟩ := AddSubgroup.mem_inf.1 hx
  exact ⟨⟨x, hxF⟩, (map_mem_ulmSubgroup_iff_of_leftInverse F.subtype r hr).1 hxβ, rfl⟩

/-! #### Fact (F) from a complement of `D`

For a complement `R` of the divisible part (`IsCompl (divisiblePart p G) R`), the projection
along `D` is a retraction `G →+ R` (Mathlib's `Submodule.projectionOnto` over `ℤ`), so the
retraction lemmas above give (F) of [Sc, Lemma 2.2]: `G_β = D ⊕ R_β` and
`h(u + r) = h_R(r)`. -/

/-- A complement of `D`, read as a complement of `ℤ`-submodules (in the order used by
`Submodule.projectionOnto`). -/
theorem isCompl_toIntSubmodule_of_isCompl {R : AddSubgroup G}
    (h : IsCompl (divisiblePart p G) R) :
    IsCompl (AddSubgroup.toIntSubmodule R) (AddSubgroup.toIntSubmodule (divisiblePart p G)) :=
  (AddSubgroup.toIntSubmodule.isCompl_iff.1 h).symm

/-- The projection onto a complement `R` of `D` along `D`, as a retraction `G →+ R`
(`projOfIsCompl_apply_coe`). -/
noncomputable def projOfIsCompl {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R) :
    G →+ R where
  toFun x := ⟨(Submodule.projectionOnto _ _ (isCompl_toIntSubmodule_of_isCompl h) x : G),
    (Submodule.projectionOnto _ _ (isCompl_toIntSubmodule_of_isCompl h) x).2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- `projOfIsCompl` is a retraction: it fixes `R`. -/
theorem projOfIsCompl_apply_coe {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R)
    (r : R) : projOfIsCompl h (r : G) = r :=
  Subtype.ext (congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (isCompl_toIntSubmodule_of_isCompl h) ⟨r, r.2⟩))

/-- **Fact (F), height form.** If `R` is a complement of `D`, `u ∈ D` and `r ∈ R`, then
`h_G(u + r) = h_R(r)` (the height of `r` read inside `R`). -/
theorem ulmHeight_add_of_isCompl {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R)
    {u : G} (hu : u ∈ divisiblePart p G) (r : R) :
    ulmHeight p G (u + r) = ulmHeight p R r := by
  rw [add_comm, ulmHeight_add_of_mem_divisiblePart hu,
    ulmHeight_coe_eq_of_retraction (projOfIsCompl h) (projOfIsCompl_apply_coe h)]

/-- **Fact (F), level form.** If `R` is a complement of `D`, then `G_β = D ⊔ R_β` (with `R_β`
the filtration of `R` itself, mapped into `G`). -/
theorem ulmSubgroup_eq_sup_of_isCompl {R : AddSubgroup G} (h : IsCompl (divisiblePart p G) R)
    (β : Ordinal.{u}) :
    ulmSubgroup p G β = divisiblePart p G ⊔ (ulmSubgroup p R β).map R.subtype := by
  have hR := ulmSubgroup_map_subtype_eq_of_retraction (p := p) (projOfIsCompl h)
    (projOfIsCompl_apply_coe h) β
  refine le_antisymm (fun x hx => ?_)
    (sup_le (divisiblePart_le_ulmSubgroup β) (hR.le.trans inf_le_right))
  obtain ⟨u, hu, r, hr, rfl⟩ := AddSubgroup.mem_sup.1 (h.sup_eq_top ▸ AddSubgroup.mem_top x)
  have hrβ : r ∈ ulmSubgroup p G β := by
    simpa using (ulmSubgroup p G β).sub_mem hx (divisiblePart_le_ulmSubgroup β hu)
  exact AddSubgroup.mem_sup.2 ⟨u, hu, r, hR.ge ⟨hr, hrβ⟩, rfl⟩

/-- The filtration of a product: `(G × H)_β = G_β × H_β`. -/
theorem ulmSubgroup_prod (β : Ordinal.{u}) :
    ulmSubgroup p (G × H) β = (ulmSubgroup p G β).prod (ulmSubgroup p H β) := by
  refine le_antisymm (fun z hz => AddSubgroup.mem_prod.2
    ⟨map_ulmSubgroup_le (AddMonoidHom.fst G H) β ⟨z, hz, rfl⟩,
      map_ulmSubgroup_le (AddMonoidHom.snd G H) β ⟨z, hz, rfl⟩⟩) fun z hz => ?_
  obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.1 hz
  simpa using add_mem (map_ulmSubgroup_le (AddMonoidHom.inl G H) β ⟨_, hx, rfl⟩)
    (map_ulmSubgroup_le (AddMonoidHom.inr G H) β ⟨_, hy, rfl⟩)

/-- The height in a product is the minimum of the heights of the coordinates. -/
theorem ulmHeight_prod (x : G) (y : H) :
    ulmHeight p (G × H) (x, y) = min (ulmHeight p G x) (ulmHeight p H y) := by
  refine le_antisymm (le_min ?_ ?_) (le_ulmHeight_iff.2 fun β hβ => ?_)
  · simpa using ulmHeight_le_ulmHeight_map (p := p) (AddMonoidHom.fst G H) (x, y)
  · simpa using ulmHeight_le_ulmHeight_map (p := p) (AddMonoidHom.snd G H) (x, y)
  · rw [ulmSubgroup_prod]
    exact AddSubgroup.mem_prod.2 ⟨coe_le_ulmHeight_iff.1 (hβ.trans (min_le_left _ _)),
      coe_le_ulmHeight_iff.1 (hβ.trans (min_le_right _ _))⟩

/-- The divisible part of a product: `D_{G × H} = D_G × D_H`. -/
theorem divisiblePart_prod :
    divisiblePart p (G × H) = (divisiblePart p G).prod (divisiblePart p H) := by
  ext ⟨x, y⟩
  simp only [mem_divisiblePart_iff, ulmSubgroup_prod, AddSubgroup.mem_prod, forall_and]

end Maps

end AbelianPGroups
