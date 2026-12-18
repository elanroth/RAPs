/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Tactic.NormNum.Ordinal
import RAPs.BackForth.Tuples

/-!
# Back-and-forth relations between tuples in abelian groups

For abelian groups `G`, `H` and tuples `ā = (a₁, …, aₖ)` in `G` and `b̄ = (b₁, …, bₖ)` in `H` of
the same length, this file defines the back-and-forth relations `(G, ā) ≤_γ (H, b̄)`, indexed by
countable ordinals `γ`, by recursion on `γ`:

* `(G, ā) ≤_0 (H, b̄)` when `ā` and `b̄` satisfy the same quantifier-free formulas, that is, when
  `aᵢ ↦ bᵢ` extends to an isomorphism `⟨ā⟩ ≅ ⟨b̄⟩` of the generated subgroups;
* `(G, ā) ≤_{γ+1} (H, b̄)` when for every finite tuple `d̄` in `H` there is a tuple `c̄` in `G` of
  the same length with `(H, b̄d̄) ≤_γ (G, āc̄)`: the challenge is posed in the right-hand group,
  answered in the left-hand group, and the two groups change places;
* at a nonzero limit `γ`, `(G, ā) ≤_γ (H, b̄)` when `(G, ā) ≤_β (H, b̄)` for every `β < γ`.

For `γ > 0` this agrees with the definition of Alvir, Csima and MacLean, which asks for an answer
`c̄` at every rank `γ' < γ` at once (`bfRel_positive_iff`). For abelian `p`-groups and `γ ≥ 1`
they are the back-and-forth relations of Ash and Knight, under which `(G, ā) ≤_γ (H, b̄)` says
that every infinitary `Σ_γ` formula true of `b̄` in `H` is true of `ā` in `G`; no logic is
formalized here. The relations need no hypothesis on the groups. Their algebraic
characterization for countable reduced abelian `p`-groups is
`RAPs.BackForth.Characterization`.

## Main definitions

* `BFBase k a b`: the rank-zero relation, an isomorphism `⟨ā⟩ ≅ ⟨b̄⟩` with `aᵢ ↦ bᵢ`.
* `BFRel γ k a b`: the relation `(G, ā) ≤_γ (H, b̄)` between `k`-tuples.
* `BFRelReverse γ k b a`: the relation `(H, b̄) ≤_γ (G, ā)` built in the same recursion; it agrees
  with `BFRel` for the swapped groups (`bfRelReverse_iff_bfRel_swap`).

## Main statements

* `bfRel_zero`, `bfRel_succ`, `bfRel_limit`: the three defining equations.
* `bfRel_positive_iff`: the relation at a positive rank in the form of Alvir, Csima and MacLean.
* `bfRel_antitone`: `≤_γ` implies `≤_β` for `β ≤ γ`.
* `bfRel_reindex`: the relations pass to any selection of coordinates.
* `bfRel_symm_of_isSuccLimit`: at a nonzero limit rank the relation is symmetric.
* `tupleIsoMap_of_bfRel`: every relation yields the isomorphism `⟨b̄⟩ ≅ ⟨ā⟩`.
* `Ordinal.zero_odd_even_limit_cases`: every ordinal is `0`, `2α + 1`, `2α + 2` or a nonzero
  limit, the case split of the characterization.

## Implementation notes

A `k`-tuple is a function `Fin k → G`, and `Fin.append` concatenates tuples. Since a successor
step consults the relation of the previous rank with the groups swapped, the relation and its
mirror image are defined together, as a pair, by `Ordinal.limitRecOn`. Ranks live in
`Ordinal.{0}`, which contains every countable ordinal. `2 * α` is the ordinal product with `2` on
the left, so `2 * α = α` when `α` is a limit (`Ordinal.two_mul_eq_self_of_isSuccLimit`).

## References

* R. Alvir, B. F. Csima and L. MacLean, *Scott complexity of reduced abelian `p`-groups*, Ann. Pure
  Appl. Logic 177 (2026), no. 7, 103727.
* C. J. Ash and J. F. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*, Elsevier,
  2000. Section 15.1.
-/

open Ordinal

universe u

section BFRelDef

variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]

/-! ### Base relation -/

/-- The rank-zero back-and-forth relation: the map `aᵢ ↦ bᵢ` extends to an isomorphism
`⟨ā⟩ ≅ ⟨b̄⟩` of the generated subgroups, equivalently `ā` and `b̄` satisfy the same
quantifier-free formulas. Heights in the ambient groups play no role at rank zero. -/
def BFBase (k : ℕ) (a : Fin k → G) (b : Fin k → H) : Prop :=
  ∃ φ : AddSubgroup.closure (Set.range a) ≃+ AddSubgroup.closure (Set.range b),
    ∀ i : Fin k,
      φ ⟨a i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩ =
        ⟨b i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩

/-- The rank-zero relation is symmetric. -/
theorem BFBase.symm {k : ℕ} {a : Fin k → G} {b : Fin k → H} :
    BFBase k a b → BFBase k b a :=
  fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, fun i ↦ φ.symm_apply_eq.2 (hφ i).symm⟩

/-- The rank-zero relation passes to any selection of coordinates `i ↦ e i`, repetitions
allowed. -/
theorem BFBase.reindex
    {n m : ℕ} {a : Fin n → G} {b : Fin n → H}
    (e : Fin m → Fin n) :
    BFBase n a b → BFBase m (a ∘ e) (b ∘ e) :=
  fun ⟨φ, hφ⟩ ↦ ((TupleIsoMap.ofBase φ hφ).reindex e).toBase.exists_of_subtype

/-! ### The directional back-and-forth system -/

/-- A family of tuple relations from `G` to `H`, simultaneously for every arity. -/
private abbrev BFRelation (G H : Type u) :=
  (k : ℕ) → (Fin k → G) → (Fin k → H) → Prop

/-- The relations `≤_α` from `G` to `H` (first component) and from `H` to `G` (second component),
defined together because a successor step of each consults the other. -/
private noncomputable def bfRelPair :
    (α : Ordinal.{0}) → BFRelation G H × BFRelation H G :=
  fun α =>
    Ordinal.limitRecOn α
      ⟨(fun k a b => BFBase k a b),
        (fun k b a => BFBase k b a)⟩
      (fun _ prev =>
        ⟨(fun k a b =>
            ∀ (m : ℕ) (c : Fin m → H), ∃ d : Fin m → G,
              prev.2 (k + m) (Fin.append b c) (Fin.append a d)),
          (fun k b a =>
            ∀ (m : ℕ) (d : Fin m → G), ∃ c : Fin m → H,
              prev.1 (k + m) (Fin.append a d) (Fin.append b c))⟩)
      (fun α _ prev =>
        ⟨(fun k a b => ∀ β (hβ : β < α), (prev β hβ).1 k a b),
          (fun k b a => ∀ β (hβ : β < α), (prev β hβ).2 k b a)⟩)

/-- The **back-and-forth relation** `(G, ā) ≤_α (H, b̄)`, written `BFRel α k a b` for `k`-tuples
`a` in `G` and `b` in `H`. At rank `0` it is `BFBase`; at `α + 1` every finite challenge `d̄` in
`H` has an answer `c̄` in `G` with `(H, b̄d̄) ≤_α (G, āc̄)`; at a nonzero limit it is the
conjunction of all lower ranks. -/
noncomputable def BFRel (α : Ordinal.{0}) : BFRelation G H :=
  (bfRelPair (G := G) (H := H) α).1

/-- The relation `(H, b̄) ≤_α (G, ā)` in the opposite direction, the second component of the
simultaneous recursion that defines `BFRel`. It is equivalent to `BFRel` for the swapped groups
(`bfRelReverse_iff_bfRel_swap`), and it appears on the right of the successor equation
`bfRel_succ`. -/
noncomputable def BFRelReverse (α : Ordinal.{0}) : BFRelation H G :=
  (bfRelPair (G := G) (H := H) α).2

/-- At rank zero the relation is the isomorphism of generated subgroups. -/
@[simp] theorem bfRel_zero (k : ℕ) (a : Fin k → G) (b : Fin k → H) :
    BFRel 0 k a b ↔ BFBase k a b := by
  simp [BFRel, bfRelPair]

@[simp] theorem bfRelReverse_zero (k : ℕ) (b : Fin k → H) (a : Fin k → G) :
    BFRelReverse 0 k b a ↔ BFBase k b a := by
  simp [BFRelReverse, bfRelPair]

/-- The successor equation: `(G, ā) ≤_{α+1} (H, b̄)` iff every challenge `c̄` in `H` has an
answer `d̄` in `G` with `(H, b̄c̄) ≤_α (G, ād̄)`. -/
@[simp] theorem bfRel_succ
    (α : Ordinal.{0}) (k : ℕ) (a : Fin k → G) (b : Fin k → H) :
    BFRel (Order.succ α) k a b ↔
      ∀ (m : ℕ) (c : Fin m → H), ∃ d : Fin m → G,
        BFRelReverse α (k + m) (Fin.append b c) (Fin.append a d) := by
  unfold BFRel BFRelReverse bfRelPair
  rw [Order.succ_eq_add_one, Ordinal.limitRecOn_add_one]

/-- The successor equation for the reverse relation, with the roles of the groups exchanged. -/
@[simp] theorem bfRelReverse_succ
    (α : Ordinal.{0}) (k : ℕ) (b : Fin k → H) (a : Fin k → G) :
    BFRelReverse (Order.succ α) k b a ↔
      ∀ (m : ℕ) (d : Fin m → G), ∃ c : Fin m → H,
        BFRel α (k + m) (Fin.append a d) (Fin.append b c) := by
  unfold BFRel BFRelReverse bfRelPair
  rw [Order.succ_eq_add_one, Ordinal.limitRecOn_add_one]

/-- At a nonzero limit `o`, `(G, ā) ≤_o (H, b̄)` iff `(G, ā) ≤_β (H, b̄)` for every `β < o`. -/
@[simp] theorem bfRel_limit
    (o : Ordinal.{0}) (ho : Order.IsSuccLimit o)
    (k : ℕ) (a : Fin k → G) (b : Fin k → H) :
    BFRel o k a b ↔ ∀ β (_hβ : β < o), BFRel β k a b := by
  unfold BFRel bfRelPair
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]

/-- The limit equation for the reverse relation. -/
@[simp] theorem bfRelReverse_limit
    (o : Ordinal.{0}) (ho : Order.IsSuccLimit o)
    (k : ℕ) (b : Fin k → H) (a : Fin k → G) :
    BFRelReverse o k b a ↔ ∀ β (_hβ : β < o), BFRelReverse β k b a := by
  unfold BFRelReverse bfRelPair
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]

/-- `BFRelReverse` is `BFRel` for the swapped groups: `(H, b̄) ≤_α (G, ā)` in either reading.
This is a theorem rather than a definitional unfolding, proved by induction on `α`. -/
theorem bfRelReverse_iff_bfRel_swap (α : Ordinal.{0}) :
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      (k : ℕ) (b : Fin k → H) (a : Fin k → G),
      BFRelReverse α k b a ↔
        BFRel (G := H) (H := G) α k b a := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
      intro G H _ _ k b a
      rw [← Order.succ_eq_add_one α]
      simp only [bfRelReverse_succ, bfRel_succ, ih]
  | limit o ho ih =>
      intro G H _ _ k b a
      rw [bfRelReverse_limit o ho, bfRel_limit o ho]
      exact forall₂_congr fun β hβ ↦ ih β hβ k b a

/-- The back-and-forth relations pass to any selection of coordinates: if
`(G, ā) ≤_α (H, b̄)` then `(G, ā ∘ e) ≤_α (H, b̄ ∘ e)` for every `e : Fin m → Fin n`, injective
or not. In particular coordinates of an answered challenge can be discarded. -/
theorem bfRel_reindex (α : Ordinal.{0}) :
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      {n m : ℕ} (a : Fin n → G) (b : Fin n → H) (e : Fin m → Fin n),
      BFRel α n a b → BFRel α m (a ∘ e) (b ∘ e) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
      intro G H _ _ n m a b e h
      rw [bfRel_zero] at h ⊢
      exact BFBase.reindex e h
  | add_one α ih =>
      intro G H _ _ n m a b e h
      rw [← Order.succ_eq_add_one α] at h ⊢
      simp only [bfRel_succ, bfRelReverse_iff_bfRel_swap] at h ⊢
      intro r c
      have key : ∀ {X : Type u} (f : Fin n → X) (g : Fin r → X),
          Fin.append f g ∘ Fin.append (fun i ↦ (e i).castAdd r) (Fin.natAdd n) =
            Fin.append (f ∘ e) g := fun f g ↦ by
        ext i
        cases i using Fin.addCases <;> simp
      exact (h r c).imp fun d hd ↦ key b c ▸ key a d ▸ ih _ _ _ hd
  | limit o ho ih =>
      intro G H _ _ n m a b e h
      rw [bfRel_limit o ho] at h ⊢
      intro β hβ
      exact ih β hβ a b e (h β hβ)

/-- `(G, ā) ≤_{α+1} (H, b̄)` implies `(G, ā) ≤_α (H, b̄)`.

This is not immediate from the definition, since the successor step is stated with the groups
swapped. The proof is by induction on `α`, through the answers to the challenges. -/
theorem bfRel_succ_self (α : Ordinal.{0}) :
    ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
      {n : ℕ} (a : Fin n → G) (b : Fin n → H),
      BFRel (Order.succ α) n a b → BFRel α n a b := by
  induction α using Ordinal.limitRecOn with
  | zero =>
      intro G H _ _ n a b h
      obtain ⟨d, hd⟩ := (bfRel_succ ..).1 h 0 Fin.elim0
      obtain rfl := Subsingleton.elim d Fin.elim0
      exact (bfRel_zero ..).2 (BFBase.symm (by simpa using hd))
  | add_one α ih =>
      intro G H _ _ n a b h
      rw [← Order.succ_eq_add_one α] at h ⊢
      rw [bfRel_succ] at h ⊢
      simp only [bfRelReverse_iff_bfRel_swap] at h ⊢
      exact fun m c ↦ (h m c).imp fun d ↦ ih _ _
  | limit o ho ih =>
      intro G H _ _ n a b h
      simp only [bfRel_succ, bfRelReverse_iff_bfRel_swap, bfRel_limit o ho] at h ⊢
      intro β hβ
      apply ih β hβ a b
      simp only [bfRel_succ, bfRelReverse_iff_bfRel_swap]
      exact fun m c ↦ (h m c).imp fun d hd ↦ hd β hβ

/-- The relations decrease with the rank: `(G, ā) ≤_α (H, b̄)` implies `(G, ā) ≤_β (H, b̄)` for
every `β ≤ α`. -/
theorem bfRel_antitone :
    ∀ {α β : Ordinal.{0}}, β ≤ α →
      ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
        {n : ℕ} (a : Fin n → G) (b : Fin n → H),
        BFRel α n a b → BFRel β n a b := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
      intro β hβ G H _ _ n a b h
      rwa [nonpos_iff_eq_zero.mp hβ]
  | add_one α ih =>
      intro β hβ G H _ _ n a b h
      rcases hβ.eq_or_lt with rfl | hβlt
      · exact h
      · exact ih (Order.lt_succ_iff.mp hβlt) a b (bfRel_succ_self α a b h)
  | limit o ho ih =>
      intro β hβ G H _ _ n a b h
      rcases hβ.eq_or_lt with rfl | hβlt
      · exact h
      · exact (bfRel_limit o ho ..).1 h β hβlt

/-- At a nonzero limit rank `α`, `(G, ā) ≤_α (H, b̄)` implies `(H, b̄) ≤_α (G, ā)`.

For each `β < α` the relation holds at `β + 1 < α`, and the answer to the empty challenge there
is `(H, b̄) ≤_β (G, ā)`. -/
theorem bfRel_symm_of_isSuccLimit
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    BFRel α n a b → BFRel α n b a := by
  intro h
  rw [bfRel_limit α hα] at h ⊢
  intro β hβ
  obtain ⟨d, hd⟩ := (bfRel_succ ..).1 (h _ (hα.succ_lt hβ)) 0 Fin.elim0
  obtain rfl := Subsingleton.elim d Fin.elim0
  exact (bfRelReverse_iff_bfRel_swap β n b a).mp (by simpa using hd)

/-- **The relations at positive rank, in the form of Alvir, Csima and MacLean.** For `α > 0`,
`(G, ā) ≤_α (H, b̄)` iff for every `β < α` and every finite tuple `c̄` in `H` there is `d̄` in `G`
with `(H, b̄c̄) ≤_β (G, ād̄)`. -/
theorem bfRel_positive_iff
    (α : Ordinal.{0}) (hα : α ≠ 0)
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (a : Fin n → G) (b : Fin n → H) :
    BFRel α n a b ↔
      ∀ β (_hβ : β < α) (m : ℕ) (c : Fin m → H), ∃ d : Fin m → G,
        BFRelReverse β (n + m) (Fin.append b c) (Fin.append a d) := by
  refine ⟨fun h β hβ ↦ (bfRel_succ ..).1 (bfRel_antitone (Order.succ_le_of_lt hβ) a b h),
    fun h ↦ ?_⟩
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hzero | ⟨β, rfl⟩ | hlimit
  · exact (hα (isMin_iff_eq_bot.mp hzero)).elim
  · exact (bfRel_succ ..).2 (h β (Order.lt_succ β))
  · exact (bfRel_limit α hlimit ..).2 fun β hβ ↦ bfRel_succ_self β a b ((bfRel_succ ..).2 (h β hβ))

/-- If `(G, ā) ≤_α (H, b̄)` at any rank, then `bᵢ ↦ aᵢ` extends to an isomorphism
`⟨b̄⟩ ≅ ⟨ā⟩`. This is the necessity of clause (a) of all three algebraic conditions. -/
theorem tupleIsoMap_of_bfRel
    (α : Ordinal.{0})
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel α n a b) : Nonempty (TupleIsoMap a b) :=
  let ⟨φ, hφ⟩ := (bfRel_zero ..).1 (bfRel_antitone (zero_le (a := α)) a b h)
  ⟨.ofBase φ hφ⟩

/-- If `(G, ā) ≤_α (H, b̄)` with `α > 0`, every finite tuple `d̄` in `H` has an answer `c̄` in `G`
such that `bᵢ ↦ aᵢ`, `dⱼ ↦ cⱼ` extends to an isomorphism `⟨b̄d̄⟩ ≅ ⟨āc̄⟩`. The necessity proofs
start from this isomorphism. -/
theorem exists_finiteTuple_baseResponse_of_bfRel
    {α : Ordinal.{0}} (hα : α ≠ 0)
    {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} {a : Fin n → G} {b : Fin n → H}
    (h : BFRel α n a b) {m : ℕ} (d : Fin m → H) :
    ∃ c : Fin m → G, Nonempty
      (TupleIsoMap (Fin.append a c) (Fin.append b d)) := by
  obtain ⟨c, hbase⟩ :=
    (bfRel_positive_iff α hα a b).mp h 0 (pos_iff_ne_zero.mpr hα) m d
  obtain ⟨φ, hφ⟩ := ((bfRelReverse_zero ..).1 hbase).symm
  exact ⟨c, ⟨.ofBase φ hφ⟩⟩

end BFRelDef

namespace Ordinal

/-- `2 * α = α` for every nonzero limit ordinal `α` (ordinal product, `2` on the left). So when
`α` is a limit, the rank just below `2 * α + 1` is `α` itself. -/
theorem two_mul_eq_self_of_isSuccLimit {α : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) : 2 * α = α :=
  mul_omega0_dvd (by norm_num) (natCast_lt_omega0 2)
    (isSuccPrelimit_iff_omega0_dvd.mp hα.isSuccPrelimit)

/-- `α + 1 ≤ 2 * α + 1`. -/
theorem succ_le_two_mul_add_one (α : Ordinal.{0}) :
    Order.succ α ≤ 2 * α + 1 :=
  Order.succ_le_succ (le_mul_right α (by norm_num))

/-- Every ordinal below `2` is `0` or `1`. -/
theorem lt_two_cases {r : Ordinal.{0}} (hr : r < 2) : r = 0 ∨ r = 1 :=
  Order.le_one_iff.1 (Order.lt_two_iff.1 hr)

/-- Every ordinal `γ` is `0`, `2 * α + 1`, `2 * α + 2`, or a nonzero limit. These are the cases
of the characterization of `≤_γ`. The proof divides by `2` on the left:
`2 * (γ / 2) + γ % 2 = γ`. -/
theorem zero_odd_even_limit_cases (γ : Ordinal.{0}) :
    γ = 0 ∨
      (∃ α : Ordinal.{0}, γ = 2 * α + 1) ∨
      (∃ α : Ordinal.{0}, γ = 2 * α + 2) ∨
      Order.IsSuccLimit γ := by
  have hdecomp := div_add_mod γ 2
  rcases lt_two_cases (mod_lt γ two_ne_zero) with hr | hr
  · rw [hr, add_zero] at hdecomp
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit (γ / 2) with hzero | ⟨α, hα⟩ | hlimit
    · rw [isMin_iff_eq_bot.mp hzero] at hdecomp
      exact .inl (by simpa using hdecomp.symm)
    · rw [← hα, mul_succ] at hdecomp
      exact .inr (.inr (.inl ⟨α, by simpa using hdecomp.symm⟩))
    · exact .inr (.inr (.inr (hdecomp ▸ isSuccLimit_mul_right (by norm_num) hlimit)))
  · exact .inr (.inl ⟨γ / 2, by simpa [hr] using hdecomp.symm⟩)

end Ordinal
