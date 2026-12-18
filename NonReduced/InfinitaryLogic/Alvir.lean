/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.Transfer
import Mathlib.Order.Directed
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Alvir's chain theorem

Let `M` be countable and `S₀ ≤ S₁ ≤ ⋯` substructures with union `M`, each `Sᵢ ⪯_{Σ_η} Sᵢ₊₁`. If
`M` is isomorphic to no `Sᵢ`, then `M` has no d-`Σ_{η+1}` Scott sentence ([M, Theorem 6.3];
[ACM26, Theorem 4.1]; [Sc], (B3)).

## Proof
The **union-of-chain lemma** says that each `Sᵢ` is `Σ_η`-elementary in the union: for every
tuple `a` of `Sᵢ`, `(Sᵢ, a) ≤_η (⋃ S, a)` (`bf_inclusion_of_chain`). It is proved by induction on
the level `γ ≤ η`, jointly with its mirror image one level up (`bf_inclusion_symm_of_forall_lt`):
`(⋃ S, a) ≤_γ (Sᵢ, a)` whenever the lemma holds below `γ` (a challenge in `Sᵢ` is answered by the
same elements). For the lemma at `γ`, a challenge `d` in the union lies in some `Sⱼ`, `j ≥ i`; the
chain gives `(Sᵢ, a) ≤_η (Sⱼ, a)`, which answers `d` by some `c` in `Sᵢ`; the mirror image at the
lower level connects the union to `Sⱼ`, and transitivity (`BF.trans`) concludes.

Then, for a Scott sentence `φ ≡ σ ∧ π` with `σ ∈ Σ_{η+1}`, `π ∈ Π_{η+1}` (`IsDSigma.exists_inf`):
* `σ` holds in `M`; its witness tuple `d` (`TransferWitness.statement`, level `β ≤ η`) lies in
  some `Sᵢ`, and `(M, d) ≤_{η+1} (Sᵢ, d)` (the mirror image), so `σ` holds in `Sᵢ`;
* `π` holds in `M` and `(M, ∅) ≤_{η+1} (Sᵢ, ∅)`, so `π` holds in `Sᵢ` (`BF.realize_of_isPi`).
So `Sᵢ ⊨ φ`, and `Sᵢ` is countable, hence `Sᵢ ≅ M`: a contradiction. No normal form is used.

## Main results
* `Substructure.sigmaElementary_of_chain` (`Sᵢ ⪯_{Σ_η} Sⱼ` for `i ≤ j`),
  `Substructure.exists_le_forall_mem_of_chain` (a finite tuple lies in one member)
* `Substructure.bf_inclusion_of_chain` (the union-of-chain lemma, for any substructure `T`
  covered by the chain) and `Substructure.sigmaElementary_of_chain_of_cover`;
  `Substructure.bf_inclusion_iSup_of_chain` (the form `T = ⨆ S`),
  `Substructure.sigmaElementary_iSup_of_chain`; the mirror image
  `Substructure.bf_inclusion_symm_of_forall_lt`; and the forms read in the ambient structure when
  the chain covers it: `Substructure.bf_subtype_of_chain`,
  `Substructure.bf_subtype_symm_add_one_of_chain`
* `AlvirChain.statement : AlvirChain.Statement L`

`SameAtomicType.of_embedding` is in `BackForth.lean`; `Substructure.SigmaElementary` with its
`trans` and `mono` is in `Scott.lean`.
-/

universe u v w w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

namespace Substructure

variable {P : Type w} [L.Structure P]

section Chain

variable {S : ℕ → L.Substructure P}

/-- Along a chain with `Sᵢ ⪯_{Σ_η} Sᵢ₊₁` for all `i`, `Sᵢ ⪯_{Σ_η} Sⱼ` for all `i ≤ j`. -/
theorem sigmaElementary_of_chain {η : Ordinal.{w}} (hS : Monotone S)
    (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) {i j : ℕ} (hij : i ≤ j) :
    SigmaElementary η (hS hij) := by
  induction hij with
  | refl => exact sigmaElementary_refl η (S i)
  | step _ ih => exact ih.trans (hch _)

/-- A finite tuple of elements of the union of a chain lies in one member of the chain, above
any given index. -/
theorem exists_le_forall_mem_of_chain (hS : Monotone S) {m : ℕ} (d : Fin m → P)
    (hd : ∀ k, ∃ i, d k ∈ S i) (i₀ : ℕ) : ∃ j, i₀ ≤ j ∧ ∀ k, d k ∈ S j := by
  choose f hf using hd
  refine ⟨max i₀ (Finset.univ.sup f), le_max_left _ _, fun k => hS ?_ (hf k)⟩
  exact (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)

variable {T : L.Substructure P} (hT : ∀ i, S i ≤ T)
include hT

/-- The mirror image of the union-of-chain lemma, one level up: if `(Sᵢ, a) ≤_{γ'} (T, a)` for
every `γ' < γ`, every `i` and every tuple `a`, then `(T, a) ≤_γ (Sᵢ, a)` (a challenge in `Sᵢ`
is answered by the same elements of `T`). No chain hypothesis is needed. -/
theorem bf_inclusion_symm_of_forall_lt {γ : Ordinal.{w}}
    (H : ∀ γ' < γ, ∀ i n (a : Fin n → S i), L.BF γ' a (inclusion (hT i) ∘ a)) (i : ℕ) {n : ℕ}
    (a : Fin n → S i) : L.BF γ (inclusion (hT i) ∘ a) a := by
  rw [bf_iff]
  refine ⟨(SameAtomicType.of_embedding (inclusion (hT i)) a).symm,
    fun γ' hγ' m d => ⟨inclusion (hT i) ∘ d, ?_⟩⟩
  rw [← Fin.comp_append]
  exact H γ' hγ' i _ (Fin.append a d)

/-- **The union-of-chain lemma** ([M], proof of Theorem 6.3). Let
`S₀ ≤ S₁ ≤ ⋯` be substructures of `P` with `Sᵢ ⪯_{Σ_η} Sᵢ₊₁`, all contained in a substructure `T`
each of whose elements lies in some `Sᵢ` (so `T` is the union). Then `Sᵢ ⪯_{Σ_η} T`: every tuple
`a` of `Sᵢ` has `(Sᵢ, a) ≤_η (T, a)`. -/
theorem bf_inclusion_of_chain {η : Ordinal.{w}} (hS : Monotone S)
    (hcov : ∀ x ∈ T, ∃ i, x ∈ S i) (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ)
    {n : ℕ} (a : Fin n → S i) : L.BF η a (inclusion (hT i) ∘ a) := by
  suffices key : ∀ γ : Ordinal.{w}, γ ≤ η →
      ∀ i n (a : Fin n → S i), L.BF γ a (inclusion (hT i) ∘ a) from key η le_rfl i n a
  intro γ
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro hγ i n a
    rw [bf_iff]
    refine ⟨SameAtomicType.of_embedding _ a, fun γ' hγ' m d => ?_⟩
    obtain ⟨j, hij, hj⟩ := exists_le_forall_mem_of_chain hS (fun k => (d k : P))
      (fun k => hcov _ (d k).2) i
    let d' : Fin m → S j := fun k => ⟨d k, hj k⟩
    let a' : Fin n → S j := inclusion (hS hij) ∘ a
    obtain ⟨c, hc⟩ :=
      (((sigmaElementary_of_chain hS hch hij) n a).mono hγ).exists_answer hγ' d'
    refine ⟨c, BF.trans ?_ hc⟩
    have hlow := bf_inclusion_symm_of_forall_lt hT
      (fun γ'' hγ'' => ih γ'' (hγ''.trans hγ') ((hγ''.trans hγ').le.trans hγ)) j
      (Fin.append a' d')
    rwa [Fin.comp_append] at hlow

/-- The union-of-chain lemma as `Σ_η`-elementarity: `Sᵢ ⪯_{Σ_η} T`. -/
theorem sigmaElementary_of_chain_of_cover {η : Ordinal.{w}} (hS : Monotone S)
    (hcov : ∀ x ∈ T, ∃ i, x ∈ S i) (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ) :
    SigmaElementary η (hT i) :=
  fun _ a => bf_inclusion_of_chain hT hS hcov hch i a

end Chain

section Union

variable {S : ℕ → L.Substructure P}

/-- **The union-of-chain lemma, `iSup` form**: along a chain with
`Sᵢ ⪯_{Σ_η} Sᵢ₊₁`, every tuple `a` of `Sᵢ` has `(Sᵢ, a) ≤_η (⨆ S, a)`. -/
theorem bf_inclusion_iSup_of_chain {η : Ordinal.{w}} (hS : Monotone S)
    (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ) {n : ℕ} (a : Fin n → S i) :
    L.BF η a (inclusion (le_iSup S i) ∘ a) :=
  bf_inclusion_of_chain (le_iSup S) hS
    (fun _ hx => (mem_iSup_of_directed hS.directed_le).1 hx) hch i a

/-- `Sᵢ ⪯_{Σ_η} ⨆ S` along a `Σ_η`-elementary chain. -/
theorem sigmaElementary_iSup_of_chain {η : Ordinal.{w}} (hS : Monotone S)
    (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ) :
    SigmaElementary η (le_iSup S i) :=
  fun _ a => bf_inclusion_iSup_of_chain hS hch i a

/-- Every element of `P` lies in a member of a chain whose supremum is `⊤`. -/
theorem exists_mem_of_iSup_eq_top (hS : Monotone S) (htop : (⨆ i, S i) = ⊤) (x : P) :
    ∃ i, x ∈ S i :=
  (mem_iSup_of_directed hS.directed_le).1 (htop ▸ mem_top x)

/-- The union-of-chain lemma read in `P` itself, for a chain with union `P`:
`(Sᵢ, a) ≤_η (P, a)`. -/
theorem bf_subtype_of_chain {η : Ordinal.{w}} (hS : Monotone S) (htop : (⨆ i, S i) = ⊤)
    (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ) {n : ℕ} (a : Fin n → S i) :
    L.BF η a ((S i).subtype ∘ a) :=
  (bf_inclusion_of_chain (fun i => le_top (a := S i)) hS
    (fun x _ => exists_mem_of_iSup_eq_top hS htop x) hch i a).trans
    (BF.of_equiv topEquiv η _)

/-- The mirror image read in `P`, one level up: for a chain with union `P` and
`Sᵢ ⪯_{Σ_η} Sᵢ₊₁`, every tuple `a` of `Sᵢ` has `(P, a) ≤_{η+1} (Sᵢ, a)`. This is the form
Alvir's theorem uses. -/
theorem bf_subtype_symm_add_one_of_chain {η : Ordinal.{w}} (hS : Monotone S)
    (htop : (⨆ i, S i) = ⊤) (hch : ∀ i, SigmaElementary η (hS (Nat.le_succ i))) (i : ℕ)
    {n : ℕ} (a : Fin n → S i) : L.BF (η + 1) ((S i).subtype ∘ a) a := by
  have hT : ∀ i, S i ≤ ⊤ := fun i => le_top
  have h := bf_inclusion_symm_of_forall_lt hT (γ := η + 1)
    (fun γ' hγ' i _ a => (bf_inclusion_of_chain hT hS
      (fun x _ => exists_mem_of_iSup_eq_top hS htop x) hch i a).mono
      (Order.lt_add_one_iff.1 hγ')) i a
  exact (BF.of_equiv topEquiv.symm (η + 1) ((S i).subtype ∘ a)).trans h

end Union

end Substructure

open ComplexityClass Substructure

/-- **Alvir's chain theorem** ([M, Theorem 6.3], [ACM26, Theorem 4.1]): a countable structure
that is the union of a `Σ_η`-elementary chain of substructures, none isomorphic to it, has no
d-`Σ_{η+1}` Scott sentence. Proved from the witness form of (T1) (`TransferWitness.statement`),
(T1) itself (`BF.realize_of_isPi`) and `IsDSigma.exists_inf`; no normal form. -/
theorem AlvirChain.statement : AlvirChain.Statement.{u, v, w} L := by
  intro M _ _ η S hS htop hch hiso ⟨φ, hφ, hscott⟩
  obtain ⟨σ, π, hσ, hπ, e⟩ := (mem_dSigma.1 hφ).exists_inf
  have hM : M ⊨ω φ := hscott.realize_self
  obtain ⟨hσM, hπM⟩ := (e M default default).1 hM
  -- the `Σ_{η+1}` half: its witness lies in some `Sᵢ`
  obtain ⟨m, d, β, hβ, H⟩ :=
    (TransferWitness.statement σ (η + 1) (InClass.add_one_ne_zero η)).1 hσ M default hσM
  obtain ⟨i, -, hi⟩ :=
    exists_le_forall_mem_of_chain hS d (fun k => exists_mem_of_iSup_eq_top hS htop (d k)) 0
  let d' : Fin m → S i := fun k => ⟨d k, hi k⟩
  have hσS : σ.Realize default (default : Fin 0 → S i) := by
    refine H (S i) default d' ?_
    have h := (bf_subtype_symm_add_one_of_chain hS htop hch i
      (Fin.append (default : Fin 0 → S i) d')).mono hβ.le
    rwa [Fin.comp_append, Subsingleton.elim ((S i).subtype ∘ _) (default : Fin 0 → M)] at h
  -- the `Π_{η+1}` half goes down to `Sᵢ` by (T1)
  have hπS : π.Realize default (default : Fin 0 → S i) := by
    have h := bf_subtype_symm_add_one_of_chain hS htop hch i (default : Fin 0 → S i)
    rw [Subsingleton.elim ((S i).subtype ∘ (default : Fin 0 → S i)) default] at h
    exact h.realize_of_isPi hπ hπM
  have hφS : S i ⊨ω φ := (e (S i) default default).2 ⟨hσS, hπS⟩
  exact (hiso i).false ((hscott (S i)).1 hφS).some

end Language

end FirstOrder
