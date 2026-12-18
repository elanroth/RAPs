/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Scott.Definability.Table
import AbelianPGroups.Targets.Scott
import AbelianPGroups.Invariants.Socle
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Basic.PPrimary
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The definability table: meanings

What the formulas and sentences of `Scott/Definability/Barker.lean` and `Table.lean` say in an
abelian group `H` ([Sc], Section 2.4, Lemmas 2.4 and 2.5, and
Section 3, paragraph "The conjuncts"; [M, Definition 4.1]). With the
class theorems of `Table.lean` this proves the `Definability.*` targets of
`AbelianPGroups/Targets/Scott.lean`.

Every meaning lemma is stated for an arbitrary valuation `v` of the free variables and an
arbitrary tuple of bound variables; the targets
specialize to `default`. The meaning of `φ_β` needs `Iio β` countable: at an uncountable limit
the conjunction of `phi` runs over a junk enumeration (`enumIio`). The targets carry
`γ.card ≤ ℵ₀`, which gives this for every level `ω·γ + k` (`countable_Iio_omega0_mul_add`).
No hypothesis on `H` is used except where the target has it (`UlmBelow`: `H` countable).

The linear-independence clause of `Γ̂`, `Θ̂` (coefficients `c : Fin m → Fin p`, not all `0`) is
matched with the basis extraction `natCast_le_fpDim_iff_of_mulP_le` (integer
coefficients, all divisible by `p`) by `forall_dvd_iff_forall_fin` (`Dimension/Lemmas.lean`): on
elements killed by `p` an integer coefficient acts through its residue mod `p`.

## Main results
* `realize_phi`, `realize_psi` (Barker, [Sc, Lemma 2.4])
* `realize_gammaHat` (`dim P_β ≥ m`), `realize_thetaHat` (`u_H(β) ≥ m`), `realize_gammaEq`,
  `realize_gammaInf`, `realize_thetaEq`, `realize_thetaInf`, `realize_thetaOf`, `realize_gammaOf`,
  `realize_div`, `realize_ulmBelow`
* `realize_ax` (abelian `p`-groups satisfy `Ax`); `AsGroup.addCommGroupOfAx`,
  `AsGroup.isPPrimary_of_ax`, `AsGroup.equivOfAx` (a model of `Ax` is an abelian `p`-group on the
  synonym `AsGroup N`, isomorphic to `N` as an `addGroup`-structure)
* the targets: `phi_target`, `psi_target`, `gammaHat_target`, `thetaHat_target`,
  `gammaEq_target`, `gammaInf_target`, `thetaEq_target`, `thetaInf_target`, `axioms_target`,
  `div_target`, `ulmBelow_target`
-/

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaω Ordinal

open scoped Ordinal Cardinal

namespace AbelianPGroups

namespace Definability

/-! ### Barker's formulas -/

variable (p : ℕ) {H : Type u} [AddCommGroup H]

/-- **Barker's `φ_β` defines `G_β`** ([Sc, Lemma 2.4]; Barker Proposition 5.1), in every
abelian group, for `Iio β` countable, for every term `t`, valuation `v` and tuple `xs`. -/
theorem realize_phi {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) {n : ℕ} (v : Empty → H)
    (t : GTerm n) (xs : Fin n → H) :
    (phi p β t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ ulmSubgroup p H β := by
  induction β using Ordinal.limitRecOn generalizing n with
  | zero => simp [phi_zero]
  | add_one β ih =>
    rw [phi_add_one, realize_ex, mem_ulmSubgroup_add_one]
    have hβ' := countable_Iio_of_le hβ (le_self_add (a := β) (b := 1))
    refine exists_congr fun y => ?_
    rw [realize_inf, ih hβ', realize_equal, addGroup.realize_smul, Term.realize_liftBound]
    simp
  | limit β hl ih =>
    rw [phi_of_isSuccLimit p hl, realize_iInf, mem_ulmSubgroup_of_isSuccLimit hl]
    constructor
    · intro h β' hβ'
      obtain ⟨i, rfl⟩ := exists_enumIio_eq hβ hβ'
      exact (ih _ hβ' (countable_Iio_of_le hβ hβ'.le) t xs).1 (h i)
    · intro h i
      have hi := enumIio_lt hl.ne_bot i
      exact (ih _ hi (countable_Iio_of_le hβ hi.le) t xs).2 (h _ hi)

/-- **`ψ_β` defines `P_β = G_β[p]`.** -/
theorem realize_psi {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) {n : ℕ} (v : Empty → H)
    (t : GTerm n) (xs : Fin n → H) :
    (psi p β t).Realize v xs ↔
      t.realize (Sum.elim v xs) ∈ ulmSubgroup p H β ∧ p • t.realize (Sum.elim v xs) = 0 := by
  rw [psi_def, realize_inf, realize_phi p hβ, realize_equal, addGroup.realize_smul,
    addGroup.realize_zero, and_comm]

/-- `ψ_β(t)` says that the value of `t` lies in the socle `P_β`. -/
theorem realize_psi_iff_mem_socle {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) {n : ℕ}
    (v : Empty → H) (t : GTerm n) (xs : Fin n → H) :
    (psi p β t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ socle p H β := by
  rw [realize_psi p hβ, mem_socle]

/-! ### Blocks of variables -/

theorem realize_blockVar {M : Type*} [Language.addGroup.Structure M] {m : ℕ} (v : Empty → M)
    (xs : Fin 0 → M) (ys : Fin m → M) (i : Fin m) :
    (blockVar m i).realize (Sum.elim v (Fin.append xs ys)) = ys i := by
  simp only [blockVar, Term.realize_var, Sum.elim_inr, Fin.append_right]

theorem realize_combTerm_blockVar {m : ℕ} (v : Empty → H) (xs : Fin 0 → H) (ys : Fin m → H)
    (c : Fin m → Fin p) :
    (combTerm (fun i => (c i : ℕ)) (blockVar m)).realize (Sum.elim v (Fin.append xs ys)) =
      ∑ i, (c i : ℕ) • ys i := by
  rw [realize_combTerm]
  simp only [realize_blockVar]

/-! ### `Γ̂`, `Θ̂`, `Γ`, `Θ` -/

variable [Fact p.Prime]

/-- **`Γ̂^m_β` says `dim P_β ≥ m`** ([Sc, Lemma 2.5], row 1). -/
theorem realize_gammaHat {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (m : ℕ) :
    H ⊨ω gammaHat p β m ↔ (m : Cardinal.{u}) ≤ socleDim p H β := by
  rw [socleDim, natCast_le_fpDim_iff_of_mulP_le (mulP_socle_le β ⊥), Sentenceω.realize_iff,
    gammaHat, realize_exs]
  refine exists_congr fun ys => ?_
  simp only [realize_inf, realize_finInf, List.forall_mem_map, List.mem_finRange, true_implies,
    realize_psi_iff_mem_socle p hβ, realize_blockVar, mem_nonzeroCoeffs, realize_not,
    realize_equal, realize_combTerm_blockVar, addGroup.realize_zero]
  refine and_congr_right fun hx => ?_
  rw [forall_dvd_iff_forall_fin p ⊥ ys fun i => (mem_socle.1 (hx i)).2]
  simp only [AddSubgroup.mem_bot]

/-- **`Θ̂^m_β` says `u_H(β) ≥ m`** ([Sc, Lemma 2.5], row 2). -/
theorem realize_thetaHat {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (m : ℕ) :
    H ⊨ω thetaHat p β m ↔ (m : Cardinal.{u}) ≤ ulmDim p H β := by
  rw [ulmDim, natCast_le_fpDim_iff_of_mulP_le (mulP_socle_le β _), Sentenceω.realize_iff,
    thetaHat, realize_exs]
  refine exists_congr fun ys => ?_
  simp only [realize_inf, realize_finInf, List.forall_mem_map, List.mem_finRange, true_implies,
    realize_psi_iff_mem_socle p hβ, realize_psi_iff_mem_socle p (countable_Iio_add_one hβ),
    realize_blockVar, mem_nonzeroCoeffs, realize_not, realize_combTerm_blockVar]
  refine and_congr_right fun hx => ?_
  rw [forall_dvd_iff_forall_fin p _ ys fun i => (mem_socle.1 (hx i)).2]

private theorem eq_natCast_iff {c : Cardinal.{u}} {m : ℕ} :
    (m : Cardinal.{u}) ≤ c ∧ ¬((m + 1 : ℕ) : Cardinal.{u}) ≤ c ↔ c = m := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.1 ((not_le.1 h2).trans Cardinal.natCast_lt_aleph0)
    rw [Nat.cast_le] at h1 h2
    rw [Nat.cast_inj]
    omega
  · rintro rfl
    rw [Nat.cast_le, Nat.cast_le]
    omega

/-- **`Γ^m_β` says `dim P_β = m`** ([Sc, Lemma 2.5], row 3). -/
theorem realize_gammaEq {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (m : ℕ) :
    H ⊨ω gammaEq p β m ↔ socleDim p H β = m := by
  rw [gammaEq, Sentenceω.realize_inf, Sentenceω.realize_not, realize_gammaHat p hβ,
    realize_gammaHat p hβ, eq_natCast_iff]

/-- **`Γ^∞_β` says `dim P_β` is infinite** ([Sc, Lemma 2.5], row 4). -/
theorem realize_gammaInf {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) :
    H ⊨ω gammaInf p β ↔ ℵ₀ ≤ socleDim p H β := by
  rw [gammaInf, Sentenceω.realize_iInf, Cardinal.aleph0_le]
  exact forall_congr' fun m => realize_gammaHat p hβ m

/-- **`Θ^m_β` says `u_H(β) = m`** ([Sc, Lemma 2.5], row 5). -/
theorem realize_thetaEq {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) (m : ℕ) :
    H ⊨ω thetaEq p β m ↔ ulmDim p H β = m := by
  rw [thetaEq, Sentenceω.realize_inf, Sentenceω.realize_not, realize_thetaHat p hβ,
    realize_thetaHat p hβ, eq_natCast_iff]

/-- **`Θ^∞_β` says `u_H(β)` is infinite** ([Sc, Lemma 2.5], row 6). -/
theorem realize_thetaInf {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) :
    H ⊨ω thetaInf p β ↔ ℵ₀ ≤ ulmDim p H β := by
  rw [thetaInf, Sentenceω.realize_iInf, Cardinal.aleph0_le]
  exact forall_congr' fun m => realize_thetaHat p hβ m

/-- **`Γ^c_β` says `dim P_β = c`**, for a countable group and `c ≤ ℵ₀`. -/
theorem realize_gammaOf [Countable H] {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable)
    {c : Cardinal.{u}} (hc : c ≤ ℵ₀) : H ⊨ω gammaOf p β c ↔ socleDim p H β = c := by
  unfold gammaOf
  split_ifs with h
  · rw [realize_gammaEq p hβ, Cardinal.cast_toNat_of_lt_aleph0 h]
  · rw [realize_gammaInf p hβ, le_antisymm hc (not_lt.1 h)]
    exact (fpDim_le_aleph0 _ _).ge_iff_eq

/-- **`Θ^c_β` says `u_H(β) = c`**, for a countable group and `c ≤ ℵ₀`. -/
theorem realize_thetaOf [Countable H] {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable)
    {c : Cardinal.{u}} (hc : c ≤ ℵ₀) : H ⊨ω thetaOf p β c ↔ ulmDim p H β = c := by
  unfold thetaOf
  split_ifs with h
  · rw [realize_thetaEq p hβ, Cardinal.cast_toNat_of_lt_aleph0 h]
  · rw [realize_thetaInf p hβ, le_antisymm hc (not_lt.1 h)]
    exact (fpDim_le_aleph0 _ _).ge_iff_eq

/-! ### `Div`, `Ulm_{<ω·γ}` -/

omit [Fact p.Prime] in
/-- **`Div` at `λ` says `G_{λ+1} = G_λ`**, i.e. `G_λ = pG_λ` ([Sc], Section 3, "The
conjuncts"). -/
theorem realize_div {lam : Ordinal.{u}} (hl : (Set.Iio lam).Countable) :
    H ⊨ω div p lam ↔ ulmSubgroup p H (lam + 1) = ulmSubgroup p H lam := by
  rw [div, Sentenceω.realize_all]
  simp only [realize_sup, realize_not, realize_phi p hl, realize_phi p (countable_Iio_add_one hl)]
  simp only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_fin_one]
  exact ⟨fun h => le_antisymm (ulmSubgroup_add_one_le lam) fun x hx =>
    (h x).resolve_left (not_not.2 hx), fun h x => h ▸ em' _⟩

/-- **`Ulm_{<ω·γ}` says the Ulm invariants below `ω·γ` are `f`**, for a countable group, a
countable `γ` and values `f β ≤ ℵ₀` ([Sc], Section 3, "The conjuncts"). -/
theorem realize_ulmBelow [Countable H] {γ : Ordinal.{u}} (hγ : γ.card ≤ ℵ₀)
    {f : Ordinal.{u} → Cardinal.{u}} (hf : ∀ β, f β ≤ ℵ₀) :
    H ⊨ω ulmBelow p γ f ↔ ∀ β < ω * γ, ulmDim p H β = f β := by
  unfold ulmBelow
  split_ifs with h0
  · subst h0
    simp [Sentenceω.realize_iff]
  · have hc : (Set.Iio (ω * γ)).Countable := by
      simpa using countable_Iio_omega0_mul_add hγ 0
    rw [Sentenceω.realize_iInf]
    constructor
    · intro h β hβ
      obtain ⟨i, rfl⟩ := exists_enumIio_eq hc hβ
      exact (realize_thetaOf p (countable_Iio_of_le hc hβ.le) (hf _)).1 (h i)
    · intro h i
      have hi := enumIio_lt (mul_ne_zero omega0_ne_zero h0) i
      exact (realize_thetaOf p (countable_Iio_of_le hc hi.le) (hf _)).2 (h _ hi)

/-! ### `Ax` -/

omit [Fact p.Prime] in
/-- Every abelian `p`-group satisfies `Ax`. -/
theorem realize_ax [IsPPrimary p H] : H ⊨ω ax p := by
  rw [Sentenceω.realize_iff, ax, realize_finInf]
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · simp [axAssoc, add_assoc]
  · simp [axZeroAdd]
  · simp [axNegAdd]
  · simp [axComm, add_comm]
  · simp only [axTorsion, realize_all, realize_iSup, realize_equal, addGroup.realize_smul,
      addGroup.realize_zero]
    exact fun x => IsPPrimary.exists_pow_nsmul_eq_zero _

end Definability

namespace AsGroup

open Definability

variable (p : ℕ) {N : Type u} [Language.addGroup.Structure N]

private theorem realize_ax_mem (h : N ⊨ω ax p) {φ : Language.addGroup.Sentenceω}
    (hφ : φ ∈ [axAssoc, axZeroAdd, axNegAdd, axComm, axTorsion p]) :
    BoundedFormulaω.Realize φ (default : Empty → N) (default : Fin 0 → N) := by
  rw [Sentenceω.realize_iff, ax, realize_finInf] at h
  exact h φ hφ

theorem add_assoc_of_ax (h : N ⊨ω ax p) (x y z : N) : add (add x y) z = add x (add y z) := by
  have := realize_ax_mem p h (φ := axAssoc) (by simp)
  simp only [axAssoc, realize_all, realize_equal, realize_add, Term.realize_var,
    Sum.elim_inr] at this
  exact this x y z

theorem zero_add_of_ax (h : N ⊨ω ax p) (x : N) : add zero x = x := by
  have := realize_ax_mem p h (φ := axZeroAdd) (by simp)
  simp only [axZeroAdd, realize_all, realize_equal, realize_add, realize_zero, Term.realize_var,
    Sum.elim_inr] at this
  exact this x

theorem neg_add_of_ax (h : N ⊨ω ax p) (x : N) : add (neg x) x = zero := by
  have := realize_ax_mem p h (φ := axNegAdd) (by simp)
  simp only [axNegAdd, realize_all, realize_equal, realize_add, realize_neg, realize_zero,
    Term.realize_var, Sum.elim_inr] at this
  exact this x

theorem add_comm_of_ax (h : N ⊨ω ax p) (x y : N) : add x y = add y x := by
  have := realize_ax_mem p h (φ := axComm) (by simp)
  simp only [axComm, realize_all, realize_equal, realize_add, Term.realize_var,
    Sum.elim_inr] at this
  exact this x y

theorem exists_nsmul_of_ax (h : N ⊨ω ax p) (x : N) : ∃ k : ℕ, nsmul (p ^ k) x = zero := by
  have := realize_ax_mem p h (φ := axTorsion p) (by simp)
  simp only [axTorsion, realize_all, realize_iSup, realize_equal, realize_smul, realize_zero,
    Term.realize_var, Sum.elim_inr] at this
  exact this x

/-- **The abelian group of a model of `Ax`**, on the type synonym `AsGroup N`: `0`, `-`, `+` are
the operations of the structure `N` (`AddGroup.ofLeftAxioms` from the left axioms of `Ax`, and
commutativity). A `def`, not an instance: it needs the proof `h`. -/
@[reducible]
def addCommGroupOfAx (h : N ⊨ω ax p) : AddCommGroup (AsGroup N) :=
  letI : Zero (AsGroup N) := ⟨(zero : N)⟩
  letI : Neg (AsGroup N) := ⟨fun x => neg (N := N) x⟩
  letI : Add (AsGroup N) := ⟨fun x y => add (N := N) x y⟩
  { AddGroup.ofLeftAxioms (G := AsGroup N) (fun a b c => add_assoc_of_ax (N := N) p h a b c)
      (fun a => zero_add_of_ax (N := N) p h a) (fun a => neg_add_of_ax (N := N) p h a) with
    add_comm := fun a b => add_comm_of_ax (N := N) p h a b }

/-- The group operations of `addCommGroupOfAx` are those of `N`; sanity of the construction. -/
theorem add_def (h : N ⊨ω ax p) :
    letI := addCommGroupOfAx p h
    ∀ x y : AsGroup N, x + y = add (N := N) x y :=
  fun _ _ => rfl

theorem nsmul_eq (h : N ⊨ω ax p) (k : ℕ) :
    letI := addCommGroupOfAx p h
    ∀ x : AsGroup N, k • x = nsmul (N := N) k x := by
  let _ := addCommGroupOfAx p h
  intro x
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_nsmul, ih]; rfl

/-- The group of a model of `Ax` is `p`-primary. -/
theorem isPPrimary_of_ax (h : N ⊨ω ax p) :
    letI := addCommGroupOfAx p h
    IsPPrimary p (AsGroup N) := by
  let _ := addCommGroupOfAx p h
  refine isPPrimary_iff.2 fun x => ?_
  obtain ⟨k, hk⟩ := exists_nsmul_of_ax p h x
  exact ⟨k, (nsmul_eq p h _ x).trans hk⟩

/-- The identity is an isomorphism of `addGroup`-structures from a model `N` of `Ax` to the
group `AsGroup N` (with its own structure `addGroupStructure`). -/
def equivOfAx (h : N ⊨ω ax p) :
    letI := addCommGroupOfAx p h
    N ≃[Language.addGroup] AsGroup N :=
  letI := addCommGroupOfAx p h
  { toEquiv := Equiv.refl N
    map_fun' := fun {n} f x => by
      cases f with
      | zero =>
        change Structure.funMap (L := Language.addGroup) addGroupFunc.zero x = (zero : N)
        exact congrArg _ (Subsingleton.elim _ _)
      | neg =>
        change Structure.funMap (L := Language.addGroup) addGroupFunc.neg x = neg (N := N) (x 0)
        exact congrArg _ (funext fun i => by fin_cases i; rfl)
      | add =>
        change Structure.funMap (L := Language.addGroup) addGroupFunc.add x =
          add (N := N) (x 0) (x 1)
        exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    map_rel' := fun r => isEmptyElim r }

end AsGroup

namespace Definability

/-! ### The targets -/

/-- Target `Definability.Phi`: `φ_{ω·γ+k}` defines `G_{ω·γ+k}`, with its classes. -/
theorem phi_target : Phi.{u} := by
  intro p _ γ k hγ
  refine ⟨fun t => phi p (ω * γ + k) t, fun n t hk => (phi_inClass p γ k n t).1 hk,
    fun n t hk => (phi_inClass p γ k n t).2 hk, fun H _ n t xs => ?_⟩
  exact realize_phi p (countable_Iio_omega0_mul_add hγ k) default t xs

/-- Target `Definability.Psi`: `ψ_{ω·γ+k}` defines `P_{ω·γ+k}`, with its classes. -/
theorem psi_target : Psi.{u} := by
  intro p _ γ k hγ
  refine ⟨fun t => psi p (ω * γ + k) t, fun n t hk => ?_, fun n t hk => psi_isSigma p γ hk t,
    fun H _ n t xs => ?_⟩
  · subst hk
    simpa using psi_isPi p γ t
  · exact realize_psi p (countable_Iio_omega0_mul_add hγ k) default t xs

/-- Target `Definability.GammaHat`. -/
theorem gammaHat_target : GammaHat.{u} := fun p _ γ k m hγ =>
  ⟨gammaHat p (ω * γ + k) m, gammaHat_isSigma p γ k m,
    fun _ _ => realize_gammaHat p (countable_Iio_omega0_mul_add hγ k) m⟩

/-- Target `Definability.ThetaHat`. -/
theorem thetaHat_target : ThetaHat.{u} := fun p _ γ k m hγ =>
  ⟨thetaHat p (ω * γ + k) m, thetaHat_isSigma p γ k m,
    fun _ _ => realize_thetaHat p (countable_Iio_omega0_mul_add hγ k) m⟩

/-- Target `Definability.GammaEq`. -/
theorem gammaEq_target : GammaEq.{u} := fun p _ γ k m hγ =>
  ⟨gammaEq p (ω * γ + k) m, gammaEq_isDSigma p γ k m,
    fun hm => hm ▸ gammaEq_zero_isPi p γ k,
    fun _ _ => realize_gammaEq p (countable_Iio_omega0_mul_add hγ k) m⟩

/-- Target `Definability.GammaInf`. -/
theorem gammaInf_target : GammaInf.{u} := fun p _ γ k hγ =>
  ⟨gammaInf p (ω * γ + k), gammaInf_isPi p γ k,
    fun _ _ => realize_gammaInf p (countable_Iio_omega0_mul_add hγ k)⟩

/-- Target `Definability.ThetaEq`. -/
theorem thetaEq_target : ThetaEq.{u} := fun p _ γ k m hγ =>
  ⟨thetaEq p (ω * γ + k) m, thetaEq_isDSigma p γ k m,
    fun hm => hm ▸ thetaEq_zero_isPi p γ k,
    fun _ _ => realize_thetaEq p (countable_Iio_omega0_mul_add hγ k) m⟩

/-- Target `Definability.ThetaInf`. -/
theorem thetaInf_target : ThetaInf.{u} := fun p _ γ k hγ =>
  ⟨thetaInf p (ω * γ + k), thetaInf_isPi p γ k,
    fun _ _ => realize_thetaInf p (countable_Iio_omega0_mul_add hγ k)⟩

/-- Target `Definability.Axioms`: `Ax` is `Π₂`, holds in every abelian `p`-group, and each of
its models is isomorphic to an abelian `p`-group (`AsGroup N` with `addCommGroupOfAx`). -/
theorem axioms_target : Axioms.{u} := fun p _ =>
  ⟨ax p, ax_isPi p, fun _ _ _ => realize_ax p, fun N _ h =>
    ⟨AsGroup N, AsGroup.addCommGroupOfAx p h, AsGroup.isPPrimary_of_ax p h,
      ⟨AsGroup.equivOfAx p h⟩⟩⟩

/-- Target `Definability.Div`. -/
theorem div_target : Div.{u} := fun p _ γ n hγ =>
  ⟨div p (ω * γ + n), div_isPi p γ n,
    fun _ _ => realize_div p (countable_Iio_omega0_mul_add hγ n)⟩

/-- Target `Definability.UlmBelow`. -/
theorem ulmBelow_target : UlmBelow.{u} := fun p _ γ f hγ hf =>
  ⟨ulmBelow p γ f, ulmBelow_isPi p γ f, fun _ _ _ => realize_ulmBelow p hγ hf⟩

end Definability

end AbelianPGroups
