/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Facts about `Fin.append` missing from Mathlib

Shared by the back-and-forth API of both libraries: appending an empty tuple, and
composing an appended tuple with a function. (`AbelianPGroups.fin_append_elim0'`,
`BackForth/Defs.lean`, states the same fact as `Fin.append_right_eq_self`.)

Also: `append_comp_castAdd`,
`append_comp_natAdd`, the block embeddings `embL`, `embR` of a scope `n + (p + q)`, and
`append_comp_embL`, `append_comp_embR`.

Also `FirstOrder.Language.update_fin_eq_snoc`:
updating a sequence at its length `n` extends its first `n` entries by `Fin.snoc`.
-/

namespace Fin

variable {X Y : Type*} {n m : ℕ}

/-- Appending an empty tuple changes nothing. -/
theorem append_right_eq_self (x : Fin n → X) (y : Fin 0 → X) : Fin.append x y = x := by
  rw [Fin.append_right_nil x y rfl]; rfl

/-- Composing an appended tuple with a function. -/
theorem comp_append (g : X → Y) (x : Fin n → X) (y : Fin m → X) :
    g ∘ Fin.append x y = Fin.append (g ∘ x) (g ∘ y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem append_comp_castAdd {p q : ℕ} (us : Fin p → X) (ws : Fin q → X) :
    Fin.append us ws ∘ Fin.castAdd q = us := by
  funext i; simp

theorem append_comp_natAdd {p q : ℕ} (us : Fin p → X) (ws : Fin q → X) :
    Fin.append us ws ∘ Fin.natAdd p = ws := by
  funext i; simp

/-- The first `n + p` variables of a scope `n + (p + q)`. -/
def embL (n p q : ℕ) : Fin (n + p) → Fin (n + (p + q)) :=
  Fin.append (Fin.castAdd (p + q)) fun j => Fin.natAdd n (Fin.castAdd q j)

/-- The first `n` and the last `q` variables of a scope `n + (p + q)`. -/
def embR (n p q : ℕ) : Fin (n + q) → Fin (n + (p + q)) :=
  Fin.append (Fin.castAdd (p + q)) fun j => Fin.natAdd n (Fin.natAdd p j)

theorem append_comp_embL {n p q : ℕ} (xs : Fin n → X) (zs : Fin (p + q) → X) :
    Fin.append xs zs ∘ embL n p q = Fin.append xs (zs ∘ Fin.castAdd q) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [embL]

theorem append_comp_embR {n p q : ℕ} (xs : Fin n → X) (zs : Fin (p + q) → X) :
    Fin.append xs zs ∘ embR n p q = Fin.append xs (zs ∘ Fin.natAdd p) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [embR]

end Fin

namespace FirstOrder.Language

/-- Updating a sequence at its length `n` extends its first `n` entries by `Fin.snoc`. -/
theorem update_fin_eq_snoc {X : Type*} (f : ℕ → X) (n : ℕ) (x : X) :
    (fun i : Fin (n + 1) => Function.update f n x i) = Fin.snoc (fun i : Fin n => f i) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    exact Function.update_of_ne (Nat.ne_of_lt j.2) _ _

end FirstOrder.Language
