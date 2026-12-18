/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Scott.Complexity

/-!
# The catalog of Scott-sentence targets

`scottClassificationTargets γ n` records, for groups of length `ω·γ + n`, the target class
of Scott sentence in each tail case, as plain data. This file checks by `rfl` that two of
its fields are the corresponding templates. It fails if a field is wired to the wrong
template, or if the catalog stops being a definition that unfolds (for instance, if it is
replaced by an opaque or axiomatized complexity).
-/

open Ordinal

/-- The limit-length field is the limit template. -/
example (γ : Ordinal) (n : ℕ) :
    (scottClassificationTargets γ n).limit = scottSentence_limit γ :=
  rfl

/-- The field for two infinite tail invariants is the corresponding template. -/
example (γ : Ordinal) (n : ℕ) :
    (scottClassificationTargets γ n).twoInfinite =
      scottSentence_twoInfinite γ n :=
  rfl
