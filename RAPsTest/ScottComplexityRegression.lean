import RAPs.Scott.Complexity

/-!
# Scott-classification boundary regressions

These checks pin the honest formal boundary: the five draft templates are
computable data, with no axiomatized complexity oracle.
-/

open Ordinal

/-- The target catalog preserves the recorded limit class. -/
example (γ : Ordinal) (n : ℕ) :
    (scottClassificationTargets γ n).limit = scottSentence_limit γ :=
  rfl

/-- The target catalog preserves the two-infinite draft class. -/
example (γ : Ordinal) (n : ℕ) :
    (scottClassificationTargets γ n).twoInfinite =
      scottSentence_twoInfinite γ n :=
  rfl
