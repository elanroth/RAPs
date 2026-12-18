/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import InfinitaryLogic.ScottExistence

/-!
# Back and forth from a given pair of tuples

Orbits need more than `nonempty_equiv_of_backForth`: starting from a pair `(a, b)` in a
back-and-forth system, the isomorphism should send `a` to `b`. The two lemmas that do this,
`exists_equiv_of_surjective` and `exists_equiv_of_backForth`, are in `ScottExistence.lean`, next
to `nonempty_equiv_of_surjective` and `nonempty_equiv_of_backForth`, which are their corollaries.
This module only imports that file, for `Montalban/Orbits.lean`.
-/
