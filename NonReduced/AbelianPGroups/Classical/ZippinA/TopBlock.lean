/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.TopBlockAmalgam
import AbelianPGroups.Classical.ZippinA.TopBlockFinite

/-!
# Zippin's existence theorem: the first steps towards `TopBlockExistence`

`ZippinA.TopBlockExistence p` (`Reduction.lean`) is proved as `topBlockExistence` in
`BlockInduction.lean`, and with it `Targets.ZippinA` (`Classical.zippinA`). This
file only gathers the two files the proof starts from:

* `topBlockExistence_of_lt_omega0` (`TopBlockFinite.lean`): every top block with top `β < ω`.
* The limit step of the construction, as far as heights (`TopBlockAmalgam.lean`): for the amalgam
  `Amalg y = (⨁ n, K n) / ⟨y n - y 0⟩`, heights below the top are read in `⨁ n, K n`
  (`ulmSubgroup_amalg_eq_map`), the top level is `⟨t⟩` (`ulmSubgroup_amalg_top`), `t` has the
  order of the `y n` (`pow_nsmul_amalgTop_ne_zero`), and for order-`p` tops the amalgam is
  countable, reduced, of length `l + 1` with `u(l) = 1` (`amalg_of_order_p`).

The Ulm invariants of the amalgam below its top are read through a quotient
(`ulmDim_amalg_eq_sum`, `BlockAmalg.lean`).
-/
