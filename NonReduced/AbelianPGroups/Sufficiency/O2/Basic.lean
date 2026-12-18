/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.LemmaM.Adjoin
import AbelianPGroups.Dimension.Lemmas
import AbelianPGroups.Classical.FilteredBasis

/-!
# Theorem O2, basic tools

Generic lemmas for the proof of Theorem O2 ([BF, Theorem 6.2], case (O2)), in
`Sufficiency/O2.lean`. They live in general files, under their full names
(`AbelianPGroups.Sufficiency.O2.*`); this file keeps the imports the other `O2/` files use.

* `O2.exists_root_ulmHeight_le` (the root not lowering heights): `LemmaM/Adjoin.lean`;
  `O2.min_ulmHeight_add_of_le`: `Filtration/Lemmas.lean`.
* `O2.FpQuot.smul_mk` (the `ZMod p`-action on a class is the `ℕ`-action of `val` on a
  representative), `O2.mk_sum_zsmul`: `Dimension/FpDim.lean`.
* `levelSub p S T β` (the classes in `FpQuot p S T` with a representative of height `≥ β`; the
  filtrations `X`, the paper's `W_β`, and `Z`, the rooms `Z_β`, of Step 1), `mem_levelSub`,
  `levelSub_antitone`; `incl` (the class map `FpQuot p S' T → FpQuot p S T` for `S' ≤ S`),
  `incl_mk`, `incl_injective`; `fpDim_le_rank_levelSub`, `rank_le_fpDim_of_le_range` (their
  ranks against `fpDim`): `Invariants/Lemmas.lean`, section `LevelSub`.
-/
