/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Classical.ZippinA.DirectSum
import AbelianPGroups.Classical.ZippinA.BlockInduction

/-!
# Zippin's existence theorem, proved

`Classical.zippinA : Targets.ZippinA p` (Zippin's theorem in [M], the "if" direction;
Zippin 1935, §9; [F, Ch. 11]): for every countable `l` and every admissible `f`, there is a
countable reduced `p`-group of length `l` with Ulm invariants `f`.

Proof: `ZippinA.zippinA_of_topBlockExistence'` (decompose `(l, f)` into top blocks and take
a direct sum) applied to `ZippinA.topBlockExistence` (every top block is realized, by
transfinite induction on blocks with a cyclic top of any order; the limit step amalgamates the
tops of a cofinal sequence of blocks, `ZippinA.Amalg`).
-/

universe u

namespace AbelianPGroups

namespace Classical

/-- **Target `ZippinA`**: Zippin's existence theorem, with no hypotheses. -/
theorem zippinA {p : ℕ} [Fact p.Prime] : Targets.ZippinA.{u} p :=
  ZippinA.zippinA_of_topBlockExistence' ZippinA.topBlockExistence

end Classical

end AbelianPGroups
