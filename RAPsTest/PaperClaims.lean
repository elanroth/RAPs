/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.Paper

/-!
# The claims of the paper that Lean checks

Every declaration under `RAPs.Paper` that checks a claim of the paper carries the tag
`@[paper_claim "<claim id>"]`. This file fails to compile if any tagged declaration depends on
`sorryAx`, on a new axiom, or on `native_decide`; see `RAPs.Paper.Claim`.
-/

#paper_claims_gate
