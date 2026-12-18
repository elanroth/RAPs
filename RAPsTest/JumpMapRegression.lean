/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import RAPs.BackForth.JumpMap

/-!
# The jump map

This file pins the interface of the jump map `ḡ_β : S_β(G, F) → S_β(H, E)` induced by
`φ : F →+ E`: it is defined by `[c] ↦ [φ c]`, it needs only the height floor at `β` and
`β + 1` (not height preservation), it is a homomorphism and not an equivalence, and its
injectivity is a condition on `φ` (`jumpMap_injective_iff`). The test fails if the jump map
is rebuilt with stronger hypotheses, as an equivalence, or with a different formula on
classes.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- The jump map is computed on representatives: `ḡ_β [c] = [φ c]`. -/
example {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β)) (hβ : IsHeightFloorAt p φ β)
    (c : jumpNum p F β) :
    jumpMap p φ hsucc hβ (QuotientAddGroup.mk c)
      = QuotientAddGroup.mk (jumpNumMap p φ hsucc c) :=
  jumpMap_mk p φ hsucc hβ c

/-- Height preservation implies the height floor, which is all the jump map needs. -/
example {F : AddSubgroup G} {E : AddSubgroup H} {φ : F →+ E}
    (hφ : IsHeightPresOn p φ) : IsHeightFloorOn p φ :=
  hφ.isHeightFloorOn p

/-- The height floor at every level gives the floor at each single level, which is what
`jumpMap` takes at `β` and `β + 1`. -/
example {F : AddSubgroup G} {E : AddSubgroup H} {φ : F →+ E}
    (hφ : IsHeightFloorOn p φ) (γ : Ordinal.{0}) : IsHeightFloorAt p φ γ :=
  hφ γ

/-- Injectivity of the jump map says that `φ` reflects the denominator: if `φ c` lies in
`p(E ∩ p^β H)` then `c` lies in `p(F ∩ p^β G)`. It is a condition on `φ`. -/
example {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β)) (hβ : IsHeightFloorAt p φ β) :
    Function.Injective (jumpMap p φ hsucc hβ) ↔
      ∀ c : jumpNum p F β,
        (φ ⟨(c : G), jumpNum_le_self p F β c.2⟩ : H) ∈ jumpDen p E β →
          (c : G) ∈ jumpDen p F β :=
  jumpMap_injective_iff p φ hsucc hβ

/-- The jump map is not injective when the target jump space is zero and the source is
not. If `jumpMap` were built as an equivalence, this would be unprovable. -/
example {F : AddSubgroup G} {E : AddSubgroup H} (φ : F →+ E) {β : Ordinal.{0}}
    (hsucc : IsHeightFloorAt p φ (Order.succ β)) (hβ : IsHeightFloorAt p φ β)
    (htarget : Subsingleton (jumpSpace p E β))
    (hsource : ¬ Subsingleton (jumpSpace p F β)) :
    ¬ Function.Injective (jumpMap p φ hsucc hβ) :=
  jumpMap_not_injective_of_target_subsingleton p φ hsucc hβ htarget hsource
