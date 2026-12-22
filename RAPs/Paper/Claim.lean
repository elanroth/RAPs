/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Lean

/-!
# Tagging a declaration with the claim of the paper that it checks

The modules under `RAPs.Paper` follow the paper's proofs claim by claim. Each claim there is a
Lean declaration tagged with the identifier of the claim:

```
@[paper_claim "thm:bf/proof-odd-step1-reach/c03"]
theorem claim_one ... := ...
```

An identifier is the label of a numbered statement of the paper (`lemma:rel-root`), or of a step
of the proof of the main theorem (`thm:bf/proof-odd-step1-reach`), followed by the number of the
claim inside it (`c03`). The tags are stored in the environment, so they can be listed
(`#paper_claims`) and checked (`#paper_claims_gate`): nothing here trusts a comment.

* `#paper_claims` lists every tagged declaration, one line per tag.
* `#paper_claims_gate` fails unless every tagged declaration depends only on Lean's three
  standard axioms. A `sorry` (which appears as `sorryAx`), a new `axiom` or a use of
  `native_decide` under any tagged declaration makes it fail.
-/

open Lean Elab Command

namespace RAPs.Paper

/-- A claim of the paper together with a declaration that checks it. -/
structure ClaimEntry where
  /-- The identifier of the claim, for example `thm:bf/proof-odd-step1-reach/c03`. -/
  id : String
  /-- The declaration tagged with the claim. -/
  decl : Name
  deriving Inhabited, BEq

/-- The claims of the paper that have been tagged, in the order the tags were added. -/
initialize paperClaimExt : SimplePersistentEnvExtension ClaimEntry (Array ClaimEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun entries entry => entries.push entry
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

/-- `@[paper_claim "id"]` records that the declaration checks the claim `id` of the paper. A
declaration may carry several tags, and a claim may be checked by several declarations. -/
syntax (name := paperClaimAttr) "paper_claim " str : attr

initialize registerBuiltinAttribute {
  name := `paperClaimAttr
  descr := "records which claim of the paper this declaration checks"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    let `(attr| paper_claim $id:str) := stx | throwUnsupportedSyntax
    unless kind == AttributeKind.global do
      throwError "`paper_claim` cannot be local or scoped"
    let id := id.getString
    if id.isEmpty || id.any Char.isWhitespace then
      throwError "`paper_claim`: the identifier must be nonempty and contain no spaces"
    let entry : ClaimEntry := { id, decl }
    if (paperClaimExt.getState (← getEnv)).contains entry then
      throwError "`paper_claim`: `{decl}` is already tagged with \"{id}\""
    modifyEnv (paperClaimExt.addEntry · entry)
}

/-- The tagged claims, sorted by identifier and then by declaration name. -/
def sortedClaims (env : Environment) : Array ClaimEntry :=
  (paperClaimExt.getState env).qsort fun x y =>
    x.id < y.id || (x.id == y.id && x.decl.toString < y.decl.toString)

/-- `#paper_claims` lists every declaration tagged with `@[paper_claim]`. -/
elab "#paper_claims" : command => do
  let claims := sortedClaims (← getEnv)
  let lines := claims.map fun c => s!"{c.id}  {c.decl}"
  logInfo (m!"{claims.size} tagged declarations\n" ++ "\n".intercalate lines.toList)

/-- The axioms a tagged declaration may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper_claims_gate` fails unless every declaration tagged with `@[paper_claim]` depends
only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#paper_claims_gate" : command => do
  let claims := sortedClaims (← getEnv)
  let mut bad : Array MessageData := #[]
  let mut seen : NameSet := {}
  for c in claims do
    if seen.contains c.decl then continue
    seen := seen.insert c.decl
    let axioms ← liftCoreM (collectAxioms c.decl)
    let extra := axioms.filter (!standardAxioms.contains ·)
    unless extra.isEmpty do
      bad := bad.push m!"{c.decl} (claim {c.id}) depends on {extra.toList}"
  unless bad.isEmpty do
    throwError (MessageData.joinSep bad.toList "\n")
  logInfo m!"{claims.size} tagged declarations for {(claims.map (·.id)).toList.eraseDups.length} \
    claims; each depends only on {standardAxioms}"

end RAPs.Paper
