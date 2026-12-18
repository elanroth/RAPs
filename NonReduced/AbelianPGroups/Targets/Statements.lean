/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import AbelianPGroups.Targets.TheoremW
import AbelianPGroups.Targets.TheoremC
import AbelianPGroups.Targets.LemmaM
import AbelianPGroups.Targets.Structure
import AbelianPGroups.Targets.Extension
import AbelianPGroups.Targets.Classical
import AbelianPGroups.Targets.Trap
import AbelianPGroups.Targets.NoteResults
import AbelianPGroups.Targets.NoteExamples
import AbelianPGroups.Targets.Scott

/-!
# All target statements of `AbelianPGroups`

Every statement is a `def ... : Prop` (a target, not a theorem); every target is proved, and its
docstring names the theorem that proves it.
Index:

* `TheoremW.{Odd,Even,Limit}{Necessity,Sufficiency}`, `TheoremW.{OddPart,EvenPart,LimitPart}`,
  `TheoremW.Statement` ([BF, Theorem 1.1]).
* `TheoremC.{OddPart,EvenPart,LimitPart,Statement,SocleClause_iff,OddClausesElim0_iff,
  EvenClausesElim0_iff,CFromW}` ([Sc, Theorem 8.1]; [BF, Corollary 1.2(ii)]).
* `LemmaM.{M1,M2,M3,Statement}` ([Sc, Lemma 6.2]).
* `Targets.{Splitting,ComplementLength,FactF,CountableStabilization,FactT,FactS,
  DivisibleClassification}`.
* `Targets.{LemmaV,LemmaX,BFRelDirectSum,Terms,LemmaSocle,LemmaShort}`; the height clauses as
  stand-alone props `Targets.{HeightClauseOdd,HeightClauseEven,HeightClauseLimit}`.
* `Targets.{RoomBstar,WClauses,ClauseMonotonicity,IsoCase,UnionLemma,Sandwich,SplittingBF,
  OddCaseSplit}` ([BF], Cor. 1.2(iii), Rem. 3.3, Prop. 4.3, Lemmas 5.1, 5.2, 5.5, 6.1).
* `Targets.{Ulm,ZippinB,InfiniteRoom,KaplanskyEx38,FuchsLemma39,Rado,M52Odd,M52Even,M52Limit,
  RestrictBstarOdd,RestrictBstarEven,RestrictBstarLimit}` (classical inputs and the reduced
  theorem).
* `Targets.{Trap,TrapOrientation,PruferSocle,KernelExample}` (concrete tests);
  `Targets.{Example22,Example23}` ([BF], Examples 2.2, 2.3).
* The group Scott targets of `Targets/Scott.lean` (`AbelianPGroups.Bridge`,
  `AbelianPGroups.Classification`, ...), imported here.
* Not imported here: `Targets.{ZippinA,PruferBounded}` (`Targets/Existence.lean`, the two
  classical existence theorems).
-/
