-- `lean_lib RAPsTest` roots at this file, so a regression module that is not imported
-- here is never compiled by `lake build` and cannot fail.  Every module under
-- `RAPsTest/` must appear below.
import RAPsTest.AxiomGate
import RAPsTest.CharacterizationRegression
import RAPsTest.D5Example
import RAPsTest.EvenExtensionRegression
import RAPsTest.EvenWindowRegression
import RAPsTest.FiniteEmbeddingRegression
import RAPsTest.FiniteRadoRegression
import RAPsTest.FiniteSocleRegression
import RAPsTest.JumpMapRegression
import RAPsTest.JumpSpaceRegression
import RAPsTest.JumpWitness
import RAPsTest.KernelRoomRegression
import RAPsTest.LocalFiniteEmbeddingRegression
import RAPsTest.NonVacuityRegression
import RAPsTest.ScottComplexityRegression
import RAPsTest.SocleLiftRegression
import RAPsTest.UlmRegression
