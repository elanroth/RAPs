-- `lean_lib RAPsTest` roots at this file, so a regression module that is not imported
-- here is never compiled by `lake build` and cannot fail.  Every module under
-- `Test/` must appear below.
import RAPsTest.UlmRegression
import RAPsTest.EvenWindowRegression
import RAPsTest.JumpSpaceRegression
import RAPsTest.JumpMapRegression
import RAPsTest.JumpWitness
import RAPsTest.D5Example
import RAPsTest.FiniteRadoRegression
import RAPsTest.KernelRoomRegression
import RAPsTest.SocleLiftRegression
import RAPsTest.FiniteSocleRegression
import RAPsTest.FiniteEmbeddingRegression
import RAPsTest.LocalFiniteEmbeddingRegression
import RAPsTest.EvenExtensionRegression
import RAPsTest.ScottComplexityRegression
import RAPsTest.CharacterizationRegression
import RAPsTest.NonVacuityRegression
import RAPsTest.AxiomGate
