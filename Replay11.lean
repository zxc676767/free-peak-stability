import Lean.Replay
import BAPWindow
import BATCharge
import BAVBudget
import BBFTube
import BBWFit
import BBWMass
import BBWPatches
import BBWProbe
import BBWSum
import BBXBase
import BBXMinima
import BBZAlign
import BBZSelect
import BBZSize
import BBZSolve
import HBInvert
import IDEOpt
import IGHModel
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuous
import NIChart
import NPGap
import NPNorm
import PRModel
import YHResult
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 11 uses dependencies checked in the first ten batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`BCWFan, `BCWFlat, `BCDTotal, `BCDOverlap, `BCDActual, `BCFBase, `BCFZone, `BCFPatch, `BCFResult, `BCHSlice, `BCHBounds, `BCHCore, `BCHResult, `BCHHull, `BCHScale, `BCHPatch, `BCGResult, `BCWAway, `BCWTip, `BCWRoute, `BCLBase, `BCNCharts, `BCLCost, `BCLSeparate, `BCLDrift, `BCLResult, `BCNResult, `BCWError, `BCWTransfer, `BCWProbe, `BCWCells, `BCWPatches, `BCWFrame, `BCWFull, `BCTPrice, `BCTResult, `BCSCompact, `BCSShift, `BCSAttain, `BCSPremium, `BCSResult, `BCPSize, `BCPPrice, `BCPPair, `BCPExtract, `BCPResult, `BCMBase, `BCMProjection, `BCMBinary, `BCMResult, `BCQCompact, `BCUPrism, `BCUMass, `BCUPositive, `BCUResult, `BCWInf, `BCQSwap, `BCQCore, `BCEClock, `BCEGame, `BCQEqual, `BCEResult, `BCQSolve, `BCQDual, `BCYPrice, `BCYResult, `BCRParts, `BCRBase, `BCRResult, `BCJBase, `BCJSupport, `BCJDiff, `BCJResult, `BCQUnique, `BCVRobust, `BCVResult, `BCWDistance, `BCWSurvival, `BCKLimit, `BCKResult, `BCQClassify, `BCQAsymptotic, `BCWCluster]
   let mut decls : Std.HashMap Name ConstantInfo := {}
   let mut checked := 0
   let mut thms := 0
   let mut shared := 0
   for mod in modules do
     if base.header.moduleNames.contains mod then
       throwError "Unexpected project module in base environment: {mod}"
     let (md, _) ← readModuleData (← findOLean mod)
     for ci in md.constants do
       if ci.isUnsafe then continue
       if ci.isPartial then
         if ci.isTheorem then throwError "Incomplete theorem {ci.name}"
         logInfo m!"Compiler helper omitted by Lean replay: {ci.name}"
         continue
       if let .axiomInfo _ := ci then throwError "Unexpected axiom declaration {ci.name}"
       checked := checked + 1
       if ci.isTheorem then thms := thms + 1
       if let some prev := (decls[ci.name]?).orElse (fun _ => base.find? ci.name) then
         unless ci.isTheorem && prev.isTheorem && ci.type == prev.type do
           throwError "Inconsistent duplicate {ci.name}"
         let .thmInfo info := ci | throwError "Expected theorem {ci.name}"
         let newName := Name.str (.str .anonymous "ReplayCopy") (toString shared)
         if decls.contains newName || base.contains newName then throwError "Name clash {newName}"
         decls := decls.insert newName (.thmInfo { info with name := newName })
         shared := shared + 1
       else
         decls := decls.insert ci.name ci
   let verified ← base.replay decls
   for (n, ci) in decls do
     let some c := verified.find? n | throwError "Missing replayed declaration {n}"
     unless c.type == ci.type do throwError "Type mismatch {n}"
   logInfo m!"KERNEL REPLAY OK | modules {modules.size} | safe declarations {checked} | theorem declarations {thms} | kernel additions {decls.size} | repeated proofs checked under fresh names {shared}"
 