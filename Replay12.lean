import Lean.Replay
import BAPSection
import BAQGlobal
import BARResult
import BBDLimit
import BBDUpper
import BBYFit
import BBYKernel
import BBYRay
import BCFBase
import BCJBase
import BCLResult
import BCPSize
import BCQClassify
import BCSShift
import BCTResult
import BCVResult
import BCWCluster
import BCWDistance
import BCWFan
import BCWFrame
import HGHom
import IACHull
import ICWContact
import ICZQuantile
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import NICone
import NICover
import NNGradient
import NNWeight
import ONProject
import ORAttain
import ORCovariant
import ORExcess
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 12 uses dependencies checked in the first eleven batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`BDWBase, `BDWMeasure, `BDFArea, `BDWFirst, `BDWInput, `BDWDefect, `BDFSlice, `BDFBand, `BDFResult, `BDSBase, `BDDBase, `BDDTrial, `BDDGauge, `BDDPoint, `BDDResult, `BDOBase, `BDOCover, `BDOLimit, `BDOResult, `BDSNorm, `BDSScalar, `BDSDrift, `BDSCone, `BDSRows, `BDSBalance, `BDSResult, `BDMCover, `BDMPower, `BDMUniform, `BDMResult, `BDWNarrow, `BDWSector, `BDWAmount, `BDWPack, `BDWExcess, `BDWOverlap, `BDWDirected, `BDXResult, `BDHBase, `BDHResult, `BDTScale, `BDTStable, `BDTResult, `BDWLevel, `BDWMajor, `BDWUpper, `BDWDistance, `BDWBudget, `BDWCluster, `BDYBase, `BDYResult, `BDYCenter, `BDPRates, `BDPZero, `BDPResult, `BDZAbsorb, `BDZTransfer, `BDZModel, `BDZClose, `BDZCriterion, `BDNSelect, `BDNHull, `BDNDetect, `BDNMark, `BDNPoly, `BDIBase, `BDIDeriv, `BDIResult, `BDKCont, `BDKSimplex, `BDKMax, `BDKResult, `BDNPair, `BDNScale, `BDZCut, `BDZPositive, `BDZActual, `BDZFamily, `BDNRecovery, `BDNResult, `BDRBase, `BDRResidual, `BDRPairing, `BDZResult]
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
 