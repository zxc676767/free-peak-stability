import Lean.Replay
import FLIntegral
import FSEnvelope
import HBBox
import HGBase
import HGTransfer
import IBNResult
import ICYVolume
import ICYWeight
import ICZPrice
import IDEOpt
import IGHReport
import IKResult
import IMStrict
import JGTVSecant
import LLBox
import Mathlib.Analysis.Calculus.DSlope
import NAGap
import NAResult
import NCResult
import NICone
import ODGauge
import ODParams
import ORDiagonal
import OTSharp
import OUAll
import OWSequence
import PRPeakLevel
import VFreeLimit
import XTFatou
import YBIntegral
import YHBase
import YKHull
import YKStrong
import YLSelect
import YMCharge
import YRMass
import YRShift
import YRSigned
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 9 uses dependencies checked in the first eight batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`BADRay, `BADHull, `BADMotion, `BADScale, `BAHCap, `BAHClip, `BAHBound, `BAHResidue, `BAHComparison, `BAPChart, `BAPMix, `BAPGeometry, `BAPStrong, `BAQMass, `BAQGauge, `BAQDef, `BAQShift, `BAQFrame, `BAHChart, `BAHBelow, `BAHTrial, `BAHInput, `BAQStrong, `BAQFubini, `BAQGlobal, `BAPLine, `BAPRay, `BAPOrder, `BAPRead, `BAPPoint, `BAGGap, `BAGRates, `BADHeight, `BADFit, `BADAll, `BAGDom, `BAGPoint, `BAGRead, `BAGGauge, `BAQCritical, `BAQEnvelope, `BAQRefined, `BAGUpper, `BAPCharge, `BAPContact, `BAPFatou, `BAPWindow, `BAVLaw, `BAVCut, `BAVSegment, `BAQFactor, `BAQStrict, `BAQScalar, `BAQPremium, `BARLoss, `BARBalance, `BAQImproved, `BARResult, `BAQSaturation, `BARSharp, `BAPSection, `BAPProbe, `BAPModel, `BAVMark, `BAVWindow, `BAVSimplex, `BAVVolume, `BAVCont, `BAVBudget, `BAVEnergy, `BAVRecovery, `BATCharge, `BATPull, `BAPProjection, `BATLower, `BATCut, `BAQDual, `BAQCharacter]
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
 