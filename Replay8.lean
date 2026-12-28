import Lean.Replay
import LYResult
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuous
import NICone
import OPMass
import OPNormalL2
import OPNudge
import OQNear
import ORCentering
import ORWeighted
import OWSequence
import QANear
import QCGap
import QCMotion
import YFExact
import YGFinal
import YHFee
import YJResult
import YKCore
import YKNormal
import ZTAligned
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 8 uses dependencies checked in the first seven batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`ICZBase, `IDBBase, `IDBEqual, `IDBConvex, `IDBStar, `IDEBase, `IACHull, `IACBound, `IACMass, `IACResult, `IBFLine, `IBFPatch, `ICZClock, `ICZTriangle, `ICZIntegrable, `ICZLaw, `ICZFee, `IDBOpt, `IDEOpt, `IDEProfile, `IDBInt, `IACCut, `IACNear, `IACTrace, `IACPower, `IACDefect, `IACFit, `IACContact, `IACObstacle, `IBFDensity, `IBFPolar, `IBFGauge, `IBFMass, `ICZQuantile, `ICZPrice, `ICZResult, `IDEAngle, `IDEMask, `ICWMass, `IGMBase, `IGMMin, `IDEDual, `IGMCompare, `IGMResult, `ICWContact, `ICWFace, `ICWClosed, `ICWResult, `IBFJoint, `IBFScaling, `IACRemainder, `IACUniform, `IACTransfer, `IACBudget, `IACApprox, `IGMPeak, `ICWUpper, `IDEQuant, `IGMMax, `IDEInterval, `IBFResult, `ICXClip, `IACAligned, `IACCost, `IACMarked, `IACSpatialControl, `IACSpatial, `IACSpatialNear, `IACSpatialPower, `IACSpatialResult, `IGMBound, `IDEUniform, `IGMVanish, `IGHModel, `IGHReport, `IBGOuter, `IBGWeighted, `IACGauge, `IBGResult, `ICXBase, `ICXSign, `ICXPair, `ICXPatch, `ICXResult, `IACFirst, `IACJoin, `IACRecovery, `IGHSequence, `IBHIntegral, `IBHZero, `IBHWhole, `IBHResult, `ICYBase, `ICYProfile, `ICYResult, `ICXWeight, `ICYWeight, `ICYDual, `IIRWeight, `IIRClose, `IACChange, `IACContinuous, `IIRSmooth, `IIRFactored, `IACDiagonal, `IIRTrial, `ICYLaw, `ICYBest, `ICYNormal, `IGHRecovery, `IBHMean, `IACRadial, `IACRaw, `IACExact, `ICYBalance, `IACVolume, `ICYVolume, `IACFocus, `IBNResult, `IKNest, `IKScale, `IKObstacle, `IKRealized, `IKResult, `IMStrict, `IPBase, `IPAxis, `IPResult, `IPCube]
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
 