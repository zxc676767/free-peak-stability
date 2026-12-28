import Lean.Replay
import BAPSection
import BAQGauge
import BAQGlobal
import BAQScalar
import BATLower
import BAVCut
import BAVEnergy
import BAVLaw
import BAVRecovery
import BAVVolume
import BAVWindow
import BLRealize
import FPBase
import HWExp
import ICZFee
import ICZPrice
import ICZQuantile
import IDEOpt
import IPCube
import IPResult
import KMGlobal
import NAGap
import NKBalance
import NLTV
import ORIntegral
import OUAll
import OUQuadratic
import QDResult
import QDTranslation
import VFDelta
import YFExact
import YKHull
import YLResult
import YRMass
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 10 uses dependencies checked in the first nine batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`BBXBase, `BBWOrd, `BBWQuote, `BBWMass, `BBFBase, `BBFCoord, `BBFFaces, `BBFMeasure, `BBFShadow, `BBXWeights, `BBXAxis, `BBXDiag, `BBXFacets, `BBXStrong, `BBZShape, `BBZCompact, `BBZAlign, `BBZSize, `BBZPrice, `BBZSelect, `BBZSolve, `BBFSurface, `BBFArea, `BBFTube, `BBFResult, `BBWSum, `BBWTotal, `BBWActual, `BBWShift, `BBZPair, `BBZResult, `BBZCap, `BBWProbe, `BBWPatches, `BBZDistance, `BBXResult, `BBWAll, `BBWFit, `BBXMinima, `BBXRobust, `BBXEnergy, `BBXCoefficient, `BBWInf, `BBUTent, `BBGBase, `BBCBase, `BBCUnion, `BBCPara, `BBCMixed, `BBCTail, `BBCClip, `BBDBalance, `BBDTrial, `BBDTail, `BBDGauge, `BBGSimple, `BBULens, `BBUGain, `BBUVol, `BBYBase, `BBYRay, `BBYKernel, `BBYAverage, `BBYFit, `BBYIntegrals, `BBYResult, `BBYUnique, `BBCResult, `BBDDCT, `BBDPoint, `BBDUpper, `BBGDet, `BBGSlide, `BBGResult, `BBUShell, `BBUBand, `BBUScale, `BBUZero, `BBYModulus, `BBYUpper, `BBYEquality, `BBCTrace, `BBCSpill, `BBDLimit, `BBUShape, `BBUHeight, `BBUMajor, `BBUPoint, `BBYBudget, `BBYDepths, `BBYStrict, `BBRTwo, `BBUUpper, `BBUResult, `BBRAttain, `BBRSub, `BBRResult, `BBJResult, `BBKBase, `BBKCert, `BBKValues, `BBKResult, `BBLResult, `BBIMargin, `BBICross, `BBIPrice, `BBIExact, `BBIDrift, `BBIGap, `BBIResult]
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
 