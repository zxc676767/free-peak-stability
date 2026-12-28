import Lean.Replay
import BBCPara
import BBCSpill
import BBCTrace
import BBXBase
import BCEResult
import BCMResult
import BCQDual
import BCUResult
import BDFArea
import BDIBase
import BDKResult
import BDNResult
import BDRPairing
import BDWBudget
import BDWDefect
import BDWFirst
import BDYBase
import BDYResult
import BDZModel
import BDZPositive
import BDZResult
import BGEqual
import IACGauge
import IACHull
import ICWClosed
import ICXWeight
import IDEMask
import IGMPeak
import LUNear
import MDResult
import MDVolume
import Mathlib.Algebra.QuadraticDiscriminant
import NCBudget
import NNStrip
import ONFacet
import ONPath
import OPBlend
import OPDensity
import OPFace
import OPGet
import OPMove
import OQDecompose
import OQNear
import OQObserve
import ORDiagonal
import ORNear
import ORWeighted
import OUVolume
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 13 uses dependencies checked in the first twelve batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`BEFBase, `BEFBM, `BEFBound, `BEFPad, `BEFPoly, `BEFResult, `BEGBase, `BEGScale, `BEGSolve, `BEGResult, `BEMBase, `BEMLinear, `BEMJet, `BEMMixed, `BEMBilinear, `BEMEnergy, `BEMCauchy, `BEMFacet, `BEMFan, `BENBase, `BENHat, `BEOBase, `BEOInt, `BEOCoercive, `BEOAttain, `BEOLimit, `BEOStable, `BEOUniform, `BEOCompact, `BEOPayoff, `BEOResult, `BEPField, `BEPFlow, `BETBase, `BETClip, `BETDecay, `BETMoving, `BETResult, `BEUResult, `BEULast, `BEVBase, `BEVResult, `BEWResult, `BEWBill, `BEHFirst, `BEHScalar, `BEHGeometry, `BEHResult, `BEIBound, `BEMEnd, `BEMUnit, `BEMAtoms, `BENSurface, `BENRows, `BENMass, `BEPRecovery, `BEPTransfer, `BEPUniform, `BEPScore, `BEPScalar, `BEPSpatial, `BEPSaddle, `BEPResult, `BEXBase, `BEXReal, `BEXResult, `BEABase, `BEACertificate, `BEATranslate, `BEHExact, `BEIFixed, `BEICompact, `BEIAlign, `BEIRead, `BEIResult, `BEISmall, `BENTail, `BENClip, `BENExpand, `BENPair, `BEQBase, `BEQScale, `BEQResult, `BEQBridge, `BERScalar, `BEAResult, `BEKBase, `BEKSequence, `BEYBase, `BELGeometry, `BELShift, `BELSample, `BERTail, `BERLimit, `BERSelf, `BERTests, `BEYLocal, `BEYShape, `BEZGlobal, `BEGFixed, `BEJApprox, `BEJSample, `BEJShape, `BEJResult, `BEJShift, `BEKPositions, `BEKShape, `BEKResult, `BELDensity, `BELGood, `BELNormalize, `BELPeak, `BELResult, `BEGMark, `BEGNecessary, `BEZResult, `BEJEnvelope]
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
 