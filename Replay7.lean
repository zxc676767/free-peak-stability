import Lean.Replay
import Mathlib.MeasureTheory.Integral.Prod
import OURealize
import PCPositive
import QCMotion
import QCResult
import QEBudget
import XTDistance
import XTFatou
import XTSpread
import XUReverse
import XVGlobal
import ZTAligned
import ZTBound
import ZTIntegral
import ZTMotion
import ZTNormalize
import ZUMotion
import ZUResult
import ZUScalar
import ZVFit
import ZWResult
import ZYAtoms
import ZYEven
import ZYResult
import ZZFPrice
import ZZMode
import ZZSlice
import ZZSplit
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 7 uses dependencies checked in the first six batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`YHBase, `YHQuantile, `YJBase, `YJCompact, `YHSign, `YHResult, `YRBase, `YRSigned, `YRPair, `YRLevels, `YRMass, `YHFeeBase, `YHFee, `YHFeeInt, `YJData, `YJDual, `YJTrace, `YRShift, `YRGeometry, `YKHull, `YKCore, `YKMass, `YJMin, `YJAngle, `YJPrimal, `YJResult, `YBQuantile, `YBIntercept, `YBOpt, `YBResult, `YRTrial, `YKScalar, `YKRead, `YKNormal, `YKShift, `YKResult, `YUEstimate, `YKStrong, `YUGap, `YBIntegral, `YBScore, `YBTrace, `YBJoint, `YBTranslate, `YBFinal, `YRStep, `YRMoving, `YRExact, `YRUniform, `YRUpper, `YRModel, `YRParam, `YRVariable, `YKCovariant, `YKPull, `YKVariable, `YKTrial, `YULimit, `YUBody, `YUResult, `YFTest, `YFResult, `YMCharge, `YPBase, `YPSupport, `YPResult, `YFSupport, `YFStability, `YFConvergence, `YFExact, `YMPoint, `YMFull, `YLSelect, `YLShape, `YLPoint, `YLAlign, `YLSolve, `YLCompact, `YLInside, `YLFinish, `YLResult, `YMLower, `YGSelect, `YGDiagonal, `YGResult, `YMResult, `YQMass, `YQCap, `YQResult, `YGRealize, `YGStrict, `YGBinary, `YGFinal, `YFExt, `YDMoving, `YDResult, `YDPoint, `YNIntegral, `YNRead, `YNTransfer, `YNResult, `YNChart, `YNClass, `YOConvex, `YOScalar, `YOResult]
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
 