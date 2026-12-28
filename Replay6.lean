import Lean.Replay
import FGReference
import FPBase
import FSHSigns
import JGTVGauge
import JGTVOffset
import JSSecant
import LBPair
import LCDist
import LGGlobal
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import NLResult
import NLTV
import OAAE
import OBPoint
import OKPress
import OKStrictAspect
import OPAsymptote
import OPBlend
import OPMass
import ORCentering
import ORDerivative
import ORRecovery
import PXNormals
import PZShape
import QCOpt
import QCResult
import QDTranslation
import QEFloor
import QEMotion
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 6 uses dependencies checked in the first five batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`XRBase, `XRMeas, `XSBase, `XSArea, `XSControl, `XSFit, `XSLoss, `XSUniform, `XSDown, `XSFlow, `XSColumn, `XRArea, `XRPrice, `XRResidual, `XRBalance, `XRWindow, `XRPay, `XRGeometry, `XRCharts, `XRCharges, `XRCombined, `XRUniform, `XRResult, `XSReal, `XSResult, `XUReverse, `XUMotion, `XUThreshold, `XUClass, `XUFit, `XURaw, `XUResult, `XUTransfer, `XTFatou, `XTWeight, `XTCross, `XTSharp, `XTSpread, `XTResult, `XUHeight, `XUSequence, `XUIntegrated, `XVGlobal, `XYBase, `XWExp, `XYZ, `XYRadial, `XYW, `XYEvent, `XYResult, `XWTime, `XWCap, `XWTangent, `XWActive, `XZBase, `XZDeriv, `XZShape, `XZEnds, `XZGlobal, `XZResult, `XTConvergence, `XTTest, `XTEstimate, `XTControl, `XTRigidity, `XTWhole, `XTUnique, `XTDensity, `XTApplication, `XTApprox, `XTDistance, `XYCollapse, `XYShape, `XYAlgebra, `XWSingle, `XWResult, `ZUBase, `ZVBase, `ZVFit, `ZTIntegral, `ZTCharge, `ZTNormalize, `ZTBound, `ZTResult, `ZUMotion, `ZUTrace, `ZURate, `ZUNorms, `ZUUniform, `ZUGeometry, `ZUScalar, `ZUResult, `ZTAntipodal, `ZVBody, `ZVResult, `ZTMotion, `ZTOdd, `ZTSymmetry, `ZVExact, `ZTAligned, `ZVDiagonal, `ZWBase, `ZWCap, `ZWLittle, `ZWResult, `ZYAtoms, `ZYEven, `ZYResult, `ZZFAttain, `ZZFAlign, `ZZFVolumes, `ZZFPrice, `ZZFit, `ZZMoShape, `ZZMode, `ZZIntegral, `ZZSlice, `ZZPDivided, `ZZPoly, `ZZSelect, `ZZExpand, `ZZForce, `ZZMass, `ZZRead, `ZZSplit, `ZZResult, `ZZGap]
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
 