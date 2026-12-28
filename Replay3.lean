import Lean.Replay
import BGDirection
import FGExpansion
import FGVolume
import FLGauge
import FPBase
import FSOCap
import HBBox
import HBInvert
import HPRidge
import JDBudget
import JGTVOffset
import JGTVSlice
import JIEssential
import JSMix
import JSRelative
import LBBase
import LBLaw
import LCResult
import LDEnvelope
import LDProb
import LDVariation
import LHScale
import LPCenter
import LUResult
import LUWeighted
import MGResult
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import PRModel
import PRSolid
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 3 uses dependencies checked in the first two batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`NABridge, `NAMono, `NBMedian, `NBStrict, `NBResult, `NAMeas, `NARoot, `NAOrder, `NAGap, `NATest, `NKBase, `NKShape, `NKLaw, `NKScore, `NKTrial, `NKInter, `NKBalance, `NKAmount, `NKCost, `NKInt, `NKLimit, `NKResult, `NIBase, `NIFace, `NISupport, `NIRealize, `NITranslate, `NIChart, `NIPieces, `NICover, `NISlice, `NITrace, `NICone, `NIPoly, `NIFan, `NIVolume, `NJLine, `NJSegment, `NJTranslate, `NJWindow, `NJSmooth, `NJPoint, `NJCauchy, `NJInterior, `NAValue, `NAZero, `NAModulus, `NAResult, `NIHeight, `NIShape, `NILaw, `NIZero, `NICoeff, `NIFamily, `NITaylor, `NIDirect, `NIFacet, `NIResult, `NKWall, `NKRatio, `NLSupport, `NLGraph, `NLFlow, `NLRoof, `NLCost, `NLMass, `NLResult, `NJPolar, `NJAlong, `NJRadius, `NJShell, `NJShellBound, `NJTrace, `NJCauchyTrace, `NJStrong, `NCProfile, `NCIdentity, `NCLimits, `NLTV, `NLPair, `NCSandwich, `NIInvert, `NIBudget, `NILower, `NJLocal, `NJMark, `NJIdentify, `NJTransport, `NJLimit, `NJResult, `NLGeom, `NLGauge, `NCNormalize, `NCEndpoints, `NCConstants, `NCBudget, `NCRemainder, `NCResult, `NNChart, `NNPerturb, `NNPoly, `NNRate, `NPContact, `NPNorm, `NPEval, `NQTransfer, `NLFinite, `NRBase, `NRCountable, `NRBounded, `NRApprox, `NQResult, `NNSlab, `NNBound, `NNStep, `NNFirst, `NNGradient, `NNSecond, `NNNull, `NNGeneral, `NPGap, `NPBand, `NPIntegral, `NPError, `NPSequence, `NPTight, `NSMoments, `NPPair, `NPResult, `NSConverge, `NSApprox, `NSResult, `NTOuter, `NTGauge, `NNInterior, `NNWeight, `NNProper, `NNRidge, `NNIdentify, `NNDensity, `NNInvariant, `NTResult, `NSCost, `NSFinite, `NQProbe, `NQEdge, `NQSplit, `NQCubic, `NQEquality, `NSCriterion, `NNDelta, `NNDist, `NNCentered, `NNStrip, `NNTranslation, `NNZero, `NSWitness, `NSPlane, `NNBilinear, `NNForm, `NNOptimal, `NNAttain, `NNOrigin, `NNResult]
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
 