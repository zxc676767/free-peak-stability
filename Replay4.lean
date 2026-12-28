import Lean.Replay
import FGReference
import FSEnvelope
import HGNearest
import JGTVGauge
import JIInvariant
import JSBudget
import LCResult
import LDQuantile
import LFPlane
import LHContinuity
import LHForm
import LHUpper
import LJAverage
import LPExists
import LPSurface
import LWRoot
import LXCriterion
import LXQuantile
import LYResult
import LZRealize
import MDResult
import MDVolume
import Mathlib.MeasureTheory.Function.FactorsThrough
import NBStrict
import NIBase
import NIFamily
import NIResult
import NKBalance
import NKBase
import NKResult
import NKTrial
import NLGraph
import NNInterior
import NNResult
import NPGap
import NPPair
import NPResult
import NPSequence
import VFreeLimit
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 4 uses dependencies checked in the first three batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`OACauchy, `OAHead, `OAWeights, `OATest, `OASpan, `OAEstimate, `ONFacet, `ONCancel, `ONScalar, `ONProject, `ONMinkowski, `ONFan, `ONPath, `ONVariation, `OPBase, `OPFactor, `OPStrict, `OPChain, `OPAverage, `OPMesh, `OPLimit, `OKBalance, `OKTr, `OKArea, `OKShell, `OKCost, `OKQ, `OKEst, `OAModulus, `OABounds, `OBLog, `OBPoint, `OBShift, `OBRadial, `OBMedian, `ONRoot, `ONRolle, `ONPoly, `ONControl, `ONPhysical, `ONJet, `ONExtract, `ONScale, `ONLimit, `ONData, `ONFinite, `ONMid, `ONCompact, `ONSecant, `ONResult, `ONSharp, `OKQuant, `OKLimit, `OKCalibrate, `OKPeak, `OKResult, `OKPivot, `OKBand, `OKStrict, `OPCouple, `OPCompress, `OPMonotone, `OPChoose, `OPExpose, `OPBounds, `OPBasePlan, `OPContact, `OPFacet, `OADiagonal, `OARegular, `OACoords, `OACompact, `OASpanNu, `OARecover, `OAAE, `OANormal, `OAObserve, `OALimit, `OATrace, `OAResult, `OCEnvelope, `OCForm, `OKWedge, `OKBlade, `OKTail, `OKCum, `OKCut, `OKWall, `OKWQ, `OKWE, `OKWL, `OKWPrice, `OKWeighted, `OKLarge, `OKClassify, `OKGamma, `OKSeparation, `OKMaximum, `OCShift, `OCRoot, `OCPair, `OCMid, `OCTransfer, `OCView, `OCEnergy, `OCRigidity, `OPPolar, `OPAffine, `OPStable, `OPResult, `OPFace, `OPFill, `OPNet, `OPProject, `OPPenalty, `OPShiftPlan, `OPDomain, `OPFibre, `OPPhysical, `OPAngular, `OPNormal, `OPMeasure, `OPTransfer, `OPFinal, `OCLine, `OCSegment, `OCFamily, `ODVary, `ODInside, `ODPerturb, `ODCost, `ODTwo, `OQJet, `OQCentral, `OQApprox, `OQNear, `OQPath, `OQSwitch, `OQShift, `OQMixed, `OQQ, `OQPositive, `OQUniform, `OQTransfer, `OQExact, `OQRays, `OQObserve, `OQEnvelope, `OQMoving, `OQRealization, `OQResult, `OQDecompose, `OQFixed, `OQSharp, `OQSelect, `OQSingle, `OQConclusion, `OKEnclose, `OKContinuous, `OKLocal, `OKObserve, `OKJoint, `OKEdge, `OKUniformCompact, `OKUniform, `OKControl, `OKGlobal, `OKJLower, `OKLower, `OKMoving, `OPPower, `OPMass, `OPBlend, `OPPad, `OPAnchor, `ODControl, `ODFit, `ODSegment, `ODMoving, `ODTrack, `ODCut, `ODSweep, `ODRaw, `ODResize, `ODBridge, `ODSlices, `ODSpatial, `ODLevel, `OKAffine, `ODHom, `ODAffine, `ODInput, `ODLayers, `ODCommon, `ODNest, `ODPoint, `ODFoot, `ODRepair, `ODUndo, `ODVertex, `ODArea, `ODFitLimit, `ODSolid, `ODTest, `OKAdaptive, `OKPlaced, `OKMoveCost, `OKOrdV, `OKLocV, `OKRangeV, `OKFold, `OKFiber, `OKStripV, `OKClip, `OKDiffV, `OKWallV, `OKUniformV, `OKReflect, `OKTrapezoid, `OKTrapBest, `OKShapeBest, `OKFar, `OKGapFar, `OKStrictZ, `OKStrictAspect, `OKRescale, `OKTile, `OKShapeV, `OKDepth, `OKCloseV, `OKBottom, `OKDown, `OKDownLayer, `OKPress, `OPNudge, `OPTruncate, `OPTrial, `OPChords, `OPQuadratic, `OPBall, `OPTrace, `OPReflect, `OPCapture, `OPInterior, `OPCover, `OPAligned, `OPNear, `OPNormalL2, `OPMove, `OPActual, `OPResidual, `OPResidualL2, `OPStrong, `OPActualTrace, `ORScalar, `ORTheta, `ORGeometry, `ORWeight, `ORCollapse, `ORSquare, `ORIntegral, `ORBound, `ORTransfer, `ORInner, `ORLocal, `ORResult, `OPUndo, `OPWeight, `OPBudget, `OPShift, `OPVary, `OPMin, `OPWindow, `OPAsymptote, `OPGet, `OPDensity, `OPComplete, `OPExterior, `OPFatou, `OPJoint, `OPShape, `OPRates, `ORGap, `ORTilt, `ORCovariant, `ORPoly, `ORUniform, `ORTrial, `ORDiagonal, `ORRecovery, `ORLimit, `ORUnit, `ORMass, `ORNear, `ORExcess, `ORAffine, `ORExpansion, `ODUniform, `ODLocal, `ODFrame, `ODSigned, `ODMeasure, `ODMass, `ODVolume, `ODFirst, `ODScalar, `ODAmount, `ODParams, `ODGauge, `ODCalibrate, `ODResult, `OPWholeMeasure, `OPTails, `OPAll, `OPGlobal, `OPDefect, `OPOffset, `OPResolution, `OPCoefficient, `ORCentering, `ORWeighted, `OREstimate, `ORDerivative, `ORVelocity, `ORChange, `ORMatched, `ORDeficit, `ORAttain, `ORRealized, `OROptimal, `ORFinal, `OKSharpV, `OKPairArea, `OKPairShell, `OKPairPrice, `OKPairEst, `OKPairFit, `OKPairLocal, `OSSequence, `OSBudget, `OTMoments, `OTWeight, `OTSharp, `OTBridge, `OUOuter, `OTOuter, `OTBudget, `OTResult, `OVBase, `OVAbsorb, `OVTrace, `OVRadial, `OVStrong, `OWSlack, `OWIntegral, `OWLimit, `OWVelocity, `OWShift, `OTMid, `OVLink, `OWAlignment, `OTRay, `OWExterior, `OWTranslate, `OWThird, `OTFlip, `OULayers, `OUBase, `OUReparam, `OUQuadratic, `OUMotion, `OUVolume, `OUCentered, `OUCoefficient, `OUTranslate, `OUFamily, `OUMass, `OUAll, `OWBeta, `OWTail, `OWBoundary, `OTStrict, `OVNear, `OWSequence, `OURealize, `OXRead, `OXJoint]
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
 