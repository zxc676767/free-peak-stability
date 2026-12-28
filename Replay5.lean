import Lean.Replay
import BLShell
import FGQuantileMax
import FLIntegral
import HBInvert
import JDRepresent
import JDSupport
import JDTensor
import JGTVPair
import JSProfile
import KGMix
import KGProfile
import LBTrans
import LCResult
import LDField
import LDMove
import LDProb
import LDQuantile
import LDSecant
import LDTilt
import LDTrialL1
import LPBound
import LPContact
import LPTwist
import LUResult
import MDInterior
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UrysohnsLemma
import NAZero
import NCResult
import NICone
import NJWindow
import NNInvariant
import NNStrip
import NPSequence
import NSFinite
import OAAE
import OARecover
import OCFamily
import ODMass
import ODResult
import OKBand
import OKJoint
import OKStrictAspect
import OKTrapBest
import OPBlend
import OPMass
import OQMoving
import OQObserve
import ORAttain
import ORCentering
import ORDiagonal
import ORIntegral
import ORUnit
import OSBudget
import OTRay
import OTSharp
import OUAll
import OULayers
import OUQuadratic
import OXJoint
import VCRoot
 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 5 uses dependencies checked in the first four batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`PDPrice, `PDPoint, `PDIntegral, `PBCap, `PBResult, `PDFull, `PDTrial, `PDBest, `PABand, `PABlend, `PAImage, `PAFit, `PAScalar, `PABound, `PAResult, `PDResult, `PCGauge, `PCProbe, `PCStrip, `PCUniform, `PCCaps, `PCGap, `PCRadius, `PCPeak, `PCFinite, `PCEnergy, `PCResult, `PEBase, `PESweep, `PEVariation, `PEAffine, `PESpatial, `PERepair, `PEBody, `PEFit, `PEResult, `PFResult, `PGData, `PGAngular, `PGBalance, `PGRadial, `PGMean, `PGIntegrable, `PGPressure, `PHGeometry, `PHDual, `PHQuantile, `PHResult, `PGResult, `PEBand, `PEMajorant, `PETrial, `PEFacet, `PEWindow, `PEBest, `PIBase, `PIIntegrable, `PKCone, `PKFamily, `PKTensor, `PIPoint, `PIObjective, `PIMass, `PIResult, `PKDual, `PJCone, `PJLine, `PJArc, `PJFace, `PJLaw, `PJResult, `PCUniversal, `PCLevels, `PCPolar, `PCCharge, `PCExtract, `PCTrace, `PCOne, `PCNormal, `PCCompact, `PCPair, `PCCharts, `PCMoving, `PCJoint, `PCConclusion, `PCAffine, `PCPositive, `PKCenter, `PKMoments, `PLApprox, `PLWindow, `PQPolar, `PQCover, `PQFold, `PQAxis, `PMBase, `PMIntegral, `PMOrder, `PMResult, `PMFiber, `PQResult, `PRateQuantile, `PRatePoint, `PRateCost, `PRateWeight, `PRateResult, `PSBase, `PSResult, `PTSupport, `PTPrice, `PLLocalize, `PLField, `PLTests, `PUWeight, `PUResult, `PZInterior, `PWUpper, `PVScale, `PZSharp, `PWLimit, `PZLimit, `PVTail, `PVContinuous, `PVResult, `PWEquality, `PZCertificate, `PZEquality, `PZResult, `PWTrials, `PWResult, `PWRecovery, `QABase, `QANear, `QAIntegral, `QAResult, `QBMoveNear, `QBMoveScalar, `QBMoveTrial, `QBMove, `QCGap, `QCCompare, `QCDistance, `PXFrame, `PXWidth, `PXSplit, `PXChord, `PXShape, `PXParallel, `PXWedge, `PXContact, `PXLimit, `PXWall, `PXEnds, `PXResult, `PZShape, `PXRestore, `PXEligible, `QCMotion, `QCMin, `QDTranslation, `QDBound, `QDResult, `QCOpt, `QCResult, `PXCarrier, `PXBoundary, `PXTilt, `PXExact, `PXEquality, `PXPair, `PXNormals, `QCChart, `QEAxis, `QEProbe, `QEResult, `QEMotion, `QEBudget, `QENormalized, `QEFloor]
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
 