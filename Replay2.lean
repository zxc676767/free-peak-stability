import Lean.Replay
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.CDF
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences
import MECheb

 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 2 uses the modules checked in batch 1. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`Threshold, `Matched, `Remainders, `RadiusAux, `Improvement, `Plus, `PlusMoment, `Truncated, `Crossing, `Matching, `Mellin, `Average, `Chord, `Prefix, `Pattern, `Tangents, `ZeroCurve, `LogAverage, `LogCurve, `ThreeSigns, `Optimum, `PlaneTower, `PlaneSegment, `PlaneClassify, `PlaneUniform, `PlaneGauge, `DensityOptimum, `PlaneGauges, `DensityEquality, `DensityExtrema, `TwoSegments, `TwoTower, `TwoCenters, `PaperFamily, `Theorem86, `EssentialPeak, `Corollaries, `CapSeries, `CapRadial, `CapPolynomial, `CapHarmonic, `CapGeometry, `CapDensity, `CapTransfer, `CapODE, `CapSign, `MinusBase, `MinusCap, `MinusGauges, `FixedMoments, `FixedRatio, `MinusMatch, `Minus87, `FixedCap, `FixedDerivative, `FixedPoint, `FixedOptimal, `FixedDensity, `FixedFrontier, `WorkedMoments, `WorkedExample, `AnalyticHeightApplications, `FixedSeparation, `GeneralBarrier, `GeneralLeft, `GeneralPrefix, `GeneralLemma, `MellinCapShape, `MellinCapTail, `MellinCapEval, `MellinCap, `Classification, `WIntervalBlend, `WIntervalPath, `WInterval, `SLDerivative, `SLTaylor, `SLIntegration, `SLOrder, `RefCalls, `NDWidth, `NDJensen, `NDSlices, `NDLayers, `NDBound, `NDMix, `NDStep, `NDBM, `NDLaw, `NDCompact, `NDLevels, `NDProfile, `CXBLeft, `CXBRight, `CXBOrder, `CXBMean, `CXBPattern, `CXCut, `CXChords, `CXRatio, `CXDensity, `RefGap, `CXSigned, `CXCompare, `CenteredInformation, `CXEqual, `RefAllCone, `RefAllMap, `RefAllShape, `RefAllSharp, `RefAllDomain, `Remark83, `NDHeightGeometry, `NDHeightBounds, `NDHeightFactor, `NDHeightLog, `NDHeightClosed, `NDHeight, `QYBase, `QYRadius, `QYSubstitution, `QYMoments, `QYRelated, `QYDensity, `QYGap, `CXIdentify, `CXEquality, `CXRigid, `CenterRigidity, `RefAllOptimal, `Section8Closure, `BPFamily, `BPMoment, `BPRatio, `BPStrict, `BPContinuity, `BPParameters, `PRCont, `PRRoof, `PRInterpolate, `PRShape, `PRMass, `PRRealize, `PRCuts, `BLCost, `BLRemove, `BLCross, `BLPattern, `BLLift, `BLModel, `BLOrder, `BPInverse, `BPMatch, `BPDepend, `BPPath, `BLRealize, `BLExtremal, `BLTail, `BLProjection, `BLChebyshev, `BLSeparation, `BLDistance, `PRBody, `PRPeak, `PRSection, `PRCumulative, `PRQuantile, `PRMatched, `PRRigidity, `BGDirection, `BGRigidity, `HDGamma, `HDHighFinal, `HDHighLimit, `HDLowBound, `HDLower, `HDLowFinal, `HDLowLimit, `HDParameters, `HDRec, `HDResidual, `HDScale, `HDShift, `HDSquare, `HDStirling, `HDUpper, `BGEqual, `PRHom, `BGHom, `PRSolid, `PRModel, `PRAffine, `PRFamily, `PRExact, `PRIdentify, `PRUpper, `PRPeakLevel, `BPULaw, `BPNormalizer, `BPExponential, `BPDominance, `BPPolynomial, `BPSumLaw, `BPReference, `HDMatched, `BLLimits, `BLShell, `BLGauge, `BLVolumes, `BLGaugeShape, `BLLower, `BLGauges, `HRBase, `HRCompare, `HRIdentity, `HRGamma, `HRLowCDF, `PRConverse, `PRCorrespondence, `PRMoving, `BPPeak, `BPProfile, `BLIdentify, `BLEquality, `BLUniform, `BLLogRegion, `BLVersion, `BLPaperD, `HRHighLaw, `HRLowLaw, `HRMoments, `HRAll, `BLWidth, `BLDomain, `MTCommon, `MTIntegral, `MTSlope, `MTPrimitive, `MTCut, `MTLayer, `MTRepresent, `MKPrimitive, `MKRolle, `MKGaps, `MKDouble, `MKKernel, `MKCount, `MKAtoms, `MKAssemble, `MTInterchange, `MTCurvature, `MKKnots, `MVBase, `MVWeights, `MVProfiles, `MVPolynomial, `MVDerivative, `MVFirst, `MVSupport, `MVDual, `MVRay, `MVFrame, `MVChart, `MVInverse, `MVApprox, `MVVariation, `MVExtra, `MSChain, `MSCount, `MSCross, `MSCut, `MSDet, `MSExpansion, `MSFixed, `MSKnots, `MSOrientation, `MSPartition, `MSSign, `MTUniform, `MTSelection, `MTCompact, `MTBoundary, `MTSlice, `MTInterval, `MTCompare, `MTRange, `MTPair, `MTConstrained, `MKBary, `MKBasis, `MKCheb, `MKCombo, `MKCompact, `MKEdges, `MKEndpoint, `MKLinear, `MKMixture, `MKPair, `MKProject, `MEVander, `MEGrid, `MEOrder, `TPBase, `TPGauge, `TPCost, `TPModel, `TPLayer, `TPFubini, `TPCrossing, `TPTouch, `TPDistance, `TPProjection, `TPPaper, `TFBase, `TFModels, `TFCross, `TFSeparate, `TFPair, `TFPolar, `TFSwap, `TUBase, `TUF, `TUFraction, `TUHeight, `TUDistance, `TUContinuity, `TUMaximum, `TUPaper, `MTWeight, `MTSystem, `MTConvert, `MTPower, `MTPowerRep, `TLIdentity, `TLRealize, `TLFinite, `TLRestricted, `TLConditional, `TLCrossValue, `MTTransport, `MTFamily, `MTEntropy, `MTRenyi, `TFDual, `TFCollapse, `TFJensen, `TFMix, `TFReduction, `TFOne, `TATelescope, `TAScale, `TAScaling, `TARoot, `TAThird, `TGBase, `TGGaussian, `TGInequality, `TZBase, `TZSlope, `TZScore, `TZLimit, `TCBase, `TCAway, `TCBounded, `TCCut, `TCDecompose, `TCInitial, `TCLayer, `TCVariation, `TCWeight, `TCWitness, `TSBase, `TSSharp, `TSMode, `TSPush, `TSDominate, `MEBlock, `MESystem, `MEOrdinary, `METriangle, `METhree, `TALyapunov, `TCPos, `TCDispersion, `TCSup, `TLGauge, `TLGeometry, `TLLifted, `TLMixtures, `TLTruncated, `TLEquality, `TSTail, `TSDCT, `TSMoving, `TSCuts, `TSNear, `TSLower, `TSLimitLower, `TSLimitUpper, `TSAsymptotic, `MKUniqueNode, `MTSame, `MTEnds, `MEMixed, `MEExact, `MEEndpoints, `TLEndpoint, `VBase, `VModel, `VEquality, `VConstants, `VLimits, `VTriangle, `VBarrier, `VSmall, `VLower, `VSup, `VFDensity, `VFSmall, `VFShift, `VFRaw, `VFLimits, `VFPeak, `VFCross, `VFTV, `VFWindow, `VFDelta, `VFDistance, `VFResult, `VCProduct, `VCCubic, `VCRatio, `VCRoot, `VCSecant, `VCPowers, `VCEnvelope, `VCSecantLaw, `VCSecond, `VCCombine, `VCResult, `VSharp, `QBase, `QFCdf, `QFCentered, `QFWidth, `QFUpper, `QFContinuous, `QFTune, `QFSupport, `QFCounter, `QGCompare, `QGPoint, `QGShape, `QGHeight, `QGL1, `QGApprox, `QGFormula, `QGGamma, `QSCap, `QSShift, `QSTwo, `QSPhi, `QSRaw, `QSScale, `QSOptimize, `QSThreshold, `QBBase, `QBCount, `QBScale, `QBPrefix, `QBLimit, `QBGroups, `QBPartial, `QBLengths, `QBRatio, `QBKind, `QBSplit, `QBSlots, `QLBase, `QLNoiseBase, `QLCurve, `QLShape, `QLJac, `QLCube, `QLRadius, `QLFiber, `QLPush, `QLMixed, `QLMoment, `QPBase, `QPMoments, `QPTransport, `QPProduct, `QPChart, `QPUniform, `VLog, `VFreeScale, `VFreeTV, `VFreeCap, `VFreeLimit, `VFree, `QLCentered, `QBNormal, `QBAsymptotic, `QBThirdBound, `QBThird, `QIProcess, `QIProject, `QIIntervals, `QIWeak, `QEBase, `QEGap, `QECond, `QEGamma, `QEMoment, `QEError, `QESmooth, `QEConverge, `QENormal, `QELaw, `QEPush, `QEVariance, `QEThird, `QPLatent, `QPExpo, `QPArrange, `QPSegment, `QPSequence, `QPAppend, `QPMarginal, `QPRealize, `QPVersion, `QPAll, `QPEnd, `QPLimit, `PLInfinite, `PLCompact, `PLBM, `PLLayer, `PLResult, `PLCut, `PLAverage, `PLTensor, `PLClip, `VOptimal, `QCRate, `PLRegular, `PLCompactLaw, `QIFactor, `QISurjection, `QPSeries, `QPRatio, `QPSubsequence, `QPCumulant, `QPCounter, `QPRefute, `QLUSC, `JHBase, `JABase, `JPCert, `JPRealize, `JAMoment, `JASample, `JAAux, `JAResult, `JPLayout, `JHLaw, `JHRaw, `JHCdf, `JHBound, `JPWeights, `JPArray, `JPBudget, `JGBase, `JGRaw, `JGMarginal, `JGDensity, `JPSegment, `JPResample, `JPLengths, `JPConcatenate, `JGShift, `JGMoments, `JGPeak, `JGLog, `JGSupport, `JPFMix, `JPDensity, `JGIntegrable, `JGVariance, `JGEnd, `JGPositive, `JGCenter, `JHHalf, `JHLimit, `JHNormal, `JHMoments, `JHThird, `JHWeak, `JAFubini, `JABetaDef, `JAPair, `JABeta, `JAAdd, `JANat, `JAGamma, `JPFull, `JGPrefix, `JPAll, `JPScale, `JPRatios, `JPEnd, `JPSkew, `JAWeak, `JACompare, `JASplit, `JACLT, `JASmooth, `JAMixture, `JASecond, `JACoupled, `JHAbsolute, `JHHalfMoments, `JHNormalThird, `JHShift, `JHDensity, `JPConverge, `JPTheorem, `JGBeta, `JIRegion, `JIStability, `JIAffine, `JIImageLaw, `JIInvariant, `JIEssential, `JIProduct, `JISharp, `JHTruncated, `JHFinite, `JNSeries, `JNRows, `JNAccuracy, `JNCrit, `JNBrackets, `JNRoots, `JNGrid, `JNFigure, `JNExamples, `JXDensity, `JXAtoms, `JXBody, `JXEnds, `JXExtropy, `JXPlus, `JXSquare, `JIFluctuations, `JHDrop, `JHCap, `JHUnconditional, `JHFourth, `JHInfo, `JHMeanBound, `JHNormalBelow, `JHTail, `JHTailMoments, `JHTailDensity, `JHTune, `JHFiniteExample, `JHCLT, `JMClosure, `JMVersion, `JMRegular, `JZLaw, `JZStats, `JZTransfer, `JYBase, `JYMixBase, `JXTaylorBase, `JXTaylorJet, `JXTaylorODE, `JXTaylor, `JMTransfer, `JMProcess, `JMThreshold, `JYLayer, `JYInitial, `JYWeighted, `JYLocal, `JYIntegral, `JYCdf, `JYRadial, `JYBind, `JYAverage, `JYLift, `JXLayerBase, `JXLayerRaw, `JXLayer, `JXTaylorSign, `JYClips, `JYPeak, `JYMixture, `JXCut, `JDBase, `JDDifferentiate, `JDMid, `JRVersion, `JBBall, `JBRecover, `JBConcave, `JBImage, `JBThreshold, `JYShift, `JYDisplacement, `JYBounded, `JYCentral, `JYMeanCut, `JYMeanLoss, `JYMeanLimit, `FPBase, `FPMom, `FHBase, `FPMix, `FPAffine, `FHPoly, `FHNoise, `FHHinge, `FPArm, `FLPrice, `FLIntegral, `FLGauge, `FPCompare, `FOCoord, `FORadii, `FOGap, `FOCap, `FOCapLaw, `FOMatch, `FOArms, `FLSupport, `FLBound, `FLSharp, `FLCross, `FLMod, `FLZero, `FLTradeLower, `FLTradeCont, `FLTradeUpper, `FLTrade, `FSRef, `FSMin, `FSRaw, `FSParts, `FSOCap, `FSOCost, `FSOCapLaw, `FSOMatch, `FSORadii, `FSOGap, `FSOArms, `FSHBase, `FSHSigns, `FSGBase, `FSHCross, `FSHIntegral, `FSHNear, `FSHExact, `FSGLog, `FSGDeriv, `FSGComparison, `FSGSharp, `FSHHinge, `FSNearGap, `FSFarGap, `FSCap, `FSBudget, `FSWeights, `FSAffine, `FSArm, `FSUniform, `FSStats, `FSFreeCap, `FSScaling, `FSFit, `FPStats, `FSChart, `FSEarly, `FSCut, `FSSlopeSmall, `FSCalibration, `FSRealize, `FSMod, `FSSharp, `FSWedgeLower, `FSLow, `FSPressClip, `FSPressScale, `FSPress, `FSRateBase, `FSRateParam, `FSRate, `FSControl, `FSSmall, `FSAsym, `FSOptimal, `FSEquality, `FSEnvelope, `FGReference, `FGSeries, `FGLimit, `FGPolynomial, `FGMixture, `FGVolume, `FGExpansion, `FGGeometric, `FGUnique, `FGQuantile, `FGQuantileStrict, `FGQuantileMax, `FGQuantileExist, `FGQuantileBuild, `FGBigO, `FGAsymptotic, `HIHeight, `HBBase, `HGBase, `HISlice, `HBBox, `HGSlab, `HGProjection, `HGHom, `HGOverlap, `HGTwo, `HBCap, `HBShape, `HBLaw, `HBFamily, `HIBox, `HBExact, `HBInvert, `HBPower, `HISquare, `HGHaar, `HGNearest, `HGTransfer, `HGNormalize, `HGInterpolation, `HGRatio, `HGNormalized, `HGRough, `HPPlaneForm, `HPPlaneArea, `HPPlaneBound, `HPPlaneOptimal, `HPRidgeForm, `HPRidgeRatio, `HGOrigin, `HGCorrected, `HPRidge, `HPRidgeFacets, `HPRidgeCompact, `HPRidgeVertex, `HPRidgeFinite, `HEDyadic, `HECross, `HCRoot, `HCResidual, `HCCone, `HCPair, `HCDual, `HCTwoLimits, `HPArc, `HPExpose, `HPMinkowski, `HPSplit, `HPPairing, `HPPolygon, `HIHull, `HWGamma, `HWExp, `HWThreshold, `HWWarp, `HWResult, `HWExample, `JWBase, `JWPrim, `JWVolume, `JWCubic, `JWLevel, `JWShape, `JWLaw, `JWLimit, `JWGamma, `JGTVGauge, `JGTVLayer, `JGTVSlice, `JGTVSplit, `JGTVAffine, `JGTVScalar, `JGTVGeometric, `JGTVOffset, `JGTVRepair, `JSMom, `JSBase, `JSSign, `JSProfile, `JDSeparate, `JDSupport, `JDUnit, `JDRepresent, `JDPolar, `JDRecovery, `JWRadial, `JWPrice, `JWProduct, `JWProb, `JWPivot, `JWRay, `JWSwap, `JWSigned, `JWFace, `JGTVMass, `JGTVUniform, `JGTVMain, `JSNear, `JGTVSecant, `JSLoss, `JSPower, `JSProbe, `JSCompact, `JSWeighted, `JSFlat, `JSSecant, `JGTVLink, `JGTVNear, `JGTVNested, `JSLocal, `JDTensor, `JDFields, `JDFormulas, `JDGlobal, `JDBudget, `JWPrices, `JWBalance, `JWModel, `JGTVProbe, `JGTVPair, `JGTVProp, `JGTVReverse, `JGTVEquiv, `JGTVZero, `JGTVGlobal, `JSSharp, `JSBudget, `JSMean, `JSMix, `JSMid, `JSShift, `JSUpper, `JSCurvature, `JSNonflat, `JSMeanBudget, `JDSequence, `JDBodies, `JDFinite, `KDCurvature, `KDMesh, `KDTel, `KDLine, `KAMap, `KAEstimate, `KADeviation, `KAAverage, `KDBound, `KDCovers, `KDIntegrated, `KANumbers, `KDDev, `KGBase, `KGMix, `KDUnit, `KGArea, `KGShift, `KGTranslated, `KGExtremes, `KGRaw, `KGMeasurable, `KGProfile, `KTBase, `KDFrame, `KDLoss, `KGCompare, `KDPair, `KTDilation, `KTTransfer, `KDSmall, `JSSmooth, `JSMatch, `JSStrict, `JSRelative, `JSExcess, `JSEnergy, `JSWeights, `JSNormalize, `JSControl, `JSFitted, `JSCost, `JSLinear, `JSProbeBound, `JSAdj, `JSGrowth, `JSRoot, `JSExact, `JSGeometry, `JSSeparation, `JSDecouple, `KLBase, `KLLine, `KLGrid, `KLLimit, `KLQuadratic, `KLFace, `KLBody, `KMCharge, `KMWindow, `KMAverage, `KMRay, `KMNormal, `KMExact, `KMUpper, `KYCompact, `KYVarying, `KYCone, `KYCertificate, `KYRadial, `KYBody, `KYRecovery, `KNPair, `KNBase, `KNLevel, `KNGood, `KNFit, `KNTranslate, `KNVertex, `KNResult, `KMMeasure, `KMFacets, `KMDomain, `KMLoss, `KRIndicator, `KRHeight, `KRPull, `KRResult, `KMHeight, `KRFit, `KYDense, `KYHausdorff, `KYProfile, `KYMain, `KPCut, `KPCubic, `KPFlow, `KPSlab, `KPMoving, `KPRegion, `KLSupport, `KLWidth, `KLArea, `KLEuclidean, `KLSharp, `KMVertical, `KMSweep, `KQBase, `KQTranslation, `KMSum, `KMBudget, `KMCoef, `KMAggregate, `KMFiber, `KMRadial, `KXZone, `KQKernel, `KXLow, `KQAnnulus, `KQSlice, `KQRadial, `KMBottom, `KMTop, `KSBase, `KSAdjust, `KRBound, `KSHeight, `KSResult, `KMGlobal, `KMPrecision, `LAArea, `LAChord, `LARef, `LAKernel, `LAWeight, `LABudget, `LAStar, `LASeparation, `LAPositive, `LASharp, `LALimit, `LBBase, `LDProb, `LDTilt, `LDQuantile, `LEPivot, `LEPrices, `LBHelpers, `LBShape, `LBSlice, `LBLaw, `LBTrans, `LBPair, `LBGood, `LFPlane, `LFWindow, `LFCharts, `LFExact, `LFHeight, `LFGap, `LFPenalty, `LFCut, `LFRows, `LFRadial, `LFFiber, `LGPay, `LGZones, `LGTotal, `LGGlobal, `LBTwo, `LBVertex, `LBControl, `LCBound, `LCIndicator, `LCCharge, `LCPull, `LCHeight, `LCUniform, `LCDist, `LCWitness, `LCResult, `LDPolar, `LDVolume, `LHBase, `LHMixed, `LHOrder, `LHBridge, `LHAlgebra, `LHCauchy, `LHForm, `LHFour, `LHUniform, `LHResidual, `LDSecant, `LDVariation, `LDLinear, `LDChart, `LDContact, `LDTruncate, `LDIntegrate, `LDTrial, `LDTV, `LHBound, `LHAffine, `LHShift, `LHAngle, `LHHausdorff, `LHContinuity, `LHNearby, `LHScale, `LHTangent, `LHCoordinates, `LHLevel, `LHUpper, `LHSurface, `LIBase, `LISlice, `LIRegular, `LIArea, `LIProfiles, `LKBase, `LJBase, `LJLine, `LJCover, `LJMap, `LJPowers, `LJAverage, `LJBound, `LJDeviation, `LJIntegrated, `LDRegular, `LDSphere, `LDNormal, `LDEnvelope, `LDTrialL1, `LHSelect, `LHFrame, `LHHeight, `LHRect, `LHRound, `LHExtract, `LHFinite, `LJOscillation, `LJPair, `LJBoth, `LJBeam, `LKOverlap, `LKTransfer, `LKLevels, `LKDist, `LKResult, `LLBase, `LLScalar, `LLArea, `LLScale, `LMMeasure, `LMAlign, `LMGap, `LDMove, `LDField, `LDAdmit, `LMUpper, `LMAugment, `LMAbsorb, `LMShift, `LLFit, `LLProjected, `LLResult, `LLBox, `LLOrder, `LMResult, `LNBase, `LNConjugate, `LNPool, `LNMinimum, `LOBase, `LOGraph, `LOEnvelope, `LOSymmetric, `LOMap, `LPBase, `LPSupport, `LPFan, `LQGeometry, `LQCore, `LQSlope, `LQMove, `LRNull, `LRJacobian, `LRBasis, `LRDet, `LRDifferential, `LRIntegral, `LREnergy, `LTBase, `LSBasis, `LNCover, `LQPoincare, `LQShrink, `LQSlack, `LQStep, `LQTrace, `LQResult, `LUCompare, `LSBox, `LSChart, `LTAffine, `LSScale, `LSScalar, `LSVolume, `LSNormalize, `LTDelta, `LTResult, `LUResult, `LPHead, `LPUnique, `LPCenter, `LPInt, `LPLocal, `LPPortion, `LPCross, `LPEnds, `LPMixed, `LPWeight, `LPBalance, `LPRealize, `LPSupportSet, `LPSurface, `LPContact, `LPContinuous, `LPFinite, `LPSlopes, `LVBase, `LVCut, `LVPair, `LWBase, `LWRoot, `LWResult, `LWNormalize, `LWGeneral, `LWScaled, `LWEquality, `LWClassify, `LXTests, `LXTilt, `LXObserved, `LXDirection, `LPTag, `LPPrimitive, `LPChain, `LPWalls, `LPGraph, `LPSlide, `LPExists, `LUWeighted, `LVClip, `LVSquares, `LVCenter, `LVTaylor, `LWBox, `LWIntersect, `LWExact, `LWSharp, `LXEquality, `LXQuantile, `LXCriterion, `LXResult, `LYBase, `LPTwist, `LPBound, `LPSharp, `LVScale, `LVRadius, `LVMain, `LYContact, `LYSqueeze, `LYLimit, `LYVariation, `LZBody, `LZRealize, `LYResult, `LVTrace, `LVDiv, `LUNear, `LUDensity, `LUNecessary, `LXSurface, `MASpectral, `MAGlobal, `MAWeight, `MAWeak, `MAColumns, `MAApprox, `MAWeakZero, `MAExtract, `MAVelocity, `MAResult, `MBPair, `MBSymm, `MBResult, `MBOutside, `MCParts, `MCWeak, `MCGradient, `MCInterior, `MCResult, `MDInterior, `MDSelect, `MDVolume, `MDResult, `MEHarmonic, `MGFlux, `MFResult, `MGResult, `MHSurface, `MHMeasure, `MHPeak, `MHData, `MHNear, `MHScalar, `MHDirection, `MHTight, `MHEquality, `MHResult]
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
 