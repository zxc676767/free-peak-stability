import Lean.Replay
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuous

 open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 2 uses the modules checked in batch 1. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`Shared, `Core, `Cut, `Witness, `Gap, `Identity, `Layer, `Cdf, `Sharp, `Legacy, `Kernels, `Point, `Differentiate, `Delta, `Model, `Transform, `Endpoint, `Curvature, `Determinant, `Height, `Upper, `ProfileLaw, `HeightLaw, `Profiles, `Cubic, `Lift, `Line, `LogConcavity, `Geometry, `DensityLift, `PlaneArea, `PlaneCuts, `PlaneRigidity, `PlaneShape, `PlaneHomothety, `PlaneRadius, `PlaneLaw, `PlaneReverse, `PlaneDensity, `PlaneCurvature, `Counterexample, `PositiveGlue, `PositiveCross, `PositiveMoment, `PositiveMid, `FullMoment, `RealLineBody, `RealLineLaw, `RealLineDensity, `AnalyticHeight, `AnalyticHeightLaw, `CenterModelLaw, `CenterModel, `CenterModelTail, `CenterOrder, `CenterBound, `Coordinates, `LeastDimension, `DimensionIntegrable, `DimensionPeak, `AnalyticHeightTail, `DimensionHeight, `DimensionAnalytic, `CenterDensity, `RefBase, `RefSplit, `RefPrimitive, `RefTrunc, `RefCDF, `RefSquare, `RefUnit, `RefSum, `RefVariance, `CXArc, `CXKernel, `CXTransfer, `CXNoise, `CXBalance, `CXMoments, `RefAll, `RefAllTilt, `BPBase, `BPArc, `BPRefMoment, `BPLaplace, `BPChange, `MTBase, `MTOrders, `MERolle, `MEExp, `MECheb]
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
 