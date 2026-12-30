import Lean.Replay
import BLRealize
import HDGamma
import JHCdf
import JHHalf
import JZLaw
import MKPrimitive
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import OAAE
import PLCompactLaw
import PLResult
import QFCdf
import QSPhi
import QSThreshold
import RefSquare
import Z7DVersion
import Z7LResult
import Z7PNoise

open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 15 uses the earlier project and the pinned Mathlib version. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`Z8ABox, `Z8BScore, `Z8BSupport, `Z8CLayer, `Z8FConcave, `Z8IBool, `Z8JData, `Z8ARank, `Z8BHyper, `Z8BMinorant, `Z8BPoint, `Z8CValue, `Z8EMass, `Z8BShape, `Z8FDensity, `Z8FInt, `Z8KN00, `Z8KN01, `Z8KN02, `Z8KN03, `Z8KN04, `Z8KN05, `Z8KN06, `Z8KN07, `Z8KN08, `Z8KN09, `Z8KN10, `Z8KN11, `Z8KP00, `Z8KP01, `Z8KP02, `Z8ASupport, `Z8BParameters, `Z8DCubic, `Z8BMajorant, `Z8BNumeric, `Z8ECombine, `Z8BLimit, `Z8FTails, `Z8AMean, `Z8BBracket, `Z8BMotion, `Z8BOutside, `Z8DNegative, `Z8DVariance, `Z8CMoments, `Z8FGeometry, `Z8BTest, `Z8BReverse, `Z8BUnique, `Z8DNormal, `Z8DMonotone, `Z8CDistance, `Z8ESmall, `Z8BOptimum, `Z8DBox, `Z8DSign, `Z8ITaylor, `Z8CResult, `Z8EMills, `Z8DReduction, `Z8IInts, `Z8CCap, `Z8CCross, `Z8EPoint, `Z8EScale, `Z8GLayer, `Z8IPoints, `Z8APrim, `Z8CGap, `Z8EDeriv, `Z8EPositive, `Z8GFirst, `Z8GSquare, `Z8GWindow, `Z8IPhi, `Z8ATilt, `Z8CRank, `Z8EEnd, `Z8EJump, `Z8GCenter, `Z8GUpper, `Z8GLower, `Z8AWeight, `Z8CEdge, `Z8ERegular, `Z8GJoin, `Z8AMix, `Z8CLow, `Z8EOrdered, `Z8FScalar, `Z8GCells, `Z8AExclude, `Z8CApproach, `Z8EJoin, `Z8FPair, `Z8GCheck, `Z8GEndpoint, `Z8AConv, `Z8CRem, `Z8LKernel, `Z8FShift, `Z8GLeaves, `Z8AWeak, `Z8LSlopes, `Z8FEnd, `Z8GTrees, `Z8JLog, `Z8CWeak, `Z8LPaired, `Z8JFrame, `Z8CIff, `Z8LFTC, `Z8JSound, `Z8CBridge, `Z8LIntegral, `Z8KTreeNeg, `Z8KTreePos, `Z8CStrong, `Z8CJoin, `Z8CRestricted, `Z8KCertificate, `Z8LBridge, `Z8KVerified, `Z8KRaw]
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
