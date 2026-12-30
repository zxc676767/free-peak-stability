import Lean.Replay
import BLTail
import FHPoly
import HDStirling
import JAMoment
import JANat
import JASample
import JHCdf
import Mathlib.Analysis.Convex.Deriv
import TZSlope
import Z7LGamma
import Z7LQuant
import Z8BOutside
import Z8FDensity
import Z8FTails
import Z8KCertificate
import Z8KRaw
import Z8LBridge

open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 16 uses the earlier project and the pinned Mathlib version. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`Z9GCdf, `Z9GKernel, `Z9RBase, `Z9SBase, `Z9GRank, `Z9GScale, `Z9GMedian, `Z9RExt, `Z9RSlope, `Z9SDensity, `Z9SFTC, `Z9SMoment, `Z9STube, `Z9WD, `Z9GBase, `Z9RDerivative, `Z9ROrder, `Z9SScale, `Z9SStein, `Z9TBase, `Z9SPrimitive, `Z9Joint, `Z9MSup, `Z9Order, `Z9GResult, `Z9RMeasure, `Z9TTail, `Z9SPairing, `Z9Trend, `Z9RPair, `Z9TCov, `Z9TMoments, `Z9Frame, `Z9Rev, `Z9UGamma, `Z9UQuantile, `Z9TSingular, `Z9TFour, `Z9Push, `Z9Rank, `Z9Marginal, `Z9UCross, `Z9URatio, `Z9UResult, `Z9TSplits, `Z9Tail, `Z9Close, `Z9Result, `Z9Raw]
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
