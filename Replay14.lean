import Lean.Replay
import BLLift
import BLTail
import BPLaplace
import BPSumLaw
import CenteredInformation
import JAAdd
import JACoupled
import JAGamma
import JAMoment
import JANat
import JASample
import JBImage
import JHHalf
import JIFluctuations
import JISharp
import JMTransfer
import JPArray
import JPConcatenate
import JPScale
import JRVersion
import Mathlib.Data.Real.Pi.Bounds
import QEThird
import QFTune
import QGGamma
import QSScale

open Lean
 
 /- Rebuild only the project's declarations on top of its external libraries.
 Each batch has no pre-imported members. Batch 14 uses dependencies checked in the first thirteen batches. -/
 set_option maxHeartbeats 0 in
 run_cmd do
   let base ← getEnv
   let modules : Array Name := #[`Z7PBase, `Z7DTail, `Z7LCov, `Z7LCross, `Z7NLower, `Z7DDefs, `Z7NStream, `Z7PArray, `Z7PCurve, `Z7PFirst, `Z7PPerspective, `Z7PScore, `Z7DGap, `Z7LClip, `Z7PNoise, `Z7DFirst, `Z7DMoments, `Z7DWeights, `Z7NLat, `Z7NEnd, `Z7PPush, `Z7DOptimal, `Z7LGamma, `Z7LQuant, `Z7NCoupled, `Z7NShape, `Z7PShape, `Z7LRate, `Z7DLimit, `Z7NLimit, `Z7PCert, `Z7LCDF, `Z7PRealize, `Z7LLift, `Z7NResult, `Z7LResult, `Z7DVersion]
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
