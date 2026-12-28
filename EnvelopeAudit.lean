import Planar
import Lean.Util.CollectAxioms

open Lean

/- Check the transitive dependencies of each safe declaration in every listed
module in one traversal, including private and generated theorems. -/
set_option maxHeartbeats 0 in
run_cmd do
  let modules : Array Name := #[`BEJEnvelope]
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut count := 0
  let mut theorems : Array Name := #[]
  for mod in modules do
    let some i := env.header.moduleNames.idxOf? mod
      | throwError "Unloaded module {mod}"
    let infos := env.header.moduleData[i]!.constants
    theorems := theorems ++ (infos.filter (·.isTheorem)).map (·.name)
    -- Unsafe compiler specializations are not proof roots. The subsequent
    -- dependency traversal itself is unrestricted.
    let entries := (infos.filter (fun x => !x.isUnsafe)).map (·.name)
    roots := roots ++ entries
    count := count + 1
  let inventory : Array Name := #[`Planar.BEJ.envelope_max, `Planar.BEJ.nested_energy, `Planar.BEJ.envelope_data, `Planar.BEJ.EnvelopeSample.sample, `Planar.BEJ.envelope_gain, `Planar.BEJ.envelope_sample, `Planar.BEJ.envelope_approach, `Planar.BEJ.envelope_least, `Planar.BEJ.envelope_supremum, `Planar.BEJ.envelope_shape_iff]
  let rootSet := Std.HashSet.ofArray roots
  let theoremSet := Std.HashSet.ofArray theorems
  for n in theorems do
    unless rootSet.contains n do
      throwError "Theorem not among safe declarations {n}"
  for n in inventory do
    unless theoremSet.contains n do
      throwError "Theorem missing from the audited roots {n}"
  logInfo m!"Public theorem inventory {inventory.size}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unapproved dependency {ax}"
  logInfo m!"AUDIT OK | modules {count} | safe declarations {roots.size} | theorem declarations {theorems.size} | axioms {state.axioms}"

/- Individual checks for the final reduction. -/
#print axioms Planar.BEJ.envelope_max
#print axioms Planar.BEJ.nested_energy
#print axioms Planar.BEJ.envelope_data
#print axioms Planar.BEJ.EnvelopeSample.sample
#print axioms Planar.BEJ.envelope_gain
#print axioms Planar.BEJ.envelope_sample
#print axioms Planar.BEJ.envelope_approach
#print axioms Planar.BEJ.envelope_least
#print axioms Planar.BEJ.envelope_supremum
#print axioms Planar.BEJ.envelope_shape_iff
