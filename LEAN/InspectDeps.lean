import BLStatement
import BLCheckpoint
import Lean

open Lean

/- Inspection only. The proof imports neither this file nor its output.
   Traverse every declaration in the type and proof closure, including all
   imported libraries. The relation statement and the checkpoint assembly
   are also roots so they can be inspected on their own. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work := [``BL.banLinial, ``BL.internal_of_relation,
    ``BL.Mask.accept_sound, ``BL.Mask.toTarget, ``BL.Mask.noParamGap, ``BL.viaCheckpoint]
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "Missing {n}"
    let m := (env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i]?)
    let kind := match c with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let children := (c.getUsedConstantsAsSet.toList.filter (· != n)).mergeSort Name.quickLt
    work := children ++ work
    IO.println (Json.compress (Json.mkObj [("name",toJson n.toString),
      ("module",toJson (m.map Name.toString)),("kind",toJson kind),
      ("unsafe",toJson c.isUnsafe),("needs",toJson (children.map Name.toString))]))
