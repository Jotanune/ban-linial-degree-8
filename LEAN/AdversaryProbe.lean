import BLFinal
import Lean
/- Offline evidence for AUDIT_FINAL.md. This probe is outside the proof.
   Inspect only BL.banLinial as the root, including the types of axioms.
   Check the seven reachable literals against the UTF-8 input files. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work := [``BL.banLinial]
  let mut cN := 0
  let mut nN := 0
  let mut axs : NameSet := {}
  let mut owners : NameSet := {}
  let mut met : NameSet := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if seen.contains n then continue
    seen := seen.insert n
    cN := cN+1
    let some c := env.checked.get.find? n | throwError "Unresolved {n}"
    let some m := (env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i]?)
      | throwError "Unknown module for {n}"
    owners := owners.insert m
    if c.isUnsafe then throwError "Unsafe {n} in {m}"
    match c with
    | .axiomInfo _ =>
      axs := axs.insert n
      IO.println s!"axiom in {m} {n}"
    | .defnInfo d => if d.safety == .partial then throwError "Partial {n} in {m}"
    | _ => pure ()
    let ds := c.getUsedConstantsAsSet
    if ds.contains ``Lean.ofReduceBool then
      nN := nN+1
      IO.println s!"uses ofReduceBool {m} {n}"
    if ds.contains ``Lean.reduceBool || ds.contains ``Lean.trustCompiler then IO.println s!"runtime {m} {n}"
    if m.toString.startsWith "BLCert" then met := met.insert m
    work := ds.toList ++ work
  let expected := [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool, ``Lean.trustCompiler]
  unless axs.toList.length == expected.length && expected.all (fun n => axs.contains n) do
    throwError "Unexpected set of transitive axioms"
  unless nN == 7 do throwError "Unexpected number of native proofs"
  IO.println s!"checked {cN}, modules {owners.toList.length}, ofReduceBool sites {nN}, cert modules {met.toList}"
  for (i,n) in [``BL.Mask.stream0,``BL.Mask.stream1,``BL.Mask.stream2,``BL.Mask.stream3,``BL.Mask.stream4,``BL.Mask.stream5,``BL.Mask.stream6].zipIdx do
    let some c := env.checked.get.find? i | throwError "Unresolved {i}"
    let some (.lit (.strVal s)) := c.value? | throwError "Expected string literal in {i}"
    let bs ← IO.FS.readBinFile s!"Certificates/p{n}.bl"
    unless some s == String.fromUTF8? bs && seen.contains i do throwError "Mismatched or unused {i}"
    IO.println s!"reachable string {i} matches {bs.size} bytes"
#print BL.banLinial
#print BL.Target
#print BL.Graph
#print BL.Graph.regular8
#print BL.Graph.deg
#print BL.Graph.internal
#print BL.Graph.core
#print axioms BL.Mask.toTarget
#print axioms BL.Mask.accept_sound
#print axioms BL.banLinial
#print axioms Lean.reduceBool
#print axioms Lean.ofReduceBool

/- The first string requests entry zero in an empty table. The second
   overflows the seven-digit parser limit before a terminating digit. -/
open BL.Mask
set_option maxHeartbeats 1000000 in
example : accept ⟨9,0,0⟩ (root 0 0) "B0" = false ∧
          accept ⟨18,-1,1⟩ (root 1 1) "PPPPPPP0" = false := by decide +kernel
