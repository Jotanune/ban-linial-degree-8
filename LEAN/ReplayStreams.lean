import Lean.Replay
import Lean

open Lean

/- Replay a single certificate in a process with no precompiled project
   plugin. Compile the two definitions to IR for the evaluator. Then send
   both theorem declarations back to the kernel. This still uses the Lean
   interpreter and ofReduceBool. It is not pure definitional reduction. -/
set_option maxHeartbeats 0 in
run_cmd do
  let some key ← IO.getEnv "BL_REPLAY_PROFILE" | throwError "set BL_REPLAY_PROFILE to 0 through 6"
  unless ["0","1","2","3","4","5","6"].contains key do throwError "invalid profile"
  let cert := Name.mkSimple ("BLCert" ++ key)
  let stream := Name.str `BL.Mask ("stream" ++ key)
  let goal := Name.str `BL.Mask ("accepted" ++ key)
  let test := Name.str goal "_nativeDecide_1"
  let full ← importModules #[{module := cert}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for i in [:full.header.moduleNames.size] do
    let some m := full.header.moduleNames[i]? | throwError "bad module"
    if m == cert then
      let some d := full.header.moduleData[i]? | throwError "missing module data"
      for ci in d.constants do
        if ci.isUnsafe || ci.isPartial then
          unless ci.name.toString.endsWith "._cstage1" || ci.name.toString.endsWith "._cstage2" do
            throwError "unexpected runtime auxiliary {ci.name}"
          continue
        if ci matches .axiomInfo _ then throwError "unexpected axiom"
        decls := decls.insert ci.name ci
  unless decls.size == 4 do throwError "unexpected module contents"
  let some (.defnInfo c) := decls[stream]? | throwError "missing stream"
  let .lit (.strVal literal) := c.value | throwError "expected string literal"
  let bytes ← IO.FS.readBinFile s!"Certificates/p{key}.bl"
  unless some literal == String.fromUTF8? bytes do throwError "wrong bytes"
  IO.println s!"{cert} matches {bytes.size} bytes. Replaying all four proof dependencies."
  let initial ← importModules #[{module := `BLMachine}] {} (loadExts := true)
  if initial.contains goal || initial.contains test || initial.contains stream then
    throwError "unexpected prior definition"
  let fresh : CoreM Unit := do
    for name in [stream,test] do
      let some (.defnInfo d) := decls[name]? | throwError "expected definition {name}"
      addAndCompile (.defnDecl d)
  let (_,rt) ← fresh.toIO {fileName := "ReplayStreams.lean", fileMap := default, options := (Elab.async.set {} false).setNat `maxHeartbeats 0}
                            {env := initial}
  if rt.messages.hasErrors then throwError "compilation error"
  decls := (decls.erase stream).erase test
  let checked ← Lean.Environment.replay decls rt.env
  if !checked.contains goal then throwError "failed to replay"
  IO.println s!"{goal} replay complete."
