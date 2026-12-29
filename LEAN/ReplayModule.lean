import Lean.Replay
import Lean

open Lean

/- Replay a single module over its actual imports, preserving private name
   scopes. This file is a post-build test and is not imported by the proof. -/
set_option maxHeartbeats 0 in
run_cmd do
  let some key ← IO.getEnv "BL_REPLAY_MODULE" | throwError "expected BL_REPLAY_MODULE"
  let some names ← IO.getEnv "BL_REPLAY_NAMES" | throwError "expected BL_REPLAY_NAMES"
  let requested := names.splitOn "\n"
  let target := key.toName
  let full ← importModules #[{module := target}] {}
  let mut found := false
  for i in [:full.header.moduleNames.size] do
    let some m := full.header.moduleNames[i]? | throwError "bad module"
    if m != target then continue
    let some d := full.header.moduleData[i]? | throwError "missing module data"
    let base ← importModules d.imports {}
    if base.header.moduleNames.contains target then throwError "target in base"
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in d.constants do
      if !requested.contains c.name.toString then continue
      if c.isUnsafe || c.isPartial then throwError "non-total {c.name}"
      if c matches .axiomInfo _ then throwError "local axiom {c.name}"
      if base.contains c.name then throwError "duplicate {c.name}"
      decls := decls.insert c.name c
    unless decls.size == requested.length do throwError "wrong number of declarations"
    let checked ← Lean.Environment.replay decls base
    for (n,_) in decls.toList do
      let some _ := checked.checked.get.find? n | throwError "not replayed {n}"
      IO.println s!"ok {n}"
    IO.println s!"done {key} {decls.size}"
    found := true
  unless found do throwError "target not loaded"
