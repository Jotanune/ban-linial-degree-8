import Lean
open Lean

/- The global import table assigns the auxiliary equation to one module.
   These two exports independently need the identical theorem. -/
set_option maxHeartbeats 0 in
run_cmd do
  let mut eq : Option ConstantInfo := none
  let target := `Function.onFun.eq_1
  for m in [`Mathlib.Data.Finset.Sigma,`Mathlib.Algebra.BigOperators.Group.Finset.Basic] do
    let full ← importModules #[{module := m}] {}
    for i in [:full.header.moduleNames.size] do
      let some n := full.header.moduleNames[i]? | throwError "bad module"
      if n != m then continue
      let some d := full.header.moduleData[i]? | throwError "bad data"
      let some c := d.constants.find? (fun v => v.name == target) | throwError "no direct definition {target} in {m}"
      let base ← importModules d.imports {}
      if base.contains target then throwError "expected this equation to be local"
      let .thmInfo _ := c | throwError "expected a theorem"
      IO.println s!"{m} defines {c.name} locally."
      if let some prev := eq then
        unless prev.type == c.type && prev.value?.isSome && prev.value? == c.value? do
          throwError "different generated equations"
        IO.println "Function.onFun.eq_1 has the same type and proof in both modules."
      eq := some c
