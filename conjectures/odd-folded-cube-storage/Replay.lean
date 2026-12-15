import Lean.Replay
import Lean.Util.Path

/- Lean 4.19.0. Load only dependencies as trusted imports. Send the study's
   exported declarations back through the kernel in a separate process. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mods : List Name := [`HintLowerBound, `Storage, `Folded, `Bounds, `Signs,
                          `Unequal, `Binary, `Comparison, `Recovery, `Optimal]
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  for mod in mods do
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      unless mods.contains dep.module do deps := deps.push dep
    for c in data.constants do
      if c.isTheorem then thms := thms.push c.name
      if decls.contains c.name then throw <| IO.userError s!"duplicate {c.name}"
      decls := decls.insert c.name c
  let base ← importModules deps {}
  for mod in mods do
    if (base.getModuleIdx? mod).isSome then throw <| IO.userError s!"preloaded {mod}"
  let env ← Environment.replay decls base
  for n in thms do
    unless (env.find? n).any (·.isTheorem) do throw <| IO.userError s!"missing {n}"
  for target in [`CubeBound.recoverable_information, `CubeBound.optimal_codes,
                 `CubeBound.no_attainment, `CubeBound.folded_seven] do
    unless thms.contains target do throw <| IO.userError s!"missing target {target}"
  IO.println s!"Kernel replay passed for {thms.size} theorem declarations in {mods.length} study modules."
