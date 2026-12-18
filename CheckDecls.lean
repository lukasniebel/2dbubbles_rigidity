module

import Lean.Environment
import Lean.Util.Path

/-! # Blueprint declaration check

Read the exported environment of the built library. This lets the executable
check declaration names without compiling the entire library to native code.
-/

/-- Check one Lean declaration per line and report all missing names together. -/
public def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "Usage: lake exe checkdecls <declaration-list>"
    return 2
  let lines ← IO.FS.lines path
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `RigidityBubbles }] {} (level := .exported)
  let mut count := 0
  let mut missing := 0
  for line in lines, index in [1:lines.size + 1] do
    let name := line.trimAscii.toString
    if name.isEmpty then continue
    count := count + 1
    unless env.contains name.toName do
      IO.eprintln s!"{path}:{index}: unknown declaration {name}"
      missing := missing + 1
  if count == 0 then
    IO.eprintln s!"{path}: no declarations to check"
    return 1
  if missing > 0 then
    IO.eprintln s!"{missing} of {count} declaration references were missing."
    return 1
  IO.println s!"Checked {count} declaration references."
  return 0
