import Lake
import Lean.Elab.Import
import Lean.Elab.ParseImportsFast
open Lake DSL

package noctium where
  version := v!"0.1.0"

@[default_target]
lean_lib Noctium

@[default_target]
lean_exe noctium where
  root := `NoctiumMain
  needs := #[`@/Noctium:shared]

lean_exe noctiumInstalled where
  srcDir := "build/install"
  root := `InstalledMain

open Lean in
script compilerInputs do
  let pkg ← getRootPackage
  let some exe := pkg.findLeanExe? `noctium | throw (IO.userError "missing noctium executable")
  let some lib := pkg.findLeanLib? `Noctium | throw (IO.userError "missing Noctium library")
  let roots := (← lib.getModuleArray).push exe.root
  let flags := #[exe.linkArgs, exe.weakLinkArgs, exe.root.leanArgs, exe.root.weakLeanArgs,
    exe.root.leancArgs, exe.root.weakLeancArgs, lib.leanArgs, lib.weakLeanArgs, lib.leancArgs,
    lib.weakLeancArgs, lib.linkArgs, lib.weakLinkArgs]
  IO.println (Lean.toJson (roots.map (·.name.components.map Lean.Name.getString!), flags)).compress
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.flush
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (path, source) ← IO.ofExcept (Json.parse line >>= fromJson? (α := String × String))
    let (imports, _, messages) ← Lean.Elab.parseImports source path
    if messages.hasErrors then throw (IO.userError s!"invalid import header in {path}")
    let lake ← Lean.parseImports' source path
    let names := (imports ++ lake.imports).map fun i => i.module.components.map Name.getString!
    output.putStrLn (toJson names).compress
    output.flush
  return 0
