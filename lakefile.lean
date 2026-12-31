import Lake
import Lean.Elab.Import
import Lean.Elab.ParseImportsFast
open Lake DSL

package noctium where
  version := v!"0.1.0"

@[default_target]
lean_lib Noctium where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_exe noctium where
  root := `NoctiumMain
  needs := #[`@/Noctium:shared]

target noctiumFrontend pkg : Lean.Json := do
  let some lib := pkg.findLeanLib? `Noctium | error "missing Noctium library"
  let env ← getAugmentedEnv
  return (← lib.shared.fetch).map fun library => Lean.toJson (library, env)

lean_lib Comparison where
  roots := #[`proofs.EffectCallLine]
  globs := #[.submodules `proofs, .one `examples.openzeppelin.ConfidentialToken]
  leanOptions := #[⟨`maxRecDepth, 20000⟩]

lean_exe noctiumInstalled where
  srcDir := "build/install"
  root := `InstalledMain

open Lean in
script compilerInputs do
  let pkg ← getRootPackage
  let some exe := pkg.findLeanExe? `noctium | throw (IO.userError "missing noctium executable")
  let some lib := pkg.findLeanLib? `Noctium | throw (IO.userError "missing Noctium library")
  let targets := #[lib, exe.toLeanLib]
  let shared : PartialBuildKey := `@/Noctium:shared
  unless lib.config.needs.isEmpty && exe.config.needs.map toString == #[toString shared] &&
      pkg.extraDepTargets.isEmpty && targets.all (·.extraDepTargets.isEmpty) do
    throw (IO.userError "unreviewed compiler dependency")
  unless pkg.externLibs.isEmpty && targets.all (fun item =>
      item.plugins.isEmpty && item.dynlibs.isEmpty &&
      item.moreLinkObjs.isEmpty && item.moreLinkLibs.isEmpty) do
    throw (IO.userError "unreviewed native compiler input")
  let roots := (← lib.getModuleArray).push exe.root
  let flags := #[exe.linkArgs, exe.weakLinkArgs, exe.root.leanArgs, exe.root.weakLeanArgs,
    exe.root.leancArgs, exe.root.weakLeancArgs, lib.leanArgs, lib.weakLeanArgs, lib.leancArgs,
    lib.weakLeancArgs, lib.linkArgs, lib.weakLinkArgs]
  let links := #[exe.linkArgs, exe.weakLinkArgs, lib.linkArgs, lib.weakLinkArgs]
  if links.any (fun args => args.any fun arg =>
      (arg.splitOn ",").any fun part => #[".o", ".obj", ".a", ".so", ".dylib", ".lib"].any fun ext =>
        part.toLower.endsWith ext) then
    throw (IO.userError "unreviewed compiler link input")
  let loaders := #["--plugin", "--load-dynlib", "--setup"]
  if flags.any (fun args => args.any fun arg => loaders.any fun opt => arg.startsWith opt) then
    throw (IO.userError "unreviewed compiler loader")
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

def checkProofs (dir : System.FilePath) (args : Array String) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["scripts/proofs/check-lake-target.py"] ++ args, cwd := some dir }
  child.wait

target Proofs pkg : Unit := Job.async do
  unless (← checkProofs pkg.dir #[]) == 0 do
    error "proof check failed"

script proof (args) do
  let [name] := args | throw (IO.userError "expected one module, such as proofs.PrivateClaim")
  checkProofs (← getRootPackage).dir #[name]
