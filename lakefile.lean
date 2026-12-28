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

target Proofs pkg : Unit := Job.async do
  let args := #["scripts/proofs/check-lake-target.py"]
  let args := match get_config? proof with
    | none => args
    | some name => args.push name
  let child ← IO.Process.spawn { cmd := "python3", args, cwd := some pkg.dir }
  unless (← child.wait) == 0 do
    error "proof check failed"

lean_lib LanguageExamples where
  roots := match get_config? languageSources with
    | none => #[`tests.LanguageExamples]
    | some paths => (paths.splitOn ",").toArray.map fun path =>
      (path.splitOn "/").foldl Lean.Name.str Lean.Name.anonymous
