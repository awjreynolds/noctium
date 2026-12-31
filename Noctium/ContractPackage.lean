import Noctium.EntryPointHash
import Noctium.Target

namespace Noctium.ContractPackage

open Lean Elab Command System

private structure Pin where
  name : String
  commit : String
  deriving FromJson

private structure Receipt where
  noctium : String
  contractSha256 : String
  deriving FromJson

/-- Checks the assumptions of each declaration in the three freshly imported modules. -/
def checkRules : CommandElabM Unit := do
  let env ← getEnv
  checkSourceApiRequirements env
  for mod in [`Contract, `Proof, `Rules] do
    let some idx := env.getModuleIdx? mod | throwError "missing import {mod}"
    let data := env.header.moduleData[idx.toNat]!
    if mod != `Contract && !data.constants.any (fun c => c matches .thmInfo _) then
      throwError "{mod}.lean must prove a theorem"
    for name in data.constNames do
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "{mod}.lean declaration {name} depends on {axiomName}"

private def git (repo : FilePath) (args : Array String) : IO String :=
  IO.Process.run {cmd := "git", cwd := some repo, args := #["--no-replace-objects"] ++ args}

private def pinnedFile (repo : FilePath) (rev file : String) : IO String := do
  let source ← git repo #["show", rev ++ ":" ++ file]
  unless source.toUTF8 == (← IO.FS.readBinFile (repo / file)) do
    throw (IO.userError s!"{file} differs from commit {rev}")
  return source

private def sources (repo : FilePath) (pin : Pin) (version : String) : IO (String × String) := do
  unless ← (repo / ".git").pathExists do
    throw (IO.userError s!"expected a Git checkout at {repo}")
  let head := (← git repo #["rev-parse", "--verify", "HEAD"]).trimAscii.toString
  unless head == pin.commit do
    throw (IO.userError s!"expected commit {pin.commit}, found {head}")
  let metadata ← pinnedFile repo head "Proof.json"
  let receipt : Receipt ← IO.ofExcept (Json.parse metadata >>= fromJson?)
  unless receipt.noctium == version do
    throw (IO.userError s!"requires Noctium {receipt.noctium}, running {version}")
  let contract ← pinnedFile repo head "Contract.lean"
  unless EntryPointHash.sha256Hex contract.toUTF8 == receipt.contractSha256 do
    throw (IO.userError "Contract.lean differs from the source recorded in Proof.json")
  return (contract, ← pinnedFile repo head "Proof.lean")

private def build (lean search : String) (dir : FilePath) (name source : String) : IO Unit := do
  let input := dir / (name ++ ".lean")
  IO.FS.writeFile input source
  let result ← IO.Process.output {
    cmd := lean
    args := #["-D", "Elab.async=false", s!"--root={dir}", "-o",
      (dir / (name ++ ".olean")).toString, input.toString]
    env := #[("LEAN_PATH", some search), ("LEAN_SYSROOT", none)]
  }
  unless result.exitCode == 0 do
    throw (IO.userError s!"Lean failed checking {name}.lean (Lean exit {result.exitCode})\n{result.stdout}{result.stderr}")
  (← IO.getStdout).putStr result.stdout
  (← IO.getStderr).putStr result.stderr

/-- Rebuilds one pinned contract and its proofs apart from the project's own Contract module. -/
def check (project : FilePath) (version lean library : String) : IO Unit := do
  let lock := project / "Dependency.json"
  let rules := project / "Rules.lean"
  unless ← lock.pathExists do
    if ← rules.pathExists then throw (IO.userError "Rules.lean needs Dependency.json")
    return
  let pin : Pin ← IO.ofExcept (Json.parse (← IO.FS.readFile lock) >>= fromJson?)
  try
    unless pin.name.toList.head?.any Char.isUpper && pin.name.toList.all Char.isAlphanum do
      throw (IO.userError "use a package name with an uppercase initial and ASCII letters or digits")
    let (contract, proof) ← sources (project / pin.name) pin version
    IO.FS.withTempDir fun dir => do
      let search := SearchPath.toString (dir :: SearchPath.parse library)
      let compile := build lean search dir
      compile "Contract" contract
      compile "Proof" proof
      compile "Rules" (← IO.FS.readFile rules)
      compile "CheckRules" "import Noctium.ContractPackage\nimport Rules\nrun_cmd Noctium.ContractPackage.checkRules\n"
    IO.println s!"PASS package {pin.name} at {pin.commit} and Rules.lean"
  catch e => throw (IO.userError s!"package {pin.name}: {e}")

end Noctium.ContractPackage
