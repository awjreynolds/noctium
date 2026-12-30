import Lean

namespace Noctium

structure Installation where
  root : System.FilePath
  digest : String

namespace Installation

def runner (i : Installation) := i.root / "libexec/noctium-replay"
def lean (i : Installation) := i.root / "toolchain/bin/lean"
def library (i : Installation) := i.root / "noctium/.lake/build/lib/lean"

def load (digest : String) : IO Installation := do
  let some root := (← IO.appPath).parent.bind (·.parent)
    | throw (IO.userError "missing Noctium installation root")
  let verify ← IO.Process.output {
    cmd := "/usr/bin/shasum", cwd := some root
    args := #["-a", "256", "-c", "--quiet", "-"]
  } (some s!"{digest}  SHA256SUMS\n")
  unless verify.exitCode == 0 do
    throw (IO.userError s!"missing or mismatched Noctium release manifest SHA256SUMS at {root}")
  let front ← IO.Process.run { cmd := "/usr/bin/shasum", cwd := some root, args := #["-a", "256", "bin/noctium"] }
  unless front == (← IO.FS.readFile (root / "FRONT.sha256")) do
    throw (IO.userError "mismatched bin/noctium or FRONT.sha256")
  let parts ← IO.Process.output {
    cmd := "/usr/bin/shasum", cwd := some root
    args := #["-a", "256", "-c", "--quiet", "SHA256SUMS"]
  }
  unless parts.exitCode == 0 do
    throw (IO.userError s!"missing or mismatched Noctium component: {parts.stdout}{parts.stderr}")
  let i := { root, digest : Installation }
  let version ← IO.Process.run { cmd := i.lean.toString, args := #["--version"] }
  unless version.startsWith s!"Lean (version {Lean.versionString}," do
    throw (IO.userError s!"expected Lean {Lean.versionString}, found {version}")
  return i

private def dependency (i : Installation) := s!".lake/packages/noctium-{i.digest}"

private def config (i : Installation) (name : String) :=
  s!"name = \"{name}\"\ndefaultTargets = [\"Contract\"]\n\n[[require]]\nname = \"noctium\"\npath = \"{i.dependency}\"\n\n[[lean_lib]]\nname = \"Contract\"\n"

private def toolchain := s!"leanprover/lean4:v{Lean.versionString}\n"

private def link (i : Installation) (project : System.FilePath) : IO Unit := do
  let path := project / i.dependency
  IO.FS.createDirAll (project / ".lake/packages")
  unless ← path.pathExists do
    discard <| IO.Process.run { cmd := "/bin/ln", args := #["-s", (i.root / "noctium").toString, path.toString] }
  unless (← IO.FS.realPath path) == (← IO.FS.realPath (i.root / "noctium")) do
    throw (IO.userError s!"wrong Noctium package at {path}")

def create (i : Installation) (project : System.FilePath) (name : String) : IO Unit := do
  IO.FS.writeFile (project / "lean-toolchain") toolchain
  IO.FS.writeFile (project / "lakefile.toml") (i.config name)
  i.link project
  discard <| IO.Process.run {
    cmd := (i.root / "toolchain/bin/lake").toString, args := #["update"], cwd := some project
    env := #[("LEAN_SYSROOT", none), ("LEAN_PATH", none)]
  }

def check (i : Installation) (project : System.FilePath) : IO Unit := do
  let mismatch := fun (field requirement : String) =>
    IO.userError s!"{field}: expected {requirement}. Compare with a new project from this release."
  let read := fun (file : String) => do
    try IO.FS.readFile (project / file)
    catch _ => throw (mismatch file "a readable UTF-8 file")
  unless (← read "lean-toolchain") == toolchain do
    throw (mismatch "lean-toolchain" s!"Lean {Lean.versionString}")
  let .ok json := Lean.Json.parse (← read "lake-manifest.json")
    | throw (mismatch "lake-manifest.json" "valid JSON")
  let .ok name := json.getObjValAs? String "name"
    | throw (mismatch "lake-manifest.json name" "a project name")
  let .ok #[pkg] := json.getObjValAs? (Array Lean.Json) "packages"
    | throw (mismatch "lake-manifest.json packages" "one package")
  for (key, value) in [("name", "noctium"), ("type", "path"), ("dir", i.dependency)] do
    unless (pkg.getObjValAs? String key).toOption == some value do
      throw (mismatch s!"lake-manifest.json packages[0].{key}" value)
  unless (← read "lakefile.toml") == i.config name do
    throw (mismatch "lakefile.toml" "the project configuration for this release")
  i.link project

end Installation
end Noctium
