import Lean.Elab.Command
import Lake.Util.Version

register_option noctium.requiredTarget : String := {
  defValue := ""
  descr := "Exact Midnight target profile required by this Noctium source file"
}

namespace Noctium

open Lean Elab Command

/-- Noctium's public Lean source API version. This is independent of native targets. -/
def sourceApiVersion : Lake.StdVer := { major := 0, minor := 1, patch := 0 }

private def normalizeSourceVersion (version : String) : Except String String := do
  let parts := (version.trimAscii.toString.splitOn ".").toArray
  unless parts.size == 2 || parts.size == 3 do
    throw s!"expected a two- or three-component version, got '{version}'"
  let numbers ← parts.mapM fun part =>
    match part.toNat? with
    | some number => pure number
    | none => throw s!"invalid source API version '{version}'"
  return s!"{numbers[0]!}.{numbers[1]!}.{numbers[2]?.getD 0}"

/-- Parse exact versions and Lake SemVer ranges for Noctium's source API. -/
def parseSourceApiRequirement (source : String) : Except String Lake.VerRange := do
  let text := source.trimAscii.toString
  if text.isEmpty then throw "source API version requirement is empty"
  let parts := text.splitOn "."
  if (parts.length == 2 || parts.length == 3) && parts.all (·.toNat?.isSome) then
    Lake.VerRange.parse ("=" ++ (← normalizeSourceVersion text))
  else
    Lake.VerRange.parse text

structure SourceApiRequirement where
  moduleName : Name
  expression : String

private initialize moduleSourceApiRequirements : SimplePersistentEnvExtension
    SourceApiRequirement (Array SourceApiRequirement) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def sourceApiRequirements (env : Environment) : Array SourceApiRequirement :=
  moduleSourceApiRequirements.getState env

elab "noctium_require_source_api" requirement:str : command => do
  let expression := requirement.getString
  match parseSourceApiRequirement expression with
  | .error error => throwErrorAt requirement "invalid Noctium source API requirement: {error}"
  | .ok _ => pure ()
  let moduleName ← getMainModule
  modifyEnv fun env => moduleSourceApiRequirements.addEntry env {moduleName, expression}

def checkSourceApiRequirements (env : Environment) : CommandElabM Unit := do
  for requirement in sourceApiRequirements env do
    let expression := requirement.expression
    let range ← match parseSourceApiRequirement expression with
      | .ok range => pure range
      | .error error => throwError "invalid Noctium source API requirement '{expression}': {error}"
    unless range.test sourceApiVersion do
      throwError "Noctium module '{requirement.moduleName}' requires source API '{expression}', current version is {sourceApiVersion}"

/-- The upstream source identity used by the selected native toolchain profile. -/
structure NativeSourcePin where
  repository : String
  tag : String
  revision : String
  declaredCrateVersion : String
  reportedCliVersion : String
  deriving Repr, BEq, Lean.FromJson, Lean.ToJson

/-- Components are pinned independently. Producer format and binary release are distinct. -/
structure TargetProfile where
  schemaVersion : Nat
  name : String
  ledger : String
  zkir : String
  circuits : String
  zkStdlib : String
  proofServer : String
  onchainRuntime : String
  qualification : String
  nativeSource : NativeSourcePin
  deriving Repr, BEq, Lean.FromJson, Lean.ToJson

namespace TargetProfile

/-- The one target of this compiler. Every version is the name that Midnight published. -/
def current : TargetProfile := {
  schemaVersion := 1
  name := "midnight-ledger-10-zkir-4.0.0-rc.2"
  ledger := "10.1.0.0-rc.2"
  zkir := "4.0.0-rc.2"
  circuits := "8.0.0-rc.2"
  zkStdlib := "3.0.0-rc.2"
  proofServer := "10.0.0-rc.2"
  onchainRuntime := "5.0.0-rc.2"
  qualification := "unqualified"
  nativeSource := {
    repository := "https://github.com/midnightntwrk/midnight-zkir"
    tag := "zkir-4.0.0-rc.2"
    revision := "57039d9cb4648424f563197b07be89dd198df704"
    declaredCrateVersion := "4.0.0-rc.2"
    reportedCliVersion := "midnight-zkir 4.0.0-rc.2"
  }
}

/-- The manifest of the target, relative to the repository root. -/
def currentManifest : String := s!"profiles/{current.name}-target.json"

end TargetProfile

structure SourceTargetRequirement where
  moduleName : Name
  profileName : String

private initialize moduleTargetRequirements : SimplePersistentEnvExtension
    SourceTargetRequirement (Array SourceTargetRequirement) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

def sourceTargetRequirements (env : Environment) : Array SourceTargetRequirement :=
  moduleTargetRequirements.getState env

/-- Require an exact Midnight profile in this module and its importers. -/
elab "noctium_require_target" profile:str : command => do
  let profileName := profile.getString
  unless profileName == TargetProfile.current.name do
    throwErrorAt profile "unknown Noctium source target requirement '{profileName}', \
      expected '{TargetProfile.current.name}'"
  let moduleName ← getMainModule
  modifyEnv fun env => moduleTargetRequirements.addEntry env {moduleName, profileName}

def TargetProfile.validate (profile : TargetProfile) : Except String TargetProfile := do
  unless profile.name == current.name do
    throw s!"unsupported target profile name '{profile.name}', expected '{current.name}'"
  unless profile == current do
    throw s!"target manifest differs from the pinned profile '{current.name}'"
  return profile

def TargetProfile.parse (source : String) : Except String TargetProfile := do
  let json ← Lean.Json.parse source
  let profile : TargetProfile ← Lean.fromJson? json
  profile.validate

def TargetProfile.load (path : System.FilePath) : IO (Except String TargetProfile) := do
  try
    return TargetProfile.parse (← IO.FS.readFile path)
  catch _ =>
    return .error s!"cannot read target manifest '{path}'"

end Noctium
