import Noctium.Cli

open Lean Noctium

private def current : TargetProfile := .current

private def refusal (profile : TargetProfile) : String :=
  match TargetProfile.parse (toJson profile).compress with
  | .ok _ => "accepted"
  | .error message => message

private def otherName (name : String) : String :=
  s!"unsupported target profile name '{name}', expected '{current.name}'"

private def changed : String := s!"target manifest differs from the pinned profile '{current.name}'"

#guard current.name == "midnight-ledger-10-zkir-4.0.0-rc.2"
#guard refusal current == "accepted"

#guard [
    "midnight-ledger-9", "midnight-ledger-9-zkir-3.2.1",
    "midnight-ledger-9-zkir-continuation-3.3.0", "midnight-ledger-10-zkir-4.0.0", ""
  ].all fun name => refusal {current with name} == otherName name

private def native : NativeSourcePin := current.nativeSource

#guard [
    {current with schemaVersion := 2},
    {current with ledger := "9.1.0.1"},
    {current with zkir := "3.2.1"},
    {current with zkir := "4.0.0"},
    {current with circuits := "7.3.0"},
    {current with zkStdlib := "2.4.0"},
    {current with proofServer := "9.0.0"},
    {current with onchainRuntime := "4.0.1"},
    {current with qualification := "qualified"},
    {current with nativeSource := {native with repository := "https://example.com/midnight-zkir"}},
    {current with nativeSource := {native with tag := "zkir-3.2.1"}},
    {current with nativeSource := {native with revision := "".pushn '0' 40}},
    {current with nativeSource := {native with declaredCrateVersion := "3.2.0"}},
    {current with nativeSource := {native with reportedCliVersion := "midnight-zkir 3.2.0"}}
  ].all (refusal · == changed)

private def withoutSource : Json :=
  match (toJson current).getObj? with
  | .ok fields => .mkObj (fields.toList.filter (·.1 != "nativeSource"))
  | .error _ => .null

#guard (withoutSource.getObjVal? "name").isOk
#guard match (TargetProfile.parse withoutSource.compress) with
  | .error message => message == "Noctium.TargetProfile.nativeSource: Noctium.NativeSourcePin.repository: String expected"
  | .ok _ => _root_.Bool.false

private def defaultTarget : String := ({input := ""} : Cli.Options).target

#guard defaultTarget == "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
#guard (Cli.usage.splitOn s!"Default target: {defaultTarget}\n").length == 2
#guard ((Cli.checkUsage ++ Cli.compileUsage).splitOn s!"(default: {defaultTarget})").length == 3

#eval show IO Unit from do
  match ← TargetProfile.load defaultTarget with
  | .ok profile => unless profile == current do
      throw (IO.userError s!"{defaultTarget} is not the pinned profile")
  | .error message => throw (IO.userError message)
  for entry in ← ("profiles" : System.FilePath).readDir do
    if entry.fileName.endsWith "-target.json" && entry.path != defaultTarget then
      throw (IO.userError s!"{entry.path} is not the target of this compiler")
