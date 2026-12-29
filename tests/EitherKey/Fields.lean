import examples.EitherKey.Contract
import tests.EitherKey.Attempt
import tests.EitherKey.Literals

namespace EitherKeyFields

open EitherKeyRules EitherKeyTest Lean
open Noctium.Verification.NativeRelation (Hash Scalar one)

structure Build where
  contract : Noctium.Contract
  digest : String
  proved : List UInt8

def builds : List Build := [
  ⟨EitherKey, "7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2",
    EitherKeyBytes.circuit⟩,
  ⟨EitherKeyLeak, "093636c7d7af6fd6870f855286fd00f66b935100277576ce6f78d31b959b2452",
    EitherKeyLiterals.leak⟩,
  ⟨EitherKeyControl, "574f466425ee67e20bb0eaee0b91ea90126cfbf26a2a6806d9f07982b6432517",
    EitherKeyLiterals.control⟩]

def filled (byte : Nat) : Bytes32 := packed (List.replicate 32 byte)

def published : Bytes32 :=
  let text := "a published recovery code".toUTF8.toList.map UInt8.toNat
  packed (text ++ List.replicate (32 - text.length) 0)

structure Start where
  name : String
  codes : Bytes32 × Bytes32

def starts : List Start :=
  [⟨"published digest", (published, filled 2)⟩, ⟨"other digest", (filled 3, filled 2)⟩]

def Start.state (s : Start) : Switch := Switch.first (sha256 s.codes.1) (sha256 s.codes.2)

def transient : Hash := fun _ => one

deriving instance BEq for Noctium.EffectCall.Node, Noctium.EffectCall.Machine, Except

def Build.run (b : Build) (s : Switch) (code : Bytes32) (again := false) :
    Except String Run := do
  let [call] := b.contract.entrypoints | throw "one export expected"
  attempt (← emitted b.contract call) sha256 transient s (assignment call sha256 s code again)

def differing (a b : List Scalar) : List Nat :=
  (List.range (max a.length b.length)).filter fun i => a[i]? != b[i]?

def hexadecimal (fields : List Scalar) : List String :=
  fields.map fun field => String.ofList (Nat.toDigits 16 field.val)

def failure (reason : String) : IO α := throw (IO.userError reason)

def expect (what : String) (holds : Bool) : IO Unit := unless holds do failure s!"{what}: failed"

def sameBytes (proved emitted : List UInt8) : Except String Unit := do
  unless proved == emitted do
    let place := ((proved.zip emitted).takeWhile fun (left, right) => left == right).length
    throw s!"the proved bytes differ from the emitted file at byte {place}, \
      {proved.length} and {emitted.length} bytes"

structure Comparison where
  fields : List Nat
  reads : Bool
  deriving BEq, Repr

def Build.compare (b : Build) (start : Start) : IO (Comparison × View × Json) := do
  let name := s!"{b.contract.name}, {start.name}"
  let state := start.state
  let mut views := []
  let mut cases := []
  for (which, code) in [("A", start.codes.1), ("B", start.codes.2)] do
    let run ← match b.run state code with
      | .ok run => pure run
      | .error reason => failure s!"{name}, code {which}: {reason}"
    expect s!"{name}, code {which}: secrets" (run.secrets == secretTape code)
    expect s!"{name}, code {which}: effect" (run.final == machine state.stop)
    expect s!"{name}, code {which}: result" (run.returned == [one])
    views := views ++ [run.view]
    cases := cases ++ [Json.mkObj [("case", s!"{start.name}, code {which}"),
      ("code", toJson code.bytes), ("A", toJson state.A.bytes), ("B", toJson state.B.bytes),
      ("fields", toJson (hexadecimal run.view.fields)),
      ("reads", toJson (hexadecimal run.view.reads))]]
  let [left, right] := views | failure "two views expected"
  return (⟨differing left.fields right.fields, left.reads != right.reads⟩, left, .arr cases.toArray)

def extraRead : List String := ["30", "50", "1", "1", "2", "c", "1", "1", "0"]

def extraPlace : Nat := 29

def Build.refusals (b : Build) (start : Start) : IO Unit := do
  let state := start.state
  let tries := (state, filled 9) :: [start.codes.1, start.codes.2].map (state.stop, ·)
  for (state, code) in tries do
    for again in [false, true] do
      let .error reason := b.run state code again
        | failure s!"{b.contract.name}: a call runs with stopped {state.stopped}"
      unless reason == "a row refuses the assignment" do
        failure s!"{b.contract.name}: another refusal, {reason}"

#eval show IO Unit from do
  let print := (← IO.getEnv "EITHER_KEY_FIELDS")
  let mut report := []
  for b in builds do
    let name := b.contract.name
    let [call] := b.contract.entrypoints | failure "one export expected"
    let circuit ← IO.ofExcept (emitted b.contract call)
    IO.ofExcept ((sameBytes b.proved circuit).mapError (s!"{name}: " ++ ·))
    let shorter := circuit.dropLast
    expect s!"{name}: the check without the last line feed"
      (circuit.getLast? == some 10 && Noctium.EffectCall.check b.contract.state call shorter)
    let .error reason := sameBytes shorter circuit | failure s!"{name}: a lost line feed passes"
    unless reason == s!"the proved bytes differ from the emitted file at byte {shorter.length}, \
        {shorter.length} and {circuit.length} bytes" do
      failure s!"{name}: another difference, {reason}"
    let digest := Noctium.EntryPointHash.sha256Hex ⟨circuit.toArray⟩
    unless digest == b.digest do failure s!"{name}: the compiler writes another file, {digest}"
    expect s!"{name}: whole-call check" (Noctium.EffectCall.check b.contract.state call circuit)
    let mut slots := []
    for start in starts do
      let (difference, view, cases) ← b.compare start
      let slot := hexadecimal ((view.fields.drop extraPlace).take extraRead.length)
      slots := slots ++ [slot]
      let expected : Comparison := if name == "EitherKeyLeak" then
        ⟨[29, 30, 31, 32, 33, 34, 35, 36], true⟩ else ⟨[], false⟩
      unless difference == expected do
        failure s!"{name}, {start.name}: the codes differ in {repr difference}"
      b.refusals start
      report := report ++ [Json.mkObj [("contract", name), ("digest", digest),
        ("cases", cases)]]
      IO.println s!"{name}, {start.name}: {view.fields.length} fields, \
        {view.reads.length} public reads with code A, codes differ in fields {difference.fields}"
    if name == "EitherKeyControl" then
      expect s!"{name}: both branches" (slots == [extraRead, List.replicate extraRead.length "0"])
  if let some file := print then IO.FS.writeFile file (Json.arr report.toArray).compress

run_cmd do
  for root in [``attempt_runs, ``two_views_refute] do
    for used in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end EitherKeyFields
