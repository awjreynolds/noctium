import examples.EitherKey.Contract
import proofs.EmittedPlan
import tests.EitherKeyBlind.Contract

namespace EitherKeyPlanRefusals

open Lean Noctium

def judge (bytes : ByteArray) : Except String Json := do
  let some stop := EitherKey.entrypoints.head? | throw "no entry"
  EmittedPlan.check EitherKey `EitherKey stop bytes.data.toList

def refuses (bytes : ByteArray) : _root_.Bool :=
  match judge bytes with
  | .error message => message == "EitherKey.stop: unexpected Impact plan"
  | .ok _ => Bool.false

def judgeOther (bytes : ByteArray) : Except String Json := do
  let some stop := EmergencyStop.entrypoints.head? | throw "no entry"
  EmittedPlan.check EmergencyStop `EmergencyStop stop bytes.data.toList

def written (plan : Json) : ByteArray := (plan.compress ++ "\n").toUTF8

def fieldNames : Json → List String
  | .obj fields => fields.toList.map (·.1)
  | _ => []

def differing (expected found : Json) : List String :=
  (fieldNames expected ++ fieldNames found).eraseDups.filter fun name =>
    (expected.getObjVal? name).toOption != (found.getObjVal? name).toOption

def rowsOf (plan : Json) : List Json :=
  ((plan.getObjVal? "operations").bind (·.getArr?)).toOption.getD #[] |>.toList

def operationReason (expected found : List Json) : String :=
  let places := (List.range (max expected.length found.length)).filter fun i =>
    expected[i]? != found[i]?
  match places with
  | [] => "no operation differs"
  | first :: rest =>
    if expected.length != found.length then
      s!"{found.length} operations instead of {expected.length}, from operation {first}"
    else if rest == [first + 1] && expected[first]? == found[first + 1]? &&
        expected[first + 1]? == found[first]? then
      s!"operations {first} and {first + 1} are exchanged"
    else
      let names := differing (expected[first]?.getD .null) (found[first]?.getD .null)
      s!"operation {first} differs in {names}"

def reason (expected : Json) (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | none => "not text"
  | some text => match Json.parse text with
    | .error _ => "not JSON"
    | .ok found =>
      if (found.getObjVal? "contractName").toOption !=
          (expected.getObjVal? "contractName").toOption then "plan of another contract"
      else match differing expected found with
        | [] => "other bytes for the same values"
        | ["operations"] => operationReason (rowsOf expected) (rowsOf found)
        | names => s!"differs in {names}"

partial def variants : Json → List Json
  | .null => [.bool Bool.false]
  | .bool b => [.bool !b]
  | .num n => [.num ⟨n.mantissa + 1, n.exponent⟩]
  | .str text => [.str (text ++ "x")]
  | .arr values => .arr (values.push .null) :: (List.range values.size).flatMap fun i =>
      let removed := Json.arr (values.eraseIdx! i)
      let repeated := Json.arr (values.insertIdx! i values[i]!)
      let exchanged := if i + 1 < values.size && values[i]! != values[i + 1]! then
        [Json.arr ((values.set! i values[i + 1]!).set! (i + 1) values[i]!)] else []
      removed :: repeated :: exchanged ++
        (variants values[i]!).map fun other => .arr (values.set! i other)
  | .obj fields => .obj (fields.insert "$added" .null) :: fields.toList.flatMap fun (name, value) =>
      .obj (fields.erase name) :: (variants value).map fun other => .obj (fields.insert name other)

def withRows (plan : Json) (change : Array Json → Array Json) : Json :=
  plan.setObjVal! "operations" (.arr (change (rowsOf plan).toArray))

def namedFaults (plan : Json) : List (String × Json × String) := [
  ("slot", withRows plan fun rows => rows.modify 4 (·.setObjVal! "slot" (toJson 0)),
    "operation 4 differs in [slot]"),
  ("code", withRows plan fun rows => rows.modify 3 (·.setObjVal! "op" "member"),
    "operation 3 differs in [op]"),
  ("missing", withRows plan (·.eraseIdx! 11), "11 operations instead of 12, from operation 11"),
  ("order", withRows plan fun rows => (rows.set! 9 rows[10]!).set! 10 rows[9]!,
    "operations 9 and 10 are exchanged")]

def setAt : List (String ⊕ Nat) → Json → Json → Json
  | [], value, _ => value
  | .inl name :: rest, value, json =>
    json.setObjVal! name (setAt rest value (json.getObjValD name))
  | .inr index :: rest, value, .arr rows => .arr (rows.modify index (setAt rest value))
  | .inr _ :: _, _, json => json

def fieldFaults : List (String × List (String ⊕ Nat) × Json) := [
  ("schemaVersion", [], toJson (3 : Nat)),
  ("contractName", [], "Other"),
  ("entrypoint", [], "other"),
  ("nativeCircuitFile", [], "EitherKey.other.zkir"),
  ("target", [], "midnight-ledger-10-zkir-4.0.0-rc.1"),
  ("targetProfile", [.inl "ledger"], "10.1.0.0-rc.0"),
  ("stateLayout", [.inl "version"], toJson (1 : Nat)),
  ("state", [.inr 0, .inl "name"], "B"),
  ("constructor", [.inl "initializers", .inr 2, .inl "value", .inl "expression", .inl "value"],
    toJson Bool.true),
  ("circuit", [.inl "inputs", .inr 0, .inl "visibility"], "public"),
  ("fifteenth", [], .null)]

def refuse (expected : Json) (name : String) (bytes : ByteArray) (wanted : String) :
    IO Unit := do
  unless refuses bytes do throw (IO.userError s!"no refusal of the fault {name}")
  let found := reason expected bytes
  unless found == wanted do throw (IO.userError s!"{name}: refused as '{found}', not '{wanted}'")
  IO.println s!"REFUSED {name}: {found}"

def replay (directory : System.FilePath) : IO Unit := do
  let emitted ← IO.FS.readBinFile (directory / "EitherKey.stop.impact.json")
  let other ← IO.FS.readBinFile (directory / "other" / "EmergencyStop.stop.impact.json")
  let plan ← IO.ofExcept (judge emitted)
  IO.println s!"COMPARED {emitted.size} bytes with the plan of the typed contract"
  discard (IO.ofExcept (judgeOther other))
  let faults := (namedFaults plan).map fun (name, copy, wanted) => (name, written copy, wanted)
  let faults := faults ++ [("other", other, "plan of another contract")]
  for (name, bytes, wanted) in faults do
    refuse plan name bytes wanted
    IO.FS.createDirAll (directory / name)
    IO.FS.writeBinFile (directory / name / "EitherKey.stop.impact.json") bytes
  refuse plan "empty" .empty "not JSON"
  refuse plan "no line end" (plan.compress.toUTF8) "other bytes for the same values"
  for (name, place, value) in fieldFaults do
    let bytes := written (setAt (.inl name :: place) value plan)
    refuse plan s!"field {name}" bytes (if name == "contractName" then "plan of another contract"
      else s!"differs in {[name]}")
    IO.FS.createDirAll (directory / name)
    IO.FS.writeBinFile (directory / name / "EitherKey.stop.impact.json") bytes
  let circuit ← IO.ofExcept (plan.getObjVal? "circuit")
  let named := plan.setObjVal! "circuit" (circuit.setObjVal! "file" "stopInputs.zkir")
  refuse plan "circuit file that was not emitted" (written named) "differs in [circuit]"
  let malformed := plan.setObjVal! "constructor" (Json.mkObj [("invalidSchema", "no schema")])
  refuse plan "malformed constructor" (written malformed) "differs in [constructor]"
  let twice := "{\"schemaVersion\":1," ++ (plan.compress.drop 1).toString ++ "\n"
  refuse plan "repeated key" twice.toUTF8 "other bytes for the same values"
  let copies := variants plan
  for copy in copies do
    unless refuses (written copy) do
      throw (IO.userError s!"no refusal of a change in {differing plan copy}")
  let reached := (copies.flatMap (differing plan)).eraseDups
  unless (fieldNames plan).all reached.contains do throw (IO.userError "a field has no fault")
  IO.println s!"REFUSED {copies.length} single changes in all {(fieldNames plan).length} fields"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EITHER_KEY_PLANS"
    | throw (IO.userError "EITHER_KEY_PLANS must name the directory of the plans")
  replay directory

end EitherKeyPlanRefusals
