import Noctium.Backend.Zkir
import examples.DoubleBooking.Contract
import examples.EitherKey.Contract
import examples.PrivateStateCounter
import tests.EntryVerdicts

open Noctium EffectCall Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative (comparisons covered)
open Noctium.Zkir (Constraint)

namespace EntryVerdictCause

def decls : List StateDecl := NoctiumExamples.PrivateStateCounter.state

def advance : Entrypoint :=
  (NoctiumExamples.PrivateStateCounter.entrypoints.find? (·.name == "advance")).getD
    {name := "missing", circuit := {name := "missing"}}

def bytes : List UInt8 :=
  match Backend.Zkir.lowerEntrypoint decls advance .rangeAndAssertions with
  | .ok json => (json.pretty ++ "\n").toUTF8.data.toList
  | .error _ => []

def steps : List Constraint := (circuitRows bytes).toOption.getD []

def uncovered : Option (List Constraint) :=
  (compileParts steps decls advance).map fun p =>
    steps.filter fun step => !covered steps p.rows p.bits step

def widening : List Constraint := comparisons steps (.reference "%input_expected") 257 9

def changedLimit : List UInt8 := Id.run do
  let .ok (.obj file) := ArtifactBytes.parseWithLimit (256 * 1024) bytes | return []
  let .ok rows := Backend.Native.arrayField (.obj file) "instructions" | return []
  let changed := rows.map fun row =>
    if (row.getObjValAs? String "op").toOption == some "less_than" &&
        (row.getObjValAs? String "a").toOption == some "%input_expected" then
      row.setObjVal! "b" (.str "0xff")
    else row
  return (Lean.Json.obj (file.insert "instructions" (.arr changed))).compress.toUTF8.data.toList

partial def casts (e : Sigma Expr) : List (Ty × String) :=
  (match e.2 with
    | .cast target (.ref name) => [(target, name)]
    | _ => []) ++ (EntryVerdicts.children e.2).flatMap casts

#guard (advance.effects.flatMap fun effect => (EntryVerdicts.describe effect).2.flatMap casts) ==
  [(.uint 256, "expected")]
#guard (EntryVerdicts.reasons decls advance bytes).toOption == some []
#guard EntryVerdicts.stopsAt decls advance bytes == none
#guard widening.length == 1 && uncovered == some []
#guard check decls advance bytes
#guard (circuitRows changedLimit).toOption.isSome
#guard EntryVerdicts.stopsAt decls advance changedLimit == some "unaccounted rows"
#guard !check decls advance changedLimit

def verdict (contract : Noctium.Contract) (name : String) : Option (List String × Option String) := do
  let call ← contract.entrypoints.find? (·.name == name)
  let json ← (Backend.Zkir.lowerEntrypoint contract.state call .rangeAndAssertions).toOption
  let bytes := (json.pretty ++ "\n").toUTF8.data.toList
  return (← (EntryVerdicts.reasons contract.state call bytes).toOption,
    EntryVerdicts.stopsAt contract.state call bytes)

#guard verdict EitherKey "stop" == some ([], none)
#guard verdict DoubleBooking "bookAlice" ==
  some ([], none)

end EntryVerdictCause
