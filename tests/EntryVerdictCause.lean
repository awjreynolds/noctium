import Noctium.Backend.Zkir
import examples.DoubleBooking.Contract
import examples.EitherKey.Contract
import examples.PrivateStateCounter
import tests.EntryVerdicts

open Noctium EffectCall Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative (comparisons covered)
open Zkir (Constraint)

namespace EntryVerdictCause

abbrev Flag := _root_.Bool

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

def accountsWith (rows : List Constraint) : Option Flag :=
  (compileParts steps decls advance).map fun p =>
    accounts steps advance {p with returns := {p.returns with rows := rows ++ p.returns.rows}}

partial def casts (e : Sigma Expr) : List (Ty × String) :=
  (match e.2 with
    | .cast target (.ref name) => [(target, name)]
    | _ => []) ++ (EntryVerdicts.children e.2).flatMap casts

#guard (advance.effects.flatMap fun effect => (EntryVerdicts.describe effect).2.flatMap casts) ==
  [(.uint 256, "expected")]
#guard (EntryVerdicts.reasons decls advance bytes).toOption ==
  some ["expression cast that widens to UInt up to 256, no full bit range"]
#guard EntryVerdicts.stopsAt decls advance bytes == some "unaccounted rows"
#guard widening.length == 1 && uncovered == some widening
#guard accountsWith [] == some Bool.false
#guard accountsWith widening == some Bool.true
#guard observable advance && validates advance && applicable decls advance.circuit.inputs &&
  uniqueNames (advance.circuit.inputs.map (·.name)) && (decls.map (·.name)).Nodup &&
  (checkSizes advance).toOption.isSome && grounded advance

def verdict (contract : Noctium.Contract) (name : String) : Option (List String × Option String) := do
  let call ← contract.entrypoints.find? (·.name == name)
  let json ← (Backend.Zkir.lowerEntrypoint contract.state call .rangeAndAssertions).toOption
  let bytes := (json.pretty ++ "\n").toUTF8.data.toList
  return (← (EntryVerdicts.reasons contract.state call bytes).toOption,
    EntryVerdicts.stopsAt contract.state call bytes)

#guard verdict EitherKey "stop" == some ([], none)
#guard verdict DoubleBooking "bookAlice" ==
  some (["effect with a literal Bool operand"], some "unaccounted rows")

end EntryVerdictCause
