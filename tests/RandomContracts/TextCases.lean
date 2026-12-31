import tests.RandomContracts.Text
import Noctium.Frontend

namespace RandomContracts
open Lean (Json toJson)
open Noctium (Contract Entrypoint)

section
open scoped Noctium

noctium_circuit compared where
  public a0 : UInt 8
  public a1 : UInt 8
  output o0 : Bool := a0 < a1
end

noctium_contract Strict where
  cell f0 : UInt 8
  entry e0 uses compared where
    write f0 := a0
    return out0 : UInt 8 := 7
  end
end

noctium_circuit comparedWrongly where
  public a0 : UInt 8
  public a1 : UInt 8
  output o0 : Bool := a0 <= a1
end

noctium_contract Loose where
  cell f0 : UInt 8
  entry e0 uses comparedWrongly where
    write f0 := a0
    return out0 : UInt 8 := 7
  end
end

noctium_contract Logged where
  cell f0 : UInt 8
  entry e0 uses compared where
    when o0 emitEvent(ShieldedSpend, nullifier := bytes32("a"))
  end
end

noctium_contract Underflow where
  cell f0 : UInt 8
  entry e0 uses compared where
    write f0 := 1 - 2
  end
end

end

#guard
  let compare := Typed.equal (Typed.boolean true) (Typed.boolean false)
  let different := (compare.run (Source.fixed [1])).1
  let same := (compare.run (Source.fixed [0])).1
  different.tree.text == "(true) != (false)" && different.meaning [] == .flag true &&
    same.tree.text == "(true) == (false)" && same.meaning [] == .flag false

private def input (name : String) : Known := fun names => (names.lookup name).getD .unknown

private def promise : Promise := {
  entry := "e0"
  outputs := [("o0", fun names => (input "a0" names).onNumbers (input "a1" names)
    fun a b => .flag (a < b))]
  act := .given (input "a0") fun held => .store "f0" (.leaves [held])
  returns := [("out0", fun _ => .number 7)]
}

private def tried (operation : Entrypoint) (left right : Nat) : Except String Attempt :=
  attempt operation [("a0", .uint 255 left), ("a1", .uint 255 right)] {cells := [("f0", .uint 255 9)]}

private def consecutiveLogs : Option (List Json) := do
  let operation ← Logged.entrypoints[0]?
  let first ← (tried operation 1 2).toOption
  let second ← (attempt operation first.inputs first.after).toOption
  let skipped ← (attempt operation [("a0", .uint 255 2), ("a1", .uint 255 1)] second.after).toOption
  [first, second, skipped].mapM fun call => (call.record.getObjVal? "events").toOption

#guard
  let one := Json.arr #[Json.mkObj [("tag", toJson 0), ("payload", toJson (97 :: List.replicate 31 0))]]
  consecutiveLogs == some [one, one, .arr #[]]

private def complaints (contract : Contract) (change : Entrypoint → Entrypoint) (left right : Nat) :
    Except String (List String) := do
  let some operation := contract.entrypoints[0]? | throw "no entry"
  return (promise.broken (← tried (change operation) left right)).getD ["undecided"]

private def withOutputs (change : List Noctium.Output → List Noctium.Output) (operation : Entrypoint) :
    Entrypoint :=
  {operation with circuit := {operation.circuit with outputs := change operation.circuit.outputs}}

#guard (complaints Strict id 1 2).toOption == some []
#guard (complaints Strict id 3 3).toOption == some []
#guard (complaints Strict (withOutputs fun _ => []) 1 2).toOption == some ["text: output o0 is missing"]
#guard (complaints Strict (withOutputs fun outputs => outputs ++ outputs.map ({· with name := "o1"}))
  1 2).toOption == some ["text: output o1 is extra"]
#guard (complaints Strict (withOutputs (·.map ({· with name := "o1"}))) 1 2).toOption ==
  some ["text: output o0 is missing", "text: output o1 is extra"]
#guard (complaints Strict (fun operation => {operation with returns := []}) 1 2).toOption ==
  some ["text: output out0 is missing"]

private def savedCases : List Json :=
  let calls := [(1, 2), (2, 1), (0, 5), (3, 3)]
  calls.filterMap fun (left, right) => do
    let operation ← Strict.entrypoints[0]?
    let attempt ← (tried operation left right).toOption
    return attempt.case "e0" (promise.expected attempt.inputs attempt.start)

private def reloadedComplaints (contract : Contract) (case : Json) : Option (List String) := do
  let operation ← contract.entrypoints[0]?
  return (← (reloaded contract operation case).toOption).2

#guard savedCases.map (reloadedComplaints Strict) == List.replicate 4 (some [])
#guard savedCases.map (reloadedComplaints Loose) == [some [], some [], some [],
  some ["text: output o0 is \"1\", the text means \"0\""]]

private def underflowing : Option (List Attempt × List String) := do
  let operation ← Underflow.entrypoints[0]?
  return ((attempts {} Underflow operation 24).run (Source.seeded 5)).1

#guard underflowing.any fun (attempts, recording) =>
  recording.isEmpty && attempts.length == 24 && attempts.all fun attempt =>
    attempt.refusal == some "unsigned subtraction underflow"
#guard underflowing.any fun (attempts, _) =>
  let (accepted, refused) := chosen attempts 3
  accepted.isEmpty && (judged accepted refused).refused.length == 3

/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
example : Typed (.bytes 32) := Typed.presentValue (Typed.digestText "a")

end RandomContracts
