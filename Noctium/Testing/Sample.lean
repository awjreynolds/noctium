import Noctium.Testing.Check

namespace Noctium.Testing

def sampleSize := 4

def withChanges (calls : Array Record) : Array Lean.Json := Id.run do
  let mut sampled : List (String × String) := []
  let mut result := #[]
  for call in calls do
    let field := fun name => ((call.json.getObjVal? name).toOption.getD .null).compress
    let operation := field "operation"
    let key := field "before" ++ field "inputs" ++ field "blockTimeSeconds"
    let known := sampled.filter (·.1 == operation)
    if field "refused" == "false" && known.length < sampleSize && !known.any (·.2 == key) then
      sampled := (operation, key) :: sampled
      result := result.push (call.json.setObjVal! "changes" (.arr (call.changes ()).toArray))
    else
      result := result.push call.json
  return result

def pairOperations (row : Record) : List String :=
  ["left", "right"].filterMap fun side => Except.toOption do
    let book ← row.json.getObjVal? side
    let visit ← book.getObjVal? "visit"
    return (← book.getObjValAs? String "contract") ++ "." ++ (← visit.getObjValAs? String "operation")

def pairTrace (calls : Array Record) : Array Lean.Json := Id.run do
  let mut sampled : List (List String × String) := []
  let mut trace := #[]
  for row in calls do
    let operations := pairOperations row
    let key := (operations, row.json.compress)
    let known := sampled.filter (·.1 == operations)
    if (row.json.getObjValAs? String "expected").toOption == some "accepted" &&
        known.length < sampleSize && !known.contains key then
      sampled := key :: sampled
      trace := trace.push (row.json.setObjVal! "changes" (.arr (row.changes ()).toArray))
    else trace := trace.push row.json
  return trace

end Noctium.Testing
