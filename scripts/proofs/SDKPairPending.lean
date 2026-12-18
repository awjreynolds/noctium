import proofs.SDKPairPending

open Lean Noctium.SDKPairPending Noctium.SDKPairABI

private def pendingCall : Pending := ⟨17, "fixture", "Aggregate:t0", 14, ⟨7, true⟩⟩

private def value (n : Fin 256) (flag : Bool) : Response :=
  valueResponse pendingCall (encodePair ⟨n, flag⟩)

private def prefixes : List (List (String × Response)) :=
  let good := value 14 true
  let err := failureResponse pendingCall
  let c := pendingCall.correlation
  let wire := encodePair ⟨14, true⟩
  let entries := (wire.getObjValAs? (Array Json) "fields").toOption.get!
  let field := entries[0]!
  let amount := (field.getObjVal? "value").toOption.get!
  let extra := fun (obj : Json) => obj.setObjVal! "extra" (toJson true)
  let replace := fun entry => wire.setObjVal! "fields" (.arr (entries.set! 0 entry))
  let invalid : List (String × Response) := [
    ("version", {good with correlation := {c with protocolVersion := 1}}),
    ("request", {good with correlation := {c with requestId := "18"}}),
    ("noncanonical", {good with correlation := {c with requestId := "017"}}),
    ("attempt", {good with correlation := {c with attemptId := "other"}}),
    ("operation", {good with correlation := {c with operation := "noctium.pair.v2"}}),
    ("capability", {good with correlation := {c with capability := "private"}}),
    ("schema", {good with correlation := {c with schema := "Aggregate:t1"}}),
    ("outcome", {good with outcome := "unknown"}),
    ("missingValue", {good with value := none}),
    ("wrongShape", {good with value := some (toJson true)}),
    ("extraObject", valueResponse pendingCall (extra wire)),
    ("extraField", valueResponse pendingCall (replace (extra field))),
    ("extraScalar", valueResponse pendingCall (replace (field.setObjVal! "value" (extra amount)))),
    ("missingError", {err with error := none}),
    ("wrongError", {err with error := some "unexpected"}),
    ("mixedError", {err with value := good.value}),
    ("mixedValue", {good with error := err.error}),
    ("crossedError", {err with correlation := {c with requestId := "18"}})]
  [[]] ++ invalid.map (fun x => [x]) ++ [invalid, invalid.reverse]

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "expected no arguments")
  for (label, response) in [("valid", value 14 true), ("invalidAmount", value 13 true),
      ("invalidFlag", value 14 false), ("failure", failureResponse pendingCall)] do
    for inputs in prefixes do
      let mut state := State.waiting pendingCall
      for (_, bad) in inputs do
        let (.rejected, next) := resume state bad | throw (IO.userError "accepted invalid response")
        unless status next == "need_host" && next.journal.isEmpty do
          throw (IO.userError "invalid response changed the pending call")
        state := next
      let (_, resumed) := resume state response
      let finished := advance resumed
      for consumed in [resumed, finished] do
        for late in [value 14 true, failureResponse pendingCall] do
          let (.rejected, next) := resume consumed late | throw (IO.userError "accepted late response")
          unless status next == status consumed && next.journal == consumed.journal do
            throw (IO.userError "late response changed the observation")
      IO.println (Json.mkObj [("prefix", toJson (inputs.map Prod.fst)), ("final", toJson label),
        ("resume", toJson (status resumed)), ("terminal", toJson (status finished)),
        ("write", toJson (!finished.journal.isEmpty))]).compress
