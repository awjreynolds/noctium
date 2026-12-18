import proofs.BoundedScalarsRawABI

open Lean Noctium Noctium.Verification Noctium.BoundedScalarsRawABI

run_cmd do
  let env ← getEnv
  for root in [``projectConfig_iff, ``projectRaw_iff, ``checkRaw_native_iff, ``checkRaw_iff,
      ``decoded_key_controls, ``decision_controls] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing BoundedScalars raw ABI theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/- Synthetic configurations only. Preserve the exact text through the outer JSON
   so the production parser sees repeated names and escape spelling. -/
private def cases : List (String × String) :=
  [("accepted", r#"{"inputs":{"expected":"0","left":"0","right":"0"},"state":{"total":"0"}}"#),
   ("accepted", r#"{"state":{"\u0074otal":"0"},"inputs":{"right":"2","\u006ceft":"1","expected":"3"}}"#),
   ("accepted", r#"{"inputs":{"expected":"510","left":"255","right":"255"},"state":{"total":"0"}}"#),
   ("circuit", r#"{"inputs":{"expected":"4","left":"1","right":"2"},"state":{"total":"0"}}"#),
   ("circuit", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"1"}}"#),
   ("prepare", r#"{"inputs":{"expected":"3","left":"01","right":"2"},"state":{"total":"0"}}"#),
   ("prepare", r#"{"inputs":{"expected":"256","left":"256","right":"0"},"state":{"total":"0"}}"#),
   ("prepare", r#"{"inputs":{"expected":"3","left":"1","wrong":"2"},"state":{"total":"0"}}"#),
   ("state", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"511"}}"#),
   ("state", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"00"}}"#),
   ("parse", r#"{"inputs":{"expected":"3","left":"1","left":"1","right":"2"},"state":{"total":"0"}}"#),
   ("parse", r#"{"inputs":{"expected":"4","expected":"3","left":"1","right":"2"},"state":{"total":"0"}}"#),
   ("parse", r#"{"inputs":{"expected":"3","left":"2","\u006ceft":"1","right":"2"},"state":{"total":"0"}}"#),
   ("parse", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"0","total":"0"}}"#),
   ("parse", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"1","\u0074otal":"0"}}"#),
   ("parse", r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"0"}}x"#)]

private def row (v : String × String) : IO Json := do
  let (expected, text) := v
  let bytes := text.toUTF8.data.toList
  let config := (parseConfig bytes).toOption
  let prior := config.bind fun c => do
    let [("total", value)] := c.2 | none
    let n ← BoundedScalarsABI.parse value
    guard (n ≤ 510)
    return n
  let projected := config.bind projectConfig
  let accepted := checkRaw bytes
  let outcome := if config.isNone then "parse" else if prior.isNone then "state"
    else if projected.isNone then "prepare" else if accepted then "accepted" else "circuit"
  unless outcome == expected && accepted == (expected == "accepted") do
    throw (IO.userError s!"expected {expected} but raw ABI classified {outcome}")
  let fields := projected.map fun stream =>
    Json.mkObj [("popeq", toJson (stream.publicValues.map Fin.val)),
                ("tape", toJson (stream.privateValues.map Fin.val))]
  return Json.mkObj [("raw", .str text), ("prior", toJson prior), ("outcome", .str outcome),
                     ("fields", toJson fields)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output file")
  let rows ← cases.mapM row
  IO.FS.writeFile path ((toJson rows).compress ++ "\n")
  IO.println s!"BoundedScalars.apply raw ABI classified {rows.length} synthetic configurations."
