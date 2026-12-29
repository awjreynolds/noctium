import Noctium.Frontend

open Lean Elab Command
open scoped Noctium

private def kindOf : Syntax → String
  | .node _ kind children =>
    if kind == choiceKind then s!"one of {(children.map (·.getKind)).toList}" else toString kind
  | other => toString other.getKind

run_cmd do
  let environment ← getEnv
  let mut kinds := []
  for row in (← IO.FS.lines "ROWS") do
    match Parser.runParserCategory environment `nlexpr row with
    | .ok source =>
      let types := source.getArgs.filter fun reading =>
        source.isOfKind choiceKind && !reading[1].isIdent
      for reading in #[source] ++ types do
        if let .unknown := (Noctium.Surface.readTree ⟨reading⟩).form then
          throwError "{row}: no reader knows this form"
      kinds := kindOf source :: kinds
    | .error message => throwError "{row}: {message}"
  IO.FS.writeFile "KINDS" ("\n".intercalate kinds.reverse)
