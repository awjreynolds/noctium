import Noctium.Verification

namespace ProofCorpus
open Lean Elab Command Noctium.Verification

/-- Copy each theorem's type into a definition named `ProofCorpus.<theorem>`.
Exporting that definition yields the statement and every definition it uses,
without the proof. Print each rendered statement and the axioms its proof uses. -/
def freeze (roots : List Name) : CommandElabM Unit := do
  let mut rows := #[]
  for root in roots do
    let some (.thmInfo info) := (← getEnv).find? root | throwError "expected a theorem: {root}"
    unless info.levelParams.isEmpty do throwError "polymorphic statement: {root}"
    liftCoreM <| addDecl (.defnDecl {
      name := `ProofCorpus ++ root, levelParams := [], type := mkSort .zero, value := info.type,
      hints := .abbrev, safety := .safe })
    let axioms ← match Audit.axiomsIn (← getEnv) root with
      | .ok names => pure names
      | .error error => throwError "{error}: {root}"
    -- The kernel export drops metadata and the `have` marker. Drop both here so
    -- the source and the replayed export render the same text.
    let statement ← liftCoreM <| Core.transform info.type (pre := fun
      | .mdata _ body => return .visit body
      | .letE name type value body true => return .visit (.letE name type value body false)
      | _ => return .continue)
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson (toString statement)), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.arr rows).compress

end ProofCorpus
