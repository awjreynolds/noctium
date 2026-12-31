import proofs.EffectCallLine

namespace Noctium.EntryVerdicts

open Lean Verification NativeRelation EffectCall
open Reason (Built circuitLimit compare declarations inModule sameBuild)

/-- Returns the verdict on an entry with every reason against it. -/
def judge (built : Built) : Json :=
  let {declared, call, circuit, plan, fields} := built
  let {contract, ..} := declared
  let refused := compare declared.name contract.constructor contract.state call circuit plan fields
  .mkObj [("contract", declared.name.toString), ("entry", call.name), ("check", refused.isEmpty),
    ("reasons", .arr (refused.toArray.map fun reason =>
      .mkObj [("text", reason.text), ("kind", reason.kind)]))]

private def changes (row : Json) : List Json := Id.run do
  let .obj fields := row | return []
  let mut copies := [Json.obj (fields.insert "extra" .null)]
  for (key, value) in fields.toList do
    let put := fun replacement => Json.obj (fields.insert key replacement)
    let replacement := if key == "b" && fields.get? "bit" == some (.str "0x01") then
      "%undefined_alternative" else "0x7f"
    copies := Json.obj (fields.erase key) :: put (.str replacement) :: copies
    if let .arr args := value then
      copies := put (.arr (args.push (.str "0x7f"))) :: copies
      for i in [:args.size] do
        copies := put (.arr (args.eraseIdx! i)) :: put (.arr (args.set! i (.str "0x7f"))) :: copies
  return copies

private def probe (name : String) (contract : Contract) (call : Entrypoint)
    (bytes impact : ArtifactBytes.Bytes) : IO Unit := do
  let .obj file ← IO.ofExcept (ArtifactBytes.parseWithLimit circuitLimit bytes)
    | throw (IO.userError "expected a circuit object")
  let rows ← IO.ofExcept (Backend.Native.arrayField (.obj file) "instructions")
  let mut count := 0
  for i in [:rows.size] do
    let row := rows[i]!
    let op ← IO.ofExcept (row.getObjValAs? String "op")
    let bit := (row.getObjValAs? String "bit").toOption.getD ""
    let literal := op == "cond_select" && bit.startsWith "0x" &&
      (row.getObjVal? "a").toOption == some (.str "0x01") &&
      (row.getObjVal? "b").toOption == some (.str "0x00")
    unless op == "transient_hash" || literal do continue
    if literal && bit == "0x01" then
      let unused := row.setObjVal! "b" (.str "0x7f")
      let equivalent := Json.obj (file.insert "instructions" (.arr (rows.set! i unused)))
      unless checkAt contract.state call equivalent.compress.toUTF8.data.toList do
        throw (IO.userError s!"{name}.{call.name} row {i}: bit 1 always selects a, so changing b must pass")
    for copy in changes row do
      let changed := Json.obj (file.insert "instructions" (.arr (rows.set! i copy)))
      if checkAt contract.state call changed.compress.toUTF8.data.toList then
        throw (IO.userError s!"{name}.{call.name} accepted changed row {i}: {copy.compress}")
      count := count + 1
  if count > 0 then
    unless checkPlan name.toName contract.constructor contract.state call bytes impact do
      throw (IO.userError s!"{name}.{call.name} failed the plan check")
    IO.println s!"{name}.{call.name}: plan accepted, {count} changed rows refused"

/-- Writes the verdict on each entry of a directory of compiled files, one per line. -/
def writeVerdicts (directory file : String) (source : Reason.Declarations) : IO Unit := do
  let mut lines := ""
  for built in ← IO.ofExcept (← (sameBuild directory source).run) do
    let {declared, call, circuit, plan, ..} := built
    if checkAt declared.contract.state call circuit then
      probe declared.name.toString declared.contract call circuit plan
    lines := lines ++ (judge built).compress ++ "\n"
  IO.FS.writeFile file lines

open Elab Command in
elab "#entry_verdicts " directory:str file:str part:(inModule)? : command => do
  elabCommand (← `(#eval writeVerdicts $directory $file $(← declarations part)))

end Noctium.EntryVerdicts
