import Noctium.Zkir.Row.Read
import Noctium.Verification.NativeRelationJson

open Lean Noctium.Zkir

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def refuse (j : Json) : IO Unit :=
  require (Row.read j).isOk.not s!"accepted malformed row {j.compress}"

private def boundaries : IO Unit := do
  for op in ["into_bytes32", "from_bytes32", "reverse_bytes", "bytes32_into_low_high",
      "bytes32_from_low_high", "div_mod_power_of_two", "reconstitute_field",
      "prepare_verification", "inner_proof", "accumulate", "verify_accumulator"] do
    let .error message := Row.read (Json.mkObj [("op", toJson op)])
      | throw (IO.userError s!"accepted {op}")
    require (message == s!"unsupported opcode {op}") s!"unnamed refusal for {op}"
  for text in ["%", "x", "0x", "0x0", "0xAA", "0x0100", "-0x", "-%x",
      "%" ++ String.ofList (List.replicate 1024 'x'), "0x" ++ String.ofList (List.replicate 64 'f')] do
    refuse (Json.mkObj [("op", "assert"), ("cond", toJson text)])
  let signed ← IO.ofExcept (Operand.read "-0x02")
  require (decide (signed.value = .immediate (-2))) "lost sign"
  require (Noctium.Verification.NativeRelationJson.decodeOperand (.str "-0x02")).isOk.not
    "native verification admitted signed syntax"
  let immediate ← IO.ofExcept (Operand.read "0x0001")
  require (decide (immediate.value = .immediate 256)) "lost little-endian value"
  refuse (json% {"op":"assert","cond":"%x","unknown":0})
  refuse (json% {"op":"constrain_bits","val":"%x","bits":1.5})
  refuse (json% {"op":"sha512","alignment":[{"tag":"other","value":{"tag":"field"}}],
    "inputs":[],"output":"%x"})
  IO.println "PASS 11 named refusals, operand boundaries and malformed rows"

private def fixtureRow (compact : Bool) (j : Json) : IO String := do
  let order := if compact then ["op", "type", "output", "guard", "inputs", "bit", "a", "b", "val", "vals"]
    else ["op", "val", "bit", "a", "b", "bits", "cond", "native", "scalar", "output", "vals"]
  let fields ← IO.ofExcept j.getObj?
  let parts := order.filterMap fun key => fields.get? key |>.map fun value =>
    (toJson key).compress ++ ": " ++ value.pretty 10000
  require (parts.length == fields.size) "unformatted fixture field"
  return "    { " ++ String.intercalate ", " parts ++ " }"

private def render (program : Json) (rows : Array Json) (original : String) : IO String := do
  if original.startsWith "{\n" then
    let [header, _] := original.splitOn "  \"instructions\": [\n"
      | throw (IO.userError "unknown fixture layout")
    let compact := program.getObjValD "do_communications_commitment" == .bool true
    let lines ← rows.toList.mapM (fixtureRow compact)
    return header ++ "  \"instructions\": [\n" ++ String.intercalate ",\n" lines ++ "\n  ]\n}\n"
  return (program.setObjVal! "instructions" (.arr rows)).pretty ++ "\n"

private def preserve (j : Json) : IO Unit := do
  let row ← IO.ofExcept (Row.read j)
  require (row.print Operand.text == j) s!"lost list edit {j.compress}"

private def checkFields : Nat → Json → (Json → Json) → IO (List String)
  | 0, _, _ => throw (IO.userError "row exceeds test depth")
  | fuel + 1, j, wrap => do
    let mut keys := []
    match j with
    | .obj fields =>
      refuse (wrap (.obj (fields.insert "extra" .null)))
      for (key, value) in fields.toList do
        let rest := fields.erase key
        let put := fun v => wrap (.obj (fields.insert key v))
        refuse (wrap (.obj rest))
        refuse (wrap (.obj (rest.insert (key ++ "_fault") value)))
        refuse (put (.bool false))
        keys := key :: keys ++ (← checkFields fuel value put)
    | .arr items =>
      refuse (wrap (.arr (items.push (.bool false))))
      for i in [:items.size] do
        let put := fun v => wrap (.arr (items.set! i v))
        refuse (put (.bool false))
        preserve (wrap (.arr (items.eraseIdx! i)))
        preserve (wrap (.arr (items.insertIdx! i items[i]!)))
        keys := keys ++ (← checkFields fuel items[i]! put)
    | _ => pure ()
    return keys

def main (paths : List String) : IO Unit := do
  boundaries
  let mut count := 0
  let mut keys : List String := []
  let mut ops : List String := []
  for path in paths do
    let raw ← IO.FS.readBinFile path
    let some original := String.fromUTF8? raw | throw (IO.userError path)
    let program ← IO.ofExcept (Json.parse original)
    let rows ← IO.ofExcept ((program.getObjVal? "instructions") >>= Json.getArr?)
    let mut printed := #[]
    for j in rows do
      let row ← IO.ofExcept (Row.read j)
      let output := row.print Operand.text
      require (output == j) s!"changed {path} row {j.compress}"
      printed := printed.push output
      count := count + 1
      let op ← IO.ofExcept (j.getObjValAs? String "op")
      if !ops.contains op || (op == "persistent_hash" && !keys.contains "length") then
        ops := (op :: ops).eraseDups
        keys := ((← checkFields 8 output id) ++ keys).eraseDups
    require ((← render program printed original).toUTF8 == raw) s!"changed bytes in {path}"
  IO.println s!"replayed {paths.length} circuits, {count} rows, {ops.length} opcodes, refused renamed fields {keys}"
  require (ops.length == 40 && keys.length == 26) "missing opcode or field coverage"
