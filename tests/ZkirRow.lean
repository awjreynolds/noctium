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

private def rowBoundaries : IO Unit := do
  for (row, key) in [
      (json% {"op":"constrain_bits","val":"%a","bits":0}, "bits"),
      (json% {"op":"less_than","a":"%a","b":"%b","bits":0,"output":"%x"}, "bits"),
      (json% {"op":"bytes_from_natives","inputs":["%a"],"len":0,"output":"%x"}, "len"),
      (json% {"op":"slice","bytes":"%a","start":0,"len":1,"output":"%x"}, "start"),
      (json% {"op":"slice","bytes":"%a","start":0,"len":1,"output":"%x"}, "len"),
      (json% {"op":"nth","bytes":"%a","index":0,"output":"%x"}, "index")] do
    preserve (row.setObjVal! key (toJson (4294967295 : Nat)))
    refuse (row.setObjVal! key (toJson (4294967296 : Nat)))
  let constant := json% {"op":"load_constant","type":"Bool","encoding":["0x01"],"output":"%x"}
  refuse (constant.setObjVal! "encoding" (json% ["%v0"]))
  let signed := json% ["0x01","-0x02","0x00"]
  preserve (constant.setObjVal! "encoding" signed)
  let entries ← IO.ofExcept signed.getArr?
  for i in [:entries.size] do
    refuse (constant.setObjVal! "encoding" (.arr (entries.set! i (.str "%v0"))))
  IO.println "PASS six u32 boundaries, signed immediates and reference refusals"

private def checkFields (op : String) : Nat → Json → (Json → Json) → IO (List String)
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
        keys := key :: keys ++ (← checkFields op fuel value put)
    | .arr items =>
      refuse (wrap (.arr (items.push (.bool false))))
      for i in [:items.size] do
        let put := fun v => wrap (.arr (items.set! i v))
        refuse (put (.bool false))
        if op == "load_constant" then refuse (put (.str "%v0"))
        let check := if op == "into_coordinates" || op == "from_coordinates" then refuse else preserve
        check (wrap (.arr (items.eraseIdx! i)))
        check (wrap (.arr (items.insertIdx! i items[i]!)))
        keys := keys ++ (← checkFields op fuel items[i]! put)
    | _ => pure ()
    return keys

private def samePaths (expected supplied : List String) : Bool :=
  expected.mergeSort == supplied.mergeSort

private def replayPaths (root : System.FilePath) (supplied : List String) : IO (List String) := do
  let tracked ← IO.Process.run {cmd := "git", args := #["ls-files", "-z", "*.zkir"]}
  let committed := (tracked.splitOn "\x00").filter (!·.isEmpty)
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/compiler-core/default.json"))
  let emitted := (← IO.ofExcept manifest.getObj?).toList.filterMap fun (path, _) =>
    if path.endsWith ".zkir" then some (root / path).toString else none
  require (!committed.isEmpty && !emitted.isEmpty) "empty circuit manifest"
  let expected := committed ++ emitted
  let paths ← if supplied.isEmpty then do
    let found := (← root.walkDir).toList.map (·.toString)
    pure (committed ++ found.filter (·.endsWith ".zkir"))
  else pure supplied
  require (samePaths expected paths) "circuit paths differ from committed and emitted manifests"
  for missing in expected do
    require (!samePaths expected (paths.erase missing)) s!"missed removal of {missing}"
  IO.println s!"PASS {committed.length} committed and {emitted.length} emitted paths, every removal refused"
  return paths

def main (args : List String) : IO Unit := do
  let root :: supplied := args | throw (IO.userError "expected emitted files directory and optional paths")
  let paths ← replayPaths root supplied
  boundaries
  rowBoundaries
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
        keys := ((← checkFields op 8 output id) ++ keys).eraseDups
    require ((← render program printed original).toUTF8 == raw) s!"changed bytes in {path}"
  IO.println s!"replayed {paths.length} circuits, {count} rows, {ops.length} opcodes, refused renamed fields {keys}"
  require (ops.length == 40 && keys.length == 26) "missing opcode or field coverage"
