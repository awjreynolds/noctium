import Noctium.Compiler

open Noctium Lean Elab Command
open scoped Noctium

noctium_uint_type Amount := UInt 8
noctium_uint_type Price := UInt 8

noctium_function keepAmount(x : Amount) : Amount where
  return x
end

noctium_function keepRaw(x : UInt 8) : UInt 8 where
  return x
end

noctium_witness preserve(value : Amount) : Amount

noctium_private_state Wallet where
  cell balance : Amount
end

private def boxWire : Helpers.Wire.Codec := {
  payload := .structure "Box"
  frameBytes := 1
  composites := {structures := [{id := "Box", fields := [{name := "amount", type := .scalar (.uint 255)}]}]}
}

private def forms : List (String × String) := [
  ("dynamicValue", "let s := vector(a, b) assert eq(elementAt(s, q), a), \"index\""),
  ("spreadValue", "let s := tuple(..vector(a, b)) assert eq(elementAt(s, 0), a), \"spread\""),
  ("ledgerValue", "output observed : Amount := disclose(a)"),
  ("recordField", "let s := record(Payload boxWire, {amount := cast(UInt 8, a)}) assert eq(cast(Amount, field(s, amount)), a), \"box\""),
  ("eitherValue", "let s := either(c, a, b) assert eq(field(s, left), a), \"either\""),
  ("patternValue", "let [x, _] := tuple(a, b) assert eq(a, x), \"pattern\""),
  ("mapParameter", "let s := map([vector(a, b)], fun x => eq(x, a))"),
  ("mapResult", "let s := map([vector(q)], fun x => cast(Amount, x)) assert eq(elementAt(s, 0), a), \"result\""),
  ("foldState", "let s := fold(a, [vector(q)], fun acc x => add(acc, cast(Amount, x))) assert eq(s, a), \"fold\""),
  ("loopItem", "for x in vector(a, b) do assert eq(x, a), \"item\" end"),
  ("optionCast", "let s := some(cast(Amount, w))"),
  ("optionValue", "let s := some(a) assert eq(field(s, value), a), \"some\""),
  ("optionEmpty", "let s := none(Amount) let t := field(s, value)"),
  ("vectorCast", "let s := vector(cast(Amount, w), cast(Amount, 0))"),
  ("vectorValue", "let s := vector(a, b) assert eq(elementAt(s, 0), a), \"vector\""),
  ("tupleValue", "let s := tuple(a, q) assert eq(elementAt(s, 0), a), \"tuple\""),
  ("sliceValue", "let s := slice(vector(a, b), 0, 1) assert eq(elementAt(s, 0), a), \"slice\""),
  ("twoCast", "output r : Amount := cast(Amount, w) output other : UInt 8 := q"),
  ("twoValues", "output r : Amount := a output other : Amount := add(a, b)"),
  ("answer", "let s := witness preserve(cast(Amount, w)) assert eq(s, cast(Amount, w)), \"answer\""),
  ("witnessArg", "let s := witness preserve(a) output r : Amount := disclose(s)"),
  ("defaultValue", "assert eq(a, default(Amount)), \"default\""),
  ("privateRead", "read private Wallet.balance as z let s := add(z, cast(Amount, 1)) stage Wallet.balance := s"),
  ("shadowUInt", "let s := map([vector(q)], fun a => ite(c, let y := a in y, a))"),
  ("shadowBool", "let s := map([vector(c)], fun a => ite(c, let y := a in y, a))"),
  ("mapCapture", "let s := map([vector(q)], fun x => eq(a, cast(Amount, x)))"),
  ("foldCapture", "let s := fold(true, [vector(q)], fun acc x => eq(a, cast(Amount, x)))"),
  ("loopCapture", "for x in vector(q) do assert eq(a, cast(Amount, x)), \"loop\" end"),
  ("rangeCapture", "for i in 0 ..< 2 do let v := witness preserve(a) end"),
  ("result", "output r : Amount := add(a, cast(Amount, w))")]

run_cmd do
  for (family, classified) in [
      (``Surface.SequenceKind, ["tuple", "vector", "packed"]),
      (``Surface.Aggregate, ["branch", "either", "present", "absentScalar", "absentNamed",
        "absentPayload", "defaultScalar", "defaultPayload", "record", "sequence", "payloadVector",
        "slice", "field", "element", "enumTag", "enumMember", "enumCast", "enumDecode", "codec"]),
      (``Surface.Control, ["name", "binding", "block", "map", "fold", "assertThen", "assertUnit",
        "disclose", "copyValue", "assumeFreshOpening", "tupleAt", "call", "witness", "commitment",
        "publicAddress"])] do
    let some (.inductInfo info) := (← getEnv).find? family | throwError "missing {family}"
    unless info.ctors.map (·.getString!) == classified do
      throwError "check named UInt cases for {family}: {info.ctors}"
  for (tag, body) in forms do
    let inputs := if ["answer", "privateRead"].contains tag then "public w : UInt 16"
      else if tag == "ledgerValue" then "private a : Amount"
      else "public a : Amount public b : Amount public w : UInt 16 public q : UInt 8 public c : Bool"
    let codec := if tag == "recordField" then " using boxWire" else ""
    for (suffix, linked) in [("Plain", ""), ("Named", " with keepAmount"), ("Raw", " with keepRaw")] do
      let text := s!"noctium_witness_circuit {tag}{suffix}{codec}{linked} where {inputs} {body} end"
      let .ok command := Parser.runParserCategory (← getEnv) `command text
        | throwError "cannot parse {text}"
      logInfo m!"{tag}{suffix}"
      try
        elabCommand command
        if tag == "ledgerValue" then
          let ledger := s!"noctium_contract Ledger{suffix} where list amounts : Amount entry append uses {tag}{suffix} arguments [a] where pushFront amounts := observed head amounts as first return result : Amount := first end end"
          let .ok contract := Parser.runParserCategory (← getEnv) `command ledger
            | throwError "cannot parse {ledger}"
          elabCommand contract
      catch error =>
        logError m!"{tag}{suffix}: {error.toMessageData}"

noctium_circuit nestedCast where
  public q : UInt 8
  assert eq(add(cast(UInt 8, cast(Amount, q)), 1), 2), "nested"
end

/-- error: conditional branches require the same nominal UInt type (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit conditionalMix with keepAmount where
  public a : Amount
  public p : Price
  output r : Amount := if true then a else p
end

/-- error: select branches require the same nominal UInt type (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit selectMix where
  public a : Amount
  public p : Price
  output r : Amount := select(true, a, p)
end

/-- error: iteration requires matching nominal UInt elements (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit mixedIndex with keepRaw where
  public a : Amount
  public p : Price
  public q : UInt 8
  let s := elementAt(vector(a, p), q)
end

/-- error: iteration requires matching nominal UInt elements (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit mixedMap where
  public a : Amount
  public p : Price
  let s := map([vector(a, p)], fun x => x)
end

/-- error: fold requires matching nominal UInt state (Amount and Price) -/
#guard_msgs in
noctium_witness_circuit mixedFold with keepAmount where
  public a : Amount
  public p : Price
  let s := fold(a, [vector(p)], fun acc x => x)
end
