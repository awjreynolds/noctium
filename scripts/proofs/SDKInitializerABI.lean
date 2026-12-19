import proofs.SDKInitializerABI

open Lean Noctium Noctium.SDKInitializerABI Noctium.Verification

private def constructorWire (value : Json) : Json :=
  Json.mkObj [("seedValue", value)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected ConstructorPreflight.inspect.impact.json")
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  unless SDKInitializerRelation.checked raw do
    throw (IO.userError "unexpected constructor Impact plan")
  let malformed := [Json.null, Json.arr #[], Json.mkObj [],
    Json.mkObj [("initialAmount", toJson "19")]] ++
    ([Json.null, toJson Bool.true, toJson (19 : Nat), Json.arr #[], Json.mkObj []] ++
      (["", "-1", "+1", "01", " 19", "19 ", "19.0", "1e1", "0xff", "65536", "999999999999999999999999"]
        |>.map toJson)).map constructorWire
  for wire in malformed do
    unless (decode wire).isNone && (initializeProjected raw wire).isNone do
      throw (IO.userError "accepted malformed constructor wire")
  let extra := Json.mkObj [("seedValue", toJson "19"), ("spent", toJson Bool.true)]
  unless decode extra == some 19 &&
      SDKInitializerRelation.readSeed "seedValue" [("seedValue", toJson "19"), ("spent", toJson Bool.true)] == none do
    throw (IO.userError "incorrect generated or native constructor field projection")
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  for h : n in [:65536] do
    let seed : Fin 65536 := ⟨n, h.upper⟩
    let wire := encode seed
    unless decode wire == some seed do
      throw (IO.userError s!"constructor roundtrip disagrees at {n}")
    let expected : NativeState.Machine := ⟨[.vector [
      .cell (NativeState.field (NativeRelation.scalar n)), .cell (NativeState.field (NativeRelation.scalar 0))]], []⟩
    unless decide (initializeProjected raw wire = some expected) do
      throw (IO.userError s!"constructor slots disagree at {n}")
    let .ok state := SDKInitializerVerification.evaluate ctx n
      | throw (IO.userError s!"source rejected constructor seed {n}")
    unless state.cells.lookup "initialAmount" == some (.uint 65535 n) &&
        state.cells.lookup "spent" == some (.bool Bool.false) do
      throw (IO.userError s!"source constructor cells disagree at {n}")
    IO.println wire.compress
