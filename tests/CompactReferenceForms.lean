import Noctium.Frontend

/-! The Noctium side of the Compact programs numeric-literals, value-limits, jubjub-scalar-bytes
and constructor-refusals in tests/compact. -/

open Noctium
open scoped Noctium

noctium_circuit numericLiterals where
  output lower : Native := disclose(cast(Native, 0x8f0a))
  output upper : Native := disclose(cast(Native, 0X8F0A))
  output octal : Native := disclose(cast(Native, 0o5073))
  output binary : Native := disclose(cast(Native, 0b1101001))
  output padded : Bytes 5 := disclose(bytes(5, "abc"))
  output empty : Bytes 2 := disclose(bytes(2, ""))
end

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

#guard match numericLiterals.run context [] with
  | .ok values => values.map Prod.snd ==
      [.native 36618, .native 36618, .native 2619, .native 105,
        .bytes 5 [97, 98, 99, 0, 0], .bytes 2 [0, 0]]
  | .error _ => Bool.false

noctium_circuit reducedScalar where
  public encoded : Bytes 32
  output reduced : Bytes 32 := toBytes32(reduceBytes(JubjubScalar, encoded))
end

private def littleEndian (value : Nat) : List Nat :=
  (List.range 32).map fun index => value / (256 ^ index) % 256

#guard [0, 7, Jubjub.scalarOrder - 1, Jubjub.scalarOrder, Jubjub.scalarOrder + 7, 2 ^ 256 - 1].all
  fun value => match reducedScalar.run context [("encoded", .bytes 32 (littleEndian value))] with
    | .ok [("reduced", reduced)] =>
      reduced == .bytes 32 (littleEndian (value % Jubjub.scalarOrder))
    | _ => Bool.false

noctium_witness stepAllowed(x : UInt 8) : Bool

/-- helper resource limit exceeded: expanded source nodes -/
#guard_msgs (substring := true) in
noctium_witness_circuit compactSizedLoop where
  public x : UInt 8
  for i in 0 ..< 4096 do
    let ok : Bool := witness stepAllowed(x)
    assert ok, "ok must hold"
  end
  output same : UInt 8 := x
end

private def contractWith (body : String) : String :=
  "noctium_contract Deployment where
  cell amount : UInt 8
  counter count
  set members : UInt 8
  map amounts : UInt 8 => UInt 8
  " ++ body ++ "
  end
end"

private def constructorWith (step : String) : String :=
  contractWith ("constructor(a : UInt 8) where
    initialize amount := a
    " ++ step)

private def entryWith (step : String) : String :=
  contractWith ("entry change uses inputs where
    write amount := a
    " ++ step)

private def refusedByBoth : List String := [
  "emitEvent(Paused)", "claimContractCall(target, commitment, claimed)", "readSelf as own", "checkpoint",
  "mintUnshielded(domain, a)", "blockTimeBefore(5) as early"]

private def acceptedByBoth : List String := [
  "decrement count by a", "remove members[a]", "remove amounts[a]", "member members[a] as present",
  "read amounts[a] as stored", "read amount as stored", "assert eq(a, 5), \"expected five\"", "reset members"]

open Lean Elab Command in
run_cmd do
  let environment ← getEnv
  let parses := fun source => (Parser.runParserCategory environment `command source).isOk
  for step in ["", "increment count by a", "readCaller as (present, kind, low, high)"] do
    unless parses (constructorWith step) do throwError "refused in a constructor: {step}"
  for step in acceptedByBoth do
    unless parses (entryWith step) && parses (constructorWith step) do throwError "refused shared step: {step}"
  for step in refusedByBoth do
    unless parses (entryWith step) do throwError "refused in an entry: {step}"
    if parses (constructorWith step) then throwError "accepted in a constructor: {step}"
