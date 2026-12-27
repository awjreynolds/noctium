import Noctium.Frontend

/-! A circuit output keeps the address type of its value, however the circuit computed it. A
ContractAddress must not pass as a user recipient. An output with no single address type is
refused as a recipient. -/

open scoped Noctium
open Noctium

private def addressCodec (id : String) : Helpers.Wire.Codec := {
  payload := .structure id
  frameBytes := 32
  composites := {structures := [{id, fields := [{name := "bytes", type := .bytes 32}]}]}
}

private def contractAddressWire := addressCodec "Noctium.Midnight.ContractAddress"
private def userAddressWire := addressCodec "Noctium.Midnight.UserAddress"

noctium_witness_circuit groupedOutputs using contractAddressWire where
  public color : Bytes32
  private target : Payload contractAddressWire
  let encoded := encode(contractAddressWire, target)
  output bound : Bytes32 := disclose(encoded)
  output flag : Bool := true
end

set_option hygiene false in
/-- A circuit whose one output has this value. -/
local macro "address_output " name:ident " := " value:nlexpr : command => `(
  noctium_witness_circuit $name using contractAddressWire, userAddressWire where
    public color : Bytes32
    public pick : Bool
    private target : Payload contractAddressWire
    let encoded := encode(contractAddressWire, target)
    let again := encoded
    output recipient : Bytes32 := disclose($value)
  end)

address_output bound := again
address_output chosen := select(pick, encoded, again)
address_output lazy := if pick then encoded else again
address_output converted := encode(userAddressWire, decode(userAddressWire, encoded))
address_output mixed := if pick then encoded else color
address_output repacked := let pair := tuple(encoded, color) in packBytes(..elementAt(pair, 0))
address_output unwrapped := packBytes(..field(some(encoded), value))
address_output split := packBytes(..slice(encoded, 0, 20), ..slice(encoded, 20, 32))
address_output indexed := let both := vector(encoded, again) in packBytes(..elementAt(both, 1))
address_output serialized := sliceBytes(serialize(encoded, 34), 2, 34)
address_output deserialized := deserialize(Bytes32, serialize(encoded, 34))
address_output framed := deserialize(Bytes32, serialize(encoded, 42))
address_output padded := deserialize(Bytes32, serialize(sliceBytes(encoded, 0, 31), 34))
address_output version := sliceBytes(serialize(encoded, 34), 0, 32)
address_output reducedShort := packBytes(cast(UInt 8, reduceBytes(Native,
  concatBytes(sliceBytes(encoded, 0, 1), sliceBytes(color, 0, 30)))), ..slice(encoded, 1, 32))
address_output reduced := packBytes(cast(UInt 8, reduceBytes(Native,
  concatBytes(sliceBytes(encoded, 0, 1), sliceBytes(color, 0, 31)))), ..slice(encoded, 1, 32))
address_output truthValue := packBytes(cast(UInt 8, cast(Bool, byteAt(encoded, 0))),
  ..slice(encoded, 1, 32))
address_output nativeBytes := packBytes(..slice(toBytes32(cast(Native, byteAt(encoded, 0))), 0, 1),
  ..slice(encoded, 1, 32))
address_output either := let both := vector(encoded, color) in
  packBytes(..elementAt(both, if pick then 0 else 1))
address_output partly := packBytes(..slice(encoded, 0, 20), ..slice(color, 20, 32))
address_output swapped := packBytes(..slice(encoded, 16, 32), ..slice(encoded, 0, 16))
address_output neighbour := let pair := tuple(encoded, color) in packBytes(..elementAt(pair, 1))
address_output hashed := persistentHash32(encoded)

set_option hygiene false in
local macro "unpacked_output " name:ident " := " value:nlexpr : command => do
  let bytes ← (Array.range 32).mapM fun index => do
    let index := Lean.Syntax.mkNumLit (toString index)
    `(noctium_tuple_item| deserialize(UInt 8, serialize(byteAt($value, $index), 4)))
  `(address_output $name := packBytes($bytes,*))

unpacked_output unpacked := encoded
unpacked_output unpackedColor := color

set_option hygiene false in
/-- A contract that spends to one output of a circuit. -/
local macro "spend_to " circuit:ident recipient:ident isContract:nlexpr : command => do
  let recipient ← `(nlexpr| $recipient:ident)
  let contract := Lean.mkIdent (circuit.getId ++ recipient.raw[0].getId ++ `Spend)
  `(noctium_contract $contract where
    cell total : Native
    entry spend uses $circuit where
      claimUnshieldedCoinSpend(color, 5, true, $isContract, $recipient)
    end
  end)

spend_to groupedOutputs bound true
spend_to bound recipient true
spend_to chosen recipient true
spend_to lazy recipient true
spend_to converted recipient false
spend_to hashed recipient false
spend_to repacked recipient true
spend_to serialized recipient true
spend_to deserialized recipient true
spend_to framed recipient true
spend_to padded recipient false
spend_to unpacked recipient true
spend_to reducedShort recipient true
spend_to nativeBytes recipient true
spend_to truthValue recipient false
spend_to unpackedColor recipient false
spend_to version recipient false
spend_to partly recipient false
spend_to swapped recipient false
spend_to neighbour recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to groupedOutputs bound false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to bound recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to chosen recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to lazy recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to repacked recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to unwrapped recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to serialized recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to deserialized recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to framed recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to unpacked recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to split recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to indexed recipient false

/-- error: claimUnshieldedCoinSpend tag must be false for UserAddress -/
#guard_msgs in spend_to converted recipient true

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_to mixed recipient false

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_to either recipient false

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_to reduced recipient true

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_to reduced recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to reducedShort recipient false

/-- error: claimUnshieldedCoinSpend tag must be true for ContractAddress -/
#guard_msgs in spend_to nativeBytes recipient false

/-! An ordinary circuit output keeps the type of the burn key. -/

noctium_circuit ordinaryOutputs where
  public color : Bytes32
  public pick : Bool
  let key : Bytes32 := shieldedBurnKey()
  output burnKey : Bytes32 := key
  output mixed : Bytes32 := select(pick, key, color)
  output plain : Bytes32 := select(pick, color, color)
  let first : Bytes 16 := sliceBytes(key, 0, 16)
  output rejoined : Bytes32 := concatBytes(first, sliceBytes(key, 16, 32))
  output twice : Bytes32 := concatBytes(first, first)
  output partly : Bytes32 := concatBytes(sliceBytes(color, 0, 16), sliceBytes(key, 16, 32))
end

spend_to ordinaryOutputs plain false
spend_to ordinaryOutputs twice false
spend_to ordinaryOutputs partly false

/-- error: claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient -/
#guard_msgs in spend_to ordinaryOutputs burnKey false

/-- error: claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient -/
#guard_msgs in spend_to ordinaryOutputs rejoined false

/-- error: claimUnshieldedCoinSpend cannot determine one address type for this value -/
#guard_msgs in spend_to ordinaryOutputs mixed false

/-! The remaining program forms, without a source spelling for a scalar Bytes32 result. -/

private def bytes32 : Helpers.ResultType := .scalar (.bytes 32)
private def address : Types.CompositeType := .structure "Noctium.Midnight.ContractAddress"

/-- A program that returns the value of this body. `target` is a ContractAddress input. -/
private def programOf (body : List Helpers.Statement) : Except String Helpers.Program :=
  Helpers.Wire.attach {
    declarations := [{
      id := ⟨0, 0⟩, name := "main", result := bytes32, body
      parameters := [⟨"target", .native⟩, ⟨"plain", .bytes 32⟩, ⟨"pick", .bool⟩]
      compositeParameters := [("target", address)]
    }, {
      id := ⟨0, 9⟩, name := "same", parameters := [⟨"value", .bytes 32⟩], result := bytes32
      body := [.return (some (.ref "value"))]
    }, {
      id := ⟨0, 8⟩, name := "first", result := bytes32
      parameters := [⟨"left", .bytes 32⟩, ⟨"right", .bytes 32⟩]
      body := [.branch (.bool _root_.Bool.true) [.return (some (.ref "left"))]
        [.return (some (.ref "right"))]]
    }]
    exports := [{
      name := "main", target := ⟨0, 0⟩
      inputs := [⟨"plain", .bytes 32, .public, {}⟩, ⟨"pick", .bool, .public, {}⟩]
      compositeInputs := [{name := "target", type := address, visibility := .public}]
    }]
  } [contractAddressWire]

private def returns (value : Helpers.Term) (role : Option Bytes32Role)
    (before : List Helpers.Statement := []) : _root_.Bool :=
  match programOf (before ++ [.return (some value)]) with
  | .ok program =>
    (((LeafTrace.ofOutputs program "main" ["r"]).lookup "r").map (·.role)).filter (· != .raw) == role
  | .error _ => _root_.Bool.false

private def evaluation : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "not used here"
}

/-- An address whose byte `index` is `first + index` modulo 256, and inputs that hold it. Each byte
of the other Bytes32 inputs is `other`. -/
private def addressInputs (circuit : Circuit) (other first : Nat) : List Nat × EvalEnv :=
  let address := (List.range 32).map fun index => (first + index) % 256
  let (bytes, others) := circuit.inputs.partition (·.ty == .native)
  (address, (bytes.zip address).map (fun (input, byte) => (input.name, .native byte)) ++
    others.map fun input => (input.name,
      if input.ty == .bool then .bool _root_.Bool.true else .bytes 32 (List.replicate 32 other)))

/-- The circuit returns the address unchanged. Each byte takes each of the 256 values. -/
private def returnsAddress (circuit : Circuit) (other : Nat := 9) : _root_.Bool :=
  let (address, inputs) := addressInputs circuit other 0
  let accepted := match circuit.run evaluation inputs with
    | .ok [(_, .bytes 32 bytes)] => bytes == address
    | _ => _root_.Bool.false
  accepted && match circuit.outputs with
    | [{ty := .bytes 32, value, ..}] => (List.range 256).all fun first =>
      let (address, inputs) := addressInputs circuit other first
      match value.eval evaluation inputs with
      | .ok bytes => bytes == address
      | .error _ => _root_.Bool.false
    | _ => _root_.Bool.false

/-- The value has the type ContractAddress and is the unchanged address. -/
private def keepsAddress (value : Helpers.Term) (before : List Helpers.Statement := []) :
    _root_.Bool :=
  returns value (some (.nominal .contractAddress)) before &&
    match programOf (before ++ [.return (some value)]) >>= fun program =>
      (Helpers.compile program "main").mapError (·.message) with
    | .ok circuit => returnsAddress circuit
    | .error _ => _root_.Bool.false

private def encoded : Helpers.Term := .call (Helpers.Wire.codecName 0 ++ "Encode") [.ref "target"]
private def isUndetermined : Option Bytes32Role := some .undetermined

private def octets (value : Helpers.Term) : List Helpers.Term :=
  (List.range 32).map fun index => .cast .native (.bytesAt value index)

private def octet (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  .bytes (.encode (.uint 255) 1) [.cast (.uint 255) (.project value (.byteIndex index))]

/-- The Bytes32 value of 32 separate bytes. -/
private def packed (value : Helpers.Term) : Helpers.Term :=
  (List.range 31).foldl (init := octet value 0) fun joined index =>
    .bytes (.concatBytes (index + 1) 1) [joined, octet value (index + 1)]

private def rebuilt (value : Helpers.Term) (octetOf : Helpers.Term → Nat → Helpers.Term) :
    Helpers.Term :=
  .project (.composite address ((List.range 32).map fun index =>
    .cast .native (.cast (.uint 255) (octetOf value index)))) (.field "bytes")

/-- As `keepsAddress`, for a value of 32 separate bytes. `address` is the encoded address. -/
private def keepsBytes (value : Helpers.Term) : _root_.Bool :=
  keepsAddress (packed (.ref "unpacked"))
    [.bind "address" bytes32 encoded, .bind "unpacked" (.composite (.bytes 32)) value]

/-- A number of byte `index` and the next one. The last byte has no next one and is read alone. -/
private def readTwo (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  if index == 31 then .bytesAt value index
  else .bytes (.fromBytes (.uint 65535) 2) [.bytes (.sliceBytes 32 index (index + 2)) [value]]

private def readTruth (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  .cast (.uint 255) (.cast .bool (.bytesAt value index))

private def readNominalUInt (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  .cast (.uint 255) (.castNominalUInt ⟨"Octet", 255⟩ (.bytesAt value index))

private def readNominalField (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  .cast (.uint 255) (.castNominalField "Octet" (.cast .native (.bytesAt value index)))

private def readWith (operation : Helpers.BytesOp) (length : Nat) (value : Helpers.Term)
    (index : Nat) : Helpers.Term :=
  .bytes operation [.bytes (.encode (.uint 255) length) [.bytesAt value index]]

private def readForeign (value : Helpers.Term) (index : Nat) : Helpers.Term :=
  let field := Foreign.Kind.base .secp256k1
  let number := readWith (.decode (.foreign field) 32) 32 value index
  let bytes := .bytes (.foreignToBytes field) [number]
  .bytes (.fromBytes (.uint 255) 1) [.bytes (.sliceBytes 32 0 1) [bytes]]

#guard [bound, chosen, lazy, converted, repacked, unwrapped, split, indexed, serialized,
  deserialized, framed, unpacked, nativeBytes].all returnsAddress
#guard returnsAddress reducedShort (other := 0)
#guard
  let (address, inputs) := addressInputs truthValue 9 7
  match truthValue.run evaluation inputs with
  | .ok [(_, .bytes 32 bytes)] => address.head? == some 7 && bytes == 1 :: address.tail
  | _ => _root_.Bool.false
#guard keepsAddress encoded
#guard keepsAddress (.call "same" [encoded])
#guard returns (.call "same" [.ref "plain"]) none
#guard keepsAddress (.select (.ref "pick") encoded encoded)
#guard keepsAddress (.ite (.ref "pick") encoded encoded)
#guard keepsAddress (.disclose {} (.at {} encoded))
#guard keepsAddress (.call "first" [encoded, encoded])
#guard returns (.call "first" [encoded, .ref "plain"]) isUndetermined
#guard returns (.call "missing" [.ref "plain"]) isUndetermined
#guard returns (.ref "missing") isUndetermined
#guard keepsBytes (.project (.composite address (octets (.ref "address"))) (.field "bytes"))
#guard returns (.project (.ref "target") (.field "bytes")) none
#guard keepsBytes (rebuilt (.ref "address") (readWith (.decode (.uint 255) 4) 4))
#guard keepsBytes (rebuilt (.ref "address") (readWith (.fromBytes (.uint 255) 4) 4))
#guard keepsBytes (rebuilt (.ref "address") (readWith (.reduceBytes .native 1) 1))
#guard keepsBytes (rebuilt (.ref "address") (readWith (.fromBytes (.uint 65535) 4) 4))
#guard keepsBytes (rebuilt (.ref "address") (readWith (.reduceBytes .native 31) 31))
#guard keepsBytes (rebuilt (.ref "address") (readWith (.fromBytes (.uint 255) 32) 32))
#guard returns (rebuilt encoded (readWith .degradeToNative 32)) isUndetermined
#guard returns (rebuilt encoded readForeign) isUndetermined
#guard returns (rebuilt encoded (readWith (.reduceBytes .native 32) 32)) isUndetermined
#guard returns (rebuilt encoded (readWith (.decode .jubjubScalar 32) 32)) isUndetermined
#guard returns (rebuilt (.ref "plain") (readWith (.decode (.uint 255) 4) 4)) none
#guard returns (rebuilt (.ref "plain") (readWith (.reduceBytes .native 32) 32)) none
#guard returns (rebuilt encoded readTwo) isUndetermined
#guard returns (rebuilt encoded readTruth) none
#guard keepsBytes (rebuilt (.ref "address") readNominalUInt)
#guard keepsBytes (rebuilt (.ref "address") readNominalField)
#guard keepsBytes (.index (.composite (.vector 2 (.bytes 32))
  (octets (.ref "address") ++ octets (.ref "address"))) (.uint 1 0))
#guard returns (.index (.composite (.vector 2 (.bytes 32))
  (octets encoded ++ octets (.ref "plain"))) (.uint 1 0)) isUndetermined
#guard returns (.bytes (.reverseBytes 32) [encoded]) none
#guard keepsAddress (.bytes (.reverseBytes 32) [.bytes .reverseBytes32 [encoded]])
#guard returns (.bytes .persistentHash32 [encoded]) none
#guard keepsAddress (.bytes (.encode (.bytes 32) 32) [encoded])
#guard keepsAddress (.bytes (.decode (.bytes 32) 32) [encoded])
#guard keepsAddress (.bytes (.decode (.bytes 32) 40) [.bytes (.encode (.bytes 32) 40) [encoded]])
#guard returns (.bytes (.encode (.bytes 31) 32) [.bytes (.sliceBytes 32 0 31) [encoded]]) none
#guard returns (.bytes (.encode (.bytes 32) 32) [.ref "missing"]) isUndetermined
#guard keepsAddress (.bytes (.sliceBytes 34 2 34) [.bytes (.serialize (.bytes 32) 34) [encoded]])
#guard returns (.bytes (.sliceBytes 34 0 32) [.bytes (.serialize (.bytes 32) 34) [encoded]]) none
#guard keepsAddress
  (.bytes (.deserialize (.bytes 32) 42) [.bytes (.serialize (.bytes 32) 42) [encoded]])
#guard returns (.bytes (.decode (.bytes 32) 34) [.bytes (.serialize (.bytes 32) 34) [encoded]]) none
#guard returns
  (.bytes (.deserialize (.bytes 32) 34) [.bytes (.serialize (.bytes 32) 34) [.ref "missing"]])
  isUndetermined
-- A later binding hides an earlier one, and a binding inside a branch ends with it.
#guard returns (.ref "value") none
  [.bind "value" bytes32 encoded, .bind "value" bytes32 (.ref "plain")]
#guard keepsAddress (.ref "value")
  [.bind "value" bytes32 encoded,
    .branch (.ref "pick") [.bind "value" bytes32 (.ref "plain")] []]

#guard match programOf [.bind "recipient" bytes32 encoded, .bind "raw" bytes32 (.ref "plain"),
    .return (some encoded)] with
  | .ok program =>
    (LeafTrace.ofOutputs program "main" ["destination", "payload"]
      [{name := "destination", binding? := some "recipient"},
        {name := "payload", binding? := some "raw"}]).map (fun (name, trace) => (name, trace.role)) ==
          [("destination", .nominal .contractAddress)]
  | .error _ => Bool.false
