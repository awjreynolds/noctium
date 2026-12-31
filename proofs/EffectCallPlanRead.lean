import Noctium.Compiler
import proofs.EffectCallDecides

/-! Read the plan file of one call. Each operand of the file is read back as a typed expression,
and each entry as one operation of the compiler. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.NativeRelationJson
open OpenZeppelinPort.ConfidentialTokenNative
open Lean (Json)

abbrev Types := List (String × Ty)

def typed (ty : Ty) (e : Sigma Expr) : Except String (Expr ty) :=
  if same : e.1 = ty then .ok (same ▸ e.2) else .error "wrong operand type"

def unsigned (e : Sigma Expr) : Except String ((maximum : Nat) × Expr (.uint maximum)) :=
  match e with
  | ⟨.uint maximum, e⟩ => .ok ⟨maximum, e⟩
  | _ => .error "expected an unsigned operand"

def decimal (text : String) : Except String Nat :=
  match ImpactDecimal.parseCanonical text with
  | some n => .ok n
  | none => .error "noncanonical decimal"

def typeNamed (name : String) : Except String Ty :=
  if name = "Bytes<32>" then .ok (.bytes 32) else
    match ImpactScalarType.parseScalarTypeName name with
    | some ty => .ok ty
    | none => .error "unsupported type"

def pair (here : Json → Except String (Sigma Expr)) (raw : Json) :
    Except String (Sigma Expr × Sigma Expr) := do
  exactFields raw ["tag", "left", "right"]
  return (← here (← raw.getObjVal? "left"), ← here (← raw.getObjVal? "right"))

/-- Read the bindings in order. Each one is in scope for the next. -/
def bindings (operand : Types → Json → Except String (Sigma Expr)) (types : Types) (body : Json) :
    List (String × Json) → Except String (Sigma Expr)
  | [] => operand types body
  | (name, raw) :: rest => do
    let value ← operand types raw
    let inner ← bindings operand ((name, value.1) :: types) body rest
    return ⟨inner.1, .letE name value.2 inner.2⟩

def readExpr (common : List (String × Json) := []) :
    Nat → Types → Json → Except String (Sigma Expr)
  | 0, _, _ => throw "operand is nested too deeply"
  | fuel + 1, types, raw => do
    let here := readExpr common fuel types
    match ← stringField raw "tag" with
    | "sharedLets" =>
      exactFields raw ["tag", "body"]
      bindings (readExpr common fuel) types (← raw.getObjVal? "body") common
    | "bytes32Literal" =>
      exactFields raw ["tag", "values"]
      return ⟨_, .bytes32Literal (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
    | "bytesLiteral" =>
      exactFields raw ["tag", "length", "values"]
      let length ← naturalField raw "length"
      return ⟨.bytes length, .bytesLiteral length
        (← (← arrayField raw "values").toList.mapM Json.getNat?)⟩
    | "toBytes32" =>
      exactFields raw ["tag", "value"]
      return ⟨_, .toBytes32 (← typed .native (← here (← raw.getObjVal? "value")))⟩
    | "sliceBytes" =>
      exactFields raw ["tag", "length", "value", "start", "end"]
      let length ← naturalField raw "length"
      let start ← naturalField raw "start"
      let stop ← naturalField raw "end"
      ensure (start ≤ stop && stop ≤ length) "invalid byte slice"
      let value ← typed (.bytes length) (← here (← raw.getObjVal? "value"))
      return ⟨_, .sliceBytes value start stop⟩
    | "concatBytes" =>
      exactFields raw ["tag", "leftLength", "rightLength", "left", "right"]
      let left ← typed (.bytes (← naturalField raw "leftLength")) (← here (← raw.getObjVal? "left"))
      let right ← typed (.bytes (← naturalField raw "rightLength")) (← here (← raw.getObjVal? "right"))
      return ⟨_, .concatBytes left right⟩
    | "bytesField" =>
      exactFields raw ["tag", "index", "value"]
      return ⟨_, .bytesField (← typed (.bytes 32) (← here (← raw.getObjVal? "value")))
        (← naturalField raw "index")⟩
    | "boolAnd" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolAnd (← typed .bool a) (← typed .bool b)⟩
    | "boolOr" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolOr (← typed .bool a) (← typed .bool b)⟩
    | "boolXor" =>
      let (a, b) ← pair here raw
      return ⟨_, .boolXor (← typed .bool a) (← typed .bool b)⟩
    | "persistentHash32" =>
      exactFields raw ["tag", "value"]
      return ⟨_, .persistentHash32 (← typed (.bytes 32) (← here (← raw.getObjVal? "value")))⟩
    | "persistentHashVector32" =>
      exactFields raw ["tag", "values"]
      let values ← (← arrayField raw "values").toList.mapM fun v => do
        typed (.bytes 32) (← here v)
      return ⟨_, .persistentHashVector32 values⟩
    | _ => match ← ImpactExpressionNode.decode raw with
      | .native text => return ⟨_, .native (← decimal text)⟩
      | .bool b => return ⟨_, .bool b⟩
      | .uint maximum text => return ⟨_, .uint (← decimal maximum) (← decimal text)⟩
      | .reference name => match types.lookup name with
        | some ty => return ⟨ty, .ref name⟩
        | none => throw "operand names an undeclared value"
      | .binary .eq left right =>
        let a ← here left
        return ⟨_, .eq a.2 (← typed a.1 (← here right))⟩
      | .binary .less left right =>
        return ⟨_, .ult (← unsigned (← here left)).2 (← unsigned (← here right)).2⟩
      | .binary .add left right =>
        return ⟨_, .add (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .binary .mul left right =>
        return ⟨_, .mul (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .binary .sub left right =>
        return ⟨_, .sub (← typed .native (← here left)) (← typed .native (← here right))⟩
      | .unsigned .add maximum left right =>
        let a ← unsigned (← here left)
        let b ← unsigned (← here right)
        ensure ((← decimal maximum) = a.1 + b.1) "wrong bound of a sum"
        return ⟨_, .uadd a.2 b.2⟩
      | .unsigned .sub maximum left right =>
        let a ← unsigned (← here left)
        ensure ((← decimal maximum) = a.1) "wrong bound of a difference"
        return ⟨_, .usub a.2 (← unsigned (← here right)).2⟩
      | .unsigned .mul maximum left right =>
        let a ← unsigned (← here left)
        let b ← unsigned (← here right)
        ensure ((← decimal maximum) = a.1 * b.1) "wrong bound of a product"
        return ⟨_, .umul a.2 b.2⟩
      | .cast target value => return ⟨_, .cast (← typeNamed target) (← here value).2⟩
      | .bind rows body => bindings (readExpr common fuel) types body rows
      | .assertThen condition body =>
        return ⟨_, .assertE (← typed .bool (← here condition)) (← here body).2⟩
      | .select condition yes no =>
        let a ← here yes
        return ⟨_, .select (← typed .bool (← here condition)) a.2 (← typed a.1 (← here no))⟩
      | .poseidon2 domain left right =>
        return ⟨_, .poseidon2 (← decimal domain) (← typed .native (← here left))
          (← typed .native (← here right))⟩

structure Item where
  guard : Option (Expr .bool)
  op : Backend.Impact.Op

def small (raw : Json) (name : String) (limit : Nat) : Except String Nat := do
  let n ← naturalField raw name
  ensure (n < limit) "operand exceeds its width"
  return n

def readAligned (types : Types) (raw : Json) : Except String Backend.Impact.Aligned := do
  let e ← readExpr [] fuel types (← raw.getObjVal? "expression")
  match ← stringField raw "alignment" with
  | "field" => return .field (← typed .native e)
  | "bit" => return .bitExpr (← typed .bool e)
  | "bytes32" => return .bytes32 (← typed (.bytes 32) e)
  | "u64" => return .counter (← typed _ e)
  | text => match ImpactWireDecoder.byteAlignmentWidth text with
    | some width => return .sized width (← typed .native e)
    | none => throw "unsupported alignment"

def readKey (types : Types) (raw : Json) : Except String Backend.Impact.Aligned := do
  exactFields raw ["alignment", "expression"]
  readAligned types raw

def readKeys (types : Types) (raw : Json) : Except String (List Backend.Impact.Aligned) := do
  (← arrayField raw "keys").toList.mapM (readKey types)

/-- An amount is a number, or an operand of 32 bits. -/
def readAmount (types : Types) (raw : Json) : Except String (Expr (.uint (2 ^ 32 - 1))) := do
  let amount ← raw.getObjVal? "amount"
  match amount.getNat? with
  | .ok n =>
    ensure (n < 2 ^ 32) "amount exceeds 32 bits"
    return .uint _ n
  | .error _ => typed _ (← readExpr [] fuel types amount)

def readCount (types : Types) (raw : Json) (name : String) :
    Except String (Expr (.uint (2 ^ 64 - 1))) := do
  typed _ (← readExpr [] fuel types (← raw.getObjVal? name))

def eventKinds : List EventKind :=
  [.shieldedSpend, .shieldedReceive, .shieldedMint, .shieldedBurn, .unshieldedSpend,
    .unshieldedReceive, .unshieldedMint, .unshieldedBurn, .paused, .unpaused, .misc]

def readBare (types : Types) (raw : Json) : Except String Backend.Impact.Op := do
  match ← stringField raw "op" with
  | "dup" => exactFields raw ["op"]; return .dup
  | "new" => exactFields raw ["op"]; return .newMap
  | "member" => exactFields raw ["op"]; return .member
  | "blockTimeCompare" =>
    exactFields raw ["op", "destination", "before", "deadline"]
    return .blockTimeCompare (← stringField raw "destination")
      (← raw.getObjValAs? _root_.Bool "before") (← readCount types raw "deadline")
  | "insert" => exactFields raw ["op", "n"]; return .insert (← small raw "n" 16)
  | "index" => match raw.getObjVal? "key" with
    | .ok key =>
      exactFields raw ["op", "slot", "pushPath", "key"]
      ensure (!(← raw.getObjValAs? _root_.Bool "pushPath")) "a keyed index leaves no path"
      return .mapIndex (← small raw "slot" 256) (← readKey types key)
    | .error _ =>
      exactFields raw ["op", "slot", "pushPath"]
      return .index (← small raw "slot" 256) (← raw.getObjValAs? _root_.Bool "pushPath")
  | "indexPath" =>
    exactFields raw ["op", "slot", "pushPath", "keys"]
    return .indexPath (← small raw "slot" 256) (← raw.getObjValAs? _root_.Bool "pushPath")
      (← readKeys types raw)
  | "push" =>
    exactFields raw ["op", "storage", "alignment", "expression"]
    return .push (← readAligned types raw) (← raw.getObjValAs? _root_.Bool "storage")
  | "popeq" =>
    exactFields raw ["op", "alignment", "expression"]
    return .popeq (← readAligned types raw)
  | "mapRemove" =>
    exactFields raw ["op", "slot", "keys"]
    return .mapRemove (← small raw "slot" 256) (← readKeys types raw)
  | "mapSize" =>
    exactFields raw ["op", "slot", "keys", "expression"]
    return .mapSize (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "expression")
  | "mapIsEmpty" =>
    exactFields raw ["op", "slot", "keys", "destination"]
    return .mapIsEmpty (← small raw "slot" 256) (← readKeys types raw)
      (← stringField raw "destination")
  | "addImmediate" =>
    exactFields raw ["op", "amount"]
    return .addImmediate (← readAmount types raw)
  | "subImmediate" =>
    exactFields raw ["op", "amount"]
    return .subImmediate (← readAmount types raw)
  | "counterLessThan" =>
    exactFields raw ["op", "slot", "keys", "threshold", "destination"]
    return .counterLessThan (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "threshold") (← stringField raw "destination")
  | "counterRaiseTo" =>
    exactFields raw ["op", "slot", "keys", "threshold"]
    return .counterBound (← small raw "slot" 256) (← readKeys types raw) .raiseTo
      (← readCount types raw "threshold")
  | "counterLowerTo" =>
    exactFields raw ["op", "slot", "keys", "threshold"]
    return .counterBound (← small raw "slot" 256) (← readKeys types raw) .lowerTo
      (← readCount types raw "threshold")
  | "listLength" =>
    exactFields raw ["op", "slot", "keys", "expression"]
    return .listLength (← small raw "slot" 256) (← readKeys types raw)
      (← readCount types raw "expression")
  | "listPopFront" =>
    exactFields raw ["op", "slot", "keys"]
    return .listPopFront (← small raw "slot" 256) (← readKeys types raw)
  | "listReset" =>
    exactFields raw ["op", "slot", "keys"]
    return .listReset (← small raw "slot" 256) (← readKeys types raw)
  | "emitEvent" =>
    exactFields raw ["op", "tag", "payload"]
    let tag ← naturalField raw "tag"
    match eventKinds.find? (·.tag = tag) with
    | some kind =>
      return .emitEvent kind (← typed _ (← readExpr [] fuel types (← raw.getObjVal? "payload")))
    | none => throw "unknown event"
  | _ => throw "unsupported operation"

def readItem (types : Types) (raw : Json) : Except String Item := do
  if (← stringField raw "op") = "guarded" then
    exactFields raw ["op", "guard", "operation"]
    return ⟨some (← typed .bool (← readExpr [] fuel types (← raw.getObjVal? "guard"))),
      ← readBare types (← raw.getObjVal? "operation")⟩
  return ⟨none, ← readBare types raw⟩

/-- A value that the host takes from the transcript when its condition holds. -/
structure Taken where
  name : String
  ty : Ty
  guard : Option (Expr .bool)

structure Returned where
  name : String
  value : Sigma Expr

/-- The parts of a plan. A host takes the declared values, evaluates the outputs of the circuit,
builds the operations and evaluates the returns. The tests and the constraints name the assertions
of the source. -/
structure HostPlan where
  reads : List Taken
  tests : List (Expr .bool)
  items : List Item
  returns : List Returned
  outputs : List Returned
  constraints : List (Expr .bool)
  file : Json

def nameAndType (raw : Json) : Except String (String × Ty) := do
  return (← stringField raw "name", ← typeNamed (← stringField raw "type"))

def optional (raw : Json) (name : String) : Option Json := (raw.getObjVal? name).toOption

/-- The two parts of a Bytes32 value in the transcript. -/
def projections (name : String) : Json :=
  let part (index : Nat) (type : String) := Json.mkObj [
    ("name", .str ("_noctium_bytes_" ++ name ++ "_" ++ toString index)), ("type", .str type)]
  .arr #[part 0 "UIntRange<256>",
    part 1 ("UIntRange<" ++ toString (2 ^ 248) ++ ">")]

/-- Read one declared value. The host needs the parts of a Bytes32 value from the ledger. A public
argument has none. -/
def readDeclared (argument : _root_.Bool) (types : Types) (raw : Json) : Except String Taken := do
  let (name, ty) ← nameAndType raw
  let parted := !argument && ty = .bytes 32
  exactFields raw (["name", "type"] ++ (if parted then ["projections"] else []) ++
    if (optional raw "guard").isSome then ["guard"] else [])
  if parted then
    ensure (sameJson 3 (← raw.getObjVal? "projections") (projections name))
      "wrong parts of a declared value"
  match optional raw "guard" with
  | none => return ⟨name, ty, none⟩
  | some guard => return ⟨name, ty, some (← typed .bool (← readExpr [] fuel types guard))⟩

def readReturned (types : Types) (raw : Json) : Except String Returned := do
  exactFields raw ["name", "type", "visibility", "expression"]
  let (name, ty) ← nameAndType raw
  ensure ((← stringField raw "visibility") = "public") "a return is public"
  return ⟨name, ⟨ty, ← typed ty (← readExpr [] fuel types (← raw.getObjVal? "expression"))⟩⟩

/-- The bindings that the outputs and the constraints share. -/
def commonBindings (circuit : Json) : Except String (List (String × Json)) := do
  match ← ImpactExpressionNode.decode (.mkObj [("tag", "lets"),
      ("bindings", ← circuit.getObjVal? "sharedBindings"), ("body", .null)]) with
  | .bind rows _ => return rows
  | _ => throw "malformed shared bindings"

def readOutput (common : List (String × Json)) (types : Types) (raw : Json) :
    Except String Returned := do
  let (name, ty) ← nameAndType raw
  let value ← bindings (readExpr common fuel) types (← raw.getObjVal? "expression") common
  return ⟨name, ⟨ty, ← typed ty value⟩⟩

def privateInputs (call : Entrypoint) : List Input :=
  call.circuit.inputs.filter (·.visibility = .«private»)

/-- Read a plan for this call. A plan may also name the circuit's outputs and its private inputs.
A plan with calls to other contracts, hosted inputs or an earlier state is refused. -/
def readPlan (call : Entrypoint) (raw : Json) : Except String HostPlan := do
  ensure (PlanFields.listed raw) "unlisted plan field"
  for name in ["continuations", "callInputs", "callInputViews", "priorState",
      "opaqueBytesCodec"] do
    ensure (optional raw name).isNone "unsupported plan field"
  ensure ((← stringField raw "entrypoint") = call.name) "plan of another entrypoint"
  let declared := (← arrayField raw "reads").toList
  let types := (← declared.mapM nameAndType) ++
    call.circuit.outputs.map (fun out => (out.name, out.ty)) ++
    (privateInputs call).map fun input => (input.name, input.ty)
  let returns ← match optional raw "returns" with
    | none => pure []
    | some rows => (← rows.getArr?).toList.mapM (readReturned types)
  let circuit ← raw.getObjVal? "circuit"
  let common ← commonBindings circuit
  let arguments := (call.circuit.inputs.filter (·.visibility = .«public»)).length
  return {
    reads := ← declared.zipIdx.mapM fun (row, i) => readDeclared (i < arguments) types row
    tests := ← (← arrayField raw "guards").toList.mapM fun test => do
      typed .bool (← readExpr [] fuel types test)
    items := ← (← arrayField raw "operations").toList.mapM (readItem types)
    returns := returns
    outputs := ← (← arrayField circuit "outputs").toList.mapM (readOutput common types)
    constraints := ← (← arrayField circuit "constraints").toList.mapM fun test => do
      typed .bool (← readExpr common fuel types test)
    file := raw }

def hostPlan (call : Entrypoint) (bytes : ArtifactBytes.Bytes) : Except String HostPlan :=
  (ArtifactBytes.parseWithLimit (1024 * 1024) bytes).bind (readPlan call)

end Noctium.EffectCall
