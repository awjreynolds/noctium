import tests.RandomContracts.Edges
import tests.RandomContracts.Named
import Noctium.Wire

namespace RandomContracts
open Noctium (Ty)
open Noctium.Surface
open Noctium.ScalarPolicy (maxUint)

structure Variable where
  name : String
  type : Ty
  secret : Bool := false
  kind : Option NamedUInt := none

def Variable.typeText (item : Variable) : String :=
  (item.kind.map (·.name)).getD (RandomContracts.typeText item.type)

structure Function where
  name : String
  parameters : List Ty
  result : Ty
  meaning : List Meaning → Meaning := fun _ => .unknown

structure Scope where
  variables : List Variable := []
  functions : List Function := []
  kinds : List NamedUInt := []
  readable : Bool := false
  environment : Environment → Environment := id

def Scope.with (scope : Scope) (name : String) (type : Ty) (secret : Bool)
    (kind : Option NamedUInt := none) : Scope :=
  {scope with variables := {name, type, secret, kind} :: scope.variables}

def Scope.bind (scope : Scope) (name : String) (value : Typed type)
    (kind : Option NamedUInt := none) : Scope :=
  {scope.with name type value.secret kind with
    environment := fun given =>
      let known := scope.environment given
      (name, value.meaning known) :: known}

def Scope.meaning (scope : Scope) (value : Typed type) : Environment → Meaning :=
  fun given => value.meaning (scope.environment given)

def Scope.typed (scope : Scope) (type : Ty) : List (Typed type) :=
  scope.variables.filterMap fun item =>
    if item.type == type && item.kind.isNone then some (Typed.name item.name item.secret) else none

def Scope.unsigned (scope : Scope) : List Unsigned :=
  scope.variables.filterMap fun item => match item.type, item.kind with
    | .uint maximum, none => some ⟨maximum, Typed.name item.name item.secret⟩
    | _, _ => none

def Scope.plain (scope : Scope) : Scope :=
  {scope with kinds := [], variables := scope.variables.filter (·.kind.isNone)}

def Scope.named (scope : Scope) (kind : NamedUInt) : List kind.Value :=
  scope.variables.filterMap fun item =>
    if item.kind == some kind then some (Typed.name item.name item.secret) else none

private def letters : String :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+-"

private def words : List String := ["", "a", "zz", letters, letters]

private def textOf (length : Nat) : Gen String :=
  return ((← pick words).take length).toString

private def zero : Unsigned := ⟨0, Typed.literal 0⟩

instance : Inhabited Unsigned := ⟨zero⟩

private def under (limit : Nat) (value : Unsigned) : Unsigned :=
  if value.1 ≤ limit then value else ⟨limit, value.2.cast _⟩

private def unsignedLeaf (scope : Scope) (limit : Nat) : Gen Unsigned := do
  let known := scope.unsigned.filter (·.1 ≤ limit)
  if !known.isEmpty && !(← oneIn 4) then return ← pick known
  let value ← edge (← pick (maximaUnder limit))
  if ← oneIn 4 then return ⟨value, Typed.annotated value⟩ else return ⟨value, Typed.literal value⟩

private def squareRoot (limit : Nat) : Nat := 2 ^ ((limit + 1).log2 / 2) - 1

private def risky : Gen Bool := oneIn 8

private def bytesLeaf (length : Nat) : Gen (Typed (.bytes length)) := do
  if h : length = 32 then
    if ← oneIn 2 then return h ▸ Typed.digestText (← textOf 32)
  return Typed.text length (← textOf length)

private def constantLeaf : (type : Ty) → Gen (Typed type)
  | .bool => return Typed.boolean (← oneIn 2)
  | .native => return Typed.constant .native (← pick fieldEdges)
  | .uint maximum => return Typed.constant (.uint maximum) (← edge maximum)
  | .bytes length => bytesLeaf length
  | _ => return default

private def exactLeaf (scope : Scope) (type : Ty) : Gen (Typed type) := do
  let known := scope.typed type
  if !known.isEmpty && !(← oneIn 4) then pick known else constantLeaf type

private def closed (value : Unsigned) : Gen Unsigned := do
  if value.2.closed then return value else return ⟨value.1, value.2.cast _⟩

private def Scope.control (scope : Scope) (condition : Typed .bool) : Typed .bool :=
  if scope.readable then condition.published else condition

private def nearby (maximum : Nat) : Gen Nat := do
  match ← below 3 with
  | 0 => return maxUint
  | _ => return max maximum 1

mutual

partial def unsigned (scope : Scope) (limit fuel : Nat) : Gen Unsigned := do
  let fuel + 1 := fuel | unsignedLeaf scope limit
  match ← weighted [(4, 0), (3, 1), (3, 2), (3, 3), (2, 4), (1, 5), (1, 6), (1, 7),
      (if scope.kinds.isEmpty then 0 else 2, 8)] with
  | 0 => unsignedLeaf scope limit
  | 1 => do
    let left ← unsigned scope (limit / 2) fuel
    let right ← unsigned scope (limit / 2) fuel
    return ⟨_, left.2.add right.2⟩
  | 2 => difference scope limit fuel
  | 3 => do
    let left ← unsigned scope (squareRoot limit) fuel
    let right ← unsigned scope (squareRoot limit) fuel
    return ⟨_, left.2.mul right.2⟩
  | 4 => do
    let maximum ← pick (maximaUnder limit)
    return ⟨maximum, ← exact scope (.uint maximum) fuel⟩
  | 5 => do
    let ⟨bound, value⟩ ← unsigned scope maxUint fuel
    let name ← fresh "n"
    let inner := scope.with name (.uint bound) value.secret
    let ⟨maximum, body⟩ ← unsigned inner limit fuel
    return ⟨maximum, Typed.binding name value body⟩
  | 6 => do
    if limit < 255 then return ← unsignedLeaf scope limit
    let length ← pick lengths
    let value ← exact scope.plain (.bytes length) fuel
    if h : 0 < length then return ⟨255, value.byteAt ⟨(← below length) % length, Nat.mod_lt _ h⟩⟩
    return zero
  | 7 => do
    let ⟨maximum, value⟩ ← unsigned scope limit fuel
    return ⟨maximum, (value.cast .native).cast _⟩
  | _ => do
    let some kind ← pick (scope.kinds.map some) | unsignedLeaf scope limit
    return ⟨min limit kind.maximum, (← namedValue scope kind fuel).cast _⟩

partial def namedValue (scope : Scope) (kind : NamedUInt) (fuel : Nat) : Gen kind.Value := do
  let known := scope.named kind
  let fuel + 1 := fuel | kind.leaf known
  match ← weighted [(2, 0), (5, 1), (1, 2), (2, 3)] with
  | 0 => kind.leaf known
  | 1 => do kind.arithmetic (← namedValue scope kind fuel) (← namedValue scope kind fuel)
  | 2 => do
    let test ← exact scope .bool fuel
    return test.select (← namedValue scope kind fuel) (← namedValue scope kind fuel)
  | _ => return kind.cast (← unsigned scope (if ← risky then maxUint else kind.maximum) fuel).2

partial def namedCondition (scope : Scope) (fuel : Nat) : Gen (Typed .bool) := do
  let some kind ← pick (scope.kinds.map some) | exactLeaf scope .bool
  let left ← namedValue scope kind fuel
  let right ← namedValue scope kind fuel
  if ← oneIn 3 then return Typed.order (← pick orders) left right
  return ← Typed.equal left right

partial def difference (scope : Scope) (limit fuel : Nat) : Gen Unsigned := do
  let left ← unsigned scope limit fuel
  let right ← unsigned scope left.1 fuel
  match ← below 5 with
  | 0 => return ⟨_, (Typed.literal left.1).sub right.2⟩
  | 1 | 2 =>
    let first ← fresh "n"
    let second ← fresh "n"
    let a : Unsigned := ⟨left.1, Typed.name first left.2.secret⟩
    let b : Unsigned := ⟨right.1, Typed.name second right.2.secret⟩
    let safe := Typed.order (← pick orders) b.2 a.2
    let body := Typed.conditional .call (scope.control safe) (a.2.sub b.2) (b.2.sub a.2 |>.cast _)
    return ⟨left.1, Typed.binding first left.2 (Typed.binding second right.2 body)⟩
  | 3 =>
    let name ← fresh "n"
    let a : Typed (.uint left.1) := Typed.name name left.2.secret
    return ⟨left.1, Typed.binding name left.2 (a.sub (Typed.select (← exact scope .bool 0) a
      (Typed.constant _ 0)))⟩
  | _ => return ⟨_, left.2.sub right.2⟩

partial def exact (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) := do
  let fuel + 1 := fuel | exactLeaf scope type
  match ← weighted [(3, 0), (6, 1), (3, 2), (if scope.readable then 3 else 0, 3)] with
  | 0 => exactLeaf scope type
  | 1 => operation scope type fuel
  | 2 => anyType scope type fuel
  | _ => readable scope type fuel

partial def operation (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) :=
  match type with
  | .bool => condition scope fuel
  | .native => fieldValue scope fuel
  | .uint maximum => bounded scope maximum fuel
  | .bytes length => byteString scope length fuel
  | _ => return default

partial def anyType (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) := do
  match ← below 5 with
  | 0 => do
    let test ← exact scope .bool fuel
    return test.select (← exact scope type fuel) (← exact scope type fuel)
  | 1 => do
    let scope := scope.plain
    let words := scope.readable && (← oneIn 2)
    return Typed.conditional (if words then .words else .call) (scope.control
        (← exact scope .bool fuel))
      (← exact scope type fuel) (← exact scope type fuel)
  | 2 => do
    let bound ← scalarType
    let value ← exact scope bound fuel
    let name ← fresh "v"
    return Typed.binding name value (← exact (scope.with name bound value.secret) type fuel)
  | 3 => return (← exact scope type fuel).disclose
  | _ => do
    let value ← exact scope type fuel
    if scope.readable then return value else return value.copy

partial def readable (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) := do
  let scope := scope.plain
  let matching := scope.functions.filter (·.result == type)
  let chosen ← if !matching.isEmpty && (← oneIn 4) then pick (matching.map some) else pure none
  if let some function := chosen then
    let arguments ← function.parameters.mapM fun parameter =>
      return ⟨parameter, ← exact scope parameter fuel⟩
    return Typed.application function.name arguments function.meaning
  match ElementType.of? type with
  | some ⟨element, same⟩ => return same ▸ (← aggregateValue scope element fuel)
  | none => exact scope type fuel

partial def aggregateValue (scope : Scope) (type : ElementType) (fuel : Nat) :
    Gen (Typed type.type) := do
  let own := exact scope type.type fuel
  match ← below 7 with
  | 0 => do
    let values ← several (1 + (← below 3)) own
    return Typed.element values (Typed.literal (← below values.length))
  | 1 => do
    let values ← several (1 + (← below 3)) own
    let last := if ← risky then 255 else values.length - 1
    return Typed.element values (← unsigned scope last fuel).2
  | 2 => do
    let first ← elementType
    return Typed.pairElement (first := first) (← exact scope first.type fuel) (← own)
  | 3 => return Typed.presentValue (← own)
  | 4 => do
    let side ← pick ["left", "right"]
    let test ← exact scope .bool fuel
    return Typed.eitherSide (scope.control test) (← own) (← own) side
  | 5 => do
    let item ← elementType
    let initial ← own
    let values ← several (1 + (← below 3)) (exact scope item.type fuel)
    let total ← fresh "total"
    let current ← fresh "item"
    let secret := initial.secret || values.any (·.secret)
    let inner := (scope.with total type.type secret).with current item.type secret
    return Typed.fold (item := item) initial values total current (← exact inner type.type fuel)
  | _ => do
    let item ← elementType
    let values ← several (1 + (← below 3)) (exact scope item.type fuel)
    let current ← fresh "item"
    let inner := scope.with current item.type (values.any (·.secret))
    let body ← exact inner type.type fuel
    return Typed.mapped (item := item) values current body (← below values.length)

partial def condition (scope : Scope) (fuel : Nat) : Gen (Typed .bool) := do
  match ← weighted [(5, 0), (3, 1), (2, 2), (2, 3), (2, 4), (1, 5), (2, 6), (1, 7), (1, 8),
      (if scope.readable then 1 else 0, 9), (if scope.kinds.isEmpty then 0 else 6, 10)] with
  | 0 => do
    let left ← closed (← unsigned scope maxUint fuel)
    return Typed.order (← pick orders) left.2 (← unsigned scope (← nearby left.1) fuel).2
  | 1 => do
    let left ← unsigned scope maxUint fuel
    return ← Typed.equalUnsigned left.2 (← unsigned scope (← nearby left.1) fuel).2
  | 2 => return ← Typed.equal (← fieldValue scope fuel) (← fieldValue scope fuel)
  | 3 => do
    let scope := scope.plain
    let kind ← below 3
    let gate := if kind == 0 then .conjunction else if kind == 1 then .disjunction else .difference
    return Typed.gate gate (← exact scope .bool fuel) (← exact scope .bool fuel)
  | 4 => do
    let scope := scope.plain
    let operation := if ← oneIn 2 then .orElse else .andThen
    return Typed.shortCircuit operation (scope.control (← exact scope .bool fuel))
        (← exact scope .bool fuel)
  | 5 => return (← exact scope.plain .bool fuel).negation
  | 6 => do
    let length ← pick lengths
    return ← Typed.equal (← exact scope (.bytes length) fuel) (← exact scope (.bytes length) fuel)
  | 7 => return (← unsigned scope maxUint fuel).2.cast .bool
  | 8 => return ← Typed.equal (← exact scope .bool fuel) (← exact scope .bool fuel)
  | 10 => namedCondition scope fuel
  | _ => do
    let scope := scope.plain
    let item ← elementType
    let test ← exact scope .bool fuel
    return Typed.isPresent (item := item) (scope.control test) (← exact scope item.type fuel)

partial def bounded (scope : Scope) (maximum fuel : Nat) : Gen (Typed (.uint maximum)) := do
  match ← weighted [(6, 0), (1, 1), (1, 2), (2, 3)] with
  | 0 => do
    let limit := if ← risky then maxUint else maximum
    return (← unsigned scope limit fuel).2.cast _
  | 1 => do
    if ← risky then return (← exact scope .native fuel).cast _
    return ((← unsigned scope maximum fuel).2.cast .native).cast _
  | 2 => do
    if maximum == 0 && !(← risky) then return ← exactLeaf scope _
    return (← exact scope .bool fuel).cast _
  | _ => decoded scope (.uint maximum) fuel

partial def decoded (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) := do
  let scope := scope.plain
  let width := (Noctium.Wire.scalarWidth type).getD 0
  let canonical ← oneIn 2
  let decoder := if canonical then Decoder.canonical else .wire
  let start := if canonical then max width 1 else width + Noctium.Wire.versionWidth
  let length := start + (← below 3)
  if ← risky then return Typed.decode decoder _ (← exact scope (.bytes length) fuel)
  let value ← exact scope type fuel
  if canonical then return Typed.decode decoder _ (value.encode length)
  return Typed.decode decoder _ (value.serialize length)

partial def fieldValue (scope : Scope) (fuel : Nat) : Gen (Typed .native) := do
  match ← weighted [(3, 0), (6, 1), (2, 2), (1, 3), (1, 4), (if scope.readable then 0 else 1, 5),
      (1, 6)] with
  | 0 => return (← unsigned scope maxUint fuel).2.cast _
  | 1 => do
    let operation := [Noctium.ScalarPolicy.Binary.add, .sub].getD (← below 3) .mul
    let left ← exact scope .native fuel
    if ← oneIn 3 then
      let right ← unsigned scope maxUint fuel
      return Typed.fieldArithmetic operation left right.2.widened
    return Typed.fieldArithmetic operation left (← exact scope .native fuel)
  | 2 => return (← exact scope .bool fuel).cast _
  | 3 => return (← exact scope.plain (.bytes 32) fuel).bytesNative
  | 4 => return Typed.decode .reducing _ (← exact scope.plain (.bytes (← pick lengths)) fuel)
  | 5 => return (← exact scope.plain .native fuel).inverse
  | _ => decoded scope .native fuel

partial def byteString (scope : Scope) (length fuel : Nat) : Gen (Typed (.bytes length)) := do
  let scope := scope.plain
  let special ← if h : length = 32 then
      if ← oneIn 2 then pure (some (h ▸ (← digestValue scope fuel))) else pure none
    else pure none
  if let some value := special then return value
  match ← weighted [(2, 0), (2, 1), (2, 2), (3, 3), (1, 4),
      (if scope.readable && length ≤ 4 && 0 < length then 2 else 0, 5)] with
  | 0 => return (← exact scope (.bytes length) fuel).reverse
  | 1 => do
    let before ← below 3
    let after ← below 3
    return Typed.slice (← exact scope (.bytes (before + length + after)) fuel)
  | 2 => do
    let first ← below (length + 1)
    if h : first + (length - first) = length then
      let left ← exact scope (.bytes first) fuel
      let right ← exact scope (.bytes (length - first)) fuel
      return h ▸ left.concat right
    return default
  | 3 => do
    let limit := if ← risky then maxUint else min maxUint (2 ^ (8 * length) - 1)
    let value ← unsigned scope limit fuel
    let native ← oneIn 3
    let source : (type : Ty) × Typed type :=
      if native then ⟨.native, value.2.cast _⟩ else ⟨.uint value.1, value.2⟩
    if (Noctium.Wire.numericBytesTarget source.1 length).isOk &&
        (length ≤ 31 || (Noctium.Wire.scalarWidth source.1).any (· ≤ length)) then
      return source.2.encode length
    exact scope (.bytes length) fuel
  | 4 => do
    let type ← scalarType
    match Noctium.Wire.scalarWidth type with
    | some width =>
      if width + Noctium.Wire.versionWidth ≤ length then
        return (← exact scope type fuel).serialize length
      exact scope (.bytes length) fuel
    | none => exact scope (.bytes length) fuel
  | _ => do
    let values ← several length (exact scope (.uint 255) fuel)
    if h : values.length = length then return h ▸ Typed.packed values
    return default

partial def digestValue (scope : Scope) (fuel : Nat) : Gen (Typed (.bytes 32)) := do
  match ← below 7 with
  | 0 => return Typed.nativeBytes .fromScalar (← exact scope .native fuel)
  | 1 => return Typed.nativeBytes .fromNative (← exact scope .native fuel)
  | 2 => return (← exact scope (.bytes 32) fuel).reverseDigest
  | 3 => return Typed.digest .persistent (← exact scope (.bytes 32) fuel)
  | 4 => return Typed.digest .sha256 (← exact scope (.bytes (← pick lengths)) fuel)
  | 5 => return Typed.digestNative (← exact scope .native fuel)
  | _ => do
    if ← oneIn 2 then
      return Typed.digestVector .persistentBytes (← several (1 + (← below 2)) (exact scope
          (.bytes 32) fuel))
    return Typed.digestVector .persistentNative (← several (1 + (← below 2))
        (exact scope .native fuel))

end

private def assignableUnsigned (scope : Scope) (maximum fuel : Nat) :
    Gen (Typed (.uint maximum)) := do
  let value ← unsigned scope (if ← risky then maxUint else maximum) fuel
  if h : value.1 ≤ maximum then return value.2.fitted h else exact scope _ fuel

private def assignableField (scope : Scope) (fuel : Nat) : Gen (Typed .native) := do
  if ← oneIn 3 then return (← unsigned scope maxUint fuel).2.widened
  exact scope .native fuel

def assignable (scope : Scope) (type : Ty) (fuel : Nat) : Gen (Typed type) :=
  match type with
  | .uint maximum => assignableUnsigned scope maximum fuel
  | .native => assignableField scope fuel
  | other => exact scope other fuel

end RandomContracts
