import Noctium.Semantics.Expression

namespace Noctium

/-- Pure transaction state. A failed transition returns no successor state. -/
structure TokenEffectKey where
  color : List Nat
  isUnshielded : Bool
  deriving Repr, BEq

structure SpendClaimKey where
  color : List Nat
  isUnshielded : Bool
  isContract : Bool
  recipient : List Nat
  deriving Repr, BEq

structure LedgerState where
  cells : List (String × Value) := []
  maps : List (String × List (Value × Value)) := []
  trees : List (String × LedgerValue) := []
  events : List (EventKind × List Nat) := []
  shieldedClaims : List (ShieldedClaimKind × List Nat) := []
  shieldedMints : List (List Nat × Nat) := []
  unshieldedMints : List (List Nat × Nat) := []
  unshieldedInputs : List (TokenEffectKey × Nat) := []
  unshieldedOutputs : List (TokenEffectKey × Nat) := []
  unshieldedSpendClaims : List (SpendClaimKey × Nat) := []
  deriving Repr, BEq

/-- The source evaluator replaces an entry and places it first in the association list. -/
def updateAssoc [BEq α] (key : α) (value : β) (entries : List (α × β)) : List (α × β) :=
  (key, value) :: entries.filter (fun item => !(item.1 == key))

def evalLedgerField (ctx : EvalContext) (env : EvalEnv) :
    LedgerFieldExpr → Except String Value
  | .mk ty expression => do
    let value ← expression.eval ctx env
    unless canonical ctx ty value do throw "noncanonical ledger record field"
    pure (Value.pack ty value)

def evaluateRecordKey (ctx : EvalContext) (env : EvalEnv)
    (values : List LedgerFieldExpr)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String Value := do
  let fields ← values.mapM fun value => do
    let payload ← match ← evalLedgerField ctx env value with
      | .native n | .uint _ n => pure [n]
      | .bool b => pure [if b then 1 else 0]
      | .bytes _ bytes => pure bytes
      | .opaqueBytes bytes => pure bytes
      | .opaqueString text => pure (text.toUTF8.data.toList.map UInt8.toNat)
      | .jubjubScalar n => pure [n]
      | .jubjubPoint x y => pure [x, y]
      | _ => throw (report .unsupportedKey)
    pure (value.ty, payload)
  pure (.record fields)

def checkedRecordBindings (ctx : EvalContext) (destinations : List (String × Ty))
    (values : List Value) (typeError canonicalError : String) :
    Except String (List (String × Value)) := do
  unless values.length == destinations.length do throw typeError
  destinations.zip values |>.mapM fun ((destination, ty), raw) => do
    let some value := raw.as ty | throw typeError
    unless canonical ctx ty value do throw canonicalError
    pure (destination, Value.pack ty value)

def evaluatePath (ctx : EvalContext) (env : EvalEnv) (keys : List PathKey) :
    Except String (List Value) := keys.mapM fun key => match key with
  | .mk ty expression => do
    let value ← expression.eval ctx env
    if !canonical ctx ty value then throw "noncanonical nested map key"
    pure (Value.pack ty value)

def treeLookup (root : LedgerValue) : List Value → Option LedgerValue
  | [] => some root
  | key :: rest => match root with
    | .scalar _ => none
    | .null => none
    | .composite .. => none
    | .list _ => none
    | .merkleTree .. | .merkleTreeKnown .. |
        .historicMerkleTree .. | .historicMerkleTreeKnown .. => none
    | .map entries => (entries.lookup key).bind fun value => treeLookup value rest

def treeMember (root : LedgerValue) (keys : List Value) : Except String Bool := do
  if keys.isEmpty then throw "nested membership path must contain at least one key"
  let parent ← match treeLookup root (keys.take (keys.length - 1)) with
    | some parent => pure parent
    | none => throw "nested membership parent is missing"
  let .map entries := parent | throw "nested membership parent is not a map"
  let some key := keys.getLast? | throw "nested membership path must contain at least one key"
  pure (entries.lookup key).isSome

def treeSet (root : LedgerValue) (keys : List Value) (value : LedgerValue) :
    Option LedgerValue := do
  match keys with
  | [] => pure value
  | key :: rest =>
    match root with
    | .scalar _ => none
    | .null => none
    | .composite .. => none
    | .list _ => none
    | .merkleTree .. | .merkleTreeKnown .. |
        .historicMerkleTree .. | .historicMerkleTreeKnown .. => none
    | .map entries =>
      if rest.isEmpty then
        pure (.map (updateAssoc key value entries))
      else do
        let child ← entries.lookup key
        let next ← treeSet child rest value
        pure (.map (updateAssoc key next entries))

/-- Remove a final map entry while preserving ancestor maps. A missing final key
is an unchanged map, matching the ledger VM's Map.remove behavior. -/
def treeRemove (root : LedgerValue) : List Value → Option LedgerValue
  | [] => none
  | [key] => match root with
    | .map entries => some (.map (entries.filter fun (oldKey, _) => oldKey != key))
    | _ => none
  | key :: rest => match root with
    | .map entries => do
      let child ← entries.lookup key
      let updated ← treeRemove child rest
      pure (.map (updateAssoc key updated entries))
    | _ => none

def mapSizeAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String Value := do
  let size ← if keys.isEmpty then
      match state.maps.lookup name with
      | some entries => pure entries.length
      | none => do
        let selected := (state.trees.lookup name).bind fun root => treeLookup root keys
        let some (.map entries) := selected
          | throw s!"size path does not address a map or set '{name}'"
        pure entries.length
    else do
      let selected := (state.trees.lookup name).bind fun root => treeLookup root keys
      let some (.map entries) := selected
        | throw s!"size path does not address a map or set '{name}'"
      pure entries.length
  let maximum := 2 ^ 64 - 1
  if size > maximum then throw "map or set size exceeds u64"
  pure (.uint maximum size)

def mapIsEmptyAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String Bool := do
  let .uint _ size ← mapSizeAt state name keys
    | throw s!"map emptiness path does not address a map or set '{name}'"
  pure (size == 0)

def resetMapAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  if keys.isEmpty && (state.maps.lookup name).isSome then
    return {state with maps := updateAssoc name [] state.maps}
  let some root := state.trees.lookup name | throw s!"missing state map or set '{name}'"
  let some updated := treeSet root keys (.map [])
    | throw s!"nested map or set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

def removeMapAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  if let ([key], some entries) := (keys, state.maps.lookup name) then
    let retained := entries.filter fun (oldKey, _) => oldKey != key
    return {state with maps := updateAssoc name retained state.maps}
  let some root := state.trees.lookup name | throw s!"missing state map or set '{name}'"
  let some updated := treeRemove root keys
    | throw s!"nested map or set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

def insertSetAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerState := do
  let some root := state.trees.lookup name | throw s!"missing set state '{name}'"
  let some updated := treeSet root keys .null
    | throw s!"set parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

def counterValueAt (ctx : EvalContext) (root : LedgerValue)
    (keys : List Value) : Except String Nat := do
  let maximum := 2 ^ 64 - 1
  let some (.scalar raw) := treeLookup root keys
    | throw "missing nested Counter value"
  let some value := raw.as (.uint maximum)
    | throw "nested Counter value type mismatch"
  if !canonical ctx (.uint maximum) value then throw "noncanonical nested Counter value"
  pure value

def counterLessThanValue (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (keys : List PathKey) (threshold : Expr (.uint (2 ^ 64 - 1))) :
    Except String Value := do
  let evaluated ← evaluatePath ctx env keys
  let limit ← threshold.eval ctx env
  unless canonical ctx (.uint (2 ^ 64 - 1)) limit do
    throw "noncanonical Counter comparison threshold"
  let some root := state.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
  let value ← counterValueAt ctx root evaluated
  pure (.bool (value < limit))

def adjustCounter (current amount : Nat) (subtract : Bool)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String Nat := do
  let maximum := 2 ^ 64 - 1
  if subtract then
    if current < amount then throw (report .counterUnderflow)
    pure (current - amount)
  else
    if current > maximum - amount then throw "Counter addition overflow"
    pure (current + amount)

def listPayloadAt (root : LedgerValue) (keys : List Value) :
    Except String (List (List Value)) := do
  let some (.list entries) := treeLookup root keys
    | throw "missing or non-list state value"
  pure entries

def blockTimeResult (ctx : EvalContext) (env : EvalEnv) (before : Bool)
    (deadline : Expr (.uint (2 ^ 64 - 1)))
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String Value := do
  let some time := ctx.blockTimeSeconds | throw (report .missingTime)
  unless time < 2 ^ 64 do throw "block time exceeds u64"
  let seconds ← deadline.eval ctx env
  unless seconds < 2 ^ 64 do throw "block time deadline exceeds u64"
  pure (.bool (if before then time < seconds else seconds < time))

end Noctium
