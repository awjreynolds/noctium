import Noctium.Semantics.Storage

namespace Noctium

private structure MerkleTreeState where
  depth : Nat
  count : Nat
  tree : Option Noctium.Merkle.Tree
  history : Option (List Nat) := none

private def merkleTreeState? : LedgerValue → Option MerkleTreeState
  | .merkleTree depth count =>
    some {depth, count, tree := if count == 0 then some .empty else none}
  | .merkleTreeKnown depth count tree => some {depth, count, tree := some tree}
  | .historicMerkleTree depth count history =>
    some {depth, count, tree := if count == 0 then some .empty else none, history := some history}
  | .historicMerkleTreeKnown depth count tree history =>
    some {depth, count, tree := some tree, history := some history}
  | _ => none

private def checkedMerkleTreeState (state : LedgerValue) : Except String MerkleTreeState := do
  let some view := merkleTreeState? state | throw "missing or malformed MerkleTree state"
  unless 2 ≤ view.depth && view.depth ≤ 32 do throw "MerkleTree depth must be between 2 and 32"
  if view.count > 2 ^ view.depth then throw "MerkleTree count exceeds its capacity"
  pure view

private def MerkleTreeState.withTree (state : MerkleTreeState) (count : Nat)
    (tree : Noctium.Merkle.Tree) : LedgerValue :=
  match state.history with
  | some history =>
    let updated := if history.contains tree.root then history else tree.root :: history
    .historicMerkleTreeKnown state.depth count tree updated
  | none => .merkleTreeKnown state.depth count tree

private def MerkleTreeState.reset (state : MerkleTreeState) : LedgerValue :=
  if state.history.isSome then LedgerValue.emptyHistoricMerkleTree state.depth
  else .merkleTree state.depth 0

private def resetMerkleTreeHistory (state : LedgerValue) : Except String LedgerValue := do
  let view ← checkedMerkleTreeState state
  unless view.history.isSome do throw "resetHistory requires a HistoricMerkleTree"
  let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
  if view.count == 0 then
    pure (LedgerValue.emptyHistoricMerkleTree view.depth)
  else
    pure (.historicMerkleTreeKnown view.depth view.count tree [tree.root])

private def checkMerkleTreeRoot (state : LedgerValue) (digest modulus : Nat) :
    Except String Bool := do
  let view ← checkedMerkleTreeState state
  unless digest < modulus do throw "MerkleTree expected root is noncanonical"
  match view.history with
  | some history => pure (history.contains digest)
  | none => do
    let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
    pure (tree.root == digest)

private def contractCallerAddress (ctx : EvalContext) : Option (List Nat) :=
  match ctx.caller with
  | some (.contract address) => some address
  | some (.user _) => none
  | none => ctx.contractCaller

private def accumulateMintAmount (entries : List (List Nat × Nat))
    (domain : List Nat) (amount : Nat) : Except String (List (List Nat × Nat)) := do
  let total := (entries.lookup domain).getD 0 + amount
  unless total < 2 ^ 64 do throw "accumulated token effects exceed the native UInt64 sum"
  pure (updateAssoc domain total entries)

private def accumulateTaggedAmount [BEq α] (entries : List (α × Nat))
    (key : α) (amount : Nat) : Except String (List (α × Nat)) := do
  match entries.lookup key with
  | none => pure (updateAssoc key amount entries)
  | some previous => do
    unless previous < 2 ^ 64 && amount < 2 ^ 64 do
      throw "existing token-effect key requires UInt64 operands"
    let total := previous + amount
    unless total < 2 ^ 64 do
      throw "accumulated token effects exceed the native UInt64 sum"
    pure (updateAssoc key total entries)

private def mintShielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1))) :
    Except String LedgerState := do
  let mints ← accumulateMintAmount state.shieldedMints
    (← domain.eval ctx env) (← amount.eval ctx env)
  pure {state with shieldedMints := mints}

private def claimShielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (kind : ShieldedClaimKind) (digest : Expr (.bytes 32)) : Except String LedgerState := do
  let claim := (kind, ← digest.eval ctx env)
  if state.shieldedClaims.contains claim then throw "shielded claim repeated in one call"
  pure {state with shieldedClaims := state.shieldedClaims ++ [claim]}

private def mintUnshielded (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (domain : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 64 - 1))) :
    Except String LedgerState := do
  let mints ← accumulateMintAmount state.unshieldedMints
    (← domain.eval ctx env) (← amount.eval ctx env)
  pure {state with unshieldedMints := mints}

private def incUnshieldedInputs (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded : Expr .bool) : Except String LedgerState := do
  let key : TokenEffectKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
  }
  let inputs ← accumulateTaggedAmount state.unshieldedInputs key (← amount.eval ctx env)
  pure {state with unshieldedInputs := inputs}

private def incUnshieldedOutputs (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded : Expr .bool) : Except String LedgerState := do
  let key : TokenEffectKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
  }
  let outputs ← accumulateTaggedAmount state.unshieldedOutputs key (← amount.eval ctx env)
  pure {state with unshieldedOutputs := outputs}

private def claimUnshieldedCoinSpend (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (color : Expr (.bytes 32)) (amount : Expr (.uint balanceMaximum))
    (isUnshielded isContract : Expr .bool) (recipient : Expr (.bytes 32)) :
    Except String LedgerState := do
  let key : SpendClaimKey := {
    color := ← color.eval ctx env
    isUnshielded := ← isUnshielded.eval ctx env
    isContract := ← isContract.eval ctx env
    recipient := ← recipient.eval ctx env
  }
  let claims ← accumulateTaggedAmount state.unshieldedSpendClaims key (← amount.eval ctx env)
  pure {state with unshieldedSpendClaims := claims}

private def readMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value) :
    Except String LedgerValue := do
  if keys.isEmpty then throw "nested MerkleTree path must contain at least one map key"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  let some selected := treeLookup root keys | throw s!"missing nested MerkleTree value '{name}'"
  pure selected

private def writeMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value)
    (value : LedgerValue) : Except String LedgerState := do
  if keys.isEmpty then throw "nested MerkleTree path must contain at least one map key"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  let some updated := treeSet root keys value
    | throw s!"nested MerkleTree parent is missing or not a map '{name}'"
  pure {state with trees := updateAssoc name updated state.trees}

private def resetMerkleTreeAt (state : LedgerState) (name : String) (keys : List Value)
    (depth : Nat) (historic emptyHistory : Bool) : Except String LedgerState := do
  if emptyHistory && !historic then throw "empty-history reset requires a HistoricMerkleTree"
  unless 2 ≤ depth && depth ≤ 32 do throw "MerkleTree depth must be between 2 and 32"
  let some root := state.trees.lookup name | throw s!"missing recursive MerkleTree state '{name}'"
  if let some existing := treeLookup root keys then
    let view ← checkedMerkleTreeState existing
    unless view.depth == depth && view.history.isSome == historic do
      throw "nested MerkleTree value does not match its declared type"
  let replacement : LedgerValue := if historic then .historicMerkleTree depth 0 (if emptyHistory then [] else [0])
    else .merkleTree depth 0
  writeMerkleTreeAt state name keys replacement

private def insertNumbered (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (key : PathKey) (advance : Bool) : Except String LedgerState := do
  let some root := state.trees.lookup name | throw "missing NumberedSet"
  let path := Value.uint 255 1 :: (← evaluatePath ctx env [key])
  if ← treeMember root path then return state
  let counter := [Value.uint 255 0]
  let current ← counterValueAt ctx root counter
  let some inserted := treeSet root path (.scalar (.uint (2 ^ 64 - 1) current))
    | throw "missing NumberedSet map"
  let next ← adjustCounter current (if advance then 1 else 0) false
  let some updated := treeSet inserted counter (.scalar (.uint (2 ^ 64 - 1) next))
    | throw "missing NumberedSet counter"
  return {state with trees := updateAssoc name updated state.trees}

private def callerValues (names : CallerBindings) (caller : Option CallerAddress) : Except String EvalEnv := do
  let blank := List.replicate 32 0
  let (present, isContract, contract, user) ← match caller with
    | none => pure (false, false, blank, blank)
    | some (.contract address) => do
      unless address.length == 32 && address.all (· ≤ 255) do throw "invalid caller address"
      pure (true, true, address, blank)
    | some (.user address) => do
      unless address.length == 32 && address.all (· ≤ 255) do throw "invalid caller address"
      pure (true, false, blank, address)
  pure [(names.present, .bool present), (names.isContract, .bool isContract),
    (names.contractAddress, .bytes 32 contract), (names.userAddress, .bytes 32 user)]

private def tokenBalanceValue (ctx : EvalContext) (env : EvalEnv)
    (color : Expr (.bytes 32)) (isUnshielded : Expr .bool)
    (query : BalanceQuery) : Except String Value := do
  let color ← color.eval ctx env
  let unshielded ← isUnshielded.eval ctx env
  let balances := if unshielded then ctx.unshieldedBalances else ctx.shieldedBalances
  let amount := (balances.lookup color).getD 0
  unless amount ≤ balanceMaximum do throw "invalid token balance"
  match query with
  | .exact => pure (.uint balanceMaximum amount)
  | .compare less limit => do
    let limit ← limit.eval ctx env
    unless amount < 2 ^ 64 && limit < 2 ^ 64 do
      throw "native balance comparisons require UInt64 operands"
    pure (.bool (if less then amount < limit else amount > limit))

/-- Execute one ordered source effect, preserving its environment and exact
error behavior. The list evaluator below folds this worker from left to right. -/
def runEffectWithEnv (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String (EvalEnv × LedgerState) := do
  let mut env := env
  let mut next := state
  do
    match effect with
    | .readCell name destination ty =>
      let some raw := next.cells.lookup name | throw s!"missing state cell '{name}'"
      let some value := raw.as ty | throw s!"state cell type mismatch '{name}'"
      if !canonical ctx ty value then throw s!"noncanonical state cell '{name}'"
      env := (destination, Value.pack ty value) :: env
    | .readMap name destination keyTy valueTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw (report (.missingMap name))
      let some raw := entries.lookup key | throw (report (.missingKey name))
      let some value := raw.as valueTy | throw (report (.mapType name))
      if !canonical ctx valueTy value then throw (report (.mapValue name))
      env := (destination, Value.pack valueTy value) :: env
    | .readMember name destination keyTy valueTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      for (oldKey, oldValue) in entries do
        let some keyValue := oldKey.as keyTy | throw s!"state map key type mismatch '{name}'"
        let some value := oldValue.as valueTy | throw s!"state map value type mismatch '{name}'"
        if !canonical ctx keyTy keyValue || !canonical ctx valueTy value then
          throw s!"noncanonical state map entry '{name}'"
      env := (destination, Value.bool (entries.lookup key).isSome) :: env
    | .readContractAddress destination =>
      env := (destination, ← contractAddressValue ctx report) :: env
    | .require condition =>
      if !(← condition.eval ctx env) then throw (report .guardFailed)
    | .claimContractCall .. =>
      throw (report .claim)
    | .claimShielded kind digest =>
      next ← claimShielded ctx env next kind digest
    | .shielded action nonce color amount address =>
      next ← claimShielded ctx env next action.kind (Wire.shieldedActionDigest action nonce color amount address)
    | .mintShielded domain amount =>
      next ← mintShielded ctx env next domain amount
    | .mintUnshielded domain amount =>
      next ← mintUnshielded ctx env next domain amount
    | .checkpoint => pure ()
    | .incUnshieldedInputs color amount isUnshielded =>
      next ← incUnshieldedInputs ctx env next color amount isUnshielded
    | .incUnshieldedOutputs color amount isUnshielded =>
      next ← incUnshieldedOutputs ctx env next color amount isUnshielded
    | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
      next ← claimUnshieldedCoinSpend ctx env next color amount isUnshielded isContract recipient
    | .emitEvent kind payload =>
      next := {next with events := next.events ++ [(kind, ← payload.eval ctx env)]}
    | .requireContractCaller address =>
      unless contractCallerAddress ctx == some (← address.eval ctx env) do throw "required contract caller mismatch"
    | .readCaller destinations =>
      env := (← callerValues destinations ctx.caller) ++ env
    | .readTokenBalance destination color isUnshielded query =>
      env := (destination, ← tokenBalanceValue ctx env color isUnshielded query) :: env
    | .blockTimeCompare destination before deadline =>
      env := (destination, ← blockTimeResult ctx env before deadline report) :: env
    | .writeCell name ty value =>
      let some existing := next.cells.lookup name | throw s!"missing state cell '{name}'"
      if (existing.as ty).isNone then throw s!"state cell type mismatch '{name}'"
      next := {next with cells := updateAssoc name (Value.pack ty (← value.eval ctx env)) next.cells}
    | .writeMap name keyTy valueTy key value =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let value := Value.pack valueTy (← value.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      for (oldKey, oldValue) in entries do
        if (oldKey.as keyTy).isNone || (oldValue.as valueTy).isNone then
          throw s!"state map type mismatch '{name}'"
      next := {next with maps := updateAssoc name (updateAssoc key value entries) next.maps}
    | .requireAbsent name keyTy key =>
      let key := Value.pack keyTy (← key.eval ctx env)
      let some entries := next.maps.lookup name | throw s!"missing state map '{name}'"
      if (entries.lookup key).isSome then throw (report .duplicateKey)
    | .readPath name destination keys ty => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some (.scalar raw) := treeLookup root evaluated
        | throw s!"missing or non-scalar nested map value '{name}'"
      let some value := raw.as ty | throw s!"nested map value type mismatch '{name}'"
      if !canonical ctx ty value then throw s!"noncanonical nested map value '{name}'"
      env := (destination, Value.pack ty value) :: env
    | .readCompositePath name _ keys type destinations => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some (.composite found leaves) := treeLookup root evaluated
        | throw s!"missing or non-composite nested map value '{name}'"
      unless found == type do
        throw s!"nested composite state type mismatch '{name}'"
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'")
    | .memberPath name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      env := (destination, .bool (← treeMember root evaluated)) :: env
    | .memberRecordSet name destination keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing record Set '{name}'"
      let some selected := treeLookup root evaluatedKeys
        | throw s!"missing record Set parent '{name}'"
      let key ← evaluateRecordKey ctx env values report
      env := (destination, .bool (← treeMember selected [key])) :: env
    | .readRecordMap name destination valueTy values parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values report
      let some (.scalar raw) := treeLookup root (evaluatedKeys ++ [key])
        | throw s!"missing record Map key in '{name}'"
      let some value := raw.as valueTy | throw s!"record Map value type mismatch '{name}'"
      if !canonical ctx valueTy value then throw s!"noncanonical record Map value '{name}'"
      env := (destination, Value.pack valueTy value) :: env
    | .readRecordMapComposite name _destination valueType values destinations parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values report
      let some (.composite foundType leaves) := treeLookup root (evaluatedKeys ++ [key])
        | throw s!"missing record Map key in '{name}'"
      unless foundType == valueType do throw s!"record Map value type mismatch '{name}'"
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        s!"record Map value type mismatch '{name}'"
        s!"noncanonical record Map value '{name}'")
    | .memberRecordMap name destination values parentKeys => do
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values report
      env := (destination, .bool (← treeMember root (evaluatedKeys ++ [key]))) :: env
    | .mapIsEmpty name destination keys => do
      let empty ← mapIsEmptyAt next name (← evaluatePath ctx env keys)
      env := (destination, .bool empty) :: env
    | .mapSize name destination keys => do
      let size ← mapSizeAt next name (← evaluatePath ctx env keys)
      env := (destination, size) :: env
    | .counterRead name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let value ← counterValueAt ctx root evaluated
      env := (destination, .uint (2 ^ 64 - 1) value) :: env
    | .counterLessThan name destination keys threshold =>
      env := (destination, ← counterLessThanValue ctx env next name keys threshold) :: env
    | .numberedInsert name key advance => next ← insertNumbered ctx env next name key advance
    | .counterBound name keys bound threshold => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let current ← counterValueAt ctx root evaluated
      let limit ← threshold.eval ctx env
      unless canonical ctx (.uint (2 ^ 64 - 1)) limit do
        throw "noncanonical Counter bound threshold"
      let value := bound.select current limit
      let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) value))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .counterAdjust name keys subtract amount => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let current ← counterValueAt ctx root evaluated
      let amount ← amount.eval ctx env
      let value ← adjustCounter current amount subtract report
      let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) value))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .counterReset name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive Counter state '{name}'"
      let some updated := treeSet root evaluated (.scalar (.uint (2 ^ 64 - 1) 0))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listLength name destination keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let maximum := 2 ^ 64 - 1
      if entries.length > maximum then throw "List length exceeds u64"
      env := (destination, .uint maximum entries.length) :: env
    | .listHead name _ keys _type destinations => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let some leaves := entries.head? | throw (report .emptyList)
      env := env ++ (← checkedRecordBindings ctx destinations leaves
        "List head record field count or type mismatch" "noncanonical List record field")
    | .listPushFront name keys _type values => do
      let evaluated ← evaluatePath ctx env keys
      let leaves ← values.mapM (evalLedgerField ctx env)
      if leaves.isEmpty then throw "List record must contain at least one field"
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let maximum := 2 ^ 64 - 1
      if entries.length ≥ maximum then throw "List length overflow"
      let some updated := treeSet root evaluated (.list (leaves :: entries))
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listPopFront name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let entries ← listPayloadAt root evaluated
      let some updated := treeSet root evaluated (.list entries.tail)
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .listReset name keys => do
      let evaluated ← evaluatePath ctx env keys
      let some root := next.trees.lookup name | throw s!"missing recursive List state '{name}'"
      let some updated := treeSet root evaluated (.list [])
        | throw s!"nested List parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .merkleTreeIsFull name destination => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      env := (destination, .bool (view.count == 2 ^ view.depth)) :: env
    | .merkleTreeCheckRoot name expected destination => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let result ← checkMerkleTreeRoot raw (← expected.eval ctx env) ctx.modulus
      env := (destination, .bool result) :: env
    | .merkleTreeInsertHash name hash => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      let capacity := 2 ^ view.depth
      if view.count == capacity then throw "MerkleTree is full"
      let some tree := view.tree | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let bytes ← hash.eval ctx env
      let updated ← Noctium.Merkle.Tree.insertHash ctx.transientHash ctx.modulus
        view.depth view.count bytes tree
      let newTree := view.withTree (view.count + 1) updated
      next := {next with trees := updateAssoc name newTree next.trees}
    | .merkleTreeInsertHashIndex name hash index => do
      let bytes ← hash.eval ctx env
      unless bytes.length == 32 && bytes.all (· < 256) do
        throw "MerkleTree inserted hash must be Bytes32"
      let index ← index.eval ctx env
      let some raw := next.trees.lookup name
        | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      let capacity := 2 ^ view.depth
      if index ≥ capacity then throw "MerkleTree index is outside its capacity"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let updated ← Noctium.Merkle.Tree.setHash ctx.transientHash ctx.modulus
        view.depth index bytes tree
      let newTree := view.withTree (max view.count (index + 1)) updated
      next := {next with trees := updateAssoc name newTree next.trees}
    | .merkleTreeReset name => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed MerkleTree state '{name}'"
      let view ← checkedMerkleTreeState raw
      next := {next with trees := updateAssoc name view.reset next.trees}
    | .merkleTreeResetHistory name => do
      let some raw := next.trees.lookup name | throw s!"missing or malformed HistoricMerkleTree state '{name}'"
      let updated ← resetMerkleTreeHistory raw
      next := {next with trees := updateAssoc name updated next.trees}
    | .merkleTreeIsFullAt name keys destination => do
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      env := (destination, .bool (view.count == 2 ^ view.depth)) :: env
    | .merkleTreeCheckRootAt name keys expected destination => do
      let evaluated ← evaluatePath ctx env keys
      let raw ← readMerkleTreeAt next name evaluated
      let result ← checkMerkleTreeRoot raw (← expected.eval ctx env) ctx.modulus
      env := (destination, .bool result) :: env
    | .merkleTreeInsertHashAt name keys hash => do
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      if view.count == 2 ^ view.depth then throw "MerkleTree is full"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let bytes ← hash.eval ctx env
      let updated ← Noctium.Merkle.Tree.insertHash ctx.transientHash ctx.modulus
        view.depth view.count bytes tree
      next ← writeMerkleTreeAt next name evaluated (view.withTree (view.count + 1) updated)
    | .merkleTreeInsertHashIndexAt name keys hash index => do
      let bytes ← hash.eval ctx env
      unless bytes.length == 32 && bytes.all (· < 256) do
        throw "MerkleTree inserted hash must be Bytes32"
      let index ← index.eval ctx env
      let evaluated ← evaluatePath ctx env keys
      let view ← checkedMerkleTreeState (← readMerkleTreeAt next name evaluated)
      if index ≥ 2 ^ view.depth then throw "MerkleTree index is outside its capacity"
      let some tree := view.tree
        | throw "MerkleTree root is unavailable for a nonempty count-only state"
      let updated ← Noctium.Merkle.Tree.setHash ctx.transientHash ctx.modulus
        view.depth index bytes tree
      next ← writeMerkleTreeAt next name evaluated (view.withTree (max view.count (index + 1)) updated)
    | .merkleTreeResetAt name keys depth historic emptyHistory => do
      let evaluated ← evaluatePath ctx env keys
      next ← resetMerkleTreeAt next name evaluated depth historic emptyHistory
    | .merkleTreeResetHistoryAt name keys => do
      let evaluated ← evaluatePath ctx env keys
      let raw ← readMerkleTreeAt next name evaluated
      let updated ← resetMerkleTreeHistory raw
      next ← writeMerkleTreeAt next name evaluated updated
    | .insertPath name keys ty value | .writePath name keys ty value => do
      let evaluated ← evaluatePath ctx env keys
      let payload := LedgerValue.scalar (Value.pack ty (← value.eval ctx env))
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some updated := treeSet root evaluated payload
        | throw s!"nested map parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .writeCompositePath name keys type values => do
      let evaluated ← evaluatePath ctx env keys
      let leaves ← values.mapM (evalLedgerField ctx env)
      let some root := next.trees.lookup name | throw s!"missing recursive state map '{name}'"
      let some updated := treeSet root evaluated (.composite type leaves)
        | throw s!"nested map parent is missing or not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .emptyMapPath name keys => do
      let evaluated ← evaluatePath ctx env keys
      next ← resetMapAt next name evaluated
    | .setInsert name keys => do
      next ← insertSetAt next name (← evaluatePath ctx env keys)
    | .setInsertRecord name keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let key ← evaluateRecordKey ctx env values report
      next ← insertSetAt next name (evaluatedKeys ++ [key])
    | .removeRecordSet name keys values => do
      let evaluatedKeys ← evaluatePath ctx env keys
      let key ← evaluateRecordKey ctx env values report
      next ← removeMapAt next name (evaluatedKeys ++ [key])
    | .writeRecordMap name values valueTy value parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values report
      let payload := LedgerValue.scalar (Value.pack valueTy (← value.eval ctx env))
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let some updated := treeSet root (evaluatedKeys ++ [key]) payload
        | throw s!"record Map root is not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .writeRecordMapComposite name valueType keyValues valueValues parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env keyValues report
      let leaves ← valueValues.mapM (evalLedgerField ctx env)
      let some root := next.trees.lookup name | throw s!"missing record Map '{name}'"
      let some updated := treeSet root (evaluatedKeys ++ [key]) (.composite valueType leaves)
        | throw s!"record Map root is not a map '{name}'"
      next := {next with trees := updateAssoc name updated next.trees}
    | .removeRecordMap name values parentKeys => do
      let evaluatedKeys ← evaluatePath ctx env parentKeys
      let key ← evaluateRecordKey ctx env values report
      next ← removeMapAt next name (evaluatedKeys ++ [key])
    | .removePath name keys => do
      next ← removeMapAt next name (← evaluatePath ctx env keys)

  pure (env, next)

theorem runEffectWithEnv_numberedInsert_present
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (key : Expr ty) (value : ty.Denote) (advance : Bool)
    (current : Nat) (entries : List (Value × LedgerValue)) (assigned : LedgerValue)
    (lookup : state.trees.lookup name = some (.map [
      (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) current)), (.uint 255 1, .map entries)]))
    (evaluated : key.eval ctx env = .ok value)
    (valid : canonical ctx ty value = true)
    (present : entries.lookup (Value.pack ty value) = some assigned) :
    runEffectWithEnv ctx (.numberedInsert name (.mk ty key) advance) env state =
      .ok (env, state) := by
  have path : evaluatePath ctx env [.mk ty key] = .ok [Value.pack ty value] := by
    simp [evaluatePath, evaluated, valid, Except.bind, Bind.bind]
    rfl
  have member : treeMember (.map [
      (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) current)), (.uint 255 1, .map entries)])
      [.uint 255 1, Value.pack ty value] = .ok true := by
    change (pure (entries.lookup (Value.pack ty value)).isSome : Except String Bool) = _
    rw [present]
    rfl
  simp [runEffectWithEnv, insertNumbered, lookup, path, member, Except.bind, Bind.bind]
  rfl

theorem runEffectWithEnv_numberedInsert_fresh
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (key : Expr ty) (value : ty.Denote) (advance : Bool)
    (current : Nat) (entries : List (Value × LedgerValue))
    (lookup : state.trees.lookup name = some (.map [
      (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) current)), (.uint 255 1, .map entries)]))
    (evaluated : key.eval ctx env = .ok value)
    (valid : canonical ctx ty value = true)
    (absent : entries.lookup (Value.pack ty value) = none)
    (canonicalCurrent : current < ctx.modulus)
    (room : current + (if advance then 1 else 0) ≤ 2 ^ 64 - 1) :
    runEffectWithEnv ctx (.numberedInsert name (.mk ty key) advance) env state =
      .ok (env, {state with trees := updateAssoc name (.map [
        (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) (current + (if advance then 1 else 0)))),
        (.uint 255 1, .map (updateAssoc (Value.pack ty value)
          (.scalar (.uint (2 ^ 64 - 1) current)) entries))]) state.trees}) := by
  have path : evaluatePath ctx env [.mk ty key] = .ok [Value.pack ty value] := by
    simp [evaluatePath, evaluated, valid, Except.bind, Bind.bind]
    rfl
  have member : treeMember (.map [
      (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) current)), (.uint 255 1, .map entries)])
      [.uint 255 1, Value.pack ty value] = .ok false := by
    change (pure (entries.lookup (Value.pack ty value)).isSome : Except String Bool) = _
    rw [absent]
    rfl
  have count : counterValueAt ctx (.map [
      (.uint 255 0, .scalar (.uint (2 ^ 64 - 1) current)), (.uint 255 1, .map entries)])
      [.uint 255 0] = .ok current := by
    have inRange : current ≤ 2 ^ 64 - 1 := by omega
    have uint64Policy : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
    have same : (Value.uint 255 0 == Value.uint 255 0) = true := by decide
    simp [counterValueAt, treeLookup, canonical_eq, inRange, canonicalCurrent, same,
      uint64Policy, Value.as, List.lookup]
    rfl
  have noOverflow : ¬ (2 ^ 64 - 1 - (if advance then 1 else 0)) < current := by omega
  simp [runEffectWithEnv, insertNumbered, lookup, path, member, count, adjustCounter,
    noOverflow, Except.bind, Bind.bind]
  rfl

/-- Execute ordered effects against a private tentative state and retain the
ordered read environment for expressions evaluated after the effects. Returning
an error never exposes that tentative state. -/
def runEffectsWithEnv (ctx : EvalContext) (effects : List Effect) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String (EvalEnv × LedgerState) :=
  effects.foldlM (fun frame effect => runEffectWithEnv ctx effect frame.1 frame.2 report)
    (env, state)

theorem runEffectsWithEnv_singleton (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) :
    runEffectsWithEnv ctx [effect] env state = runEffectWithEnv ctx effect env state := by
  simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil, bind_pure]

private instance : LawfulBEq ShieldedClaimKind where
  eq_of_beq {left right} equal := by cases left <;> cases right <;> first | rfl | cases equal
  rfl {kind} := by cases kind <;> rfl

/-- A claim fails when the call already holds it, whichever effect recorded it. -/
theorem runEffectsWithEnv_repeated_claim (ctx : EvalContext) (before after : List Effect)
    (env reachedEnv : EvalEnv) (state reached : LedgerState) (kind : ShieldedClaimKind)
    (digest : Expr (.bytes 32)) (value : List Nat)
    (ran : runEffectsWithEnv ctx before env state = .ok (reachedEnv, reached))
    (evaluated : digest.eval ctx reachedEnv = .ok value)
    (claimed : (kind, value) ∈ reached.shieldedClaims) :
    runEffectsWithEnv ctx (before ++ .claimShielded kind digest :: after) env state =
      .error "shielded claim repeated in one call" := by
  simp only [runEffectsWithEnv] at ran ⊢
  rw [List.foldlM_append, ran]
  simp [List.foldlM_cons, runEffectWithEnv,
    claimShielded, evaluated, claimed, Except.bind, Bind.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]

/-- A claim that succeeds is recorded. -/
theorem runEffectsWithEnv_records_claim (ctx : EvalContext) (env nextEnv : EvalEnv)
    (state next : LedgerState) (kind : ShieldedClaimKind) (digest : Expr (.bytes 32))
    (value : List Nat) (evaluated : digest.eval ctx env = .ok value)
    (ran : runEffectsWithEnv ctx [.claimShielded kind digest] env state = .ok (nextEnv, next)) :
    nextEnv = env ∧ (kind, value) ∈ next.shieldedClaims := by
  by_cases claimed : (kind, value) ∈ state.shieldedClaims
  · have failed := runEffectsWithEnv_repeated_claim ctx [] [] env env state state kind digest value
      rfl evaluated claimed
    simp only [List.nil_append] at failed
    rw [failed] at ran
    cases ran
  · simp [runEffectsWithEnv, runEffectWithEnv,
      claimShielded, evaluated, claimed, Except.bind, Bind.bind, Pure.pure, Except.pure] at ran
    obtain ⟨rfl, rfl⟩ := ran
    simp

/-- Two consecutive claims of one digest through one kind fail from every state. -/
theorem runEffectsWithEnv_same_claim_twice (ctx : EvalContext) (after : List Effect)
    (env : EvalEnv) (state : LedgerState) (kind : ShieldedClaimKind)
    (first second : Expr (.bytes 32)) (value : List Nat)
    (firstValue : first.eval ctx env = .ok value)
    (secondValue : second.eval ctx env = .ok value) :
    runEffectsWithEnv ctx (.claimShielded kind first :: .claimShielded kind second :: after)
      env state = .error "shielded claim repeated in one call" := by
  by_cases claimed : (kind, value) ∈ state.shieldedClaims
  · exact runEffectsWithEnv_repeated_claim ctx [] _ env env state state kind first value
      rfl firstValue claimed
  · exact runEffectsWithEnv_repeated_claim ctx [.claimShielded kind first] after env env state
      {state with shieldedClaims := state.shieldedClaims ++ [(kind, value)]} kind second value
      (by
        simp [runEffectsWithEnv, runEffectWithEnv,
          claimShielded, firstValue, claimed, Except.bind, Bind.bind, Pure.pure, Except.pure])
      secondValue (by simp)

def runGuardedActiveEffect (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (effect : Effect)
    (report : EvaluationIssue → String := EvaluationIssue.message) :
    Except String (EvalEnv × LedgerState) :=
  runEffectWithEnv ctx effect env state report

/-- The guarded runner and the unguarded runner give one active effect the same meaning. This does
not cover an effect whose guard is false, or a list of effects. -/
theorem runGuardedActiveEffect_eq_runEffectsWithEnv (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (effect : Effect) :
    runGuardedActiveEffect ctx env state effect = runEffectsWithEnv ctx [effect] env state :=
  (runEffectsWithEnv_singleton ctx effect env state).symm

def runGuardedEffectStep (ctx : EvalContext)
    (initialEnv : EvalEnv) (initialState : LedgerState) (effect : Effect)
    (guard : Option (Expr .bool))
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String (EvalEnv × LedgerState) := do
  let mut env := initialEnv
  let mut next := initialState
  if guard.isSome then
    match effect with
    | .readCell .. | .readMap .. | .readMember .. |
        .readContractAddress .. | .writeCell .. | .writeMap .. | .require .. |
        .readTokenBalance .. |
        .readPath .. | .readCompositePath .. | .memberPath .. | .insertPath .. |
        .writePath .. | .writeCompositePath .. | .emptyMapPath .. | .setInsert .. | .counterRead .. |
        .memberRecordSet .. | .readRecordMap .. | .readRecordMapComposite .. |
        .memberRecordMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
        .removeRecordMap .. | .setInsertRecord .. | .removeRecordSet .. |
        .counterLessThan .. |
        .numberedInsert .. | .counterBound .. | .counterAdjust .. | .counterReset .. | .removePath .. |
        .listLength .. | .listHead .. | .listPushFront .. | .listPopFront .. | .listReset .. |
        .mapIsEmpty .. | .mapSize .. | .merkleTreeIsFull .. |
        .merkleTreeCheckRoot .. | .merkleTreeInsertHash .. |
        .merkleTreeInsertHashIndex .. | .merkleTreeReset .. | .merkleTreeResetHistory .. |
        .merkleTreeIsFullAt .. | .merkleTreeCheckRootAt .. |
        .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. |
        .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. |
        .claimContractCall .. | .claimShielded .. | .shielded .. | .mintShielded .. | .mintUnshielded .. |
        .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. |
        .requireContractCaller .. | .checkpoint | .blockTimeCompare .. |
        .emitEvent .. | .readCaller .. => pure ()
    | _ => throw "native guards are supported only on ledger reads, writes, and require effects"
  let active ← match guard with
    | some condition => condition.eval ctx env
    | _ => pure true
  if active then
    let (updatedEnv, updatedState) ← runGuardedActiveEffect ctx env next effect report
    env := updatedEnv
    next := updatedState
  else
    match effect with
    | .readCell _ destination ty =>
      env := (destination, ← defaultValue ty) :: env
    | .readMap _ destination _ ty _ =>
      env := (destination, ← defaultValue ty) :: env
    | .readMember _ destination .. =>
      env := (destination, .bool false) :: env
    | .memberRecordSet _ destination .. =>
      env := (destination, .bool false) :: env
    | .memberRecordMap _ destination .. =>
      env := (destination, .bool false) :: env
    | .readRecordMap _ destination ty .. =>
      env := (destination, ← defaultValue ty) :: env
    | .readContractAddress destination =>
      env := (destination, .bytes 32 (List.replicate 32 0)) :: env
    | .readTokenBalance destination _ _ query =>
      let value := match query with
        | .exact => Value.uint balanceMaximum 0
        | .compare .. => Value.bool false
      env := (destination, value) :: env
    | .writeCell .. | .writeMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
        .require .. | .claimContractCall .. | .claimShielded .. | .shielded .. |
        .requireContractCaller .. | .checkpoint | .mintShielded .. |
        .mintUnshielded .. | .incUnshieldedInputs .. | .incUnshieldedOutputs .. |
        .claimUnshieldedCoinSpend .. | .emitEvent .. |
        .insertPath .. | .writePath .. |
        .writeCompositePath .. | .emptyMapPath .. | .listPushFront .. |
        .listPopFront .. | .listReset .. | .setInsert .. | .setInsertRecord .. |
        .removeRecordMap .. | .removeRecordSet .. | .removePath .. => pure ()
    | .readPath _ destination _ ty =>
      env := (destination, ← defaultValue ty) :: env
    | .readCompositePath _ _ _ _ destinations =>
      env := env ++ (← defaultBindings destinations)
    | .readRecordMapComposite _ _ _ _ destinations _ =>
      env := env ++ (← defaultBindings destinations)
    | .readCaller destinations =>
      env := (← callerValues destinations none) ++ env
    | .memberPath _ destination _ => env := (destination, .bool false) :: env
    | .blockTimeCompare destination .. => env := (destination, .bool false) :: env
    | .mapIsEmpty _ destination _ => env := (destination, .bool false) :: env
    | .mapSize _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .counterRead _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .counterLessThan _ destination _ _ => env := (destination, .bool false) :: env
    | .merkleTreeIsFull _ destination | .merkleTreeCheckRoot _ _ destination |
        .merkleTreeIsFullAt _ _ destination | .merkleTreeCheckRootAt _ _ _ destination =>
      env := (destination, .bool false) :: env
    | .numberedInsert .. | .counterBound .. | .counterAdjust .. | .counterReset .. => pure ()
    | .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. |
        .merkleTreeReset .. | .merkleTreeResetHistory .. |
        .merkleTreeInsertHashAt .. | .merkleTreeInsertHashIndexAt .. |
        .merkleTreeResetAt .. | .merkleTreeResetHistoryAt .. => pure ()
    | .listLength _ destination _ => env := (destination, .uint (2 ^ 64 - 1) 0) :: env
    | .listHead _ _ _ _ destinations =>
      env := env ++ (← defaultBindings destinations)
    | _ => throw "native guards are supported only on ledger reads, writes, and require effects"
  pure (env, next)

private theorem runGuardedEffectStep_unguarded_bind (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    runGuardedEffectStep ctx env state effect none =
      Except.bind (runGuardedActiveEffect ctx env state effect)
        (fun (updatedEnv, updatedState) => .ok (updatedEnv, updatedState)) := by
  rfl

theorem runGuardedEffectStep_unguarded (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    runGuardedEffectStep ctx env state effect none =
      runGuardedActiveEffect ctx env state effect := by
  rw [runGuardedEffectStep_unguarded_bind]
  cases active : runGuardedActiveEffect ctx env state effect with
  | error err => simp [Except.bind]
  | ok result => cases result <;> simp [Except.bind]

structure PendingCallClaim where
  sequence : Nat
  address : List Nat
  entryPointHash : List Nat
  commitmentFields : List Nat
  deriving BEq

private def pendingCommitmentFields (ctx : EvalContext) (env : EvalEnv) :
    Expr .native → Except String (List Nat)
  | .disclose _ body | .copyValue body => pendingCommitmentFields ctx env body
  | .letE (source := ty) name value body => do
    let localValue ← value.eval ctx env
    pendingCommitmentFields ctx ((name, Value.pack ty localValue) :: env) body
  | .transientHash fields => do
    if fields.isEmpty || fields.length > transientHashInputLimit fields then
      throw "invalid call commitment field count"
    fields.mapM fun field => do
      let value ← field.eval ctx env
      if value >= ctx.modulus then throw "noncanonical call commitment field"
      return value
  | _ => throw "expected a terminal transient_hash for call commitment"

def runEffectsPendingLedger (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv) (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) :
    Except String (EvalEnv × LedgerState × Array PendingCallClaim) := do
  unless guards.isEmpty || guards.length == effects.length do
    throw "effect guard metadata length mismatch"
  let mut locals := env
  let mut next := state
  let mut claims : Array PendingCallClaim := #[]
  for (effect, index) in effects.zipIdx do
    let guard := guards[index]?.getD none
    match effect with
    | .claimContractCall target selector commitment =>
      if let some condition := guard then
        unless ← condition.eval ctx locals do continue
      let address ← (target.eval ctx locals).mapError fun _ => "cannot evaluate call address"
      let entryPointHash ← (selector.eval ctx locals).mapError fun _ => "cannot evaluate call selector"
      unless canonical ctx (.bytes 32) address && canonical ctx (.bytes 32) entryPointHash do
        throw "noncanonical call address or selector"
      let commitmentFields ← (pendingCommitmentFields ctx locals commitment).mapError
        fun reason => s!"cannot evaluate call commitment: {reason}"
      claims := claims.push ⟨claims.size, address, entryPointHash, commitmentFields⟩
    | _ =>
      let (updated, after) ← runGuardedEffectStep ctx locals next effect guard report
      locals := updated
      next := after
  return (locals, next, claims)

end Noctium
