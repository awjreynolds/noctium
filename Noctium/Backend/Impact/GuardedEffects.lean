import Noctium.Backend.Impact.AppendEffect
import Noctium.GuardedExpression

namespace Noctium.Backend.Impact

open GuardedExpression (freshActivityName freshActivityName_not_mem)

private def pathExpressionNames (keys : List PathKey) : List String :=
  keys.flatMap fun key => match key with
    | .mk _ value => expressionNames value

private def totalizeActivityValue (guard : Expr .bool) (avoid : List String)
    (value : Expr ty) : Expr ty :=
  let name := freshActivityName (avoid ++ expressionNames guard ++ expressionNames value)
  .letE name guard (Noctium.GuardedExpression.totalize (.ref name) value)

private def ledgerFieldExprNames (values : List LedgerFieldExpr) : List String :=
  values.flatMap fun
    | .mk _ value => expressionNames value

private def totalizeLedgerFieldExpr (guard : Expr .bool) (avoid : List String)
    (value : LedgerFieldExpr) : LedgerFieldExpr :=
  match value with
  | .mk ty expression => .mk ty (totalizeActivityValue guard avoid expression)

private def totalizeActivityKey (guard : Expr .bool) (avoid : List String) :
    (ty : Ty) → Expr ty → Expr ty
  | .foreign kind, value =>
    let name := freshActivityName (avoid ++ expressionNames guard ++ expressionNames value)
    .letE name guard (.select (.ref name)
      (Noctium.GuardedExpression.totalize (.ref name) value)
      (Noctium.GuardedExpression.zeroValue (.foreign kind)))
  | _, value => totalizeActivityValue guard avoid value

private def totalizePathKeys (condition : Expr .bool) (keys : List PathKey) : List PathKey :=
  let avoid := pathExpressionNames keys
  keys.map fun key => match key with
    | .mk (.uint _) (.uint _ _) => key
    | .mk .native value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      let guardedValue := Noctium.GuardedExpression.totalize (.ref guardName) value
      .mk .native (.letE guardName condition
        (.select (.ref guardName) guardedValue (.native 0)))
    | .mk .bool value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      let guardedValue := Noctium.GuardedExpression.totalize (.ref guardName) value
      .mk .bool (.letE guardName condition
        (.select (.ref guardName) guardedValue (.bool false)))
    | .mk (.uint maximum) value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      let guardedValue := Noctium.GuardedExpression.totalize (.ref guardName) value
      .mk (.uint maximum) (.letE guardName condition
        (.select (.ref guardName) guardedValue (.uint maximum 0)))
    | .mk (.bytes 32) value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      let guardedValue := Noctium.GuardedExpression.totalize (.ref guardName) value
      .mk (.bytes 32) (.letE guardName condition (.select (.ref guardName) guardedValue
        (.bytes32Literal (List.replicate 32 0))))
    | .mk (.bytes length) value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      let guardedValue := Noctium.GuardedExpression.totalize (.ref guardName) value
      .mk (.bytes length) (.letE guardName condition (.select (.ref guardName) guardedValue
        (Noctium.GuardedExpression.zeroValue (.bytes length))))
    | .mk (.foreign kind) value =>
      .mk (.foreign kind) (totalizeActivityKey condition avoid (.foreign kind) value)
    | .mk ty value =>
      let guardName := freshActivityName (avoid ++ expressionNames condition ++ expressionNames value)
      .mk ty (.letE guardName condition (Noctium.GuardedExpression.totalize (.ref guardName) value))

def totalizeActivityCondition (guard condition : Expr .bool) : Expr .bool :=
  let name := freshActivityName (expressionNames guard ++ expressionNames condition)
  .letE name guard
    (.select (.ref name) (Noctium.GuardedExpression.totalize (.ref name) condition) (.bool true))

/-- The guarded requirement rewrite captures the gate under a fresh binder,
which is absent from both the gate and the required condition. -/
theorem totalizeActivityCondition_shape (guard condition : Expr .bool) :
    ∃ name,
      totalizeActivityCondition guard condition =
        .letE name guard
          (.select (.ref name)
            (Noctium.GuardedExpression.totalize (.ref name) condition) (.bool true)) ∧
      name ∉ expressionNames guard ∧ name ∉ expressionNames condition := by
  let avoid := expressionNames guard ++ expressionNames condition
  let name := freshActivityName avoid
  have fresh : name ∉ avoid := by
    simpa [name, avoid] using freshActivityName_not_mem avoid
  have guardFresh : name ∉ expressionNames guard := by
    intro member
    exact fresh (List.mem_append_left _ member)
  have conditionFresh : name ∉ expressionNames condition := by
    intro member
    exact fresh (List.mem_append_right _ member)
  refine ⟨name, ?_, guardFresh, conditionFresh⟩
  simp [totalizeActivityCondition, name, avoid]

/-- Lower one source effect. Writes bind their opcode groups to the activity
guard. Guarded requirements become assertions with no VM operation groups. -/
def appendEffectWithActivity (state : List StateDecl) (effect : Effect)
    (guard : Option (Expr .bool)) (plan : Plan) : Except String Plan := do
  let loweredEffect ← match guard, effect with
    | none, _ => pure effect
    | some condition, .writeCell name ty value =>
      pure (.writeCell name ty (totalizeActivityValue condition [] value))
    | some condition, .writeMap name keyTy valueTy key value =>
      let avoid := expressionNames key ++ expressionNames value
      pure (.writeMap name keyTy valueTy
        (totalizeActivityKey condition avoid keyTy key)
        (totalizeActivityValue condition avoid value))
    | some condition, .claimContractCall address entryPointHash commitment =>
      let avoid := expressionNames address ++ expressionNames entryPointHash ++
        expressionNames commitment
      pure (.claimContractCall
        (totalizeActivityValue condition avoid address)
        (totalizeActivityValue condition avoid entryPointHash)
        (totalizeActivityValue condition avoid commitment))
    | some condition, .shielded action nonce color amount address =>
      let action := match action with
        | .output (.bool isContract) => .output (.bool isContract)
        | .output tag => .output (totalizeActivityValue condition (expressionNames tag) tag)
        | .receive | .input => action
      pure (.shielded action
        (totalizeActivityValue condition (expressionNames nonce) nonce)
        (totalizeActivityValue condition (expressionNames color) color)
        (totalizeActivityValue condition (expressionNames amount) amount)
        (totalizeActivityValue condition (expressionNames address) address))
    | some condition, .claimShielded kind digest =>
      pure (.claimShielded kind
        (totalizeActivityValue condition (expressionNames digest) digest))
    | some condition, .mintShielded domain amount =>
      pure (.mintShielded
        (totalizeActivityValue condition (expressionNames domain) domain)
        (totalizeActivityValue condition (expressionNames amount) amount))
    | some condition, .mintUnshielded domain amount =>
      pure (.mintUnshielded
        (totalizeActivityValue condition (expressionNames domain) domain)
        (totalizeActivityValue condition (expressionNames amount) amount))
    | some condition, .incUnshieldedInputs color amount isUnshielded =>
      pure (.incUnshieldedInputs
        (totalizeActivityValue condition (expressionNames color) color)
        (totalizeActivityValue condition (expressionNames amount) amount)
        (totalizeActivityValue condition (expressionNames isUnshielded) isUnshielded))
    | some condition, .incUnshieldedOutputs color amount isUnshielded =>
      pure (.incUnshieldedOutputs
        (totalizeActivityValue condition (expressionNames color) color)
        (totalizeActivityValue condition (expressionNames amount) amount)
        (totalizeActivityValue condition (expressionNames isUnshielded) isUnshielded))
    | some condition, .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient =>
      pure (.claimUnshieldedCoinSpend
        (totalizeActivityValue condition (expressionNames color) color)
        (totalizeActivityValue condition (expressionNames amount) amount)
        (totalizeActivityValue condition (expressionNames isUnshielded) isUnshielded)
        (totalizeActivityValue condition (expressionNames isContract) isContract)
        (totalizeActivityValue condition (expressionNames recipient) recipient))
    | some condition, .emitEvent kind payload =>
      pure (.emitEvent kind (totalizeActivityValue condition (expressionNames payload) payload))
    | some condition, .requireContractCaller address =>
      pure (.requireContractCaller (totalizeActivityValue condition (expressionNames address) address))
    | some _, .readCaller .. => pure effect
    | some condition, .readTokenBalance destination color isUnshielded query =>
      let limitNames := match query with
        | .exact => []
        | .compare _ limit => expressionNames limit
      let avoid := expressionNames color ++ expressionNames isUnshielded ++ limitNames
      let query := match query with
        | .exact => .exact
        | .compare less limit => .compare less (totalizeActivityValue condition avoid limit)
      pure (.readTokenBalance destination
        (totalizeActivityValue condition avoid color)
        (totalizeActivityValue condition avoid isUnshielded) query)
    | some condition, .blockTimeCompare destination before deadline =>
      pure (.blockTimeCompare destination before
        (totalizeActivityValue condition (expressionNames deadline) deadline))
    | some condition, .readMap name destination keyTy valueTy key =>
      pure (.readMap name destination keyTy valueTy
        (totalizeActivityKey condition (expressionNames key) keyTy key))
    | some condition, .readMember name destination keyTy valueTy key =>
      pure (.readMember name destination keyTy valueTy
        (totalizeActivityKey condition (expressionNames key) keyTy key))
    | some condition, .readPath name destination keys ty =>
      pure (.readPath name destination (totalizePathKeys condition keys) ty)
    | some condition, .readCompositePath name destination keys type destinations =>
      pure (.readCompositePath name destination (totalizePathKeys condition keys) type destinations)
    | some condition, .memberPath name destination keys =>
      pure (.memberPath name destination (totalizePathKeys condition keys))
    | some condition, .memberRecordSet name destination keys values =>
      let avoid := pathExpressionNames keys ++ ledgerFieldExprNames values
      pure (.memberRecordSet name destination (totalizePathKeys condition keys)
        (values.map (totalizeLedgerFieldExpr condition avoid)))
    | some condition, .readRecordMap name destination ty values parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames values
      pure (.readRecordMap name destination ty
        (values.map (totalizeLedgerFieldExpr condition avoid))
        (totalizePathKeys condition parentKeys))
    | some condition, .readRecordMapComposite name destination valueType values destinations parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames values
      pure (.readRecordMapComposite name destination valueType
        (values.map (totalizeLedgerFieldExpr condition avoid)) destinations
        (totalizePathKeys condition parentKeys))
    | some condition, .memberRecordMap name destination values parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames values
      pure (.memberRecordMap name destination
        (values.map (totalizeLedgerFieldExpr condition avoid))
        (totalizePathKeys condition parentKeys))
    | some condition, .writeRecordMap name values valueTy value parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames values ++
        expressionNames value
      pure (.writeRecordMap name
        (values.map (totalizeLedgerFieldExpr condition avoid)) valueTy
        (totalizeActivityValue condition avoid value)
        (totalizePathKeys condition parentKeys))
    | some condition, .writeRecordMapComposite name valueType keyValues valueValues parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames keyValues ++
        ledgerFieldExprNames valueValues
      pure (.writeRecordMapComposite name valueType
        (keyValues.map (totalizeLedgerFieldExpr condition avoid))
        (valueValues.map (totalizeLedgerFieldExpr condition avoid))
        (totalizePathKeys condition parentKeys))
    | some condition, .removeRecordMap name values parentKeys =>
      let avoid := pathExpressionNames parentKeys ++ ledgerFieldExprNames values
      pure (.removeRecordMap name
        (values.map (totalizeLedgerFieldExpr condition avoid))
        (totalizePathKeys condition parentKeys))
    | some condition, .counterRead name destination keys =>
      pure (.counterRead name destination (totalizePathKeys condition keys))
    | some condition, .counterLessThan name destination keys threshold =>
      let avoid := pathExpressionNames keys ++ expressionNames threshold
      pure (.counterLessThan name destination (totalizePathKeys condition keys)
        (totalizeActivityValue condition avoid threshold))
    | some condition, .numberedInsert name key advance =>
      let .mk ty value := key
      pure (.numberedInsert name (.mk ty (totalizeActivityKey condition (expressionNames value) ty value)) advance)
    | some condition, .counterBound name keys bound threshold =>
      let avoid := pathExpressionNames keys ++ expressionNames threshold
      pure (.counterBound name (totalizePathKeys condition keys) bound
        (totalizeActivityValue condition avoid threshold))
    | some condition, .counterAdjust name keys subtract amount =>
      let amount := match amount with
        | .uint _ _ => amount
        | _ => totalizeActivityValue condition
            (pathExpressionNames keys ++ expressionNames amount) amount
      pure (.counterAdjust name (totalizePathKeys condition keys) subtract amount)
    | some condition, .counterReset name keys =>
      pure (.counterReset name (totalizePathKeys condition keys))
    | some condition, .listLength name destination keys =>
      pure (.listLength name destination (totalizePathKeys condition keys))
    | some condition, .mapIsEmpty name destination keys =>
      pure (.mapIsEmpty name destination (totalizePathKeys condition keys))
    | some condition, .mapSize name destination keys =>
      pure (.mapSize name destination (totalizePathKeys condition keys))
    | some condition, .listHead name destination keys type destinations =>
      pure (.listHead name destination (totalizePathKeys condition keys) type destinations)
    | some condition, .listPushFront name keys type values =>
      let avoid := pathExpressionNames keys ++ ledgerFieldExprNames values
      pure (.listPushFront name (totalizePathKeys condition keys) type
        (values.map (totalizeLedgerFieldExpr condition avoid)))
    | some condition, .setInsertRecord name keys values =>
      let avoid := pathExpressionNames keys ++ ledgerFieldExprNames values
      pure (.setInsertRecord name (totalizePathKeys condition keys)
        (values.map (totalizeLedgerFieldExpr condition avoid)))
    | some condition, .removeRecordSet name keys values =>
      let avoid := pathExpressionNames keys ++ ledgerFieldExprNames values
      pure (.removeRecordSet name (totalizePathKeys condition keys)
        (values.map (totalizeLedgerFieldExpr condition avoid)))
    | some condition, .listPopFront name keys =>
      pure (.listPopFront name (totalizePathKeys condition keys))
    | some condition, .listReset name keys =>
      pure (.listReset name (totalizePathKeys condition keys))
    | some condition, .merkleTreeInsertHash name hash =>
      pure (.merkleTreeInsertHash name
        (totalizeActivityValue condition (expressionNames hash) hash))
    | some condition, .merkleTreeInsertHashIndex name hash index =>
      let avoid := expressionNames hash ++ expressionNames index
      pure (.merkleTreeInsertHashIndex name
        (totalizeActivityValue condition avoid hash)
        (totalizeActivityValue condition avoid index))
    | some condition, .merkleTreeCheckRoot name expected destination =>
      pure (.merkleTreeCheckRoot name
        (totalizeActivityValue condition (expressionNames expected) expected) destination)
    | some condition, .merkleTreeIsFullAt name keys destination =>
      pure (.merkleTreeIsFullAt name (totalizePathKeys condition keys) destination)
    | some condition, .merkleTreeCheckRootAt name keys expected destination =>
      let avoid := pathExpressionNames keys ++ expressionNames expected
      pure (.merkleTreeCheckRootAt name (totalizePathKeys condition keys)
        (totalizeActivityValue condition avoid expected) destination)
    | some condition, .merkleTreeInsertHashAt name keys hash =>
      let avoid := pathExpressionNames keys ++ expressionNames hash
      pure (.merkleTreeInsertHashAt name (totalizePathKeys condition keys)
        (totalizeActivityValue condition avoid hash))
    | some condition, .merkleTreeInsertHashIndexAt name keys hash index =>
      let avoid := pathExpressionNames keys ++ expressionNames hash ++ expressionNames index
      pure (.merkleTreeInsertHashIndexAt name (totalizePathKeys condition keys)
        (totalizeActivityValue condition avoid hash)
        (totalizeActivityValue condition avoid index))
    | some condition, .merkleTreeResetAt name keys depth historic emptyHistory =>
      pure (.merkleTreeResetAt name (totalizePathKeys condition keys) depth historic emptyHistory)
    | some condition, .merkleTreeResetHistoryAt name keys =>
      pure (.merkleTreeResetHistoryAt name (totalizePathKeys condition keys))
    | some _, .merkleTreeReset .. | some _, .merkleTreeResetHistory .. => pure effect
    | some condition, .removePath name keys =>
      pure (.removePath name (totalizePathKeys condition keys))
    | some condition, .insertPath name keys ty value =>
      let avoid := pathExpressionNames keys ++ expressionNames value
      pure (.insertPath name (totalizePathKeys condition keys) ty
        (totalizeActivityValue condition avoid value))
    | some condition, .writePath name keys ty value =>
      let avoid := pathExpressionNames keys ++ expressionNames value
      pure (.writePath name (totalizePathKeys condition keys) ty
        (totalizeActivityValue condition avoid value))
    | some condition, .writeCompositePath name keys type values =>
      let avoid := pathExpressionNames keys ++ ledgerFieldExprNames values
      pure (.writeCompositePath name (totalizePathKeys condition keys) type
        (values.map (totalizeLedgerFieldExpr condition avoid)))
    | some condition, .emptyMapPath name keys =>
      pure (.emptyMapPath name (totalizePathKeys condition keys))
    | some condition, .setInsert name keys =>
      pure (.setInsert name (totalizePathKeys condition keys))
    | some _, .readCell .. | some _, .readContractAddress .. |
        some _, .merkleTreeIsFull .. | some _, .checkpoint => pure effect
    | some condition, .require required =>
      pure (.require (totalizeActivityCondition condition required))
    | some _, .requireAbsent .. => throw "native guards are supported only on ledger reads, writes, and require effects"
  let before := plan.operations.length
  let result ← appendEffect state loweredEffect plan
  let added := result.operations.length - before
  match guard, effect with
  | some _, .require _ => pure result
  | some condition, .readCell .. | some condition, .readMap .. | some condition, .readMember .. |
      some condition, .blockTimeCompare .. =>
    let readIndex := plan.reads.length
    let some read := result.reads[readIndex]? | throw "guarded read did not append a read binding"
    let reads := result.reads.take readIndex ++ [{read with guard := some condition}]
    let priorGuards := if plan.activityGuards.isEmpty then List.replicate before none
      else plan.activityGuards
    pure {result with
      reads := reads
      activityGuards := priorGuards ++ List.replicate added (some condition)}
  | some condition, .readContractAddress .. | some condition, .readPath .. | some condition, .readCompositePath .. |
      some condition, .memberPath .. | some condition, .memberRecordSet .. |
      some condition, .memberRecordMap .. | some condition, .readRecordMap .. |
      some condition, .readRecordMapComposite .. | some condition, .counterRead .. |
      some condition, .counterLessThan .. |
      some condition, .listLength .. | some condition, .listHead .. |
      some condition, .readTokenBalance .. | some condition, .mapSize .. | some condition, .mapIsEmpty .. |
      some condition, .merkleTreeIsFull .. | some condition, .merkleTreeCheckRoot .. |
      some condition, .merkleTreeIsFullAt .. | some condition, .merkleTreeCheckRootAt .. =>
    let readIndex := plan.reads.length
    let some read := result.reads[readIndex]? | throw "guarded nested read did not append a read binding"
    let reads := result.reads.take readIndex ++ [{read with guard := some condition}]
    let priorGuards := if plan.activityGuards.isEmpty then List.replicate before none
      else plan.activityGuards
    pure {result with
      reads := reads
      activityGuards := priorGuards ++ List.replicate added (some condition)}
  | some condition, .writeCell .. | some condition, .writeMap .. |
      some condition, .writeRecordMap .. | some condition, .writeRecordMapComposite .. =>
    let priorGuards := if plan.activityGuards.isEmpty then List.replicate before none
      else plan.activityGuards
    pure {result with activityGuards := priorGuards ++ List.replicate added (some condition)}
  | some condition, .requireContractCaller .. | some condition, .readCaller .. =>
    let priorGuards := if plan.activityGuards.isEmpty then List.replicate before none
      else plan.activityGuards
    let reads := plan.reads ++ ((result.reads.drop plan.reads.length).map fun read =>
      {read with guard := some condition})
    pure {result with reads, activityGuards := priorGuards ++ List.replicate added (some condition)}
  | some condition, .insertPath .. | some condition, .writePath .. |
      some condition, .writeCompositePath .. | some condition, .emptyMapPath .. |
      some condition, .numberedInsert .. | some condition, .counterBound .. |
      some condition, .counterAdjust .. | some condition, .counterReset .. |
      some condition, .listPushFront .. | some condition, .listPopFront .. |
      some condition, .listReset .. | some condition, .removePath .. |
      some condition, .setInsert .. | some condition, .setInsertRecord .. |
      some condition, .removeRecordSet .. | some condition, .removeRecordMap .. |
      some condition, .merkleTreeInsertHash .. | some condition, .merkleTreeReset .. |
      some condition, .merkleTreeInsertHashIndex .. |
      some condition, .merkleTreeResetHistory .. |
      some condition, .merkleTreeInsertHashAt .. | some condition, .merkleTreeInsertHashIndexAt .. |
      some condition, .merkleTreeResetAt .. | some condition, .merkleTreeResetHistoryAt .. |
      some condition, .claimContractCall .. | some condition, .claimShielded .. |
      some condition, .shielded .. |
      some condition, .mintShielded .. |
      some condition, .mintUnshielded .. | some condition, .incUnshieldedInputs .. |
      some condition, .incUnshieldedOutputs .. | some condition, .claimUnshieldedCoinSpend .. |
      some condition, .emitEvent .. | some condition, .checkpoint =>
    let priorGuards := if plan.activityGuards.isEmpty then List.replicate before none
      else plan.activityGuards
    pure {result with activityGuards := priorGuards ++ List.replicate added (some condition)}
  | none, _ =>
    if plan.activityGuards.isEmpty then pure result
    else
      let priorGuards := plan.activityGuards
      pure {result with activityGuards := priorGuards ++ List.replicate added none}
  | some _, .requireAbsent .. => throw "native guards are supported only on ledger reads, writes, and require effects"

/-- A guarded require appends its totalized condition to the plan's existing
guard list and leaves operation lowering unchanged. -/
@[simp] theorem appendEffectWithActivity_require (state : List StateDecl)
    (gate required : Expr .bool) (plan : Plan) :
    appendEffectWithActivity state (.require required) (some gate) plan =
      appendEffect state (.require (totalizeActivityCondition gate required)) plan := by
  rfl

/-- An accepted guarded non-foreign Map read emits the operations of the
exact rewritten key. Its activity binder is absent from the source key. -/
theorem appendEffectWithActivity_readMap_key (state : List StateDecl)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool) (before after : Plan)
    (nonForeign : ∀ kind, keyTy ≠ .foreign kind)
    (accepted : appendEffectWithActivity state (.readMap name destination keyTy valueTy key)
      (some guard) before = .ok after) :
    ∃ binder, binder ∉ expressionNames key ∧ ∃ raw,
      appendEffect state (.readMap name destination keyTy valueTy
        (.letE binder guard (Noctium.GuardedExpression.totalize (.ref binder) key)))
        before = .ok raw ∧ after.operations = raw.operations := by
  let avoid := expressionNames key ++ expressionNames guard ++ expressionNames key
  let binder := freshActivityName avoid
  have fresh : binder ∉ expressionNames key := by
    intro member
    exact freshActivityName_not_mem avoid
      (List.mem_append_left _ (List.mem_append_left _ member))
  have rewritten : totalizeActivityKey guard (expressionNames key) keyTy key =
      .letE binder guard (Noctium.GuardedExpression.totalize (.ref binder) key) := by
    cases keyTy <;> simp_all [totalizeActivityKey, totalizeActivityValue, binder, avoid]
  unfold appendEffectWithActivity at accepted
  simp only [exceptBindOk] at accepted
  obtain ⟨effect, effectAccepted, raw, appended, wrapped⟩ := accepted
  simp only [rewritten, Pure.pure, Except.pure] at effectAccepted
  cases effectAccepted
  have sameOps : after.operations = raw.operations := by
    cases readFound : raw.reads[before.reads.length]? with
    | none => simp [readFound] at wrapped
    | some read =>
      have projected := congrArg (Except.map Plan.operations) wrapped
      simp only [readFound, Pure.pure, Except.pure, Except.map] at projected
      exact (Except.ok.inj projected).symm
  exact ⟨binder, fresh, raw, appended, sameOps⟩

/-- An accepted guarded Cell write exposes the totalized source value and its
fresh activity binder. On an active guard, verification can recover the
source evaluation without assuming the totalized expression is equivalent on
inactive paths. -/
theorem appendEffectWithActivity_writeCell_value (state : List StateDecl)
    (name : String) (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (before after : Plan)
    (accepted : appendEffectWithActivity state (.writeCell name ty value)
      (some guard) before = .ok after) :
    ∃ binder, binder ∉ expressionNames value ∧ ∃ raw,
      appendEffect state (.writeCell name ty
        (.letE binder guard (Noctium.GuardedExpression.totalize (.ref binder) value)))
        before = .ok raw ∧ after.operations = raw.operations := by
  let avoid := expressionNames guard ++ expressionNames value
  let binder := freshActivityName avoid
  have fresh : binder ∉ expressionNames value := by
    intro member
    exact freshActivityName_not_mem avoid (List.mem_append_right _ member)
  have rewritten : totalizeActivityValue guard [] value =
      .letE binder guard (Noctium.GuardedExpression.totalize (.ref binder) value) := by
    simp [totalizeActivityValue, binder, avoid]
  unfold appendEffectWithActivity at accepted
  simp only [exceptBindOk] at accepted
  obtain ⟨effect, effectAccepted, raw, appended, wrapped⟩ := accepted
  simp only [rewritten, Pure.pure, Except.pure] at effectAccepted
  cases effectAccepted
  have sameOps : after.operations = raw.operations := by
    have projected := congrArg (Except.map Plan.operations) wrapped
    simp only [Pure.pure, Except.pure, Except.map] at projected
    exact (Except.ok.inj projected).symm
  exact ⟨binder, fresh, raw, appended, sameOps⟩

/-- An accepted guarded scalar Map write exposes separately fresh
totalizations for its key and value. Both expressions evaluate like their
source terms when the guard is active. -/
theorem appendEffectWithActivity_writeMap_key_value (state : List StateDecl)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool) (before after : Plan)
    (nonForeign : ∀ kind, keyTy ≠ .foreign kind)
    (accepted : appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) (some guard) before = .ok after) :
    ∃ keyBinder, keyBinder ∉ expressionNames key ∧
      ∃ valueBinder, valueBinder ∉ expressionNames value ∧ ∃ raw,
        appendEffect state (.writeMap name keyTy valueTy
          (.letE keyBinder guard (Noctium.GuardedExpression.totalize
            (.ref keyBinder) key))
          (.letE valueBinder guard (Noctium.GuardedExpression.totalize
            (.ref valueBinder) value))) before = .ok raw ∧
        after.operations = raw.operations := by
  let avoid := expressionNames key ++ expressionNames value
  let keyBinder := freshActivityName (avoid ++ expressionNames guard ++ expressionNames key)
  let valueBinder := freshActivityName (avoid ++ expressionNames guard ++ expressionNames value)
  have keyFresh : keyBinder ∉ expressionNames key := by
    intro member
    exact freshActivityName_not_mem
      (avoid ++ expressionNames guard ++ expressionNames key)
      (List.mem_append_right _ member)
  have valueFresh : valueBinder ∉ expressionNames value := by
    intro member
    exact freshActivityName_not_mem
      (avoid ++ expressionNames guard ++ expressionNames value)
      (List.mem_append_right _ member)
  have rewrittenKey : totalizeActivityKey guard avoid keyTy key =
      .letE keyBinder guard (Noctium.GuardedExpression.totalize (.ref keyBinder) key) := by
    cases keyTy <;> simp_all [totalizeActivityKey, totalizeActivityValue,
      keyBinder, avoid]
  have rewrittenValue : totalizeActivityValue guard avoid value =
      .letE valueBinder guard (Noctium.GuardedExpression.totalize
        (.ref valueBinder) value) := by
    simp [totalizeActivityValue, valueBinder, avoid]
  unfold appendEffectWithActivity at accepted
  simp only [exceptBindOk] at accepted
  obtain ⟨effect, effectAccepted, raw, appended, wrapped⟩ := accepted
  simp only [avoid, rewrittenKey, rewrittenValue, Pure.pure, Except.pure] at effectAccepted
  cases effectAccepted
  have sameOps : after.operations = raw.operations := by
    have projected := congrArg (Except.map Plan.operations) wrapped
    simp only [Pure.pure, Except.pure, Except.map] at projected
    exact (Except.ok.inj projected).symm
  exact ⟨keyBinder, keyFresh, valueBinder, valueFresh, raw, appended, sameOps⟩

end Noctium.Backend.Impact
