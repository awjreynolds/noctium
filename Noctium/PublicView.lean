import Noctium.Compile
import Noctium.Frontend.Core

namespace Noctium.PublicView
open Lean (Name Json toJson)

structure Line where
  label : String
  span : SourceSpan
  dependencies : List String := []
  description : String := ""

structure View where
  lines : List Line
  report : Json

private def readDescription : Effect → String
  | .readMember .. | .memberPath .. | .memberRecordMap .. | .memberRecordSet .. => "whether the key exists"
  | .mapIsEmpty .. => "whether the collection is empty"
  | .mapSize .. => "collection size"
  | .listLength .. => "list length"
  | .listHead .. => "first item"
  | .counterLessThan .. => "counter comparison result"
  | .blockTimeCompare .. => "time comparison result"
  | .merkleTreeIsFull .. | .merkleTreeIsFullAt .. => "whether the tree is full"
  | .merkleTreeCheckRoot .. | .merkleTreeCheckRootAt .. => "whether the root matches"
  | .readTokenBalance .. => "balance query result"
  | _ => "value read"

private def fieldDescription (role : String) : String :=
  match role with
  | "key" | "key[0]" => "map key"
  | "value" => "value written"
  | "payload" => "event data"
  | "expected" => "root compared"
  | "entryPointHash" => "called entry hash"
  | "commitment" => "other call’s commitment"
  | "isContract" => "whether the recipient is a contract"
  | "isUnshielded" => "whether the token is unshielded"
  | "color" => "token type"
  | other => if other.startsWith "key[" then "nested map " ++ other else other

private def actionDescription : Effect → String
  | .requireAbsent .. => "key is absent"
  | .checkpoint => "ledger checkpoint"
  | .listPopFront .. => "first item removed"
  | .listReset .. => "list cleared"
  | .counterReset .. => "counter reset"
  | .merkleTreeReset .. | .merkleTreeResetAt .. => "tree reset"
  | .merkleTreeResetHistory .. | .merkleTreeResetHistoryAt .. => "tree history cleared"
  | _ => "state change"

private def publication (out : Output) : Json :=
  Json.mkObj [("name", toJson out.name), ("expression", NativeExpression.reportJson out.value)]

private def conditionShapeAt : Nat → Json → Json
  | 0, _ => .null
  | depth + 1, .arr values => .arr (values.map (conditionShapeAt depth))
  | depth + 1, .obj fields =>
    let literal := ["constant", "uint", "bool", "bytesLiteral", "bytes32Literal", "foreignConstant"].any fun tag =>
      fields.get? "tag" == some (.str tag)
    Json.mkObj (fields.toList.filterMap fun (key, value) =>
      if literal && ["value", "values", "encoding"].contains key then none
      else some (key, conditionShapeAt depth value))
  | _ + 1, other => other

private def conditionShape (value : Json) : Json :=
  conditionShapeAt value.compress.length value

private def publicOperand : Disclosure.LedgerOperand → Json
  | .selector name sink value | .payload name sink value =>
    Json.mkObj [("name", toJson name), ("sink", toJson sink), ("expression", NativeExpression.reportJson value)]
  | .path sink keys => Json.mkObj [("sink", toJson sink),
      ("path", toJson (keys.map fun | .mk _ value => NativeExpression.reportJson value))]

private abbrev Dependencies := List (String × List String)

private def dependencies (env : Dependencies) (value : Expr ty) : List String :=
  let used := Backend.Impact.expressionNames value
  (env.flatMap fun (name, names) => if used.contains name then names else []).eraseDups

private structure Condition where
  label : String
  expression : Json
  names : List String
  deriving BEq, Inhabited

private def arithmetic (env : Dependencies) (label : String) (value : Expr ty) : List Condition :=
  let names := dependencies env value
  [⟨label, NativeExpression.reportJson value, names⟩]

mutual
private def checks (env : Dependencies) : Expr ty → List Condition
  | .native _ | .bool _ | .uint _ _ | .opaqueBytesEmpty | .opaqueStringEmpty
  | .foreignBase _ _ | .foreignScalar _ _ | .foreignPoint _ _ => []
  | .opaqueBytesProjection value => checks env value
  | .opaqueStringProjection value => checks env value
  | .foreignEncodedField value _ | .foreignUnary _ value | .foreignToBytes value
  | .foreignFromBytes _ value => checks env value
  | .foreignBinary _ left right => checks env left ++ checks env right
  | .bytesField value _ | .bytesAt value _ => checks env value
  | .sha256 value | .sha512 value | .keccak256 value
  | .keccak256Secp256k1Point value | .persistentHash32 value => checks env value
  | .bytes32Literal _ | .bytesLiteral _ _ => []
  | .persistentHashVector32 values => values.flatMap (checks env)
  | .persistentHashNative value => checks env value
  | .persistentHashFab _ _ values => checkFields env values
  | .transientHashFab _ _ values => checkFields env values
  | .hashToCurveFab _ _ values => checkFields env values
  | .sha512Fab _ _ values | .keccak256Fab _ _ values => checkFields env values
  | .persistentCommitFab _ _ opening values | .transientCommitFab _ _ opening values =>
    checks env opening ++ checkFields env values
  | .hashToCurve values | .persistentHashNativeVector values | .transientHash values => values.flatMap (checks env)
  | .toBytes32 value | .fromBytes32 value | .fromBytes value => checks env value
  | .reverseBytes32 value | .reverseBytes value | .sliceBytes value _ _ => checks env value
  | .concatBytes left right => checks env left ++ checks env right
  | .jubjubScalarFromNative value | .jubjubScalarToNative value
  | .jubjubMulGenerator value | .jubjubNeg value
  | .jubjubCoordinate value _ => checks env value
  | .jubjubMul point scalar | .jubjubAdd point scalar =>
    checks env point ++ checks env scalar
  | .jubjubFromCoordinates x y => checks env x ++ checks env y
  | .ref _ => []
  | .boolAnd left right | .boolOr left right | .boolXor left right
  | .add left right => checks env left ++ checks env right
  | .mul left right => checks env left ++ checks env right
  | .sub left right => checks env left ++ checks env right
  | .uadd left right => checks env left ++ checks env right
  | .ult left right => checks env left ++ checks env right
  | .usub left right => checks env left ++ checks env right ++
    arithmetic env "success requires the first amount to cover the second" (Expr.usub left right)
  | .umul left right => checks env left ++ checks env right
  | .inv value => checks env value
  | .copyValue value => checks env value
  | .cast (source := source) target value =>
    let narrowed := match target, source with
      | .uint n, .uint m => decide (m > n)
      | .uint _, .native | .bool, .native | .bool, .uint _ => _root_.Bool.true
      | _, _ => _root_.Bool.false
    checks env value ++ if narrowed then
      let bound := match target with | .uint n => n | _ => 1
      arithmetic env s!"success requires a value from 0 to {bound}" (Expr.cast target value)
    else []
  | .letE name value body => checks env value ++ checks ((name, dependencies env value) :: env) body
  | .assertE condition body => checks env condition ++
    [⟨"success requires the inline assertion", NativeExpression.reportJson condition, dependencies env condition⟩] ++
    checks env body
  | .disclose _ value => checks env value
  | .eq left right => checks env left ++ checks env right
  | .select condition yes no =>
    let control := dependencies env condition
    checks env condition ++ (checks env yes ++ checks env no).map fun check =>
      {check with names := (control ++ check.names).eraseDups}
  | .poseidon2 _ left right => checks env left ++ checks env right
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | have _h := sizeOfSigmaExprMemberLt (by assumption); omega
    | have _h := sizeOfSigmaExprHeadLt _ _; omega
    | have h := sizeOfMemberListLt (by assumption); omega
    | omega

private def checkFields (env : Dependencies) : List (Sigma Expr) → List Condition
  | [] => []
  | ⟨_, value⟩ :: rest => checks env value ++ checkFields env rest
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact sizeOfSigmaExprHeadLt _ _
    | omega
end

private def relevant (control : List String) (items : List Condition) : List Condition :=
  (items.filter fun item => !control.isEmpty || !item.names.isEmpty ||
    item.label == "success requires the inline assertion").eraseDups

def constraintInputs (circuit : Circuit) : List String :=
  let used := circuit.constraints.flatMap Backend.Impact.expressionNames
  (circuit.inputs.filter fun input => input.visibility == .private && used.contains input.name).map (·.name)

private def wireNames : Json → List String
  | .str wire => [wire]
  | .arr values => values.toList.filterMap (·.getStr?.toOption)
  | _ => []

private def operands : Json → List String
  | .obj fields => fields.toList.flatMap fun (key, value) =>
    if key == "output" || key == "outputs" then [] else wireNames value
  | _ => []

private def relationInputs (ep : Entrypoint) (relation : Json) : List String := Id.run do
  let mut origins : Std.HashMap String (List String) := {}
  for input in ep.circuit.inputs do
    if input.visibility == .private then
      for wire in input.nativeIdentifiers ++ input.callArgumentIdentifiers do
        origins := origins.insert wire [input.name]
  let mut required := []
  let mut bounded := []
  let .ok rows := (relation.getObjVal? "instructions").bind Json.getArr? | return []
  for row in rows do
    let field := fun key => (row.getObjVal? key).toOption.getD .null
    let op := ((field "op").getStr?).toOption.getD ""
    if op == "private_input" || op == "public_input" then continue
    let names := ((operands row).flatMap fun wire => origins.getD wire []).eraseDups
    for wire in wireNames (field "output") ++ wireNames (field "outputs") do
      origins := origins.insert wire names
    if op == "constrain_bits" then
      let wire := ((field "val").getStr?).toOption.getD ""
      if wire.startsWith "%input_" && !bounded.contains wire then
        bounded := wire :: bounded
        continue
    if ["assert", "inv", "constrain_bits", "constrain_eq"].contains op then
      required := names ++ required
  return required.eraseDups

private def circuitInfo (env : Lean.Environment) (name : Name) (ep : Entrypoint) : Option CircuitInfo :=
  let decl := (circuitDeclaration env name ep.circuit.name).toName
  (circuitRegistry.getState env).find? (·.declName == decl)

private def readTarget : Effect → Option String
  | .readCell s .. | .readMap s .. | .readMember s .. | .readPath s .. | .memberPath s ..
  | .memberRecordSet s .. | .readRecordMap s .. | .readRecordMapComposite s ..
  | .memberRecordMap s .. | .readCompositePath s .. | .mapIsEmpty s .. | .mapSize s ..
  | .counterRead s .. | .counterLessThan s .. | .listLength s .. | .listHead s ..
  | .merkleTreeIsFull s .. | .merkleTreeCheckRoot s .. | .merkleTreeIsFullAt s ..
  | .merkleTreeCheckRootAt s .. | .requireAbsent s .. => some s
  | _ => none

private def directOutput : Expr ty → Option String
  | .ref n => some n
  | .disclose _ v | .copyValue v => directOutput v
  | _ => none

private def fields : Disclosure.LedgerOperand → List (String × Sigma Expr)
  | .selector role _ value | .payload role _ value => [(role, ⟨_, value⟩)]
  | .path _ keys => keys.zipIdx.map fun (.mk ty value, index) => (s!"key[{index}]", ⟨ty, value⟩)

private def resultNames (env : Dependencies) : Expr ty → List String
  | .letE name value body => resultNames ((name, resultNames env value) :: env) body
  | .assertE _ body => resultNames env body
  | .disclose _ value | .copyValue value => resultNames env value
  | value => dependencies env value

def operation (name : Name) (ep : Entrypoint) (context : Option Lean.Environment := none)
    (state : Option (List StateDecl) := none) : View := Id.run do
  let exposed := fun (i : Input) => i.visibility == .«public»
  let inputs := ep.circuit.inputs
  let hidden := (inputs.filter (!exposed ·)).map (·.name)
  let mut env := hidden.map fun n => (n, [n])
  let mut writes : Dependencies := []
  let mut lines : Array Line := #[]
  let mut ledger := #[]
  let mut conditions := #[]
  let mut published := []
  let mut success := []
  for arg in ep.callArguments do
    lines := lines.push ⟨s!"argument commitment {arg.name}", arg.span, [arg.name], "argument in call commitment"⟩
  for input in inputs.filter exposed do
    lines := lines.push {label := s!"public input {input.name}", span := input.span, description := "public input"}
  let info := context.bind fun ctx => circuitInfo ctx name ep
  let registered := info.bind (·.sourceChecks)
  let hosted := registered.isSome && (info.bind (·.sourceProgram?)).isSome
  let located := registered.getD
    (ep.circuit.constraints.map fun predicate => {span := ep.circuit.span, predicate})
  let mut circuitChecks : List (SourceSpan × Condition) := []
  for check in located do
    let predicate := check.predicate
    let implicitChecks := relevant [] (checks env predicate)
    let explicit := if check.assertion then
      [Condition.mk "success requires" (NativeExpression.reportJson predicate) (dependencies env predicate)]
      else []
    circuitChecks := circuitChecks ++ (implicitChecks.eraseDups ++ explicit).map (check.span, ·)
  for out in ep.circuit.outputs do
    unless hosted do
      circuitChecks := circuitChecks ++ (relevant [] (checks env out.value)).map (out.span, ·)
    env := (out.name, resultNames env out.value) :: env
  for (span, condition) in circuitChecks do
    lines := lines.push ⟨condition.label, span, condition.names, ""⟩
    conditions := conditions.push condition.expression
    success := success ++ condition.names
  let required := constraintInputs ep.circuit
  for (effect, index) in ep.effects.zipIdx do
    let span := ep.effectSpans[index]?.getD ep.span
    let guard := ep.effectGuardAt index
    let control := guard.toList.flatMap (dependencies env)
    let descriptor := Disclosure.describeEffect effect
    let values : List (String × Sigma Expr) := match descriptor with
      | .proofConstraint _ predicate => [("predicate", ⟨Ty.bool, predicate⟩)]
      | .publicEffect _ _ _ _ operands _ => operands.flatMap fields
    let implicitChecks := guard.toList.flatMap (checks env) ++ values.flatMap fun (_, v) => checks env v.2
    for condition in relevant control implicitChecks do
      let deps := (control ++ condition.names).eraseDups
      lines := lines.push ⟨condition.label, span, deps, ""⟩
      conditions := conditions.push (Json.mkObj [("guard", toJson (guard.map NativeExpression.reportJson)),
        ("requires", toJson condition.label), ("expression", condition.expression)])
      success := success ++ deps
    match descriptor with
    | .proofConstraint _ predicate =>
      let deps := (control ++ dependencies env predicate).eraseDups
      success := success ++ deps
      lines := lines.push ⟨"success requires", span, deps, ""⟩
      conditions := conditions.push (Json.mkObj [
        ("guard", toJson (guard.map NativeExpression.reportJson)),
        ("predicate", NativeExpression.reportJson predicate)])
    | .publicEffect kind _ _ sink operands reads =>
      if guard.isSome then
        let action := if effect.writeTarget.isSome then "write" else if !reads.isEmpty then "read"
          else if kind == "emitEvent" then "event" else "operation"
        lines := lines.push ⟨s!"guard {kind}", span, control, s!"whether the {action} happened"⟩
      let prior := ((readTarget effect).bind fun key => writes.lookup key).getD []
      let origins := values.flatMap fun pair => resultNames env pair.2.2
      let deps := (control ++ prior ++ origins).eraseDups
      if (values.isEmpty && reads.isEmpty) || kind == "requireAbsent" then
        lines := lines.push ⟨kind, span, deps, actionDescription effect⟩
      for ((role, v), i) in values.zipIdx do
        if let some released := directOutput v.2 then published := released :: published
        let description := if role == "field" then s!"value field {i + 1}" else fieldDescription role
        lines := lines.push ⟨s!"  {kind} {role}", span, (control ++ resultNames env v.2).eraseDups, description⟩
      for (destination, i) in reads.zipIdx do
        let label := readDescription effect
        let description := if reads.length > 1 then s!"{label}, field {i + 1}" else label
        lines := lines.push ⟨s!"  {kind} read {destination}", span, deps, description⟩
      if let some target := effect.writeTarget then
        let previous := if guard.isNone && kind == "writeCell" then [] else (writes.lookup target).getD []
        writes := (target, (deps ++ previous).eraseDups) :: writes
      env := reads.map (fun r => (r, deps)) ++ env
      ledger := ledger.push (Json.mkObj [("effect", toJson kind), ("sink", toJson sink),
        ("guard", toJson (guard.map NativeExpression.reportJson)),
        ("operands", toJson (operands.map publicOperand)), ("reads", toJson reads)])
  for out in ep.returns do
    for condition in (relevant [] (checks env out.value)) do
      lines := lines.push ⟨condition.label, out.span, condition.names, ""⟩
      conditions := conditions.push condition.expression
      success := success ++ condition.names
    lines := lines.push ⟨s!"return commitment {out.name}", out.span, resultNames env out.value, "return in call commitment"⟩
  let mut extra := []
  if let some ledgerState := state then
    let pruned := Passes.pruneEntrypoint ep
    match Backend.Zkir.lowerPrunedEntrypoint ledgerState pruned Compile.shippedRewrites with
    | .ok (_, relation) => extra := relationInputs pruned relation
    | .error _ =>
      lines := lines.push ⟨"relation unavailable", ep.span, [], "could not check generated conditions"⟩
  let unplaced := (required ++ extra).eraseDups.filter (!success.contains ·)
  if !unplaced.isEmpty then
    lines := lines.push ⟨"condition not located", ep.span, unplaced, "condition not located"⟩
    conditions := conditions.push (Json.mkObj [("unlocatedPrivateInputs", toJson unplaced)])
  lines := lines.push ⟨"call succeeded", ep.span, success.eraseDups, "call succeeded"⟩
  let report := Json.mkObj [("name", toJson s!"{name}.{ep.name}"),
    ("publicInputs", toJson ((inputs.filter exposed).map (·.name))),
    ("committedArguments", toJson ep.callInputs),
    ("privateInputs", toJson (hidden.filter (!ep.callInputs.contains ·))),
    ("committedReturns", toJson (ep.returns.map publication)),
    ("publicValues", Json.mkObj [
      ("outputs", toJson ((ep.circuit.outputs.filter fun o => published.contains o.name).map publication)),
      ("ledger", toJson ledger),
      ("successRequires", toJson (conditions.map conditionShape))])]
  return ⟨lines.toList, report⟩

end Noctium.PublicView
