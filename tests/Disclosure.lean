import Noctium.Backend.Zkir

open Noctium

private def originSpan : SourceSpan := {file := "private-source.lean", line := 4, column := 7}
private def sinkSpan : SourceSpan := {file := "public-sink.lean", line := 12, column := 3}
private def releaseSpan : SourceSpan := {file := "authorization.lean", line := 9, column := 5}
private def secret : Input := {name := "secret", ty := .native, visibility := .«private», span := originSpan}
private def flag : Input := {name := "flag", ty := .bool, visibility := .«private», span := originSpan}
private def publicValue : Input := {name := "publicValue", ty := .native, visibility := .«public»}
private def result (value : Expr ty) : Output := {name := "result", ty, value, span := sinkSpan}
private def relation (value : Expr ty) : Circuit := {
  name := "disclosure", inputs := [secret, flag, publicValue], outputs := [result value], span := sinkSpan}
private def has (text fragment : String) : Bool := (text.splitOn fragment).length > 1
private def rejected (value : Except Diagnostic α) : Bool := match value with | .error _ => true | _ => false
private def accepted (value : Except Diagnostic α) : Bool := match value with | .ok _ => true | _ => false

-- DISC-DATA and NL-DISC-PRIVATE-ARG-OUTPUT.
#guard match Disclosure.circuit (relation (.ref "secret" : Expr .native)) with
  | .error diagnostic => diagnostic.span == sinkSpan && has diagnostic.message "secret" &&
      has diagnostic.message "private-source.lean:4:7" && has diagnostic.message "public output 'result'"
  | _ => false
#guard accepted (Disclosure.circuit (relation (.ref "publicValue" : Expr .native)))

-- No primitive, comparison, cast or hash grants automatic declassification.
#guard rejected (Disclosure.circuit (relation (.poseidon2 1 (.ref "secret") (.native 0))))
#guard rejected (Disclosure.circuit (relation (.eq (.ref "secret" : Expr .native) (.native 0))))
#guard rejected (Disclosure.circuit (relation (.cast .bool (.ref "secret" : Expr .native))))
#guard rejected (Disclosure.circuit (relation (.add (.ref "secret") (.native 1))))
#guard rejected (Disclosure.circuit (relation (.sub (.ref "secret") (.native 1))))
#guard rejected (Disclosure.circuit (relation (.mul (.ref "secret") (.native 1))))
#guard rejected (Disclosure.circuit (relation (.select (.ref "flag") (.native 1) (.native 0))))

private def unsignedInput : Input := {name := "small", ty := .uint 255, visibility := .«private»}
private def unsignedRelation (value : Expr ty) : Circuit := {
  name := "unsigned", inputs := [unsignedInput], outputs := [result value]}
#guard rejected (Disclosure.circuit (unsignedRelation (.uadd (.ref "small" : Expr (.uint 255)) (.uint 1 1))))
#guard rejected (Disclosure.circuit (unsignedRelation (.usub (.ref "small" : Expr (.uint 255)) (.uint 1 1))))
#guard rejected (Disclosure.circuit (unsignedRelation (.umul (.ref "small" : Expr (.uint 255)) (.uint 1 1))))

-- Authorizing a payload alone leaves a private selection predicate private.
#guard rejected (Disclosure.circuit (relation (
  .select (.ref "flag") (.disclose releaseSpan (.native 1)) (.native 0))))
#guard accepted (Disclosure.circuit (relation (
  .select (.disclose releaseSpan (.ref "flag")) (.native 1) (.native 0))))
#guard accepted (Disclosure.circuit (relation (
  .disclose releaseSpan (.select (.ref "flag") (.native 1) (.native 0)))))
#guard rejected (Disclosure.circuit (relation (
  .select (.disclose releaseSpan (.ref "flag")) (.ref "secret") (.native 0))))

-- An authorization affects the wrapped value, never another occurrence.
#guard rejected (Disclosure.circuit {
  name := "scoped", inputs := [secret], outputs := [
    {name := "authorized", ty := .native, value := .disclose releaseSpan (.ref "secret")},
    {name := "unrelated", ty := .native, value := .ref "secret"}]})

-- Provider/private-state declarations strengthen private origins for this slice.
#guard match Disclosure.circuit {relation (.ref "secret" : Expr .native) with
    privateOrigins := [("secret", .provider)]} with
  | .error diagnostic => has diagnostic.message "provider result 'secret'"
  | _ => false
#guard match Disclosure.circuit {relation (.ref "secret" : Expr .native) with
    privateOrigins := [("secret", .privateState)]} with
  | .error diagnostic => has diagnostic.message "private-state read 'secret'"
  | _ => false
#guard rejected (Disclosure.circuit {relation (.ref "secret" : Expr .native) with
  privateOrigins := [("secret", .parameter)]})
#guard rejected (Disclosure.circuit {relation (.native 0) with
  privateOrigins := [("missing", .provider)]})
#guard rejected (Disclosure.circuit {relation (.native 0) with
  privateOrigins := [("secret", .provider), ("secret", .privateState)]})
#guard rejected (Disclosure.circuit {relation (.native 0) with
  privateOrigins := [("publicValue", .provider)]})
#guard rejected (Disclosure.circuit {relation (.native 0) with inputs := [publicValue, secret, secret]})
#guard match Disclosure.origins [] (.disclose releaseSpan (.ref "unknown" : Expr .native)) with
  | .error _ => true | _ => false

private def state : List StateDecl := [
  {name := "cell", kind := .cell .native}, {name := "map", kind := .map .native .native}]
private def entry (effects : List Effect) : Entrypoint := {
  name := "entry", circuit := {name := "local", inputs := [secret, flag]}, effects,
  span := originSpan, effectSpans := effects.map (fun _ => sinkSpan)}
private def caps : Capabilities := {stateMaps := true, poseidon2 := true}

#guard accepted ((entry [.writeCell "cell" .native (.ref "secret")]).validate caps state)
#guard match Disclosure.entrypoint (entry [.writeCell "cell" .native (.ref "secret")]) with
  | .error diagnostic => diagnostic.span == sinkSpan && has diagnostic.message "public cell write 'cell'"
  | _ => false
#guard accepted (Disclosure.entrypoint (entry [
  .writeCell "cell" .native (.disclose releaseSpan (.ref "secret"))]))
#guard rejected (Disclosure.entrypoint (entry [
  .writeCell "cell" .native (.select (.ref "flag") (.native 1) (.native 0))]))
#guard rejected (Disclosure.entrypoint (entry [
  .writeMap "map" .native .native (.ref "secret") (.native 1)]))
#guard rejected (Disclosure.entrypoint (entry [
  .writeMap "map" .native .native (.native 1) (.ref "secret")]))
#guard rejected (Disclosure.entrypoint (entry [
  .readMap "map" "read" .native .native (.ref "secret")]))
#guard rejected (Disclosure.entrypoint (entry [
  .requireAbsent "map" .native (.ref "secret")]))
#guard accepted (Disclosure.entrypoint (entry [
  .readCell "cell" "old" .native, .writeCell "cell" .native (.ref "old")]))
#guard rejected (Disclosure.entrypoint {entry [.readCell "cell" "old" .native] with
  effectSpans := [sinkSpan, originSpan]})

-- Assertions remain intended relation constraints, separate from value sinks.
#guard accepted (Disclosure.circuit {relation (.native 0) with
  constraints := [.eq (.ref "secret" : Expr .native) (.native 7)]})
#guard accepted (Disclosure.entrypoint (entry [
  .require (.eq (.ref "secret" : Expr .native) (.native 7)),
  .writeCell "cell" .native (.native 1)]))

private def privateControl : Disclosure.Origins := [{name := "flag", kind := .parameter, span := originSpan}]
private def futureSink : Disclosure.Sink := {description := "future guarded public write", span := sinkSpan}
-- NL-DISC-GUARD-CONSTANT. A constant payload still exposes the operation's activity.
#guard rejected (Disclosure.checkSink futureSink [] privateControl)
#guard rejected (Disclosure.entrypoint (entry [.writeCell "cell" .native (.native 1)]) privateControl)
#guard rejected (Disclosure.entrypoint (entry [
  .writeCell "cell" .native (.disclose releaseSpan (.native 1))]) privateControl)

-- An inherited guard also controls operations without their own guard expression.
#guard match Disclosure.entrypoint (entry [.readContractAddress "self"]) privateControl with
  | .error diagnostic => has diagnostic.message "private control" &&
      has diagnostic.message "public contract address read"
  | _ => false
#guard accepted (Backend.Zkir.lowerEntrypoint [] (entry [.readContractAddress "self"]))

-- Proof-only predicates check their origin bindings and keep their private guards.
#guard accepted (Disclosure.entrypoint {
  entry [.require (.eq (.ref "secret" : Expr .native) (.native 7))] with
    effectGuards := [some (.ref "flag")]})

-- Public backend entrypoints cannot bypass the mandatory pass through typed IR.
#guard rejected (Backend.Zkir.lowerCircuit (relation (.ref "secret" : Expr .native)))
#guard rejected (Backend.Impact.lower state (entry [.writeCell "cell" .native (.ref "secret")]))
#guard rejected (Backend.Zkir.lowerEntrypoint state (entry [.writeCell "cell" .native (.ref "secret")]))
#guard accepted (Backend.Zkir.lowerCircuit (relation (.disclose releaseSpan (.ref "secret" : Expr .native))))

example (sink : Disclosure.Sink) (payload control : Disclosure.Origins) :
    Disclosure.checkSink sink payload control = .ok () ↔ payload = [] ∧ control = [] :=
  Disclosure.sink_accepts_iff sink payload control

example (ctx : EvalContext) (env : EvalEnv) (value : Expr ty) :
    (Expr.disclose releaseSpan value).eval ctx env = value.eval ctx env :=
  disclose_evaluation ctx env releaseSpan value

private def rejectsSecret (value : Expr ty) : Bool :=
  match Disclosure.circuit (relation value) with
  | .error diagnostic => has diagnostic.message "private parameter 'secret'"
  | .ok _ => false

#guard rejectsSecret (.add (.native 1) (.ref "secret"))
#guard rejectsSecret (.select (.bool false) (.native 1) (.ref "secret"))
#guard rejectsSecret (.letE "local" (.ref "secret" : Expr .native) (.ref "local" : Expr .native))
#guard rejectsSecret (.assertE (.bool true) (.ref "secret" : Expr .native))
#guard rejectsSecret (.persistentHashNative (.ref "secret"))
#guard rejectsSecret (.persistentHashNativeVector [.ref "secret", .native 0])

#guard match Disclosure.circuit (relation (.native 1)) privateControl with
  | .error diagnostic => has diagnostic.message "private control from parameter 'flag'"
  | .ok _ => false
#guard match Disclosure.entrypoint {entry [.writeCell "cell" .native (.native 1)] with
    effectGuards := [some (.ref "flag")]} with
  | .error diagnostic => has diagnostic.message "private control from parameter 'flag'"
  | .ok _ => false
#guard match Disclosure.entrypoint {entry [] with
    returns := [result (.ref "secret" : Expr .native)]} with
  | .error diagnostic => has diagnostic.message "public entrypoint return 'result'"
  | .ok _ => false
#guard match Disclosure.entrypoint (entry [.setInsert "members" [.mk .native (.ref "secret")]]) with
  | .error diagnostic => has diagnostic.message "public set insertion path 'members'"
  | .ok _ => false

private def hiddenBytes : Expr (.bytes 32) := .toBytes32 (.ref "secret" : Expr .native)
private def zeroBytes : Expr (.bytes 32) := .bytes32Literal (List.replicate 32 0)

#guard rejectsSecret (.bytesAt hiddenBytes 0)
#guard rejectsSecret (.reverseBytes hiddenBytes)
#guard rejectsSecret (.concatBytes hiddenBytes zeroBytes)
#guard rejectsSecret (.concatBytes zeroBytes hiddenBytes)
#guard rejectsSecret (.sha256 hiddenBytes)
#guard rejectsSecret (.persistentHash32 hiddenBytes)
#guard rejectsSecret (.fromBytes32 hiddenBytes : Expr .native)
#guard rejectsSecret (.inv (.ref "secret" : Expr .native))
#guard match Disclosure.circuit {relation (.native 0) with constraints := [.ref "unknown"]} with
  | .error diagnostic => has diagnostic.message "missing disclosure origin rule for reference 'unknown'"
  | _ => false

private def refusesOperand (effect : Effect) (name := "secret") : Bool :=
  let input : Input := {name := "amount", ty := .uint (2 ^ 128 - 1), visibility := .«private»}
  let ep := entry [effect]
  match Disclosure.entrypoint {ep with circuit := {ep.circuit with inputs := input :: ep.circuit.inputs}} with
  | .error diagnostic => diagnostic.span == sinkSpan && has diagnostic.message s!"private parameter '{name}'"
  | .ok _ => false

#guard refusesOperand (.shielded (.output (.ref "flag")) zeroBytes zeroBytes (.uint _ 1) zeroBytes) "flag"
#guard refusesOperand (.shielded .input hiddenBytes zeroBytes (.uint _ 1) zeroBytes)
#guard refusesOperand (.shielded .input zeroBytes hiddenBytes (.uint _ 1) zeroBytes)
#guard refusesOperand (.shielded .input zeroBytes zeroBytes (.ref "amount") zeroBytes) "amount"
#guard refusesOperand (.shielded .input zeroBytes zeroBytes (.uint _ 1) hiddenBytes)
#guard refusesOperand (.claimShielded .spend hiddenBytes)
#guard refusesOperand (.mintShielded hiddenBytes (.uint _ 1))
#guard refusesOperand (.mintShielded zeroBytes (.cast _ (.ref "amount" : Expr (.uint (2 ^ 128 - 1))))) "amount"
#guard refusesOperand (.mintUnshielded hiddenBytes (.uint _ 1))
#guard refusesOperand (.mintUnshielded zeroBytes (.cast _ (.ref "amount" : Expr (.uint (2 ^ 128 - 1))))) "amount"
#guard refusesOperand (.incUnshieldedInputs hiddenBytes (.uint _ 1) (.bool true))
#guard refusesOperand (.incUnshieldedInputs zeroBytes (.ref "amount") (.bool true)) "amount"
#guard refusesOperand (.incUnshieldedOutputs hiddenBytes (.uint _ 1) (.bool true))
#guard refusesOperand (.incUnshieldedOutputs zeroBytes (.ref "amount") (.bool true)) "amount"
#guard refusesOperand (.claimUnshieldedCoinSpend hiddenBytes (.uint _ 1) (.bool true) (.bool false) zeroBytes)
#guard refusesOperand (.claimUnshieldedCoinSpend zeroBytes (.ref "amount") (.bool true) (.bool false) zeroBytes) "amount"
#guard refusesOperand (.claimUnshieldedCoinSpend zeroBytes (.uint _ 1) (.ref "flag") (.bool false) zeroBytes) "flag"
#guard refusesOperand (.claimUnshieldedCoinSpend zeroBytes (.uint _ 1) (.bool true) (.ref "flag") zeroBytes) "flag"

private def hiddenPath : List PathKey := [.mk .native (.native 1), .mk .native (.ref "secret")]

#guard refusesOperand (.readPath "m" "v" hiddenPath .native)
#guard refusesOperand (.memberPath "m" "v" hiddenPath)
#guard refusesOperand (.mapIsEmpty "m" "v" hiddenPath)
#guard refusesOperand (.mapSize "m" "v" hiddenPath)
#guard refusesOperand (.counterRead "m" "v" hiddenPath)
#guard refusesOperand (.listLength "m" "v" hiddenPath)
#guard refusesOperand (.merkleTreeIsFullAt "m" hiddenPath "v")
#guard refusesOperand (.counterBound "m" hiddenPath .raiseTo (.uint _ 1))
#guard refusesOperand (.counterAdjust "m" hiddenPath false (.uint _ 1))
#guard refusesOperand (.insertPath "m" hiddenPath .native (.native 1))
#guard refusesOperand (.writePath "m" hiddenPath .native (.native 1))
#guard refusesOperand (.counterReset "m" hiddenPath)
#guard refusesOperand (.listPopFront "m" hiddenPath)
#guard refusesOperand (.listReset "m" hiddenPath)
#guard refusesOperand (.merkleTreeResetHistoryAt "m" hiddenPath)
#guard refusesOperand (.emptyMapPath "m" hiddenPath)

#guard refusesOperand (.claimContractCall hiddenBytes zeroBytes (.native 1))
#guard refusesOperand (.claimContractCall zeroBytes hiddenBytes (.native 1))
#guard refusesOperand (.claimContractCall zeroBytes zeroBytes (.ref "secret"))
#guard refusesOperand (.requireContractCaller hiddenBytes)
