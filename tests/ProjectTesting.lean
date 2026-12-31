import Noctium.Testing

open Noctium.Testing

private def failure (test : Test) : String :=
  match test.result with
  | .ok _ => "unexpected success"
  | .error reason => reason

#guard failure (unit "only time" (warp 0)) == "This test makes no call. Use call or refuse at least once."
#guard failure (unit "rewind" do warp 9; warp 8) == "block time cannot go backwards from 9 to 8 seconds"
#guard failure (unit "overflow" (warp (2 ^ 64))) == "block time must fit UInt 64 seconds"
#guard failure (unit "empty" (pure ())) == "This test makes no call. Use call or refuse at least once."
#guard failure (property "noop" [1] fun _ => pure ()) == "This test makes no call. Use call or refuse at least once."
#guard failure (property "empty" ([] : List Nat) fun _ => pure ()) == "no cases"
#guard failure (property "late" [1, 2, 3] fun n => do
  if n > 1 then throw s!"bad input {n}") == "case 2: bad input 2"
#guard failure (stateMachine "empty" 0 ([] : List Nat) fun s n => pure (s + n)) == "no actions"
#guard failure (stateMachine "thread state" 0 [1, 2, 3] fun s n => do
  if s == 3 then throw s!"stop at {n}"
  return s + n) == "step 3: stop at 3"


private def ctx : Noctium.EvalContext := {
  modulus := 101
  poseidon2 := fun _ _ _ => .error "unexpected hash"
}

private def sample : Call := {
  entry := {
    name := "pay"
    span := ⟨"Contract.lean", 9, 3⟩
    circuit := {
      name := "payment"
      span := ⟨"Contract.lean", 2, 1⟩
      inputs := [
        ⟨"amount", .native, .public, {}⟩,
        ⟨"secret", .native, .private, {}⟩
      ]
    }
    effects := [.require (.bool false), .require (.bool false)]
    effectGuards := [some (.bool false), none]
    effectSpans := [⟨"Contract.lean", 10, 5⟩, ⟨"Contract.lean", 11, 5⟩]
  }
  inputs := [("secret", .native 73), ("amount", .native 7)]
}

private def suppliedClock (second : Nat) := unit "supplied clock" do
  warp 100
  discard (sample.check {ctx with blockTimeSeconds := some second} {} fun _ => pure ())

#guard (suppliedClock 100).result.isOk
#guard failure (suppliedClock 99) == "warp and call context specify different block times"

private def expectSuccess (call : Call) : Test :=
  unit "trace" (discard (call.check ctx {} fun result => discard result))

#guard failure (expectSuccess sample) ==
  "state transition guard failed\n  pay(amount=7) at Contract.lean:11:5"
#guard failure (expectSuccess {sample with inputs := [("secret", .native 73)]}) ==
  "missing input 'amount'\n  pay() at Contract.lean:2:1"
#guard failure (expectSuccess {sample with entry := {sample.entry with effectSpans := []}}) ==
  "state transition guard failed\n  pay(amount=7) at Contract.lean:9:3"

#guard failure (stateMachine "prefix" 0 [1, 2, 3] (fun s n => do
  if n == 2 then throw "stop"
  return s + n) (some fun n =>
    {sample with inputs := [("secret", .native 73), ("amount", .native n)]})) ==
  "step 2: stop\n  public actions: pay(amount=1) -> pay(amount=2)"

private def providerCall : Call :=
  {sample with entry := {sample.entry with circuit :=
    {sample.entry.circuit with privateOrigins := [("amount", .provider)]}}}

#guard failure (stateMachine "origin" 0 [providerCall] (fun _ _ => throw "stop") (some id)) ==
  "step 1: stop\n  public actions: pay()"

#guard failure (unit "private" (discard (sample.check ctx {} fun _ => throw "secret 73"))) ==
  "state transition guard failed\n  pay(amount=7) at Contract.lean:11:5"

private def missingFunction (ctx : Noctium.EvalContext) : String :=
  let condition := Noctium.Expr.eq (.poseidon2 0 (.native 1) (.native 2)) (.native 1)
  let request := { sample with entry := {sample.entry with
    effects := [.require condition], effectGuards := [], effectSpans := [⟨"Contract.lean", 12, 5⟩]} }
  failure (unit "missing function" (discard (request.check ctx {} fun result => discard result)))

#guard missingFunction context == "source tests do not provide poseidon2\n  pay(amount=7) at Contract.lean:12:5"
#guard missingFunction ctx == "Private state operation failed. Check the expression types and starting state.\n  pay(amount=7) at Contract.lean:12:5"

private def oracleFailure (result : Except String α) : String :=
  match result with
  | .ok _ => "unexpected success"
  | .error reason => missingFunction {ctx with poseidon2 := fun _ _ _ => .error reason}

#guard [
  (oracleFailure (context.jubjub.pointValid (0, 0)), "jubjub.pointValid"),
  (oracleFailure (context.jubjub.fromCoordinates 0 0), "jubjubFromCoordinates"),
  (oracleFailure (context.jubjub.mulGenerator 0), "jubjubMulGenerator"),
  (oracleFailure (context.jubjub.mul (0, 0) 0), "jubjubMul"),
  (oracleFailure (context.jubjub.add (0, 0) (0, 0)), "jubjubAdd"),
  (oracleFailure (context.jubjub.neg (0, 0)), "jubjubNeg"),
  (oracleFailure (context.jubjub.hashToCurve []), "hashToCurve"),
  (oracleFailure (context.foreign.pointAdd .secp256k1 .identity .identity), "foreign.pointAdd"),
  (oracleFailure (context.foreign.pointMul .secp256k1 .identity 0), "curveMul"),
  (oracleFailure (context.foreign.mulGenerator .secp256k1 0), "curveMulGenerator"),
  (oracleFailure (context.foreign.pointToBytes .secp256k1 .identity), "foreign.pointToBytes"),
  (oracleFailure (context.foreign.pointFromBytes .secp256k1 []), "foreign.pointFromBytes"),
  (oracleFailure (context.transientHash []), "transientHash"),
  (oracleFailure (context.opaqueBytesCompress []), "opaqueBytesCompress"),
  (oracleFailure (context.sha512 []), "sha512"),
  (oracleFailure (context.keccak256 []), "keccak256"),
  (oracleFailure (context.jubjubToBytes32 (0, 0)), "jubjubToBytes32"),
  (oracleFailure (context.jubjubFromBytes32 []), "jubjubFromBytes32"),
  (oracleFailure (context.poseidon2 0 0 0), "poseidon2")].all fun (message, name) =>
    message == s!"source tests do not provide {name}\n  pay(amount=7) at Contract.lean:12:5"

#guard oracleFailure (α := Nat) (.error "state transition guard failed") == missingFunction ctx

private def replayOrder : Check Unit := do
  for n in [7, 3, 8] do
    let call := { sample with inputs := [("secret", .native 73), ("amount", .native n)] }
    discard (call.check ctx {cells := [("price", .native n)]} fun _ => pure ())

#guard match replayOrder.run #[] with
  | .error _ => false
  | .ok (_, calls) =>
    let order := (calls.filter (!·.isDeployment)).toList.map (·.json) |>.map (fun call => do
      let inputs ← call.getObjVal? "inputs"
      let before ← call.getObjVal? "before"
      let after ← call.getObjVal? "after"
      pure (← inputs.getObjValAs? String "amount", ← before.getObjValAs? String "price",
        before == after, ← call.getObjValAs? Bool "refused"))
    order.map Except.toOption ==
      [some ("7", "7", true, true), some ("3", "3", true, true), some ("8", "8", true, true)]

private def steps : Noctium.Contract := {
  name := "Steps"
  state := [{ name := "price", kind := .cell .native }]
  constructor := some { initializers := [⟨"price", .scalar .native, .scalar (.native 5)⟩] }
  entrypoints := [
    { name := "start", circuit := sample.entry.circuit
      effects := [.writeCell "price" .native (.native 8),
        .require (.eq (.ref "amount" : Noctium.Expr .native) (.native 7))] },
    { name := "finish", circuit := sample.entry.circuit
      effects := [.readCell "price" "old" .native,
        .require (.eq (.ref "old" : Noctium.Expr .native) (.native 8)),
        .writeCell "price" .native (.native 9)] }]
}

test_interface steps

private def start (amount : Nat) := steps.start (amount := amount) (secret := 73)
private def finish := steps.finish (amount := 7) (secret := 73)

private def generated : SequenceConfig steps := {
  seed := 42
  runs := 6
  depth := 8
  replayRun := 2
  calls := [fun g => start (randNat g 6 7).1, fun _ => finish]
  invariants := [("initialized", fun s => (steps.price s).isSome)]
}

private def trial (config : SequenceConfig steps) := sequences "steps" steps.deploy config

private def broken := trial { generated with invariants := generated.invariants ++
  [("never nine", fun s => steps.price s != some 9)] }

#guard (trial generated).result.isOk
#guard failure broken ==
  "invariant never nine failed, shortened to 2 calls: start(amount=7) -> finish(amount=7)"
#guard match broken.failureReplay with
  | none => false
  | some record => match record.run #[] with
    | .error _ => false
    | .ok (_, calls) =>
      ((calls.filter (!·.isDeployment)).toList.map (·.json)).map (fun row => ((row.getObjValAs? String "operation").toOption,
        ((row.getObjVal? "after").bind (·.getObjValAs? String "price")).toOption)) ==
        [(some "start", some "8"), (some "finish", some "9")]

#guard failure (trial { generated with runs := 0 }) == "Sequence runs is zero. Set runs to at least 1."
#guard failure (trial { generated with replayRun := 0 }) ==
  "Sequence replayRun starts at 1. Choose a positive run number."
#guard failure (trial { generated with calls := [] }) == "Sequence calls is empty. Add a call generator."
#guard failure (trial { generated with invariants := [("", fun _ => true)] }) ==
  "Sequence invariant 1 needs a nonempty label."
#guard failure (trial { generated with invariants := [("a", fun _ => true), ("a", fun _ => true)] }) ==
  "Sequence invariant 2 repeats a label. Choose a unique label."
#guard failure (trial { generated with depth := 0 }) == "Sequence depth is zero. Set depth to at least 1."
#guard failure (trial { generated with replayRun := 7 }) == "Sequence replayRun exceeds runs. Choose a run from 1 through runs."
#guard failure (trial { generated with invariants := [] }) ==
  "Sequence invariants is empty. Add an invariant."
#guard failure (trial { generated with calls := generated.calls ++ generated.calls }) ==
  "Sequence call 3 repeats an entry. Use one generator per entry."
#guard failure (trial { generated with calls := [fun _ => {finish with request := sample}] }) == "unknown call pay"
#guard failure (trial { generated with calls := [fun _ => {start 7 with request := {(start 7).request with inputs := [("secret", .native 73)]}}] }) ==
  "evaluation failed at start(): missing input 'amount'\n  start() at Contract.lean:2:1"

#guard (trial generated).name ==
  "steps (seed 42) source: 6 sequences of length 8, 15 accepted, 33 refused, replay run 2"
#guard failure (trial { generated with calls := [fun _ => finish] }) ==
  "6 sequences of length 8, 0 accepted, 48 refused, never accepted: finish"
#guard failure (trial { generated with depth := 1, calls :=
    [fun _ => start 7, fun _ => finish] }) ==
  "6 sequences of length 1, 4 accepted, 2 refused, never accepted: finish"

private def replayTrace (test : Test) : Except String (List (String × Bool × String)) := do
  let (_, calls) ← test.check.run #[]
  ((calls.filter (!·.isDeployment)).toList.map (·.json)).mapM fun row => do
    let before ← row.getObjVal? "before"
    let after ← row.getObjVal? "after"
    let refused ← row.getObjValAs? Bool "refused"
    if refused && before != after then throw "refused call changed state"
    return (← row.getObjValAs? String "operation", refused, ← before.getObjValAs? String "price")

#guard (replayTrace (trial generated)).toOption == some [
  ("finish", true, "5"), ("start", true, "5"), ("finish", true, "5"), ("start", true, "5"),
  ("start", true, "5"), ("start", false, "5"), ("start", true, "8"), ("start", false, "8")]
#guard (replayTrace (trial { generated with seed := 43 })).toOption !=
  (replayTrace (trial generated)).toOption

#guard broken.name == "steps (seed 42) source: 1 sequence of length 7, 2 accepted, 5 refused"
#guard failure (trial { generated with runs := 1, replayRun := 1, depth := 1, calls := [fun _ => finish] }) ==
  "1 sequence of length 1, 0 accepted, 1 refused, never accepted: finish"

#guard broken.sequenceResult.map Lean.toJson == some (Lean.Json.mkObj [
  ("seed", 42), ("runs", 6), ("depth", 8), ("attemptedRuns", 1),
  ("accepted", 2), ("refused", 5), ("failure", "never nine"),
  ("shortSequence", Lean.toJson ["start(amount=7)", "finish(amount=7)"])])

#guard (trial generated).sequenceResult.map Lean.toJson == some (Lean.Json.mkObj [
  ("seed", 42), ("runs", 6), ("depth", 8), ("attemptedRuns", 6),
  ("accepted", 15), ("refused", 33), ("failure", .null), ("shortSequence", .arr #[])])

open scoped Noctium

noctium_circuit rewardInputs where
  private base : UInt 8
  private bonus : UInt 8
  output amount : UInt 16 := disclose(add(base, bonus))
  assert base > 0, "empty base"
end

noctium_contract Reward where
  cell limit : UInt 16
  constructor() where
    initialize limit := 100
  end
  entry claim uses rewardInputs where
    read limit as left
    assert amount <= left, "reserve too low"
  end
  entry quote uses rewardInputs where
    assert amount > 0, "empty quote"
  end
end

test_interface Reward

private def claim (base : Nat) := Reward.claim (base := base) (bonus := 3)

private def localnetTrace : Check Unit := do
  let initial ← Reward.deploy
  let paid ← call initial (claim 9)
  let kept ← refuse paid "reserve too low" (claim 99)
  discard (refuse kept "empty base" (claim 0))

#guard match localnetTrace.run #[] with
  | .error _ => Bool.false
  | .ok (_, rows) =>
    rows.all (fun row => (row.json.getObjVal? "message").isOk == Bool.false) &&
    (rows.filter (!·.isDeployment)).toList.map (fun row => (row.localnetJson.getObjValAs? String "message").toOption) ==
      [none, some "reserve too low", some "empty base"]

#guard match (trial generated).check.run #[] with
  | .error _ => Bool.false
  | .ok (_, rows) =>
    rows.toList.filterMap (fun row => (row.localnetJson.getObjValAs? String "message").toOption) ==
      List.replicate 6 "state transition guard failed"

#guard (unit "typed outputs" do
  let initial ← Reward.deploy
  unless Reward.claim.amount initial == none do throw "output before call"
  let paid ← call initial (claim 9)
  unless Reward.claim.amount paid == some 12 do throw "wrong payout"
  unless Reward.quote.amount paid == none do throw "wrong operation"
  let kept ← refuse paid "reserve too low" (claim 99)
  unless Reward.claim.amount kept == none do throw "stale output").result.isOk

private def firstFailure (action : Action Reward) (expected : Option String := none) : String :=
  failure (unit "claim" do
    let initial ← Reward.deploy
    match expected with
    | none => discard (call initial action)
    | some message => discard (refuse initial message action))

#guard (firstFailure (claim 300)).contains "call input 1 'base': use a UInt from 0 through 255."
#guard (firstFailure (claim 99)).contains "unexpected refusal: reserve too low"
#guard (firstFailure (claim 0)).contains "unexpected refusal: empty base"
#guard (firstFailure (claim 99) (some "typo")).contains "expected refusal: typo, actual: reserve too low"
#guard (firstFailure (claim 9) (some "timeout")).contains "expected refusal: timeout, actual: accepted"

#guard (failure (sequences "bad input" Reward.deploy {
  seed := 1, runs := 1, depth := 1
  calls := [fun _ => claim 300]
  invariants := [("unused", fun _ => Bool.true)]
})).contains "call input 1 'base': use a UInt from 0 through 255."

#guard (failure (unit "constructor range" (discard
  (deployContract Reward [("limit", .uint 255 300)] [])))) == "constructor input 1 'limit': use a UInt from 0 through 255."
#guard (failure (unit "wallet range" (discard
  (deployContract Reward [] [("key", .bytes 1 [256])])))) == "wallet input 1 'key', byte 1: use an integer from 0 through 255."

noctium_circuit lockInputs where
  private pin : UInt 8
  private nonce : Native
  private key : Bytes32
  private flag : Bool
  public account : UInt 8
  public now : UInt 32
end

noctium_contract Locks where
  map lockedUntil : UInt 8 => UInt 32
  map remaining : UInt 8 => UInt 16
  entry unchecked uses lockInputs where
    read lockedUntil[account] as deadline
    assert deadline <= now, "locked"
  end
  entry checked uses lockInputs where
    member lockedUntil[account] as known
    assert known, "unknown account"
    when known read lockedUntil[account] as deadline
    assert deadline <= now, "locked"
  end
  entry debit uses lockInputs where
    insert remaining[account] := cast(UInt 16, now - 1)
  end
  entry denied uses lockInputs where
    assert flag, "denied"
  end
end

test_interface Locks

private def lockFailure (action : Action Locks) : String :=
  failure (unit "lock" do discard (call (← Locks.deploy) action))

private def bytes := List.replicate 32 73

private def mapSetupFailure (state : Noctium.LedgerState) : String :=
  let action := Locks.unchecked 173 3567190281 (List.replicate 32 173) Bool.false 2 10
  failure (unit "map setup" do
    let initial ← Locks.deploy
    discard (call {initial with ledger := state} action))

#guard (mapSetupFailure {}).contains "Map absent. Initialize the map before this call."
#guard (mapSetupFailure {maps := [("lockedUntil", [(.uint 255 2, .native 3567190281)])]}).contains
  "Stored value has the wrong type."
#guard (mapSetupFailure {maps := [("lockedUntil", [(.uint 255 2, .uint (2^32-1) (2^32))])]}).contains
  "Invalid stored value."
#guard !(mapSetupFailure {}).contains "3567190281" && !(mapSetupFailure {}).contains "173"

#guard (lockFailure (Locks.unchecked 73 73 bytes Bool.false 2 10)).contains
  "Key absent. Use 'member ... as known' then 'assert known, \"unknown account\"' before a plain 'read'. To start at zero, use 'when known read'."
#guard (unit "missing account stays refused" do
  discard (refuse (← Locks.deploy) "unknown account" (Locks.checked 73 73 bytes Bool.false 2 10))).result.isOk

#guard (lockFailure (Locks.debit 73 73 bytes Bool.false 2 0)).contains
  "Subtraction below zero. Write 'assert b <= a' above a - b."
#guard (lockFailure (Locks.debit 73 73 bytes Bool.false 2 65537)).contains "Check the cast range."

#guard lockFailure (Locks.denied 300 73 bytes Bool.false 2 10) ==
  "call input 1 'pin': use a UInt from 0 through 255.\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 (2^256) bytes Bool.false 2 10) ==
  s!"call input 2 'nonce': use a Native from 0 through {Noctium.Testing.context.modulus - 1}.\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 73 (List.replicate 32 300) Bool.false 2 10) ==
  "call input 3 'key', byte 1: use an integer from 0 through 255.\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 73 [73] Bool.false 2 10) ==
  "call input 3 'key': supply exactly 32 bytes.\n  denied(account=2, now=10)"
#guard (lockFailure (Locks.denied 73 73 bytes Bool.false 2 10)).contains
  "unexpected refusal: denied (expected acceptance)\nhelp: Compare the test caller, inputs and starting state with the failing check.\n  denied(account=2, now=10) at"

#guard [Noctium.PrivateOriginKind.parameter, .provider, .privateState].all fun origin =>
  let action := Locks.denied 300 73 bytes Bool.false 2 10
  let op := action.request.entry
  let op := {op with circuit := {op.circuit with privateOrigins := [("pin", origin)]}}
  let contract := {Locks with entrypoints := [op]}
  failure (unit "origin" do
    let initial ← deployContract contract [] []
    let changed : Action contract :=
      {action with request := {action.request with «entry» := op}}
    discard (refuse initial "denied" changed)) ==
    "call input 1 'pin': use a UInt from 0 through 255.\n  denied(account=2, now=10)"

noctium_circuit pingInputs where
  private amount : UInt 8
  output next : UInt 16 := disclose(add(amount, 1))
  assert amount > 0, "empty ping"
end

noctium_contract LeftOwner where
  cell total : UInt 16
  set seen : UInt 16
  map stored : UInt 16 => UInt 16
  entry ping uses pingInputs where
    write total := next
  end
end

noctium_contract RightOwner where
  cell total : UInt 16
  set seen : UInt 16
  map stored : UInt 16 => UInt 16
  entry ping uses pingInputs where
    write total := 99
  end
end

test_interface LeftOwner
test_interface RightOwner

#guard (unit "each contract runs its own entry" do
  let left ← call (← LeftOwner.deploy) (LeftOwner.ping 7)
  let right ← call (← RightOwner.deploy) (RightOwner.ping 7)
  unless LeftOwner.total left == some 8 && RightOwner.total right == some 99 do
    throw "wrong write"
  discard (refuse left "empty ping" (LeftOwner.ping 0))
  discard (refuse right "empty ping" (RightOwner.ping 0))).result.isOk

section
variable (left : Snapshot LeftOwner) (right : Snapshot RightOwner)

#guard_msgs(drop info) in #check call left (LeftOwner.ping 7)
#guard_msgs(drop info) in #check_failure call left (RightOwner.ping 7)
#guard_msgs(drop info) in #check refuse left "empty ping" (LeftOwner.ping 0)
#guard_msgs(drop info) in #check_failure refuse left "empty ping" (RightOwner.ping 0)
#guard_msgs(drop info) in #check LeftOwner.ping.next left
#guard_msgs(drop info) in #check_failure LeftOwner.ping.next right
#guard_msgs(drop info) in #check LeftOwner.total left
#guard_msgs(drop info) in #check_failure LeftOwner.total right
#guard_msgs(drop info) in #check LeftOwner.seen left 7
#guard_msgs(drop info) in #check_failure LeftOwner.seen right 7
#guard_msgs(drop info) in #check LeftOwner.stored left 7
#guard_msgs(drop info) in #check_failure LeftOwner.stored right 7
end

private def pings (action : StdGen → Action LeftOwner) : SequenceConfig LeftOwner := {
  seed := 1, runs := 1, depth := 1, calls := [action]
  invariants := [("written", fun state => (LeftOwner.total state).isSome)]
}

#guard_msgs(drop info) in #check sequences "pings" LeftOwner.deploy (pings fun _ => LeftOwner.ping 7)
#guard_msgs(drop info) in #check_failure sequences "pings" RightOwner.deploy (pings fun _ => LeftOwner.ping 7)
#guard_msgs(drop info) in #check_failure pings fun _ => RightOwner.ping 7
#guard_msgs(drop info) in #check scenario "pings" LeftOwner.deploy [7] (call · <| LeftOwner.ping ·) (LeftOwner.ping ·)
#guard_msgs(drop info) in
#check_failure scenario "pings" LeftOwner.deploy [7] (call · <| LeftOwner.ping ·) (RightOwner.ping ·)

noctium_circuit shiftedRules where
  public n : UInt 32
  let m : UInt 32 := n
  assert n <= 10, "first limit"
  output r : UInt 32 := assert(n <= 20, "second limit", m)
end

noctium_contract RuleSite where
  cell total : UInt 32
  constructor(initial : UInt 32) where
    initialize total := initial
    assert initial > 0, "initial must be positive"
    assert initial <= 10, "initial too high"
  end
  entry shift uses shiftedRules where
    write total := r
  end
end

test_interface RuleSite

private def expectShift (message : String) (action := RuleSite.shift 11) := unit "shift" do
  discard (refuse (← RuleSite.deploy 1) message action)

#guard (expectShift "first limit").result.isOk
#guard (failure (expectShift "second limit")).contains "expected refusal: second limit, actual: first limit"
#guard (failure (expectShift "first limit" { RuleSite.shift 11 with constraints := [] })).contains
  "cannot tell which rule"
#guard (failure (expectShift "second limit" { RuleSite.shift 11 with
  constraints := [(1, "second limit", "", 1, 1), (1, "first limit", "", 1, 1)] })).contains "cannot tell which rule"
#guard (failure (unit "zero" do discard (RuleSite.deploy 0))).contains "initial must be positive"
#guard (failure (unit "large" do discard (RuleSite.deploy 11))).contains "initial too high"

private def shiftedSequence := sequences "positions" (RuleSite.deploy 1) {
  seed := 42, runs := 1, depth := 12
  calls := [fun g => RuleSite.shift (randNat g 10 11).1]
  invariants := [("ok", fun _ => Bool.true)]
}

#guard match shiftedSequence.check.run #[] with
  | .error _ => Bool.false
  | .ok (_, rows) =>
    let names := rows.toList.filterMap (·.refusalMessage)
    !names.isEmpty && names.all (· == "first limit")

noctium_circuit rulesBeforeBytes where
  public y : Native
  public n : UInt 8
  assert y == y, "always true"
  assert y == 3, "must be three"
  let b : Bytes32 := toBytes32(cast(Native, n - uint(1)))
end

noctium_circuit rulesBeforeUInt where
  public y : Native
  public n : UInt 8
  assert y == y, "always true"
  assert y == 3, "must be three"
  let z : UInt 8 := n
end

noctium_contract TrailingLet where
  entry bytesCase uses rulesBeforeBytes where
  end
  entry uintCase uses rulesBeforeUInt where
  end
end

test_interface TrailingLet

private def trailingRefusal (action : Action TrailingLet) (message : String) := unit "trailing let" do
  discard (refuse (← TrailingLet.deploy) message action)

#guard [TrailingLet.bytesCase 4 2, TrailingLet.uintCase 4 2].all fun action =>
  (trailingRefusal action "must be three").result.isOk &&
  (failure (trailingRefusal action "always true")).contains "expected refusal: always true, actual: must be three"

noctium_contract DeploymentRules where
  cell value : UInt 8
  constructor(n : UInt 8, enabled : Bool) where
    initialize value := n
    if enabled then { assert n == 7, "branch seven" } else { }
    checkNumber(n)
  end
  noctium_function checkNumber(x : UInt 8) : Unit where
    assert x == 7, "function seven"
  end
  entry inspect uses rulesBeforeUInt where end
end

test_interface DeploymentRules

#guard (failure (unit "branch" do discard (DeploymentRules.deploy 4 Bool.true))).contains "branch seven"
#guard (failure (unit "function" do discard (DeploymentRules.deploy 4 Bool.false))).contains "function seven"
#guard (failure (expectShift "second limit")).contains "ProjectTesting.lean:463:"
#guard (sample.privateFailure {} .counterUnderflow).contains "Counter"
#guard (sample.privateFailure {} .emptyList).contains "empty"
#guard (sample.privateFailure {} .castRange).contains "cast"
#guard (sample.privateFailure {} (classify (encodeIssue .expressionAssertion)).code).contains "inside an expression"

noctium_uint_type SmallAmount := UInt 8

noctium_circuit smallSum where
  public x : SmallAmount
  public y : SmallAmount
  output total : SmallAmount := add(x, y)
end

noctium_circuit narrowing where
  public value : Native
  output small : UInt 64 := cast(UInt 64, value)
end

noctium_circuit noInputs where
end

noctium_contract CallMistakes where
  map stored : UInt 8 => UInt 8
  counter count
  entry sum uses smallSum where
  end
  entry narrow uses narrowing where
  end
  entry lookup uses noInputs where
    read stored[1] as found
  end
  entry lower uses noInputs where
    decrement count by 1
  end
end

test_interface CallMistakes

private def callMistake (action : Action CallMistakes) : String :=
  (failure (unit "mistake" do discard (call (← CallMistakes.deploy) action))).takeWhile (· != '\n') |>.toString

#guard (unit "sum at the limit" do discard (call (← CallMistakes.deploy) (CallMistakes.sum 200 55))).result.isOk
#guard callMistake (CallMistakes.sum 255 1) ==
  "A cast, sum or product exceeds its type’s range. Assert the limit before it."
#guard callMistake (CallMistakes.narrow (2 ^ 64)) ==
  "A cast, sum or product exceeds its type’s range. Assert the limit before it."
#guard callMistake CallMistakes.lookup == "missing map key in 'stored'"
#guard callMistake CallMistakes.lower ==
  "Counter subtraction below zero. Check the balance before decrementing."
