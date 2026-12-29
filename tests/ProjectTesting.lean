import Noctium.Testing

open Noctium.Testing

private def failure (test : Test) : String :=
  match test.result with
  | .ok _ => "unexpected success"
  | .error reason => reason

#guard failure (unit "only time" (warp 0)) == "no typed calls recorded"
#guard failure (unit "rewind" do warp 9; warp 8) == "block time cannot go backwards from 9 to 8 seconds"
#guard failure (unit "overflow" (warp (2 ^ 64))) == "block time must fit UInt 64 seconds"
#guard failure (unit "empty" (pure ())) == "no typed calls recorded"
#guard failure (property "noop" [1] fun _ => pure ()) == "no typed calls recorded"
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
#guard missingFunction ctx == "private call failed\n  pay(amount=7) at Contract.lean:12:5"

#guard [
  ("qualified Jubjub point-validation oracle is unavailable", "jubjub.pointValid"),
  ("qualified Jubjub coordinate oracle is unavailable", "jubjubFromCoordinates"),
  ("qualified Jubjub generator-multiplication oracle is unavailable", "jubjubMulGenerator"),
  ("qualified Jubjub multiplication oracle is unavailable", "jubjubMul"),
  ("qualified Jubjub addition oracle is unavailable", "jubjubAdd"),
  ("qualified Jubjub negation oracle is unavailable", "jubjubNeg"),
  ("qualified hash_to_curve oracle is unavailable", "hashToCurve"),
  ("qualified foreign point-addition oracle is unavailable", "foreign.pointAdd"),
  ("qualified foreign point-multiplication oracle is unavailable", "curveMul"),
  ("qualified foreign generator-multiplication oracle is unavailable", "curveMulGenerator"),
  ("qualified foreign point-serialization oracle is unavailable", "foreign.pointToBytes"),
  ("qualified foreign point-decoding oracle is unavailable", "foreign.pointFromBytes"),
  ("qualified transient_hash oracle is unavailable", "transientHash"),
  ("qualified Bytes32 persistent-hash oracle is unavailable", "persistentHash32"),
  ("qualified FAB Compress oracle is unavailable", "opaqueBytesCompress"),
  ("qualified SHA-512 oracle is unavailable", "sha512"),
  ("qualified Keccak-256 oracle is unavailable", "keccak256"),
  ("qualified Jubjub byte-serialization oracle is unavailable", "jubjubToBytes32"),
  ("qualified Jubjub byte-decoding oracle is unavailable", "jubjubFromBytes32"),
  ("unsupported test oracle: poseidon2", "poseidon2"),
  ("reference evaluator does not execute cross-contract claims", "claimContractCall"),
  ("missing execution contract address", "readSelf")].all fun (reason, name) =>
    missingFunction {ctx with poseidon2 := fun _ _ _ => .error reason} ==
      s!"source tests do not provide {name}\n  pay(amount=7) at Contract.lean:12:5"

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

#guard failure (trial { generated with depth := 0 }) == "invalid sequence bounds or replay run"
#guard failure (trial { generated with replayRun := 7 }) == "invalid sequence bounds or replay run"
#guard failure (trial { generated with invariants := [] }) ==
  "provide distinct named calls and invariants"
#guard failure (trial { generated with calls := generated.calls ++ generated.calls }) ==
  "provide distinct named calls and invariants"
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

#guard (firstFailure (claim 300)).contains "input base exceeds limit 255"
#guard (firstFailure (claim 99)).contains "unexpected refusal: reserve too low"
#guard (firstFailure (claim 0)).contains "unexpected refusal: empty base"
#guard (firstFailure (claim 99) (some "typo")).contains "expected refusal: typo, actual: reserve too low"
#guard (firstFailure (claim 9) (some "timeout")).contains "expected refusal: timeout, actual: accepted"

#guard (failure (sequences "bad input" Reward.deploy {
  seed := 1, runs := 1, depth := 1
  calls := [fun _ => claim 300]
  invariants := [("unused", fun _ => Bool.true)]
})).contains "input base exceeds limit 255"

#guard (failure (unit "constructor range" (discard
  (deployContract Reward [("limit", .uint 255 300)] [])))) == "input limit exceeds limit 255"
#guard (failure (unit "wallet range" (discard
  (deployContract Reward [] [("key", .bytes 1 [256])])))) == "input key exceeds limit 255"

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
    insert remaining[account] := cast(UInt 16, sub(now, 1))
  end
  entry denied uses lockInputs where
    assert flag, "denied"
  end
end

test_interface Locks

private def lockFailure (action : Action Locks) : String :=
  failure (unit "lock" do discard (call (← Locks.deploy) action))

private def bytes := List.replicate 32 73

#guard (lockFailure (Locks.unchecked 73 73 bytes Bool.false 2 10)).contains
  "A skipped read gives zero. If a missing entry must fail, assert membership before the read."
#guard (unit "missing account stays refused" do
  discard (refuse (← Locks.deploy) "unknown account" (Locks.checked 73 73 bytes Bool.false 2 10))).result.isOk

#guard (lockFailure (Locks.debit 73 73 bytes Bool.false 2 0)).contains
  "Subtraction below zero. Assert b <= a and guard the write with 'when b <= a' for sub(a, b)."
#guard (lockFailure (Locks.debit 73 73 bytes Bool.false 2 65537)).contains "Check the cast range."

#guard lockFailure (Locks.denied 300 73 bytes Bool.false 2 10) ==
  "input pin exceeds limit 255\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 (2^256) bytes Bool.false 2 10) ==
  s!"input nonce exceeds limit {Noctium.Testing.context.modulus - 1}\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 73 (List.replicate 32 300) Bool.false 2 10) ==
  "input key exceeds limit 255\n  denied(account=2, now=10)"
#guard lockFailure (Locks.denied 73 73 [73] Bool.false 2 10) ==
  "input key expected 32 bytes\n  denied(account=2, now=10)"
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
    "input pin exceeds limit 255\n  denied(account=2, now=10)"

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
