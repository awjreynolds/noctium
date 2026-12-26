import proofs.SDKApprovalIdentity
import Lean

open Lean Noctium.SDKApprovalIdentity

run_cmd do
  let env ← getEnv
  for root in [``validId_iff, ``ask_iff, ``wallet_iff, ``crossed, ``crossed_target, ``stale,
      ``cancelled_before, ``asked_once, ``cancelled_after, ``no_second_decision,
      ``wallet_trace, ``two_services] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing SDK approval theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def target : Noctium.SDKRecovery.Target :=
  ⟨String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b'),
    String.ofList (List.replicate 64 'c')⟩
private def profile := "midnight-ledger-10-zkir-4.0.0-rc.2"

private def controls (event operation : String) : Except String Nat := do
  let expected := subjectOf profile event target
  let r : Request := ⟨expected, 1, "9007199254740993", operation, "wallet", 101⟩
  let p : Prompt := ⟨target.attempt, r.requestId, operation, "wallet", profile⟩
  let seen := ["1"]
  let silent : Result := ⟨seen, []⟩
  let asked : Result := ⟨r.requestId :: seen, [.ask p]⟩
  let approved : Result := ⟨r.requestId :: seen, [.ask p, .wallet r]⟩
  let submit := fun (subject : Subject) (req : Request) =>
    run subject "prepare" seen req .clear (some true) (some req)
  unless decide (submit expected r = approved) do throw "valid request refused or wrong callback projection"
  let wrong := [
    {expected with profile := "other"},
    {expected with attempt := target.transaction},
    {expected with address := target.transaction},
    {expected with event := if event == "Deploy" then "Call" else "Deploy"},
    {expected with attempt := ""}, {expected with address := ""}, {expected with event := ""}]
  for changed in wrong do
    unless decide (submit changed r = silent) &&
        decide (submit expected {r with subject := changed} = silent) do
      throw "crossed expected or pending identity reached approval"
  let noncanonical := [
    {expected with profile := ""}, {expected with event := "Maintain"},
    {expected with attempt := String.ofList (List.replicate 64 'A')},
    {expected with address := String.ofList (List.replicate 63 'c')}]
  for changed in noncanonical do
    unless decide (submit changed {r with subject := changed} = silent) do
      throw "matching malformed subject reached approval"
  let invalid := [{r with abiVersion := 2}, {r with capability := ""},
    {r with operation := "chain.submit.v1"}] ++
    ["", "0", "1", "07", "-1", "+1", "1e1", "18446744073709551616"].map
      (fun id => {r with requestId := id})
  for req in invalid do
    unless decide (submit expected req = silent) do throw "malformed or repeated request reached approval"
  unless decide (run expected "submit" seen r .clear (some true) (some r) = silent) do
    throw "approval outside preparation"
  let check := fun timing reply current => run expected "prepare" seen r timing reply current
  for reply in [some true, some false, none] do
    unless decide (check .beforeDecision reply (some r) = silent) &&
        decide (check .awaitingDecision reply (some r) = asked) &&
        decide (check .beforeWallet reply (some r) = asked) do
      throw "cancellation permitted a callback or wallet handoff"
  for reply in [some false, none] do
    unless decide (check .clear reply (some r) = asked) do throw "refusal or exception reached the wallet"
  let replaced := [none, some {r with metadata := 102}, some {r with requestId := "2"},
    some {r with capability := "new-wallet"}, some {r with operation := "other"}]
  for current in replaced do
    unless decide (check .clear (some true) current = asked) do throw "stale decision reached the wallet"
  pure (2 * wrong.length + noncanonical.length + invalid.length + 1 + 9 + 2 + replaced.length)

private def sequence (event : String) : Except String Unit := do
  let subject := subjectOf profile event target
  let fund : Request := ⟨subject, 1, "1", "funding.native.v1", "funding", 41⟩
  let sign : Request := ⟨subject, 1, "18446744073709551615", "approval.sign.v1", "signing", 42⟩
  let same := {sign with requestId := fund.requestId}
  let step := fun seen r => run subject "prepare" seen r .clear (some true) (some r)
  let first := step [] fund
  let second := step first.seen sign
  unless decide (first.effects = [.ask (prompt fund), .wallet fund]) &&
      decide (second.effects = [.ask (prompt sign), .wallet sign]) &&
      decide (second.seen = [sign.requestId, fund.requestId]) do
    throw "funding and signing lost distinct decisions"
  for prior in [first, run subject "prepare" [] fund .clear (some false) (some fund),
      run subject "prepare" [] fund .awaitingDecision (some true) (some fund)] do
    unless decide (step prior.seen same = ⟨prior.seen, []⟩) do
      throw "funding ID reused for signing"

def main : IO Unit := do
  let mut rejected := 0
  for event in ["Deploy", "Call"] do
    IO.ofExcept (sequence event)
    for operation in ["funding.native.v1", "approval.sign.v1"] do
      rejected := rejected + (← IO.ofExcept (controls event operation))
  IO.println s!"SDK approval identity checked 12 theorems, both service sequences, {rejected} blocked wallet handoffs and 6 cross-service replays."
