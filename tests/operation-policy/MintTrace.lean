import examples.openzeppelin.ConfidentialToken

/- Run fixed public calls through the source mint. Curve and hash results are
arithmetic stand-ins, so the trace covers source behaviour only. This file
imports the contract alone and still runs after an edit breaks its proofs. -/
namespace MintTrace
open Noctium

private def word (n : Nat) : List Nat := n :: List.replicate 31 0
private def cap : Nat := 2 ^ 128 - 1
private def alice : Value := .bytes 32 (word 9)

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
  persistentHash32 := fun bytes => .ok (word (if bytes[39]? == some 98 then 2 else 3))
  jubjub := {
    pointValid := fun _ => .ok ()
    fromCoordinates := fun x y => .ok (x, y)
    mulGenerator := fun k => .ok (k, 2 * k)
    mul := fun p k => .ok (p.1 * k, p.2 * k)
    add := fun p q => .ok (p.1 + q.1, p.2 + q.2) } }

private def initial (supply : Nat) : LedgerState := {
  cells := [("initialized", .bool Bool.true), ("totalSupply", .uint cap supply)]
  trees := [
    ("encryptionKeys", .map [(alice, .composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native 5, .native 7])]),
    ("pending", .map [(alice, .composite
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.native 1, .native 5, .native 3, .native 4])]),
    ("memos", .map []), ("creditEpochs", .map []),
    ("balances", .map []), ("escrow", .map []), ("escrowSpendEpochs", .map [])] }

private def ciphertext (state : LedgerState) : Except String (List Nat) := do
  let some (.map entries) := state.trees.lookup "pending" | throw "missing pending"
  let some (.composite _ [.native a, .native b, .native c, .native d]) := entries.lookup alice
    | throw "missing ciphertext"
  return [a, b, c, d]

private def call (state : LedgerState) (value epoch keyX : Nat) :
    Except String (EvalEnv × LedgerState) := do
  let some mint := OpenZeppelinPort.ConfidentialToken.entrypoints.find? (·.name == "mint")
    | throw "missing mint"
  let [a, b, c, d] ← ciphertext state | throw "invalid ciphertext"
  mint.run context [("recipient", alice), ("value", .uint cap value),
    ("recipientPk", .jubjubPoint keyX 7), ("previousC1X", .native a), ("previousC1Y", .native b),
    ("previousC2X", .native c), ("previousC2Y", .native d),
    ("epoch", .uint (2 ^ 64 - 1) epoch), ("$helper8", .bytes 32 (word 17))] state

private def number (n : Nat) : Lean.Json := Lean.toJson (toString n)

/-- Report the outcome, supply, ciphertext coordinates and credit epoch. -/
private def row (before : LedgerState) (result : Except String (EvalEnv × LedgerState)) :
    Except String Lean.Json := do
  let (outcome, state) := match result with
    | .ok (_, after) => ("accepted", after)
    | .error message => (message, before)
  let some (.uint _ supply) := state.cells.lookup "totalSupply" | throw "missing supply"
  let some (.map epochs) := state.trees.lookup "creditEpochs" | throw "missing epochs"
  let epoch ← match epochs.lookup alice with
    | none => pure 0
    | some (.scalar (.uint _ n)) => pure n
    | _ => throw "invalid epoch"
  return .arr #[Lean.toJson outcome, number supply,
    .arr ((← ciphertext state).map number).toArray, number epoch]

/-- Two mints, then a repeated epoch, a wrong key and a mint above the cap. -/
def trace : Except String Lean.Json := do
  let start := initial 10
  let first := call start 4 1 5
  let (_, next) ← first
  return .arr #[← row start first, ← row next (call next 6 2 5), ← row next (call next 6 1 5),
    ← row next (call next 6 2 8), ← row (initial cap) (call (initial cap) 1 1 5)]

end MintTrace

def main : IO Unit := do
  IO.println (← IO.ofExcept MintTrace.trace).compress
