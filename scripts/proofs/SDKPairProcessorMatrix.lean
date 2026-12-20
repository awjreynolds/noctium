import proofs.SDKPairArgumentsPolicy
import proofs.SDKPairWitnessControl

namespace SDKPairProcessorMatrix

open Noctium
open SDKPairWitnessVerification (Request ledger)

private def sourceContext : EvalContext :=
  { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unexpected poseidon2" }

private def row (r : Request) : Except String String := do
  let columns := [
    toString r.expected.val, toString r.request.amount.val, toString r.request.okay.toNat,
    toString r.answer.amount.val, toString r.answer.okay.toNat]
  let label := String.intercalate "/" columns
  let observation := SDKPairWitnessControl.interpret r
  unless observation.providerView == ((r.request.amount, r.request.okay), (r.answer.amount, r.answer.okay)) do
    throw s!"{label}: incorrect provider request or reply"
  let witnessEntry := SDKPairWitnessVerification.subject.entry
  let arguments := SDKPairArgumentsVerification.subject.entry
  unless witnessEntry.callArguments.isEmpty &&
      SDKPairArgumentsVerification.selectedArguments r.env ==
        some [("request.amount", .native r.request.amount.val), ("request.okay", .native r.request.okay.toNat)] do
    throw s!"{label}: incorrect selected call arguments"
  let before := ledger r.request.amount
  let witnessRun := witnessEntry.run sourceContext r.env before
  let argumentsRun := arguments.run sourceContext r.env before
  let status ← if r.answer.amount == r.expected && r.answer.okay then do
    unless observation.disclosed == some (r.expected, Bool.true) &&
        observation.writes == [("cache/last", r.expected)] do
      throw s!"{label}: incorrect provider disclosure or staged write"
    let disclosed : EvalEnv := [("result.amount", .native r.expected.val), ("result.okay", .native 1)]
    let after := ledger r.expected
    let .ok (witnessOut, witnessAfter) := witnessRun
      | throw s!"{label}: PairWitness rejected a matching reply"
    unless witnessOut == disclosed && witnessAfter == after do
      throw s!"{label}: incorrect PairWitness outputs or ledger"
    let .ok (argumentsOut, argumentsAfter) := argumentsRun
      | throw s!"{label}: PairCallArguments rejected a matching reply"
    unless argumentsOut == disclosed ++ [("amount", .uint 255 r.expected.val)] &&
        argumentsAfter == after do
      throw s!"{label}: incorrect PairCallArguments return or ledger"
    pure "completed"
  else do
    unless observation.disclosed.isNone && observation.writes.isEmpty do
      throw s!"{label}: unexpected provider disclosure or staged write"
    let .error "circuit constraint failed" := witnessRun
      | throw s!"{label}: PairWitness did not refuse the reply with a failed constraint"
    let .error "circuit constraint failed" := argumentsRun
      | throw s!"{label}: PairCallArguments did not refuse the reply with a failed constraint"
    pure "failed"
  return String.intercalate "\t" (columns ++ [status])

def matrix : Except String (Array String) := do
  let samples : List (Fin 256) := [0, 1, 14, 255]
  let flags : List _root_.Bool := [Bool.false, Bool.true]
  let mut rows := #[]
  for expected in samples do
    for amount in samples do
      for flag in flags do
        for replyAmount in [expected, expected + 1] do
          for replyFlag in flags do
            rows := rows.push (← row ⟨expected, ⟨amount, flag⟩, ⟨replyAmount, replyFlag⟩⟩)
  return rows

end SDKPairProcessorMatrix

def main : IO Unit := do
  for line in ← IO.ofExcept SDKPairProcessorMatrix.matrix do
    IO.println line
