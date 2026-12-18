import proofs.SDKPairWitnessElaboration
import proofs.SDKPairArgumentsVerification

namespace Noctium.SDKPairArgumentsElaborationControls

open SDKPairWitnessElaboration (frame)

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def run (entrypoint : Entrypoint) (env : EvalEnv) : Except String (EvalEnv × LedgerState) :=
  entrypoint.run context env (SDKPairWitnessVerification.ledger 17)

private def accept (expected amount : Nat) (flag : _root_.Bool) : Except String Unit := do
  let env := frame (.uint 255 expected) (.native amount) (.native flag.toNat)
    (.native expected) (.native 1)
  let selected : EvalEnv := [("request.amount", .native amount), ("request.okay", .native flag.toNat)]
  unless SDKPairArgumentsVerification.selectedArguments env == some selected do
    throw "PairCallArguments selected different arguments"
  let (witnessOut, witnessState) ← run SDKPairWitnessVerification.subject.entry env
  let (argumentsOut, argumentsState) ← run SDKPairArgumentsVerification.subject.entry env
  let disclosed : EvalEnv := [("result.amount", .native expected), ("result.okay", .native 1)]
  let after : LedgerState := {cells := [("total", .uint 255 expected)]}
  unless witnessOut == disclosed && argumentsOut == disclosed ++ [("amount", .uint 255 expected)] do
    throw "wrong disclosure or UInt8 amount return"
  unless witnessState == after && argumentsState == after do
    throw "wrong state after a matching reply"

private def reject (name : String) (env : EvalEnv) (reason : String) : Except String Unit := do
  let .error witnessError := run SDKPairWitnessVerification.subject.entry env
    | throw s!"PairWitness accepted {name}"
  let .error argumentsError := run SDKPairArgumentsVerification.subject.entry env
    | throw s!"PairCallArguments accepted {name}"
  unless witnessError == reason && argumentsError == reason do
    throw s!"{name} had unexpected refusals: PairWitness '{witnessError}', PairCallArguments '{argumentsError}'"

def check : Except String Unit := do
  unless SDKPairWitnessVerification.subject.entry.callArguments.isEmpty do
    throw "PairWitness selected call arguments"
  for (expected, amount, flag) in [(0, 255, Bool.false), (0, 0, Bool.true),
      (255, 0, Bool.false), (255, 255, Bool.true)] do
    accept expected amount flag

  let x : Value := .uint 255 255
  let lo : Value := .native 0
  let hi : Value := .native 255
  let yes : Value := .native 1
  for (slot, env) in [
      ("expected", frame (.uint 256 255) lo lo hi yes),
      ("request.amount", frame x (.uint 255 0) lo hi yes),
      ("request.okay", frame x lo (.bool Bool.false) hi yes),
      ("$helper7", frame x lo lo x yes),
      ("$helper8", frame x lo lo hi (.bool Bool.true))] do
    reject s!"wrong type tag at {slot}" env s!"input type mismatch for '{slot}'"
  reject "public UInt8 overflow" (frame (.uint 255 256) lo lo hi yes) "noncanonical input 'expected'"
  for (name, env) in [
      ("request UInt8 overflow", frame x (.native 256) lo hi yes),
      ("request Bool overflow", frame x lo (.native 2) hi yes),
      ("reply UInt8 overflow", frame x lo lo (.native 256) yes),
      ("reply Bool overflow", frame x lo lo hi (.native 2))] do
    reject name env "scalar conversion exceeds unsigned bound"
  reject "wrong reply amount" (frame x lo lo (.native 254) yes) "circuit constraint failed"
  reject "false reply bit" (frame x lo lo hi lo) "circuit constraint failed"

end Noctium.SDKPairArgumentsElaborationControls

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "expected no arguments")
  IO.ofExcept Noctium.SDKPairArgumentsElaborationControls.check
  IO.println "PairWitness and PairCallArguments passed 4 raw-frame boundary checks and 12 refusals."
