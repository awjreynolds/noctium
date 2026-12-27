import Noctium.Compiler
import Noctium.Frontend
import Noctium.Verification.CallCertificate

/-! What the caller certificate covers besides the ticket booth, and what it
refuses although the source and the circuit are correct. -/

open scoped Noctium

noctium_circuit payInputs where
  private count : UInt 32
end

noctium_contract PayShape where
  entry pay uses payInputs arguments [count] where
  end
end

noctium_interface PayCall where
  entry pay accepts [count : UInt 32] yields []
end

noctium_implements PayShape implements PayCall

noctium_circuit callInputs where
  private opening : Native
  private second : Native
  private count : UInt 32
end

/- Two callees, two claims and a native cell. -/
noctium_contract TwoCalls where
  cell left : Bytes32
  cell right : Bytes32
  cell last : Native
  entry both uses callInputs where
    read left as first
    read right as other
    claimContractCall(first,
      disclose(callCommitment(PayShape, PayCall, "pay", opening, [count], [])))
    claimContractCall(other,
      disclose(callCommitment(PayShape, PayCall, "pay", second, [count], [])))
    write last := disclose(cast(Native, count))
  end
end

/- Refused: the certificate has no rule for `require`. -/
noctium_contract Limited where
  cell left : Bytes32
  cell limit : UInt 32
  entry both uses callInputs where
    read left as first
    read limit as most
    assert eq(count, most), "count does not match most"
    claimContractCall(first,
      disclose(callCommitment(PayShape, PayCall, "pay", opening, [count], [])))
  end
end

/- Refused: `again` reads a cell after its write. -/
noctium_contract ReadBack where
  cell left : Bytes32
  cell last : Native
  entry both uses callInputs where
    read left as first
    write last := disclose(opening)
    read last as again
    claimContractCall(first,
      disclose(callCommitment(PayShape, PayCall, "pay", again, [count], [])))
  end
end

/- Refused: the contract also declares a map, which has no slot in the model. -/
noctium_contract Mapped where
  cell left : Bytes32
  map seen : Native => Native
  entry both uses callInputs where
    read left as first
    claimContractCall(first,
      disclose(callCommitment(PayShape, PayCall, "pay", opening, [count], [])))
  end
end

namespace CallCertificateScope
open Lean Noctium Verification Backend NativeRelation

deriving instance ToExpr for Visibility
deriving instance ToExpr for Operand
deriving instance ToExpr for Instruction
deriving instance ToExpr for Program

private def lowered (contract : Contract) (operation : Entrypoint) : Except String Program := do
  let (_, relation) ← (Zkir.lowerPrunedEntrypoint contract.state
    (Passes.pruneEntrypoint operation) .rangeAndAssertions).mapError fun found =>
      Diagnostic.message found
  return (← NativeRelationJson.decodeScalarCall relation).body

def both : Entrypoint := TwoCalls.entrypoints[0]'(by decide)

elab "lowered_calls" : term =>
  match lowered TwoCalls both with
  | .ok program => return toExpr program
  | .error message => throwError message

def calls : Program := lowered_calls

theorem two_calls_checked :
    CallCertificate.check TwoCalls.state both calls = Bool.true := by decide +kernel

private def swapGroups (first second : Nat) (program : Program) : Program :=
  let row := fun index => program.instructions[index]?.getD (.output [])
  {program with instructions := program.instructions.mapIdx fun index instruction =>
    if index = first then row second else if index = second then row first else instruction}

/-- The rows which publish a claim: `push` of a cell with three atoms. -/
private def claimRows : List Nat :=
  calls.instructions.zipIdx.filterMap fun
    | (.impact _ (_ :: _ :: .immediate atoms :: _), index) =>
      if atoms = scalar 3 then some index else none
    | _ => none

private def verdict (contract : Contract) : Except String _root_.Bool := do
  let [operation] := contract.entrypoints | throw "expected one entrypoint"
  return CallCertificate.check contract.state operation (← lowered contract operation)

private def demand (ok : _root_.Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

/-- Relations which behave as the source does and differ in what the caller returns
or in how the ledger ties the call to its proof. `%input_opening` is private. -/
private def outputMutations : List (String × Program) :=
  let returning := fun values : List Operand =>
    calls.instructions.filter (fun row => !(row matches .output _)) ++ [.output values]
  [("a returned private opening", {calls with
      instructions := returning [.reference "%input_opening"], outputArity := 1}),
    ("a returned private opening with no declared output", {calls with
      instructions := returning [.reference "%input_opening"]}),
    ("a declared output that is never returned", {calls with outputArity := 1}),
    ("a relation without the communication commitment",
      {calls with communicationsCommitment := Bool.false})]

#eval do
  let [first, second] := claimRows | throw (IO.userError "expected two claims")
  demand (!CallCertificate.check TwoCalls.state both (swapGroups first second calls))
    "exchanged claims are accepted"
  demand (calls.instructions.contains (.input .«private» "%input_opening"))
    "the opening is not a private input"
  for (label, program) in outputMutations do
    demand (!CallCertificate.check TwoCalls.state both program) s!"{label} is accepted"
  for contract in [Limited, ReadBack, Mapped] do
    demand (!(← IO.ofExcept (verdict contract))) "an uncovered caller is accepted"

run_cmd
  for root in [``two_calls_checked, ``CallCertificate.accepted_iff,
      ``CallCertificate.sourceChecks_state, ``CallCertificate.accepted_unique,
      ``CallCertificate.assigned_run, ``CallCertificate.check_silent,
      ``CallMachine.flat_inj] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "{root} rests on {name}"

end CallCertificateScope
