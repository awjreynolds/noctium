import Noctium.Frontend
import Noctium.Verification.ShippedGuardedCertificate

/-! The shipped certificate checks refuse programs that their theorems cannot
cover. Each refused program lowers, and each has an accepted neighbour that
differs only in the unsupported declaration or input. -/

open scoped Noctium

namespace ShippedApplicabilityTests

noctium_circuit delta where
  private amount : UInt 128
end

noctium_circuit deltaBytes where
  private amount : UInt 128
  private tag : Bytes 32
end

noctium_circuit noInputs where
end

noctium_contract Scalars where
  cell total : UInt 128
  cell paused : Bool
  map balances : Native => UInt 64
  entry bump uses delta where
    read total as previous
    write total := disclose(cast(UInt 128, add(previous, amount)))
  end
end

noctium_contract BytesCell where
  cell total : UInt 128
  cell owner : Bytes 32
  entry bump uses delta where
    read total as previous
    write total := disclose(cast(UInt 128, add(previous, amount)))
  end
end

noctium_contract BytesInput where
  cell total : UInt 128
  entry bump uses deltaBytes where
    read total as previous
    write total := disclose(cast(UInt 128, add(previous, amount)))
  end
end

noctium_contract CounterTree where
  tree creditEpochs : Bytes32 => Counter
  cell totalSupply : UInt 128
  entry totalSupply uses noInputs where
    read totalSupply as currentSupply
    return supply : UInt 128 := currentSupply
  end
end

noctium_contract SupplyOnly where
  cell totalSupply : UInt 128
  entry totalSupply uses noInputs where
    read totalSupply as currentSupply
    return supply : UInt 128 := currentSupply
  end
end

open Noctium Noctium.Backend Noctium.Verification Noctium.Verification.ShippedRewrites
open Noctium.Verification.ShippedApplicability

def entryOf (contract : Contract) : Entrypoint :=
  contract.entrypoints.headD {name := "", circuit := {name := ""}}

def written (json : Except Diagnostic Lean.Json) : ArtifactBytes.Bytes :=
  match json with
  | .ok json => (json.pretty ++ "\n").toUTF8.data.toList
  | .error _ => []

/-- The results of the unguarded and guarded checks on the shipped bytes. -/
def checks (state : List StateDecl) (entrypoint : Entrypoint) : List _root_.Bool :=
  let bytes := written (Zkir.lowerEntrypoint state entrypoint defaultRewrites)
  [ShippedCertificate.check state entrypoint bytes,
    ShippedGuardedCertificate.check state entrypoint bytes]

def lowers (state : List StateDecl) (entrypoint : Entrypoint) : _root_.Bool :=
  (Zkir.lowerEntrypoint state entrypoint defaultRewrites).isOk

#guard checks Scalars.state (entryOf Scalars) == [Bool.true, Bool.true]
#guard checks SupplyOnly.state (entryOf SupplyOnly) == [Bool.true, Bool.true]

#guard [BytesCell, BytesInput, CounterTree].all fun contract =>
  lowers contract.state (entryOf contract)
#guard checks BytesCell.state (entryOf BytesCell) == [Bool.false, Bool.false]
#guard checks BytesInput.state (entryOf BytesInput) == [Bool.false, Bool.false]
#guard checks CounterTree.state (entryOf CounterTree) == [Bool.false, Bool.false]

/- Removing the unsupported part is enough for acceptance. -/
#guard checks (BytesCell.state.take 1) (entryOf BytesCell) == [Bool.true, Bool.true]
#guard checks (CounterTree.state.drop 1) (entryOf CounterTree) == [Bool.true, Bool.true]
#guard checks BytesInput.state {entryOf BytesInput with circuit := delta} == [Bool.true, Bool.true]

/-- The result of the standalone check on the shipped circuit bytes. -/
def standalone (circuit : Circuit) : _root_.Bool :=
  ShippedCertificate.checkCircuit circuit (written (Zkir.lowerCircuit circuit defaultRewrites))

#guard (Zkir.lowerCircuit deltaBytes defaultRewrites).isOk
#guard standalone delta
#guard !standalone deltaBytes

/- Two declarations of one name and an out-of-range integer also have no admitted
state. -/
#guard stateApplicable Scalars.state
#guard !stateApplicable (Scalars.state ++ Scalars.state.take 1)
#guard stateApplicable [{name := "wide", kind := .cell (.uint (2 ^ 128 - 1))}]
#guard !stateApplicable [{name := "wide", kind := .cell (.uint Field.modulus)}]

/- The ledger root of these theorems is one array, so sixteen fields are refused. -/
private def cells (count : Nat) : List StateDecl :=
  (List.range count).map fun index => {name := s!"cell{index}", kind := .cell .native}

#guard stateRefusal (cells 15) == none
#guard stateRefusal (cells 16) == some "the contract has 16 ledger fields; these theorems \
  cover at most 15, because a larger root is nested"
#guard stateRefusal (cells 2 ++ cells 1) == some "two ledger fields have the same name"
#guard stateRefusal BytesCell.state == some "ledger field 'owner' is not a scalar Cell or Map"
#guard !inputsApplicable {name := "twice", inputs := delta.inputs ++ delta.inputs}

/-- No state is admitted for a contract with an unused Bytes32 cell. -/
theorem bytes_cell_uncovered (source : LedgerState) (slots : List NativeState.Slot) :
    ¬ GenericStateEncoding.AdmittedState BytesCell.state source slots := fun admitted =>
  (by decide : ¬ ∀ declaration ∈ BytesCell.state,
    GenericStateEncoding.declarationSupported declaration = Bool.true)
      admitted.declarationsSupported

theorem counter_tree_uncovered (source : LedgerState) (slots : List NativeState.Slot) :
    ¬ GenericStateEncoding.AdmittedState CounterTree.state source slots := fun admitted =>
  (by decide : ¬ ∀ declaration ∈ CounterTree.state,
    GenericStateEncoding.declarationSupported declaration = Bool.true)
      admitted.declarationsSupported

/-- No assignment carries canonical inputs for an unused Bytes32 input. -/
theorem bytes_input_uncovered (values : EvalEnv) (inputs : NativeRelation.Assignment) :
    ¬ ScalarNormalization.CanonicalInputs deltaBytes values inputs := by
  intro admitted
  obtain ⟨⟨name, ty, _, _⟩, inside, rfl⟩ :
      ∃ input ∈ deltaBytes.inputs, input.ty = .bytes 32 := by decide
  obtain ⟨_, _, canonical⟩ := admitted.complete _ inside
  simp [ScalarNormalization.Canonical, ScalarNormalization.sourceNumber?] at canonical

/-- Any accepted entrypoint has an admitted state and canonical inputs. -/
example (state : List StateDecl) (entrypoint : Entrypoint) (bytes : ArtifactBytes.Bytes)
    (accepted : ShippedGuardedCertificate.check state entrypoint bytes = Bool.true) :
    (∃ source slots, GenericStateEncoding.AdmittedState state source slots) ∧
      ∃ values inputs, ScalarNormalization.CanonicalInputs entrypoint.circuit values inputs :=
  ShippedGuardedCertificate.check_applicable accepted

end ShippedApplicabilityTests
