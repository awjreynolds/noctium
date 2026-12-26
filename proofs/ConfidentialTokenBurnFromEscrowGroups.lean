import proofs.ConfidentialTokenBurnFromNativeEscrow
import proofs.ConfidentialTokenMintImpactGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactGroups (concreteGroups)

def projection : Program := ⟨rows, 0, Bool.false⟩

def resultFields (w : Assignment) : List Scalar :=
  (List.range' 266 11).map fun i => w ("%v" ++ toString i)

/-- Bind the two FAB limbs of one key independently of the record wires. -/
def KeyAgreement (w : Assignment) (name : String) (bytes : List Nat) : Prop :=
  w ("%input__noctium_bytes32_" ++ name ++ "_high") =
      scalar (NativeRelationJson.littleEndianValue (bytes.drop 31)) ∧
  w ("%input__noctium_bytes32_" ++ name ++ "_low31") =
      scalar (NativeRelationJson.littleEndianValue (bytes.take 31))

variable {owner spender : List Nat} {w : Assignment}

theorem escrow_groups (fromKey : KeyAgreement w "fromAddress" owner)
    (spenderKey : KeyAgreement w "spenderId" spender) :
    (escrowOps owner spender (resultFields w)).flatMap concreteGroups =
      projection.groups w := by
  obtain ⟨oh, ol⟩ := fromKey
  obtain ⟨sh, sl⟩ := spenderKey
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  change w "%input__noctium_bytes32_spenderId_high" = _ at sh
  change w "%input__noctium_bytes32_spenderId_low31" = _ at sl
  simp only [escrowOps, List.flatMap_cons, List.flatMap_nil, concreteGroups,
    ConfidentialTokenMintImpactGroups.indexFields, ConfidentialTokenMintImpactGroups.push,
    ConfidentialTokenMintImpactGroups.bytesFields, ← oh, ← ol, ← sh, ← sl]
  rfl

/-- Under explicit operand agreement the ten observed groups describe the same
concrete execution, including the escrow record, the read and the debit. -/
theorem checked_suffix {ctx : EvalContext} {env : EvalEnv} {hash : Hash}
    {streams : InputStreams} {observed : List (List Scalar)}
    {xs : Ledger} {owners spenders : Entries}
    (sat : CircuitSatisfies hash NativeSupply.fragment streams w observed)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (recordValues : fields ctx env .escrow outputs = some (resultFields w))
    (root : xs[7]? = some (.map owners))
    (child : owners.lookup owner = some (.map spenders))
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))))
    (reads : List Cell) :
    ∃ ops, evaluateOperations ctx env schedule = some ops ∧
      let suffix := ops ++ (NativeSupply.operations (w NativeSupply.current)
        (w NativeSupply.result)).map Concrete.scalar
      suffix.flatMap concreteGroups = projection.groups w ++ observed ∧
      (w NativeSupply.debit).val ≤ (w NativeSupply.current).val ∧
      suffix.foldlM applyOp (start xs reads) = some (start
        ((xs.set 7 (updated owners spenders owner spender (resultFields w))).set 6
          (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
        (reads ++ [.scalar (NativeState.sized 16 (w NativeSupply.current))])) := by
  refine ⟨_, evaluate_write fromKey spenderKey recordValues, ?_,
    execute_suffix sat root child slot spender (resultFields w) reads⟩
  rw [List.flatMap_append, escrow_groups ownerWire spenderWire, NativeSupply.transcript sat]
  rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow
