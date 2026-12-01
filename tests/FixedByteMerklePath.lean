import Noctium.Frontend
import Noctium.Helpers.MerklePath

open scoped Noctium
open Noctium

private def pathId : Types.DeclId := "FixedByteMerklePath.Path"

private def rootProgramResult :=
  Helpers.MerklePath.rootTypedLeafProgram {} pathId (.bytes 4) 2

#guard rootProgramResult.isOk

private def rootProgram : Helpers.Program := rootProgramResult.toOption.getD {}

private def pathWire : Helpers.Wire.Codec := {
  payload := Types.MerklePath.pathType pathId
  frameBytes := 70
  composites := rootProgram.composites
}

noctium_witness readPath() : Payload pathWire

noctium_witness_circuit fixedByteMerklePathInputs using pathWire with rootProgram where
  let proofPath := witness readPath()
  output root := disclose(invoke(merklePathRootTypedLeaf, [proofPath]))
end

/- error: undisclosed private -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedFixedByteRoot using pathWire with rootProgram where
  let proofPath := witness readPath()
  output root := invoke(merklePathRootTypedLeaf, [proofPath])
end

noctium_contract FixedByteMerklePath where
  entry root uses fixedByteMerklePathInputs where
    return root
  end
end
