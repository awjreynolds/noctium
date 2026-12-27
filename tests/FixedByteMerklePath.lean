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

/-- undisclosed private provider result 'readPath' -/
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

private def zeroPathId : Types.DeclId := "FixedByteMerklePathZero.Path"

private def zeroRootProgramResult :=
  Helpers.MerklePath.rootTypedLeafProgram {} zeroPathId (.bytes 4) 0

#guard zeroRootProgramResult.isOk

private def zeroRootProgram : Helpers.Program := zeroRootProgramResult.toOption.getD {}

private def zeroPathWire : Helpers.Wire.Codec := {
  payload := Types.MerklePath.pathType zeroPathId
  frameBytes := 36
  composites := zeroRootProgram.composites
}

noctium_witness readZeroPath() : Payload zeroPathWire

noctium_witness_circuit fixedByteMerklePathZeroInputs using zeroPathWire with zeroRootProgram where
  let proofPath := witness readZeroPath()
  output root := disclose(invoke(merklePathRootTypedLeaf, [proofPath]))
end

noctium_contract FixedByteMerklePathZero where
  entry root uses fixedByteMerklePathZeroInputs where
    return root
  end
end
