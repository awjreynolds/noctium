import Noctium.Frontend
import Noctium.Types.MerklePath
import Noctium.Helpers.MerklePath
import Noctium.Backend.NativeExpected
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Types

private def merklePathId : DeclId := "MerklePathRootNoLeafHash.Path"

private def merklePathEnvironment : CompositeEnv :=
  MerklePath.environment {} merklePathId (.scalar .native) 2

private def merklePathType : CompositeType := MerklePath.pathType merklePathId

private def merklePathWire : Helpers.Wire.Codec := {
  payload := merklePathType
  frameBytes := 98
  composites := merklePathEnvironment
}

private def merklePathRootNoLeafHashProgram : Helpers.Program :=
  Helpers.MerklePath.rootNoLeafHashProgram merklePathId 2

private def merklePathZeroId : DeclId := "MerklePathRootNoLeafHashZero.Path"

private def merklePathZeroWire : Helpers.Wire.Codec := {
  payload := MerklePath.pathType merklePathZeroId
  frameBytes := 32
  composites := MerklePath.environment {} merklePathZeroId (.scalar .native) 0
}

private def merklePathZeroProgram : Helpers.Program :=
  Helpers.MerklePath.rootNoLeafHashProgram merklePathZeroId 0

private def merklePathThreeId : DeclId := "MerklePathRootNoLeafHashThree.Path"

private def merklePathThreeWire : Helpers.Wire.Codec := {
  payload := MerklePath.pathType merklePathThreeId
  frameBytes := 131
  composites := MerklePath.environment {} merklePathThreeId (.scalar .native) 3
}

private def merklePathThreeProgram : Helpers.Program :=
  Helpers.MerklePath.rootNoLeafHashProgram merklePathThreeId 3

#guard
  let helper := Helpers.MerklePath.rootNoLeafHashProgram merklePathId 3
  match helper.declarations with
  | [declaration] => (Helpers.checkDeclaration helper declaration).isOk
  | _ => Bool.false

#guard
  let helper := merklePathZeroProgram
  match helper.declarations with
  | [declaration] => (Helpers.checkDeclaration helper declaration).isOk
  | _ => Bool.false

#guard
  let helper := merklePathThreeProgram
  match helper.declarations with
  | [declaration] => (Helpers.checkDeclaration helper declaration).isOk
  | _ => Bool.false

noctium_witness proofPath() : Payload merklePathWire

noctium_witness_circuit merklePathRootInputs using merklePathWire
    with merklePathRootNoLeafHashProgram where
  let proof := witness proofPath()
  let path := field(proof, path)
  let currentRoot := invoke(merklePathRootNoLeafHash, [field(proof, leaf), path])
  output root := disclose(currentRoot)
end

/-- undisclosed private provider result 'proofPath' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedMerklePathRoot
    using merklePathWire with merklePathRootNoLeafHashProgram where
  let proof := witness proofPath()
  let path := field(proof, path)
  let currentRoot := invoke(merklePathRootNoLeafHash, [field(proof, leaf), path])
  output root := currentRoot
end

noctium_witness proofPathZero() : Payload merklePathZeroWire

noctium_witness_circuit merklePathZeroRootInputs using merklePathZeroWire
    with merklePathZeroProgram where
  let proof := witness proofPathZero()
  let path := field(proof, path)
  let currentRoot := invoke(merklePathRootNoLeafHash, [field(proof, leaf), path])
  output root := disclose(currentRoot)
end

noctium_witness proofPathThree() : Payload merklePathThreeWire

noctium_witness_circuit merklePathThreeRootInputs using merklePathThreeWire
    with merklePathThreeProgram where
  let proof := witness proofPathThree()
  let path := field(proof, path)
  let currentRoot := invoke(merklePathRootNoLeafHash, [field(proof, leaf), path])
  output root := disclose(currentRoot)
end

noctium_contract MerklePathRootNoLeafHashSource where
  entry digest uses merklePathRootInputs where
    return root
  end
end

noctium_contract MerklePathRootNoLeafHashZeroSource where
  entry digestZero uses merklePathZeroRootInputs where
    return root
  end
end

noctium_contract MerklePathRootNoLeafHashThreeSource where
  entry digestThree uses merklePathThreeRootInputs where
    return root
  end
end

private def merklePathRootEntry : Entrypoint :=
  match MerklePathRootNoLeafHashSource.entrypoints with
  | ep :: _ => ep
  | _ => {name := "missing", circuit := {name := "missing"}}

#guard match Backend.Native.expectedEntrypoint MerklePathRootNoLeafHashSource.state
    merklePathRootEntry with
  | .ok _ => Bool.true
  | .error _ => Bool.false

#guard match Backend.Zkir.lowerEntrypoint MerklePathRootNoLeafHashSource.state
    merklePathRootEntry with
  | .ok _ => Bool.true
  | .error _ => Bool.false

private def validMerklePathValue : AggregateValue :=
  MerklePath.pathValue merklePathId (.scalar .native 5) [
    MerklePath.pathEntryValue 17 Bool.true,
    MerklePath.pathEntryValue 29 Bool.false
  ]

private def malformedMerklePathBool : AggregateValue :=
  MerklePath.pathValue merklePathId (.scalar .native 5) [
    .structure MerklePath.pathEntryId [
      ("sibling", MerklePath.digestValue 17),
      ("goes_left", .scalar .bool 2)
    ],
    MerklePath.pathEntryValue 29 Bool.false
  ]

private def malformedMerklePathShape : AggregateValue :=
  MerklePath.pathValue merklePathId (.scalar .native 5) [
    MerklePath.pathEntryValue 17 Bool.true
  ]

#guard match Types.compileType merklePathEnvironment merklePathType with
  | .ok compiled =>
      match Types.checkValue compiled validMerklePathValue with
      | .ok checked => checked.leaves == [5, 17, 1, 29, 0]
      | .error _ => Bool.false
  | .error _ => Bool.false

#guard match Types.compileType merklePathEnvironment merklePathType with
  | .ok compiled =>
      match Types.checkValue compiled malformedMerklePathBool with
      | .error message => message == "aggregate scalar is outside its type"
      | .ok _ => Bool.false
  | .error _ => Bool.false

#guard match Types.compileType merklePathEnvironment merklePathType with
  | .ok compiled =>
      match Types.checkValue compiled malformedMerklePathShape with
      | .error "aggregate vector length mismatch" => Bool.true
      | _ => Bool.false
  | .error _ => Bool.false

noctium_witness spendPath() : Payload merklePathWire

noctium_witness_circuit spendInputs using merklePathWire with merklePathRootNoLeafHashProgram where
  let proof := witness spendPath()
  let leaf := field(proof, leaf)
  let currentRoot := invoke(merklePathRootNoLeafHash, [leaf, field(proof, path)])
  output spentLeaf : Native := disclose(leaf)
  output candidateRoot : Native := disclose(field(currentRoot, field))
end

noctium_circuit addInputs where
  public leafHash : Bytes32
end

-- The spent marker is the one Native value that the root proves. A caller that inserted `leafHash`
-- finds it as `degradeToNative(leafHash)`.
noctium_contract SpentLeafSource where
  historicMerkleTree entries : 2
  set spent : Native

  entry addHash uses addInputs where
    insertHash entries := leafHash
  end

  entry spend uses spendInputs where
    checkRoot entries against candidateRoot as known
    assert eq(known, true), "known must be true"
    member spent[spentLeaf] as used
    assert eq(used, false), "used must be false"
    insert spent[spentLeaf]
  end
end
