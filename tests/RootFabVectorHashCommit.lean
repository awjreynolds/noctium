import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Types

private def rootVectorEnvironment : CompositeEnv := {}
private def rootVectorType : CompositeType := .vector 2 (.scalar (.uint 65535))

noctium_circuit rootFabVectorHashCommitInputs where
  private first : UInt 16
  private second : UInt 16
  private persistentOpening : Bytes32
  private transientOpening : Native
  output persistentDigest : Bytes32 := disclose(persistentHashFab(
    rootVectorEnvironment, rootVectorType, [first, second]))
  output persistentCommitDigest : Bytes32 := disclose(persistentCommitFab(
    rootVectorEnvironment, rootVectorType, persistentOpening, [first, second]))
  output transientDigest : Native := disclose(transientHashFab(
    rootVectorEnvironment, rootVectorType, [first, second]))
  output transientCommitDigest : Native := disclose(transientCommitFab(
    rootVectorEnvironment, rootVectorType, transientOpening, [first, second]))
end

noctium_contract RootFabVectorHashCommit where
  entry digest uses rootFabVectorHashCommitInputs where
    return persistentHash : Bytes32 := persistentDigest
    return persistentCommit : Bytes32 := persistentCommitDigest
    return transientHash : Native := transientDigest
    return transientCommit : Native := transientCommitDigest
  end
end

private def shortRootVector : List (Sigma Expr) := [⟨.uint 65535, .uint 65535 258⟩]

#guard match validateTransientFabHashFields rootVectorEnvironment rootVectorType shortRootVector with
  | .error message => message == "transient FAB value count differs from its layout"
  | .ok _ => Bool.false

#guard match validateFabHashLayout rootVectorEnvironment rootVectorType shortRootVector,
    validateFabCommitLayout rootVectorEnvironment rootVectorType shortRootVector with
  | .error hashError, .error commitError =>
    hashError == "mixed FAB field count is outside the source limit or differs from its layout" &&
      commitError == hashError
  | _, _ => Bool.false
