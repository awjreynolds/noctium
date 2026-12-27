import Noctium.IR

namespace Noctium.Backend.Impact

mutual
/-- Names referenced or bound by an expression, including its nested lets. -/
def expressionNames : Expr ty → List String
  | .native _ | .bool _ | .uint _ _ | .opaqueBytesEmpty | .opaqueStringEmpty
  | .foreignBase _ _ | .foreignScalar _ _ | .foreignPoint _ _ => []
  | .opaqueBytesProjection value => expressionNames value
  | .opaqueStringProjection value => expressionNames value
  | .foreignEncodedField value _ | .foreignUnary _ value | .foreignToBytes value
  | .foreignFromBytes _ value => expressionNames value
  | .foreignBinary _ left right => expressionNames left ++ expressionNames right
  | .bytesField value _ | .bytesAt value _ => expressionNames value
  | .sha256 value | .sha512 value | .keccak256 value
  | .keccak256Secp256k1Point value | .persistentHash32 value => expressionNames value
  | .bytes32Literal _ | .bytesLiteral _ _ => []
  | .persistentHashVector32 values => values.flatMap expressionNames
  | .persistentHashNative value => expressionNames value
  | .persistentHashFab _ _ values => expressionNamesFabValues values
  | .transientHashFab _ _ values => expressionNamesFabValues values
  | .hashToCurveFab _ _ values => expressionNamesFabValues values
  | .sha512Fab _ _ values | .keccak256Fab _ _ values => expressionNamesFabValues values
  | .persistentCommitFab _ _ opening values | .transientCommitFab _ _ opening values =>
    expressionNames opening ++ expressionNamesFabValues values
  | .hashToCurve values | .persistentHashNativeVector values | .transientHash values => values.flatMap expressionNames
  | .toBytes32 value | .fromBytes32 value | .fromBytes value => expressionNames value
  | .reverseBytes32 value | .reverseBytes value | .sliceBytes value _ _ => expressionNames value
  | .concatBytes left right => expressionNames left ++ expressionNames right
  | .jubjubScalarFromNative value | .jubjubScalarToNative value
  | .jubjubMulGenerator value | .jubjubNeg value
  | .jubjubCoordinate value _ => expressionNames value
  | .jubjubMul point scalar | .jubjubAdd point scalar =>
    expressionNames point ++ expressionNames scalar
  | .jubjubFromCoordinates x y => expressionNames x ++ expressionNames y
  | .ref name => [name]
  | .boolAnd left right | .boolOr left right | .boolXor left right
  | .add left right => expressionNames left ++ expressionNames right
  | .mul left right => expressionNames left ++ expressionNames right
  | .sub left right => expressionNames left ++ expressionNames right
  | .uadd left right => expressionNames left ++ expressionNames right
  | .ult left right => expressionNames left ++ expressionNames right
  | .usub left right => expressionNames left ++ expressionNames right
  | .umul left right => expressionNames left ++ expressionNames right
  | .inv value => expressionNames value
  | .copyValue value | .cast _ value => expressionNames value
  | .letE name value body => name :: (expressionNames value ++ expressionNames body)
  | .assertE condition body => expressionNames condition ++ expressionNames body
  | .disclose _ value => expressionNames value
  | .eq left right => expressionNames left ++ expressionNames right
  | .select condition yes no =>
    expressionNames condition ++ expressionNames yes ++ expressionNames no
  | .poseidon2 _ left right => expressionNames left ++ expressionNames right
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | have _h := sizeOfSigmaExprMemberLt (by assumption); omega
    | have _h := sizeOfSigmaExprHeadLt _ _; omega
    | have h := sizeOfMemberListLt (by assumption); omega
    | omega

private def expressionNamesFabValues : List (Sigma Expr) → List String
  | [] => []
  | ⟨_, value⟩ :: rest => expressionNames value ++ expressionNamesFabValues rest
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact sizeOfSigmaExprHeadLt _ _
    | omega
end

end Noctium.Backend.Impact
