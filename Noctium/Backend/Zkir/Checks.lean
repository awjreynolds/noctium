import Noctium.IR
import Noctium.Backend.Impact
import Noctium.Passes
import Noctium.Backend.NativeExpected
import Noctium.Backend.NativeProducer
import Noctium.Backend.RangeDedup

namespace Noctium.Backend.Zkir

namespace Internal
end Internal

open Internal

open Lean

/-- Initial relation producer. Ledger transcript/state integration is separate. -/
def Internal.nativeType : Json := toJson ("Scalar<BLS12-381>" : String)

theorem nativeType_eq : nativeType = toJson ("Scalar<BLS12-381>" : String) := rfl

/-- The reason that `rejectLowering` put into a program that it refused. -/
def Internal.loweringRefusal? (program : Json) : Option String := do
  let instructions ← (program.getObjValD "instructions").getArr?.toOption
  let refusal ← instructions.find? fun instruction =>
    (instruction.getObjValD "op").getStr?.toOption == some "noctium_invalid_lowering"
  (refusal.getObjValD "message").getStr?.toOption

/-- Return the original program only if the producer accepts the supplied expectation. -/
def validateProduced (span : SourceSpan) (expected : Native.Expected) (program : Json) :
    Except Diagnostic Json :=
  match Native.validate expected program with
  | .ok _ => .ok program
  | .error message => .error {span, message :=
      (loweringRefusal? program).getD ("native producer invariant: " ++ message)}

theorem validateProduced_ok (span : SourceSpan) (expected : Native.Expected) (program result : Json) :
    validateProduced span expected program = .ok result ↔
      result = program ∧ Native.validate expected program = .ok () := by
  cases checked : Native.validate expected program <;> simp [validateProduced, checked]
  constructor <;> intro equal <;> exact equal.symm

inductive Rewrites where
  | disabled
  | rangeAndAssertions
  | includingComparisons
  deriving BEq

def optimizedInstructions (rewrites : Rewrites) (instructions : Array Json) : Array Json :=
  match rewrites with
  | .disabled => instructions
  | .rangeAndAssertions => RangeDedup.removeDuplicateAssertions (RangeDedup.run instructions)
  | .includingComparisons =>
    RangeDedup.removeDuplicateAssertions (RangeDedup.reuseComparisons (RangeDedup.run instructions))

def optimizedExpected (rewrites : Rewrites) (expected : Native.Expected) : Native.Expected :=
  if rewrites == .disabled then expected
  else {expected with assertions := expected.assertions.eraseDups}

theorem Internal.bind_ok (first : Except ε α) (next : α → Except ε β) (value : β) :
    Except.bind first next = .ok value ↔ ∃ intermediate, first = .ok intermediate ∧ next intermediate = .ok value := by
  cases first <;> simp [Except.bind]

def nativeModulus : Nat := Field.modulus

mutual
def Internal.checkConstants : Expr ty → Except String Unit
  | .native n => if n < nativeModulus then pure () else throw "noncanonical Native constant"
  | .bool _ | .ref _ | .opaqueBytesEmpty | .opaqueStringEmpty => pure ()
  | .foreignBase curve value => discard (Foreign.encodeField (.base curve) value)
  | .foreignScalar curve value => discard (Foreign.encodeField (.scalar curve) value)
  | .foreignPoint curve value => discard (Foreign.encodePoint curve value)
  | .foreignEncodedField value _ | .foreignUnary _ value | .foreignToBytes value
  | .foreignFromBytes _ value => Internal.checkConstants value
  | .foreignBinary _ left right => do Internal.checkConstants left; Internal.checkConstants right
  | .uint maximum value =>
    if maximum ≤ ScalarPolicy.maxUint && value ≤ maximum then pure ()
    else throw "noncanonical unsigned constant"
  | .bytesField value _ | .bytesAt value _ => Internal.checkConstants value
  | .opaqueBytesProjection value => Internal.checkConstants value
  | .opaqueStringProjection value => Internal.checkConstants value
  | .toBytes32 value => Internal.checkConstants value
  | .copyValue value | .reverseBytes32 value | .reverseBytes value | .sliceBytes value _ _ => Internal.checkConstants value
  | .concatBytes left right => do Internal.checkConstants left; Internal.checkConstants right
  | .bytesLiteral _ _ => pure ()
  | .fromBytes32 value => Internal.checkConstants value
  | .fromBytes value => Internal.checkConstants value
  | .inv value => Internal.checkConstants value
  | .sha256 value | .sha512 value | .keccak256 value
  | .keccak256Secp256k1Point value | .persistentHash32 value => Internal.checkConstants value
  | .bytes32Literal _ => pure ()
  | .persistentHashVector32 _ => pure ()
  | .persistentHashNative value => Internal.checkConstants value
  | .persistentHashFab _ _ values | .transientHashFab _ _ values => checkFabConstants values
  | .sha512Fab _ _ values | .keccak256Fab _ _ values => checkFabConstants values
  | .persistentCommitFab _ _ opening values => do
    Internal.checkConstants opening
    checkFabConstants values
  | .transientCommitFab _ _ opening values => do
    Internal.checkConstants opening
    checkFabConstants values
  | .hashToCurve values | .persistentHashNativeVector values | .transientHash values => checkNativeConstants values
  | .hashToCurveFab _ _ values => checkFabConstants values
  | .jubjubScalarFromNative value | .jubjubScalarToNative value
  | .jubjubMulGenerator value | .jubjubNeg value
  | .jubjubCoordinate value _ => Internal.checkConstants value
  | .jubjubMul point scalar | .jubjubAdd point scalar => do
    Internal.checkConstants point
    Internal.checkConstants scalar
  | .jubjubFromCoordinates x y => do
    Internal.checkConstants x
    Internal.checkConstants y
  | .boolAnd a b | .boolOr a b | .boolXor a b
  | .add a b | .mul a b | .sub a b | .eq a b
  | .ult a b | .uadd a b | .usub a b | .umul a b => do Internal.checkConstants a; Internal.checkConstants b
  | .cast _ value => Internal.checkConstants value
  | .letE _ value body => do Internal.checkConstants value; Internal.checkConstants body
  | .assertE condition body => do Internal.checkConstants condition; Internal.checkConstants body
  | .disclose _ value => Internal.checkConstants value
  | .select c a b => do Internal.checkConstants c; Internal.checkConstants a; Internal.checkConstants b
  | .poseidon2 domain a b => do
    unless domain < nativeModulus do throw "noncanonical Poseidon domain tag"
    Internal.checkConstants a
    Internal.checkConstants b
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact sizeOfSigmaExprHeadLt _ _
    | exact sizeOfSigmaExprValueLt _
    | have := sizeOfMemberListLt (by assumption); omega
    | omega

private def checkFabConstants : List (Sigma Expr) → Except String Unit
  | [] => pure ()
  | ⟨_, value⟩ :: rest => do
    Internal.checkConstants value
    checkFabConstants rest
termination_by values => sizeOf values
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact sizeOfSigmaExprHeadLt _ _
    | omega

private def checkNativeConstants : List (Expr .native) → Except String Unit
  | [] => pure ()
  | value :: rest => do
    Internal.checkConstants value
    checkNativeConstants rest
termination_by values => sizeOf values
decreasing_by all_goals simp_wf <;> omega
end

end Noctium.Backend.Zkir
