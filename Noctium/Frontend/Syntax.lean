import Lean

namespace Noctium
open Lean

declare_syntax_cat nltype
scoped syntax (name := nominalUIntTypeName) (priority := low) ident : nltype
scoped syntax (name := unknownSizedType) (priority := low) ident num : nltype
scoped syntax "Native" : nltype
scoped syntax "Bool" : nltype
scoped syntax "UInt" num : nltype
scoped syntax "UIntRange" num : nltype
scoped syntax "Bytes32" : nltype
scoped syntax "ContractRef" ident : nltype
scoped syntax "Bytes" num : nltype
scoped syntax "OpaqueBytes" : nltype
scoped syntax "OpaqueString" : nltype
scoped syntax "JubjubScalar" : nltype
scoped syntax "JubjubPoint" : nltype
scoped syntax "Secp256k1Base" : nltype
scoped syntax "Secp256k1Scalar" : nltype
scoped syntax "Secp256k1Point" : nltype
scoped syntax "Secp256r1Base" : nltype
scoped syntax "Secp256r1Scalar" : nltype
scoped syntax "Secp256r1Point" : nltype
scoped syntax "Curve25519Base" : nltype
scoped syntax "Curve25519Scalar" : nltype
scoped syntax "Curve25519Point" : nltype
scoped syntax "[" nltype,* "]" : nltype
scoped syntax "Vector(" num "," nltype ")" : nltype
scoped syntax "Maybe(" nltype ")" : nltype
scoped syntax "Either(" nltype "," nltype ")" : nltype

declare_syntax_cat nlexpr
scoped syntax ident : nlexpr
scoped syntax num : nlexpr
scoped syntax "true" : nlexpr
scoped syntax "false" : nlexpr
scoped syntax "let" ident ":=" nlexpr "in" nlexpr : nlexpr
scoped syntax (name := ordinaryTupleProjectionSyntax) "tupleAt(" ident "," num ")" : nlexpr
scoped syntax "assert(" nlexpr "," str "," nlexpr ")" : nlexpr
scoped syntax "assert(" nlexpr "," str ")" : nlexpr
scoped syntax "add(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "mul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "sub(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "inv(" nlexpr ")" : nlexpr
scoped syntax "copyValue(" nlexpr ")" : nlexpr
scoped syntax "uint(" num ")" : nlexpr
scoped syntax "cast(" nltype "," nlexpr ")" : nlexpr
scoped syntax "default(" nltype ")" : nlexpr
scoped syntax "disclose(" nlexpr ")" : nlexpr
scoped syntax "assumeFreshOpening(" nlexpr ")" : nlexpr
scoped syntax "boolAnd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolOr(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolNot(" nlexpr ")" : nlexpr
scoped syntax "andThen(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "orElse(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolXor(" nlexpr "," nlexpr ")" : nlexpr
declare_syntax_cat nlorder
scoped syntax "<" : nlorder
scoped syntax "<=" : nlorder
scoped syntax ">" : nlorder
scoped syntax ">=" : nlorder
scoped syntax:65 (name := infixSubtraction) nlexpr:66 "-" nlexpr:66 : nlexpr
scoped syntax:50 (name := solidityEquality) nlexpr:51 "==" nlexpr:51 : nlexpr
scoped syntax:50 nlexpr:51 nlorder nlexpr:51 : nlexpr

def orderFlags (op : TSyntax `nlorder) : _root_.Bool × _root_.Bool :=
  match op with
  | `(nlorder| <) => (Bool.false, Bool.false)
  | `(nlorder| <=) => (Bool.true, Bool.true)
  | `(nlorder| >) => (Bool.true, Bool.false)
  | _ => (Bool.false, Bool.true)

scoped syntax "eq(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "ite(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "select(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "poseidon2(" num "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "persistentHash32(" nlexpr ")" : nlexpr
scoped syntax "sha256(" nlexpr ")" : nlexpr
scoped syntax "sha512(" nlexpr ")" : nlexpr
scoped syntax "keccak256(" nlexpr ")" : nlexpr
scoped syntax "secp256k1EcdsaVerify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256r1EcdsaVerify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubSchnorrVerify(" "[" nlexpr,* "]" "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "ed25519Verify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256k1EthereumAddress(" nlexpr ")" : nlexpr
scoped syntax "reverseBytes32(" nlexpr ")" : nlexpr
scoped syntax "bytes(" num "," str ")" : nlexpr
scoped syntax "reverseBytes(" nlexpr ")" : nlexpr
scoped syntax "sliceBytes(" nlexpr "," num "," num ")" : nlexpr
scoped syntax "concatBytes(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "bytes32(" str ")" : nlexpr
scoped syntax "nativeToken()" : nlexpr
scoped syntax "tokenType(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "publicAddressContract(" nlexpr ")" : nlexpr
scoped syntax "publicAddressUser(" nlexpr ")" : nlexpr
scoped syntax "persistentHashVector32(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentHashNative(" nlexpr ")" : nlexpr
scoped syntax "persistentHashNativeVector(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentHashFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "hashToCurveFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "sha512Fab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "keccak256Fab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentCommitFab(" ident "," ident "," nlexpr "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientCommitFab(" ident "," ident "," nlexpr "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashNativeVector(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashValue(" nlexpr ")" : nlexpr
scoped syntax "shieldedOutputNonce(" nlexpr ")" : nlexpr
scoped syntax "shieldedBurnKey(" ")" : nlexpr
scoped syntax "shieldedIndexedNonce(" nlexpr "," nlexpr ")" : nlexpr
declare_syntax_cat nlcallvalue
scoped syntax nlexpr : nlcallvalue
scoped syntax ident ":=" "fields(" nlexpr,* ")" : nlcallvalue
scoped syntax "callCommitment(" ident "," str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "callCommitment(" str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "callCommitment(" ident "," ident "," str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "persistentHashPoint(" nlexpr ")" : nlexpr
scoped syntax "hashToCurve(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "toBytes32(" nlexpr ")" : nlexpr
scoped syntax "fromBytes(" nltype "," nlexpr ")" : nlexpr
scoped syntax "reduceBytes(" nltype "," nlexpr ")" : nlexpr
scoped syntax "serialize(" nlexpr "," num ")" : nlexpr
scoped syntax "toBytes(" nlexpr "," num ")" : nlexpr
scoped syntax "deserialize(" nltype "," nlexpr ")" : nlexpr
scoped syntax "byteAt(" nlexpr "," num ")" : nlexpr
scoped syntax "degradeToNative(" nlexpr ")" : nlexpr
scoped syntax "upgradeFromNative(" nlexpr ")" : nlexpr
scoped syntax "reduceToJubjubScalar(" nlexpr ")" : nlexpr
scoped syntax "jubjubScalarToNative(" nlexpr ")" : nlexpr
scoped syntax "jubjubMulGenerator(" nlexpr ")" : nlexpr
scoped syntax "jubjubMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubAdd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubNeg(" nlexpr ")" : nlexpr
scoped syntax "jubjubX(" nlexpr ")" : nlexpr
scoped syntax "jubjubY(" nlexpr ")" : nlexpr
scoped syntax "jubjubFromCoordinates(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256k1Base(" num ")" : nlexpr
scoped syntax "secp256k1Scalar(" num ")" : nlexpr
scoped syntax "secp256k1Point(" num "," num ")" : nlexpr
scoped syntax "secp256k1Identity()" : nlexpr
scoped syntax "secp256r1Base(" num ")" : nlexpr
scoped syntax "secp256r1Scalar(" num ")" : nlexpr
scoped syntax "secp256r1Point(" num "," num ")" : nlexpr
scoped syntax "secp256r1Identity()" : nlexpr
scoped syntax "curve25519Base(" num ")" : nlexpr
scoped syntax "curve25519Scalar(" num ")" : nlexpr
scoped syntax "curve25519Point(" num "," num ")" : nlexpr
scoped syntax "curve25519Identity()" : nlexpr
scoped syntax "foreignAdd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignSub(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignNeg(" nlexpr ")" : nlexpr
scoped syntax "foreignInv(" nlexpr ")" : nlexpr
scoped syntax "curveMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "curveMulGenerator(" nlexpr ")" : nlexpr
scoped syntax "curveX(" nlexpr ")" : nlexpr
scoped syntax "curveY(" nlexpr ")" : nlexpr
scoped syntax "curveFromCoordinates(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignToBytes(" nlexpr ")" : nlexpr

scoped syntax "witness" ident "(" nlexpr,* ")" : nlexpr
scoped syntax "hashToCurveValue(" nlexpr ")" : nlexpr
scoped syntax "if" nlexpr "then" nlexpr "else" nlexpr : nlexpr
scoped syntax "cast(" "Payload" ident "," nlexpr ")" : nlexpr
declare_syntax_cat noctium_callback_step
scoped syntax "let" ident ":=" nlexpr : noctium_callback_step
scoped syntax "assert" nlexpr "," str : noctium_callback_step
scoped syntax "do" noctium_callback_step* "return" nlexpr "end" : nlexpr
scoped syntax "map(" "[" nlexpr,* "]" "," "fun" ident* "=>" nlexpr ")" : nlexpr
scoped syntax "fold(" nlexpr "," "[" nlexpr,* "]" "," "fun" ident* "=>" nlexpr ")" : nlexpr
scoped syntax "encode(" ident "," nlexpr ")" : nlexpr
scoped syntax "decode(" ident "," nlexpr ")" : nlexpr
scoped syntax "deserialize(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "default(" "Payload" ident ")" : nlexpr
declare_syntax_cat noctium_record_field
scoped syntax ident ":=" nlexpr : noctium_record_field
scoped syntax ".." nlexpr : noctium_record_field
scoped syntax "record(" "Payload" ident "," "{" noctium_record_field,* "}" ")" : nlexpr
declare_syntax_cat noctium_tuple_item
scoped syntax nlexpr : noctium_tuple_item
scoped syntax ".." nlexpr : noctium_tuple_item
scoped syntax "tuple(" noctium_tuple_item,* ")" : nlexpr
scoped syntax (name := readablePackBytes) "packBytes(" noctium_tuple_item,* ")" : nlexpr
scoped syntax (name := readableVector) "vector(" noctium_tuple_item,* ")" : nlexpr
scoped syntax "vector(" "Payload" ident "," "[" noctium_tuple_item,* "]" ")" : nlexpr
scoped syntax "some(" nlexpr ")" : nlexpr
scoped syntax "none(" "Payload" ident ")" : nlexpr
scoped syntax "none(" nltype ")" : nlexpr
scoped syntax "none(" ident ")" : nlexpr
scoped syntax "either(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax (name := readableEitherLeft) "left(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "right(" "Payload" ident "," nlexpr ")" : nlexpr
scoped syntax "field(" nlexpr "," ident ")" : nlexpr
scoped syntax "elementAt(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax (name := readableSequenceSlice) "slice(" nlexpr "," num "," num ")" : nlexpr
scoped syntax "enumTag(" nlexpr ")" : nlexpr
scoped syntax "enumMember(" ident "," ident ")" : nlexpr
scoped syntax notFollowedBy(&"assertThen" <|> &"assertUnit") ident "(" nlexpr,* ")" : nlexpr

def recordField (field : TSyntax `noctium_record_field) :
    Option (Option (TSyntax `ident) × TSyntax `nlexpr) :=
  match field with
  | `(noctium_record_field| $name:ident := $source:nlexpr) => some (some name, source)
  | `(noctium_record_field| ..$source:nlexpr) => some (none, source)
  | _ => none

def tupleItem (item : TSyntax `noctium_tuple_item) :
    Option (_root_.Bool × TSyntax `nlexpr) :=
  match item with
  | `(noctium_tuple_item| ..$source:nlexpr) => some (_root_.Bool.true, source)
  | `(noctium_tuple_item| $source:nlexpr) => some (_root_.Bool.false, source)
  | _ => none

inductive CallbackStep (α : Type)
  | bind (site : TSyntax `noctium_callback_step) (name : Ident) (value : α)
  | require (site : TSyntax `noctium_callback_step) (condition : α) (message : TSyntax `str)

def CallbackStep.parts : CallbackStep α → Option Ident × α
  | .bind _ name value => (some name, value)
  | .require _ condition _ => (none, condition)

def callbackStep (site : TSyntax `noctium_callback_step) :
    Option (CallbackStep (TSyntax `nlexpr)) :=
  match site with
  | `(noctium_callback_step| let $name:ident := $value:nlexpr) => some (.bind site name value)
  | `(noctium_callback_step| assert $condition:nlexpr, $message:str) =>
    some (.require site condition message)
  | _ => none

end Noctium
