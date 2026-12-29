namespace Noctium.Testing

def unavailableFunction : String → Option String
  | "qualified Jubjub point-validation oracle is unavailable" => some "jubjub.pointValid"
  | "qualified Jubjub coordinate oracle is unavailable" => some "jubjubFromCoordinates"
  | "qualified Jubjub generator-multiplication oracle is unavailable" => some "jubjubMulGenerator"
  | "qualified Jubjub multiplication oracle is unavailable" => some "jubjubMul"
  | "qualified Jubjub addition oracle is unavailable" => some "jubjubAdd"
  | "qualified Jubjub negation oracle is unavailable" => some "jubjubNeg"
  | "qualified hash_to_curve oracle is unavailable" => some "hashToCurve"
  | "qualified foreign point-addition oracle is unavailable" => some "foreign.pointAdd"
  | "qualified foreign point-multiplication oracle is unavailable" => some "curveMul"
  | "qualified foreign generator-multiplication oracle is unavailable" => some "curveMulGenerator"
  | "qualified foreign point-serialization oracle is unavailable" => some "foreign.pointToBytes"
  | "qualified foreign point-decoding oracle is unavailable" => some "foreign.pointFromBytes"
  | "qualified transient_hash oracle is unavailable" => some "transientHash"
  | "qualified Bytes32 persistent-hash oracle is unavailable" => some "persistentHash32"
  | "qualified FAB Compress oracle is unavailable" => some "opaqueBytesCompress"
  | "qualified SHA-512 oracle is unavailable" => some "sha512"
  | "qualified Keccak-256 oracle is unavailable" => some "keccak256"
  | "qualified Jubjub byte-serialization oracle is unavailable" => some "jubjubToBytes32"
  | "qualified Jubjub byte-decoding oracle is unavailable" => some "jubjubFromBytes32"
  | "unsupported test oracle: poseidon2" => some "poseidon2"
  | "reference evaluator does not execute cross-contract claims" => some "claimContractCall"
  | "missing execution contract address" => some "readSelf"
  | _ => none

end Noctium.Testing
