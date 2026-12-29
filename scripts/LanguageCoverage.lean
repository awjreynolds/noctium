import scripts.LanguageKinds
import proofs.ConfidentialTokenNativeExpression
import proofs.EffectCallValues

open Noctium Noctium.EffectCall OpenZeppelinPort.ConfidentialTokenNative
open Noctium.Zkir (Constraint)

namespace LanguageCoverage

#guard (locate [] 2 [] (.bytes32Literal (List.replicate 32 0))).isSome
#guard (locate [] 2 [] (.bytes32Literal [0])).isNone
#guard (shapeOf (.merkleTree 3 Bool.false)).isNone
#guard (shapeOf (.merkleTree 3 Bool.true)).isNone
#guard (shapeOf (.set .native)).isSome

def steps : List Constraint :=
  [.toBytes "x" "d", .bytesIntoNatives "d" "lo" "hi"]

#guard (locate steps 3 [("x", .native, .field (.reference "x"))]
  (.toBytes32 (.ref "x" : Expr .native))).isSome
#guard (locate steps 3 [] (.toBytes32 (.native 1))).isNone
#guard (locate steps 3 [("x", .jubjubScalar, .exponent "x")]
  (.toBytes32 (.ref "x" : Expr .jubjubScalar))).isNone

def hashSteps : List Constraint :=
  [.persistentHash (List.replicate 3 .bytes32) (List.replicate 6 (.reference "x")) "digest",
    .bytesIntoNatives "digest" "lo" "hi"]

#guard (locate hashSteps 3 [("a", .bytes 32, .bytes (.reference "x") (.reference "x"))]
  (.persistentHashVector32 [.ref "a", .ref "a", .ref "a"])).isSome
#guard (locate hashSteps 3 [] (.persistentHashVector32 [])).isNone

end LanguageCoverage

namespace Noctium.Other
scoped syntax (name := nlexprTrue) "duplicateTruth" : nlexpr
end Noctium.Other

open scoped Noctium Noctium.Other

run_cmd do
  let kinds := LanguageReference.grammar (← Lean.getEnv)
  let names := (kinds.filter (·.1 == `nlexpr)).map fun k => LanguageReference.kindName k.2
  unless names.contains "nlexprTrue" && names.contains "Noctium.Other.nlexprTrue" do
    throwError "the language inventory lost a namespace"
