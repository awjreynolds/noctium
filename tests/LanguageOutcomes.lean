import Noctium.Frontend

open Noctium Noctium.Helpers
namespace LanguageOutcomes

private def unary : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "identity", parameters := [⟨"value", .native⟩],
      result := .scalar .native, body := [.return (some (.ref "value"))]}]
}

#guard (resolve unary 0 "identity" [.scalar .native]).isOk
#guard [[], [.scalar .native, .scalar .native]].all fun arguments =>
  match resolve unary 0 "identity" arguments with
  | .error diagnostic => diagnostic.message.contains "no compatible helper overload"
  | .ok _ => Bool.false

open scoped Noctium

private def pairWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar .bool]
  frameBytes := 2
}

noctium_witness_circuit pairDefault using pairWire where
  output pair := default(Payload pairWire)
end

noctium_witness_circuit narrowTuple where
  public first : UInt 16
  public second : UInt 16
  output items := tuple(cast(UInt 8, first), cast(UInt 8, second))
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected hash"
}

#guard match pairDefault.run ctx [] with
  | .ok values => values == [("result.0", .native 0), ("result.1", .native 0)]
  | .error _ => Bool.false

private def narrow (first second : Nat) :=
  narrowTuple.run ctx [("first", .uint 65535 first), ("second", .uint 65535 second)]

#guard match narrow 128 255 with
  | .ok values => values == [("result.0", .native 128), ("result.1", .native 255)]
  | .error _ => Bool.false
#guard !(narrow 256 255).isOk
#guard !(narrow 128 256).isOk

end LanguageOutcomes
