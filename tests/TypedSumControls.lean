import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace TypedSumControls

-- Use the Either declaration with typed Compress leaves, without a reversible frame.
private def eitherWire : Wire.Codec := Wire.either "TypedSumControls.TextOrBytes"
  {payload := .scalar .opaqueString, frameBytes := 32}
  {payload := .scalar .opaqueBytes, frameBytes := 32}

private def echoProgram : Helpers.Program := {
  composites := eitherWire.composites
  declarations := [{
    id := ⟨0, 0⟩, name := "preserve"
    parameters := [⟨"tag", .bool⟩, ⟨"text", .opaqueString⟩, ⟨"binary", .opaqueBytes⟩]
    result := .composite eitherWire.payload
    declaredPure := Bool.true
    body := [.return (some (.composite eitherWire.payload [
       .ref "tag", .ref "text", .ref "binary"]))]}]
}

noctium_witness_circuit echo with echoProgram where
  public tag : Bool
  public text : OpaqueString
  public binary : OpaqueBytes
  output echoed := invoke(preserve, [tag, text, binary])
  output selected := either(tag, text, binary)
end

private def flags : Wire.Codec := {
  payload := .vector 2 (.scalar .bool)
  frameBytes := 2
}

noctium_witness_circuit options using flags where
  public pair : Payload flags
  output presentPair := some(pair)
  output absentPair := none(Payload flags)
end

end TypedSumControls

noctium_contract TypedSumControls where
  cell seen : Bool
  entry echo uses TypedSumControls.echo where
    write seen := disclose(eq(result.echoed.is_left, 1))
    return echoed
    return selected
  end
  entry options uses TypedSumControls.options where
    return presentPair
    return absentPair
  end
end
