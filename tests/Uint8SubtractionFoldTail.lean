import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium

private def subtractionItemsWire : Noctium.Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

noctium_witness foldItems() : Payload subtractionItemsWire
noctium_witness afterFold(expected : UInt 8) : Unit

noctium_witness_circuit subtractionFoldTail using subtractionItemsWire where
  let folded : UInt 8 := fold(uint(7), [witness foldItems()],
    fun acc item => sub(acc, item))
  witness afterFold(folded)
  output result : UInt 8 := disclose(folded)
end

#guard
  let compiled := Noctium.Witness.compile subtractionFoldTail.__program
    "noctium.witness-circuit.subtractionFoldTail.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["foldItems", "afterFold"]

noctium_contract Uint8SubtractionFoldTail where
  entry run uses subtractionFoldTail where
    return folded : UInt 8 := result
  end
end
