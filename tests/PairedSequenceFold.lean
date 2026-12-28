import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium

private def pairedFoldBytes : Noctium.Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

noctium_witness foldSeed() : Native
noctium_witness foldLeft() : Payload pairedFoldBytes
noctium_witness foldRight() : Payload pairedFoldBytes

noctium_witness_circuit pairedSequenceFold using pairedFoldBytes where
  let sum : Native := fold(witness foldSeed(),
    [witness foldLeft(), witness foldRight()],
    fun acc left right =>
      add(add(mul(acc, 10), mul(cast(Native, left), 2)), cast(Native, right)))
  output result : Native := disclose(sum)
end

#guard
  let compiled := Noctium.Witness.compile pairedSequenceFold.__program
    "noctium.witness-circuit.pairedSequenceFold.v1"
  compiled.toOption.map (fun source => source.calls.map (·.name)) ==
    some ["foldSeed", "foldLeft", "foldRight"]

/-- error: fold sequence lengths must match -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUnequalPairedFold where
  output result : Native := fold(7, [vector(1, 2), vector(3)],
    fun acc left right => add(add(mul(acc, 10), mul(left, 2)), right))
end

noctium_contract PairedSequenceFold where
  entry run uses pairedSequenceFold where
    return folded : Native := result
  end
end
