import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace ReadableRecordConstruction

private def readingWire : Helpers.Wire.Codec := {
  payload := .structure "ReadableRecordConstruction.Reading"
  frameBytes := 34
  composites := {structures := [{
    id := "ReadableRecordConstruction.Reading"
    fields := [
      {name := "reading", type := .scalar .native},
      {name := "count", type := .scalar (.uint 255)},
      {name := "active", type := .scalar .bool}
    ]
  }]}
}

private def envelopeWire : Helpers.Wire.Codec := {
  payload := .structure "ReadableRecordConstruction.Envelope"
  frameBytes := 66
  composites := {structures := readingWire.composites.structures ++ [{
    id := "ReadableRecordConstruction.Envelope"
    fields := [
      {name := "payload", type := readingWire.payload},
      {name := "epoch", type := .scalar .native}
    ]
  }]}
}

private def pairWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar .native, .scalar .bool]
  frameBytes := 33
}

private def vectorWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

private def wideVectorWire : Helpers.Wire.Codec := {
  payload := .vector 3 (.scalar (.uint 65535))
  frameBytes := 6
}

private def emptyVectorWire : Helpers.Wire.Codec := {
  payload := .vector 0 (.scalar (.uint 255))
  frameBytes := 0
}

noctium_witness observeActive(marker : Native) : Bool
noctium_witness observeCount(marker : Native) : UInt 8
noctium_witness observeReading(marker : Native) : Native
noctium_witness loadBase(marker : Native) : Payload readingWire
noctium_witness loadPair(marker : Native) : Payload pairWire
noctium_witness loadVector(marker : Native) : Payload vectorWire
noctium_witness loadBytes(marker : Native) : Bytes 2
noctium_witness loadUnit(marker : Native) : Unit

private def genericCountSource : Noctium.Helpers.Specialization.Program := {
  base := {witnesses := [observeCount.__witnessSignature]},
  declarations := [
    {id := ⟨0, 0⟩, name := "observe",
      parameters := [{name := "T", kind := .type}],
      values := [("marker", .native)], result := .parameter "T",
      body := [.return (some (.cast (.parameter "T")
        (.witnessCall "count" "ReadableRecordConstruction.observeCount" [.ref "marker"])))]},
    {id := ⟨0, 1⟩, name := "countTwice",
      values := [("seed", .native)], result := .uint (.literal 65535),
      body := [
        .bind "first" (.uint (.literal 255))
          (.call ⟨0, 0⟩ [.type (.uint (.literal 255))] [.ref "seed"]),
        .bind "second" (.uint (.literal 65535))
          (.call ⟨0, 0⟩ [.type (.uint (.literal 65535))]
            [.binary .add (.ref "seed") (.native 1)]),
        .bind "total" (.uint (.literal 65535))
          (.cast (.uint (.literal 65535))
            (.binary .add
              (.cast (.uint (.literal 65535)) (.ref "first"))
              (.ref "second"))),
        .return (some (.disclose {} (.ref "total")))
      ]}
  ],
  exports := [{
    name := "countTwice",
    target := ⟨0, 1⟩,
    inputs := [{name := "seed", type := .native, visibility := .public}]
  }]
}

noctium_witness_circuit specializedCount from generic(genericCountSource) entry "countTwice"

private def readingHelpers : Helpers.Program := {
  scopes := [{id := 0}, {id := 1, parent := some 0}]
  declarations := [
    {id := ⟨0, 0⟩, name := "raiseReading",
      parameters := [{name := "base", ty := .native}, {name := "active", ty := .bool}],
      compositeParameters := [("base", readingWire.payload)],
      result := .composite readingWire.payload, declaredPure := _root_.Bool.true,
      body := [
        .bind "nextReading" (.scalar .native)
          (.call "increment" [.project (.ref "base") (.field "reading")]),
        .return (some (.composite readingWire.payload [
          .ref "nextReading",
          .project (.ref "base") (.field "count"),
          .ref "active"
        ]))]},
    {id := ⟨0, 1⟩, name := "increment",
      parameters := [{name := "value", ty := .native}], result := .scalar .native,
      declaredPure := _root_.Bool.true,
      body := [.return (some (.binary .add (.ref "value") (.native 1)))]},
    {id := ⟨1, 0⟩, name := "increment",
      parameters := [{name := "value", ty := .native}], result := .scalar .native,
      declaredPure := _root_.Bool.true,
      body := [.return (some (.binary .add (.ref "value") (.native 10)))]}
  ],
  composites := readingWire.composites
}

noctium_witness_circuit helperRewrite using readingWire with readingHelpers where
  public seed : Native
  let rewritten := invoke(raiseReading, [
    witness loadBase(seed),
    witness observeActive(add(seed, 1))
  ])
  output result := disclose(rewritten)
end

noctium_witness_circuit helperProject using readingWire with readingHelpers where
  public seed : Native
  let rewritten := invoke(raiseReading, [witness loadBase(seed), true])
  output readingOnly : Native := disclose(field(rewritten, reading))
end

/-- error: no compatible helper overload 'raiseReading' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsHelperArity using readingWire with readingHelpers where
  public seed : Native
  output result := disclose(invoke(raiseReading, [witness loadBase(seed)]))
end

/-- undisclosed private provider result 'ReadableRecordConstruction.loadBase' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedHelper using readingWire with readingHelpers where
  public seed : Native
  output result := invoke(raiseReading, [witness loadBase(seed), true])
end

noctium_witness_circuit build using readingWire where
  public seed : Native
  let constructed := record(Payload readingWire, {
    active := witness observeActive(add(seed, 1)),
    count := witness observeCount(add(seed, 2)),
    reading := witness observeReading(add(seed, 3))
  })
  output result := disclose(constructed)
end

#guard build.__program.composites.structures.any fun declaration =>
  declaration.id == "ReadableRecordConstruction.Reading" &&
  declaration.fields.map (fun field => (field.name, field.type)) == [
    ("reading", .scalar .native), ("count", .scalar (.uint 255)),
    ("active", .scalar .bool)]

private def callNames (program : Noctium.Helpers.Program) (name : String) : List String :=
  match Noctium.Witness.compile program
    s!"noctium.witness-circuit.ReadableRecordConstruction.{name}.v1" with
  | .ok compiled => compiled.calls.map (·.name)
  | .error _ => []

#guard callNames build.__program "build" == [
  "ReadableRecordConstruction.observeActive",
  "ReadableRecordConstruction.observeCount",
  "ReadableRecordConstruction.observeReading"]

noctium_witness_circuit patch using readingWire, envelopeWire where
  public seed : Native
  let updated := record(Payload readingWire, {
    ..witness loadBase(seed),
    active := witness observeActive(add(seed, 1)),
    count := witness observeCount(add(seed, 2))
  })
  let replaced := record(Payload readingWire, {
    ..witness loadBase(add(seed, 3)),
    active := false,
    count := uint(1),
    reading := seed
  })
  assert eq(field(replaced, reading), seed), "check failed: eq(field(replaced, reading), seed)"
  let wrapped := record(Payload envelopeWire, {payload := updated, epoch := 0})
  let patched := record(Payload envelopeWire, {..wrapped, epoch := seed})
  output result := disclose(field(patched, payload))
end

#guard callNames patch.__program "patch" == [
  "ReadableRecordConstruction.loadBase",
  "ReadableRecordConstruction.observeActive",
  "ReadableRecordConstruction.observeCount",
  "ReadableRecordConstruction.loadBase"]

noctium_witness_circuit spreadTuple using pairWire, vectorWire where
  public seed : Native
  let head := tuple(seed, ..witness loadPair(add(seed, 1)))
  let octets := tuple(
    ..witness loadVector(add(seed, 2)),
    ..witness loadBytes(add(seed, 3))
  )
  output result := disclose(tuple(
    head,
    octets,
    ..witness loadUnit(add(seed, 4)),
    ..tuple(),
    tuple(true, uint(1))
  ))
end

#guard (Noctium.Witness.compile spreadTuple.__program
  "noctium.witness-circuit.ReadableRecordConstruction.spreadTuple.v1").isOk

noctium_witness_circuit packOctets using vectorWire where
  public seed : Native
  let packed := packBytes(
    7,
    ..witness loadVector(add(seed, 2)),
    ..witness loadBytes(add(seed, 3)),
    ..witness loadUnit(add(seed, 4)),
    ..tuple(),
    23
  )
  output revealed : Bytes 6 := disclose(reverseBytes(packed))
end

#guard (Noctium.Witness.compile packOctets.__program
  "noctium.witness-circuit.ReadableRecordConstruction.packOctets.v1").isOk

noctium_witness_circuit sliceSequences using pairWire, vectorWire where
  public seed : Native
  let suffix := slice(witness loadPair(add(seed, 1)), 1, 2)
  let values := slice(witness loadVector(add(seed, 2)), 1, 2)
  let empty := slice(witness loadPair(add(seed, 3)), 2, 2)
  let octet := slice(witness loadBytes(add(seed, 4)), 1, 2)
  output result := disclose(tuple(suffix, values, empty, octet))
end

#guard (Noctium.Witness.compile sliceSequences.__program
  "noctium.witness-circuit.ReadableRecordConstruction.sliceSequences.v1").isOk

noctium_witness_circuit constructVectors using vectorWire, wideVectorWire, emptyVectorWire where
  public seed : Native
  let values := witness loadVector(add(seed, 2))
  let inferred := vector(uint(5), ..values)
  let widened := vector(Payload wideVectorWire, [uint(5), ..values])
  let empty := vector(Payload emptyVectorWire, [..witness loadUnit(add(seed, 4))])
  output result := disclose(tuple(inferred, widened, empty))
end

#guard (Noctium.Witness.compile constructVectors.__program
  "noctium.witness-circuit.ReadableRecordConstruction.constructVectors.v1").isOk

/-- error: vector element count does not match its declared length -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsVectorLength using wideVectorWire where
  public seed : Native
  output result := disclose(vector(Payload wideVectorWire, [uint(5)]))
end

/-- error: vector element has an incompatible declared type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsVectorElementType using wideVectorWire where
  public seed : Native
  output result := disclose(vector(Payload wideVectorWire, [true, uint(5), uint(6)]))
end

/-- error: slice requires start ≤ stop ≤ sequence length -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsOutOfBoundsVectorSlice using vectorWire where
  public seed : Native
  output result := disclose(slice(witness loadVector(seed), 1, 3))
end

/-- error: packBytes element requires an unsigned type within UInt8 -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsWidePackByte where
  public wide : UInt 16
  output result : Bytes 1 := disclose(packBytes(wide))
end

/-- error: expected a tuple, vector, fixed Bytes or Unit -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsScalarSpread where
  public seed : Native
  output result := disclose(tuple(..seed))
end

/-- undisclosed private parameter 'pair.0' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedTupleSpread using pairWire where
  private pair : Payload pairWire
  output result := tuple(..pair)
end

private def otherReadingWire : Helpers.Wire.Codec := {
  payload := .structure "ReadableRecordConstruction.OtherReading"
  frameBytes := 34
  composites := {structures := [{
    id := "ReadableRecordConstruction.OtherReading"
    fields := [
      {name := "reading", type := .scalar .native},
      {name := "count", type := .scalar (.uint 255)},
      {name := "active", type := .scalar .bool}
    ]
  }]}
}

noctium_witness loadOtherBase(marker : Native) : Payload otherReadingWire

/-- error: record spread requires the same nominal Payload type -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsOtherNominalSpread using readingWire, otherReadingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    ..witness loadOtherBase(seed)
  }))
end

/-- error: record spread must appear once, before named fields -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsLateSpread using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    active := false,
    ..witness loadBase(seed)
  }))
end

/-- error: unknown record field 'x' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUnknownField using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    active := true, count := uint(0), reading := 0, x := 0
  }))
end

/-- error: duplicate record field 'count' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsDuplicateField using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    active := true, count := uint(0), count := uint(1), reading := 0
  }))
end

/-- error: missing record field 'active' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsMissingField using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    count := uint(0), reading := 0
  }))
end

/-- error: readable witness expression type mismatch -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsBadFieldType using readingWire where
  public seed : Native
  output result := disclose(record(Payload readingWire, {
    active := true, count := true, reading := 0
  }))
end

/-- undisclosed private provider result 'ReadableRecordConstruction.observeReading' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsUndisclosedPrivate using readingWire where
  public seed : Native
  output result := record(Payload readingWire, {
    active := witness observeActive(add(seed, 1)),
    count := witness observeCount(add(seed, 2)),
    reading := witness observeReading(add(seed, 3))
  })
end

end ReadableRecordConstruction

noctium_contract ReadableRecordConstruction where
  entry genericCount uses ReadableRecordConstruction.specializedCount where
    return observed : UInt 16 := result
  end
  entry helperRewrite uses ReadableRecordConstruction.helperRewrite where
    return result
  end
  entry helperProject uses ReadableRecordConstruction.helperProject where
    return result : Native := readingOnly
  end
  entry build uses ReadableRecordConstruction.build where
    return result
  end
  entry patch uses ReadableRecordConstruction.patch where
    return result
  end
  entry spreadTuple uses ReadableRecordConstruction.spreadTuple where
    return result
  end
  entry packOctets uses ReadableRecordConstruction.packOctets where
    return result : Bytes 6 := revealed
  end
  entry sliceSequences uses ReadableRecordConstruction.sliceSequences where
    return result
  end
  entry constructVectors uses ReadableRecordConstruction.constructVectors where
    return result
  end
end

-- The two generic calls feed one widened public result.
example : ReadableRecordConstruction.specializedCount.outputs.map (fun o => (o.name, o.ty)) =
    [("result", .uint 65535)] := rfl
