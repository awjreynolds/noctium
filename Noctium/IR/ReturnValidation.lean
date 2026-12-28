import Noctium.IR.Contract
import Noctium.IR.ExpressionValidation

namespace Noctium

private def fabChunkWidths (length : Nat) : List Nat := Id.run do
  if length == 0 then return []
  let count := (length + 30) / 31
  let highWidth := length - 31 * (count - 1)
  return highWidth :: List.replicate (count - 1) 31

private partial def layoutByteRanges (layout : Types.Layout) (offset : Nat := 0) :
    List (Nat × Nat) :=
  match layout with
  | .bytes length .byteField => if length == 0 then [] else [(offset, length)]
  | .tuple items => Id.run do
      let mut current := offset
      let mut ranges := []
      for item in items do
        ranges := ranges ++ layoutByteRanges item current
        current := current + item.leafCount
      return ranges
  | .structure _ fields => Id.run do
      let mut current := offset
      let mut ranges := []
      for (_, field) in fields do
        ranges := ranges ++ layoutByteRanges field current
        current := current + field.leafCount
      return ranges
  | .vector length element => Id.run do
      let mut current := offset
      let mut ranges := []
      for _ in [0:length] do
        ranges := ranges ++ layoutByteRanges element current
        current := current + element.leafCount
      return ranges
  | _ => []

private partial def layoutReturnFieldTypes (layout : Types.Layout) : List Ty :=
  match layout with
  | .opaque type => [type]
  | .tuple items => items.flatMap layoutReturnFieldTypes
  | .structure _ fields => fields.flatMap (layoutReturnFieldTypes ∘ Prod.snd)
  | .vector length element => (List.replicate length (layoutReturnFieldTypes element)).flatten
  | _ => List.replicate layout.leafCount .native

/-- Validate entrypoint return values after all source effects. -/
def Entrypoint.validateEffectSuffix (caps : Capabilities) (e : Entrypoint)
    (env : TypeEnv) : Except Diagnostic Unit := do
  unless uniqueNames (e.returns.map (·.name)) do
    throw {span := e.span, message := "duplicate entrypoint return label"}
  unless (e.returns.map Output.nativeReturnFieldCount).sum ≤ maxEntrypointReturnFields do
    throw {span := e.span, message := "entrypoint return field limit exceeded"}
  for output in e.returns do
    if (env.lookup output.name).isSome then
      throw {span := output.span, message := s!"entrypoint return '{output.name}' shadows a source binding"}
    match output.ty.validatePublicReturn caps with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
    match output.value.validate caps env with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
  unless uniqueNames (e.returnViews.map (·.name)) do
    throw {span := e.span, message := "duplicate logical entrypoint return name"}
  unless e.returnViews.length ≤ maxEntrypointReturnFields do
    throw {span := e.span, message := "entrypoint logical return view limit exceeded"}
  let mut groupedFields : List String := []
  for view in e.returnViews do
    unless !view.name.isEmpty do
      throw {span := e.span, message := "logical entrypoint return name must not be empty"}
    if (e.returns.any (·.name == view.name)) then
      throw {span := e.span, message := s!"logical return '{view.name}' conflicts with a physical return field"}
    unless uniqueNames view.fields do
      throw {span := e.span, message := s!"duplicate physical field in logical return '{view.name}'"}
    let checked ← match Types.checkedExpansion Types.defaultLimits view.environment view.type e.span with
      | .ok checked => pure checked
      | .error diagnostic => throw {span := e.span, message := diagnostic.message}
    let byteRanges := layoutByteRanges checked.value
    unless uniqueNames (view.packedBytesFields.map (fun field => toString field.leafOffset)) do
      throw {span := e.span, message := s!"duplicate packed byte return leaf offset in '{view.name}'"}
    let mut packedReduction := 0
    let mut packedNames : List String := []
    let mut previousEnd := 0
    let mut firstPacked := true
    for packed in view.packedBytesFields do
      unless packed.byteLength > 0 && byteRanges.contains (packed.leafOffset, packed.byteLength) do
        throw {span := e.span, message := s!"packed return '{view.name}' does not select a Bytes field"}
      unless packed.chunkWidths == fabChunkWidths packed.byteLength &&
          packed.fields.length == packed.chunkWidths.length do
        throw {span := e.span, message := s!"packed return '{view.name}' has invalid FAB chunk widths"}
      unless firstPacked || previousEnd ≤ packed.leafOffset do
        throw {span := e.span, message := s!"packed return '{view.name}' fields overlap or are out of logical order"}
      firstPacked := false
      previousEnd := packed.leafOffset + packed.byteLength
      unless uniqueNames packed.fields do
        throw {span := e.span, message := s!"duplicate packed return field in '{view.name}'"}
      unless uniqueNames (packedNames ++ packed.fields) do
        throw {span := e.span, message := s!"packed return field is used more than once in '{view.name}'"}
      packedNames := packedNames ++ packed.fields
      let contiguous := (view.fields.dropWhile (· != packed.fields.headD "")).take packed.fields.length
      unless contiguous == packed.fields do
        throw {span := e.span, message := s!"packed return '{view.name}' chunks must be contiguous"}
      packedReduction := packedReduction + packed.byteLength - packed.fields.length
    unless packedReduction ≤ checked.expandedLeaves &&
        view.fields.length == view.physicalFieldCount checked.expandedLeaves do
      throw {span := e.span, message := s!"logical return '{view.name}' field count does not match its type"}
    unless view.fields.length ≤ maxEntrypointReturnFields do
      throw {span := e.span, message := "entrypoint return field limit exceeded"}
    let fieldsInEntryOrder := e.returns.filterMap fun output =>
      if view.fields.contains output.name then some output.name else none
    unless fieldsInEntryOrder == view.fields do
      throw {span := e.span, message := s!"logical return '{view.name}' fields do not follow physical return order"}
    for fieldName in view.fields do
      if groupedFields.contains fieldName then
        throw {span := e.span, message := s!"physical return field '{fieldName}' belongs to multiple logical returns"}
      groupedFields := groupedFields ++ [fieldName]
    unless packedNames.all view.fields.contains do
      throw {span := e.span, message := s!"packed return '{view.name}' references a field outside its view"}
    let mut logicalIndex := 0
    let mut physicalIndex := 0
    let logicalTypes := layoutReturnFieldTypes checked.value
    let mut physicalTypes : List Ty := []
    while logicalIndex < checked.expandedLeaves do
      if let some packed := view.packedBytesFields.find? (·.leafOffset == logicalIndex) then
        unless (view.fields.drop physicalIndex).take packed.fields.length == packed.fields do
          throw {span := e.span, message := s!"packed return '{view.name}' fields do not follow schema order"}
        logicalIndex := logicalIndex + packed.byteLength
        physicalIndex := physicalIndex + packed.fields.length
        physicalTypes := physicalTypes ++ List.replicate packed.fields.length .native
      else
        let some type := logicalTypes[logicalIndex]?
          | throw {span := e.span, message := s!"logical return '{view.name}' is missing a field type"}
        logicalIndex := logicalIndex + 1
        physicalIndex := physicalIndex + 1
        physicalTypes := physicalTypes ++ [type]
    unless physicalIndex == view.fields.length do
      throw {span := e.span, message := s!"logical return '{view.name}' mapping leaves physical fields unused"}
    for (fieldName, type) in view.fields.zip physicalTypes do
      let some output := e.returns.find? (·.name == fieldName)
        | throw {span := e.span, message := s!"logical return '{view.name}' references missing physical field '{fieldName}'"}
      unless output.ty == type do
        throw {span := output.span, message := s!"logical return field '{fieldName}' does not match its physical type"}

end Noctium
