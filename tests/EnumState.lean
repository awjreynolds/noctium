import Noctium.Compiler

open Noctium Lean
open scoped Noctium

namespace EnumState

noctium_enum Phase where draft live closed end
noctium_enum Other where a b c end

noctium_circuit values where
  public p : Phase
  public q : Other
  output next : Phase := p
end

noctium_contract Workflow where
  cell phase : Phase
  map phases : Phase => Phase
  set seen : Phase
  list queue : Phase
  cell memo : struct Memo { phase : Phase }
  cell ordinal : UInt 8
  constructor(initial : Phase) where
    initialize phase := initial
  end
  entry store uses values where
    write phase := next
    read phase as current
    insert phases[p] := current
    read phases[current] as found
    insert seen[found]
    member seen[p] as present
    pushFront queue := found
    head queue as latest
    write memo := fields(latest)
    read memo as item
    write ordinal := cast(UInt 8, item_phase)
    return stored : Phase := item_phase
    return known : Bool := present
  end
end

private def ctx : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def store (n : Nat) : Except String (EvalEnv × LedgerState) := do
  let [ep] := Workflow.entrypoints | throw "missing store"
  ep.run ctx [("p", .uint 2 n), ("q", .uint 2 0)] {
    cells := [("phase", .uint 2 0), ("ordinal", .uint 255 0)]
    maps := [("phases", [])]
    trees := [("seen", .map []), ("queue", .list []),
      ("memo", .composite (.structure "EnumState.Workflow.Memo") [.uint 2 0])]}

run_cmd do
  let some (StateKind.cell ty) := (Workflow.state.find? (·.name == "phase")).map (·.kind)
    | throwError "missing phase"
  unless ty == .uint 2 && ty.storedWidth == some 1 do throwError "wrong phase width or range"
  for n in [0, 1, 2] do
    match store n with
    | .error msg => throwError msg
    | .ok (results, state) =>
      unless results.lookup "stored" == some (.uint 2 n) &&
          results.lookup "known" == some (.bool _root_.Bool.true) &&
          state.cells.lookup "ordinal" == some (.uint 255 n) &&
          state.cells.lookup "phase" == some (.uint 2 n) &&
          state.maps.lookup "phases" == some [(.uint 2 n, .uint 2 n)] do
        throwError "wrong stored ordinal {n}"
  match store 3 with
  | .error "noncanonical input 'p'" => pure ()
  | .error message => throwError "unexpected ordinal refusal: {message}"
  | .ok _ => throwError "accepted an out-of-range ordinal"
  let [ep] := Workflow.entrypoints | throwError "missing entry"
  if let .error diagnostic := Backend.Impact.lowerLedger Workflow.state ep then
    throwError diagnostic.message
  logInfo "passed enum Cell, Map, Set, List and record round trips, ordinal bound and Impact lowering"

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherCell where
  cell phase : Phase
  entry store uses values where
    write phase := q
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OrdinalCell where
  cell phase : Phase
  entry store uses values where
    write phase := 1
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract LostCell where
  cell number : UInt 8
  entry store uses values where
    write number := next
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherKey where
  map phases : Phase => Phase
  entry store uses values where
    insert phases[q] := p
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherValue where
  map phases : Phase => Phase
  entry store uses values where
    insert phases[p] := q
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherSet where
  set seen : Phase
  entry store uses values where
    insert seen[q]
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherList where
  list queue : Phase
  entry store uses values where
    pushFront queue := q
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract OtherField where
  cell memo : struct Memo { phase : Phase }
  entry store uses values where
    write memo := fields(q)
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract LostKey where
  map table : UInt 2 => Phase
  entry store uses values where
    insert table[next] := p
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract LostSet where
  set seen : UInt 2
  entry store uses values where
    insert seen[next]
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract LostList where
  list queue : UInt 2
  entry store uses values where
    pushFront queue := next
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_circuit lostOutput where
  public p : Phase
  output n : UInt 2 := p
end

/-- error: cast an enum to UInt before arithmetic or order comparison -/
#guard_msgs in
noctium_circuit ordered where
  public p : Phase
  assert p < p, "not ordered"
end

/-- error: cast an enum to UInt before arithmetic or order comparison -/
#guard_msgs in
noctium_circuit added where
  public p : Phase
  output n : UInt 8 := cast(UInt 8, add(p, p))
end

/-- error: duplicate Noctium source type 'Phase' -/
#guard_msgs in
noctium_uint_type Phase := UInt 2

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract WrongInitial where
  cell phase : Phase
  constructor(initial : Other) where
    initialize phase := initial
  end
  entry store uses values where end
end

noctium_contract Nested where
  tree history : Phase => Other => Phase
  cell saved : Phase
  historicMerkleTree logTree : 2 of Phase
  noctium_function save(x : Phase) : Unit where
    write saved := x
  end
  entry store uses values where
    insert history[p][q] := p
    read history[p][q] as result
    save(result)
    read saved as priorValue
    insertLeaf logTree := priorValue
  end
end

/-- error: enum values must match the declared enum type. Use an explicit cast to store an ordinal -/
#guard_msgs in
noctium_contract WrongRead where
  cell phase : Phase
  cell other : Other
  entry store uses values where
    read phase as current
    write other := current
  end
end

end EnumState

namespace ReverseOrder
noctium_uint_type Status := UInt 8

/-- error: duplicate Noctium source type 'Status' -/
#guard_msgs in
noctium_enum Status where draft live end
end ReverseOrder

namespace SharedTypeNames
noctium_enum Phase where draft live end
noctium_field_type Amount := Field

/-- error: duplicate Noctium source type 'Phase' -/
#guard_msgs in
noctium_field_type Phase := Field

/-- error: duplicate Noctium source type 'Amount' -/
#guard_msgs in
noctium_enum Amount where small large end

/-- error: duplicate Noctium source type 'Amount' -/
#guard_msgs in
noctium_uint_type Amount := UInt 8

noctium_circuit enumAfterCollision where
  public value : Phase
  output result : Phase := value
end

#guard enumAfterCollision.inputs.map (·.ty) == [.uint 1]
end SharedTypeNames
