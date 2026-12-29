import Noctium.Frontend

open Lean Elab Command Noctium

private def commandLines (lines : List String) : String := "\n".intercalate lines

private def depth (place : String) : Nat := if place == "last" then 2 else 4

private def fields (place : String) : List String := [
  s!"cell {place}Cell : Native", s!"counter {place}Count", s!"map {place}Table : Bytes32 => Native",
  s!"list {place}Queue : Native", s!"merkleTree {place}Tree : {depth place}"]

private def again (place : String) (statements : List String) : List String :=
  if place == "last" then statements else []

private def writes (place : String) : List String := [
  s!"write {place}Cell := {place}Amount", s!"increment {place}Count by {place}Step",
  s!"insert {place}Table[owner] := {place}Price", s!"pushFront {place}Queue := {place}Amount",
  s!"insertField {place}Tree := {place}Amount"] ++
  again place (s!"pushFront {place}Queue := {place}Amount" ::
    List.replicate 3 s!"insertField {place}Tree := {place}Amount")

private def reads (place : String) : List String := [
  s!"read {place}Cell as {place}Value", s!"read {place}Count as {place}Total",
  s!"read {place}Table[owner] as {place}Entry", s!"length {place}Queue as {place}Length",
  s!"isFull {place}Tree as {place}Full"]

private def results (place : String) : List String := [
  s!"return {place}ValueOut : Native := {place}Value", s!"return {place}TotalOut : UInt 64 := {place}Total",
  s!"return {place}EntryOut : Native := {place}Entry", s!"return {place}LengthOut : UInt 64 := {place}Length",
  s!"return {place}FullOut : Bool := {place}Full"]

private def clears (place : String) : List String := [
  s!"reset {place}Cell", s!"reset {place}Count", s!"remove {place}Table[owner]",
  s!"popFront {place}Queue", s!"reset {place}Tree"] ++ again place [s!"popFront {place}Queue"]

private def bothEnds (part : String → List String) : List String := part "first" ++ part "last"

private def wideRoot (total : Nat) : String :=
  let between := (List.range (total - (bothEnds fields).length)).map fun index => s!"cell between{index} : Native"
  commandLines <| [s!"noctium_contract WideRoot{total} where"] ++ fields "first" ++ between ++ fields "last" ++
    ["entry put uses wideInputs where"] ++ bothEnds writes ++ ["end"] ++
    ["entry putWhen uses wideInputs where"] ++ (bothEnds writes).map ("when enabled " ++ ·) ++ ["end"] ++
    ["entry get uses wideOwner where"] ++ bothEnds reads ++ bothEnds results ++ ["end"] ++
    ["entry clear uses wideOwner where"] ++ bothEnds clears ++ ["end", "end"]

private def elaborateSource (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok command => elabCommand command
  | .error reason => throwError reason

noctium_circuit wideInputs where
  public enabled : Bool
  public owner : Bytes32
  public firstAmount : Native
  public firstPrice : Native
  public firstStep : UInt 16
  public lastAmount : Native
  public lastPrice : Native
  public lastStep : UInt 16
end

noctium_circuit wideOwner where
  public owner : Bytes32
end

run_cmd
  for total in [257, 3375] do elaborateSource (wideRoot total)

run_cmd
  let names := (List.range 3375).map fun index => s!"field{index}"
  elaborateSource <| commandLines <| ["noctium_contract WideConstructor where"] ++
    names.map (s!"cell {·} : Native") ++ ["constructor(start : Native) where"] ++
    names.map (s!"initialize {·} := start") ++ ["end", "end"]

#guard WideRoot3375.state.map (·.name) == (WideRoot257.state.take 5).map (·.name) ++
  (List.range 3365).map (s!"between{·}") ++ (WideRoot257.state.drop 252).map (·.name)
#guard WideConstructor.state.map (·.name) == (List.range 3375).map (s!"field{·}")
#guard WideConstructor.constructor.any fun initial =>
  initial.initializers.map (·.state) == WideConstructor.state.map (·.name)

private def helperRefusal (fields : Nat) : Option String :=
  match Helpers.syntacticPreflight {} {
      ledger := (List.range fields).map fun index => {name := s!"field{index}", kind := .cell .bool}} with
  | .ok _ => none
  | .error diagnostic => some diagnostic.message

#guard helperRefusal 256 != helperRefusal 257
#guard helperRefusal 257 ==
  some "helper resource limit exceeded: a contract with these helpers has at most 256 ledger fields"

run_cmd
  let before ← get
  elaborateSource (wideRoot 3376)
  let messages ← (← get).messages.toList.mapM fun message => message.data.toString
  modify fun _ => before
  unless messages == ["a contract has 3376 ledger fields; the limit is 3375"] do
    throwError "unexpected answer to 3376 fields: {messages}"
