import Noctium.Compiler

open Lean Elab Command
open scoped Noctium
open Noctium

namespace FormCases

noctium_uint_type Score := UInt 8
noctium_uint_type Level := UInt 8
noctium_field_type Amount := Field
noctium_enum Phase where Open Closed end

def composites : Types.CompositeEnv := {
  structures := [{
    id := "FormCases.Pair"
    fields := [{name := "count", type := .scalar (.uint 255)}, {name := "ready", type := .scalar .bool}]
  }]
  enumerations := [
    {id := "FormCases.Status", variants := [{name := "Pending"}, {name := "Done"}]},
    {id := "FormCases.Other.Status", variants := [{name := "Pending"}, {name := "Done"}]}]
}

def nativePairType : Types.CompositeType := .tuple [.scalar .native, .scalar .native]
def pairWire : Helpers.Wire.Codec := {payload := .structure "FormCases.Pair", frameBytes := 2, composites}
def statusWire : Helpers.Wire.Codec :=
  {payload := .enumeration "FormCases.Status", frameBytes := 2, composites}
def otherWire : Helpers.Wire.Codec :=
  {payload := .enumeration "FormCases.Other.Status", frameBytes := 2, composites}
def flagsWire : Helpers.Wire.Codec := {payload := .vector 2 (.scalar .bool), frameBytes := 2}
def noneWire : Helpers.Wire.Codec := {payload := .vector 0 (.scalar .native), frameBytes := 0}
def eitherWire : Helpers.Wire.Codec := Helpers.Wire.either "FormCases.Either" pairWire flagsWire

noctium_circuit peerInputs where
  private amount : UInt 8
  output provided : UInt 8 := disclose(amount)
end
noctium_circuit joinInputs where
  private left : UInt 8
  private right : Bool
  output first : UInt 8 := disclose(left)
  output second : Bool := disclose(right)
end
noctium_circuit emptyInputs where
end

noctium_contract Peer where
  cell total : UInt 8
  entry update uses peerInputs arguments [amount] where
    write total := provided
    return stored : UInt 8 := provided
  end
  entry join uses joinInputs arguments [left, right] where
    write total := first
    return kept : UInt 8 := first
    return agreed : Bool := second
  end
end
noctium_interface PeerCall where
  entry update accepts [value : UInt 8] yields [stored : UInt 8]
end
noctium_implements Peer implements PeerCall

noctium_function helper(value : UInt 8) : UInt 8 where
  return value
end
noctium_witness lookup(value : Native) : Native
noctium_witness accept(values : Payload noneWire) : Native
noctium_witness level(score : FormCases.Score) : FormCases.Score
noctium_witness ready(flags : Payload flagsWire, pair : Payload pairWire) : Bool

structure Outcome where
  failed : _root_.Bool
  messages : List (String × String × String)

private def severityName : MessageSeverity → String
  | .information => "information"
  | .warning => "warning"
  | .error => "error"

private def runMessages (command : Syntax) : CommandElabM Outcome := do
  let before := (← get).messages
  modify fun state => {state with messages := {}}
  try elabCommand command catch error => logException error
  let messages := (← get).messages
  modify fun state => {state with messages := before}
  let rows ← messages.toList.mapM fun message => do
    let finish := message.endPos.getD message.pos
    pure (severityName message.severity,
      s!"{message.pos.line}:{message.pos.column}-{finish.line}:{finish.column}",
      ← message.data.toString)
  return {failed := messages.hasErrors, messages := rows}

def caseRecord (name : Ident) (attempt : Nat) (command : Syntax) (emits := Bool.true) :
    CommandElabM Json := do
  let before ← get
  let elaborated ← runMessages command
  let traces := (circuitRegistry.getState (← getEnv)).filter (·.declName == name.getId)
    |>.toList.map fun info => reprStr info.outputTraces
  let compiled ← if elaborated.failed || !emits then pure none else some <$> do
    let directory := s!"{← getFileName}.out/{name.getId}/{attempt}"
    let target ← IO.FS.readFile TargetProfile.currentManifest
    runMessages (← `(#noctium_compile_target $(quote directory):str $(quote target):str
      $(quote "output"):str))
  modify fun _ => before
  return Json.mkObj [("elaborated", toJson elaborated.messages), ("traces", toJson traces),
    ("compiled", toJson (compiled.map (·.messages)))]

def report (name : Ident) (records : List Json) : CommandElabM Unit := do
  let line := Json.mkObj [("case", toJson name.getId.toString), ("records", toJson records)]
  IO.FS.withFile ((← getFileName) ++ ".messages") .append (·.putStrLn line.compress)

def nominalTypes : List String :=
  ["FormCases.Score", "FormCases.Level", "FormCases.Amount", "FormCases.Phase"]

private def resultTypes (record : Json) : List String :=
  let messages := (record.getObjValAs? (List (String × String × String)) "elaborated").toOption
  match (messages.getD []).map (·.2.2) with
  | [text] =>
    match text.splitOn "Expected Native, found " with
    | [_, rest] => (rest.splitOn ".\nhelp:").take 1
    | _ => if ["nominal", "enum"].any fun word => (text.splitOn word).length > 1 then nominalTypes else []
  | _ => []

private partial def namesNominal (source : Syntax) : _root_.Bool :=
  source.isIdent && nominalTypes.contains source.getId.toString ||
    source.getArgs.any namesNominal

private def triedTypes : List String := nominalTypes ++ ["UInt 8", "Bool", "Bytes32"]

private def byteLength? : String → Option Nat
  | "Bytes32" => some 32
  | text => if text.startsWith "Bytes " then (text.drop 6).toNat? else none

syntax formReading := (&"read_as" ident)?

private def readAs (form : TSyntax ``formReading) (value : TSyntax `nlexpr) :
    CommandElabM (TSyntax `nlexpr) := do
  let `(formReading| read_as $form:ident) := form | return value
  unless value.raw.isOfKind choiceKind do throwErrorAt form "the text has one reading only"
  let wanted ← match form.getId with
    | `ident => pure Bool.true
    | `nltype => pure Bool.false
    | _ => throwErrorAt form "unknown reading"
  let some found := value.raw.getArgs.find? (·[1].isIdent == wanted)
    | throwErrorAt value "the text has no such reading"
  pure ⟨found⟩

declare_syntax_cat form_input
syntax ident ":" noctium_witness_input_type : form_input

elab "core_form " name:ident "(" inputs:form_input,* ")" " := " value:nlexpr
    form:formReading : command => do
  let value ← readAs form value
  let inputs ← inputs.getElems.mapM fun input => do
    let `(form_input| $id:ident : $type:nltype) := input | throwErrorAt input "core input"
    pure (id, type)
  let declared ← inputs.mapM fun (id, type) => `(nlcstmt| public $id:ident : $type:nltype)
  let circuit := fun (type : TSyntax `nltype) =>
    `(noctium_circuit $name:ident where
        $declared:nlcstmt*
        let $(mkIdent `held):ident : $type := $value
        output $(mkIdent `answer):ident : $type := $value
      end)
  let first ← caseRecord name 0 (← circuit (← `(nltype| Native)))
  let mut records := [first]
  let nominal := inputs.any (fun (_, type) => namesNominal type) || namesNominal value
  let inferred := resultTypes first
  for found in (inferred ++ if nominal then triedTypes else []).eraseDups do
    if let .ok type := Parser.runParserCategory (← getEnv) `nltype found then
      records := records ++ [← caseRecord name records.length (← circuit ⟨type⟩)]
  if let some length := inferred.head?.bind byteLength? then
    let joined ← `(noctium_circuit $name:ident where
        $declared:nlcstmt*
        output $(mkIdent `answer):ident : Bytes $(quote (length + 32)) :=
          concatBytes($value, shieldedBurnKey())
      end)
    records := records ++ [← caseRecord name records.length joined (emits := Bool.false)]
  let (names, types) := inputs.unzip
  let step ← `(nlconstructorinit| for $(mkIdent `step):ident in 0 ..< 1 do
      let $(mkIdent `held):ident := $value:nlexpr
      increment $(mkIdent `total):ident by 1
    end)
  let built ← `(noctium_contract $name:ident where
    counter $(mkIdent `total):ident
    constructor($[$names:ident : $types:nltype],*) where
      $step:nlconstructorinit
    end
    entry $(mkIdent `inspect):ident uses $(mkIdent `emptyInputs):ident where
      read $(mkIdent `total):ident as $(mkIdent `count):ident
    end
  end)
  report name (records ++ [← caseRecord name records.length built (emits := Bool.false)])

private def authored (name : Ident) (attempt : Nat) (inputs : Array (TSyntax `form_input))
    (last : Array (TSyntax `noctium_witness_statement)) : CommandElabM Json := do
  let inputs ← inputs.mapM fun input => do
    let `(form_input| $id:ident : $type:noctium_witness_input_type) := input
      | throwErrorAt input "authored input"
    `(noctium_witness_statement| public $id:ident : $type)
  let statements := inputs ++ last
  caseRecord name attempt (← `(noctium_witness_circuit $name:ident
      using $(mkIdent `pairWire), $(mkIdent `statusWire), $(mkIdent `otherWire),
        $(mkIdent `flagsWire), $(mkIdent `eitherWire), $(mkIdent `noneWire) with $(mkIdent `helper) where
      $statements:noctium_witness_statement*
    end))

elab "authored_form " name:ident "(" inputs:form_input,* ")" " := " value:nlexpr
    form:formReading : command => do
  let value ← readAs form value
  let first ← authored name 0 inputs.getElems #[← `(noctium_witness_statement|
    output $(mkIdent `answer):ident := disclose(tuple($value:nlexpr)))]
  let mut records := [first]
  if (resultTypes first).length > 1 then
    for nominal in nominalTypes do
      if let .ok type := Parser.runParserCategory (← getEnv) `nltype nominal then
        let type : TSyntax `nltype := ⟨type⟩
        records := records ++ [← authored name records.length inputs.getElems #[← `(noctium_witness_statement|
          output $(mkIdent `answer):ident : $type := disclose($value:nlexpr))]]
  report name records

elab "asserted_form " name:ident "(" inputs:form_input,* ")" " := " value:nlexpr : command => do
  report name [← authored name 0 inputs.getElems #[
    ← `(noctium_witness_statement| assert $value:nlexpr, "holds"),
    ← `(noctium_witness_statement| output $(mkIdent `answer):ident : Bool := true)]]

end FormCases
open FormCases
