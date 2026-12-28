import Noctium.Helpers.SourceLimits

namespace Noctium.Helpers

open Noctium.Helpers.Internal

-- Keep only side-effect-free scalar terms eligible. In particular, disclosures,
-- external effects, helper calls and witness terms retain ordinary loop expansion.
private partial def staticAssertionTerm : Term → Bool
  | .native _ | .bool _ | .uint _ _ | .ref _ => true
  | .binary _ left right | .boolAnd left right | .boolOr left right
  | .boolXor left right | .ult left right | .eq left right =>
    staticAssertionTerm left && staticAssertionTerm right
  | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .at _ value => staticAssertionTerm value
  | _ => false

def Internal.flatStaticAssertionSequence : List Statement → Bool
  | [] => false
  | body => body.all fun
    | .assert condition _ => staticAssertionTerm condition
    | _ => false

private partial def flatReferenceName : Term → Option String
  | .ref name => some name
  | .at _ value => flatReferenceName value
  | _ => none

private def flatUnitWitnessProvider (program : Program) (name : String) : Bool :=
  match program.witnesses.find? (·.name == name) with
  | some signature =>
    signature.result == .unit && signature.parameters.map (·.type) == [.scalar .native]
  | none => false

def Internal.flatUnitWitnessCallName (program : Program) (index : String) :
    List Statement → Option String
  | [.evaluate (.witnessCall _ name [argument])] =>
    if flatReferenceName argument == some index && flatUnitWitnessProvider program name then
      some name else none
  | [.bind alias (.scalar .native) source,
      .evaluate (.witnessCall _ name [argument])] =>
    if flatReferenceName source == some index && flatReferenceName argument == some alias &&
        flatUnitWitnessProvider program name then some name else none
  | _ => none

private partial def stripTermAt : Term → Term
  | .at _ value => stripTermAt value
  | value => value

private def flatNativeWitnessProvider (program : Program) (name : String) : Bool :=
  match program.witnesses.find? (·.name == name) with
  | some signature =>
    signature.result == .scalar .native && signature.parameters.length == 1
  | none => false

private def flatIndexReference (index : String) (term : Term) : Bool :=
  match stripTermAt term with
  | .ref name => name == index
  | _ => false

private def flatScalarIndexType : Ty → Bool
  | .native | .uint _ => true
  | _ => false

private def flatTypedIndexArgument (program : Program) (index name : String)
    (argument : Term) : Bool := Id.run do
  let some signature := program.witnesses.find? (·.name == name) | return false
  let [parameter] := signature.parameters | return false
  match stripTermAt argument with
  | .ref argumentName =>
    return argumentName == index && parameter.type == .scalar .native &&
      parameter.sourceNominal.isNone && parameter.sourceNominalField.isNone
  | .cast target value =>
    return flatIndexReference index value && parameter.type == .scalar target &&
      flatScalarIndexType target && parameter.sourceNominal.isNone &&
      parameter.sourceNominalField.isNone
  | .castNominalUInt target value =>
    return flatIndexReference index value && parameter.type == .scalar (.uint target.maximum) &&
      parameter.sourceNominal == some target.name && parameter.sourceNominalField.isNone
  | _ => return false

private def flatNativeLiteral (term : Term) : Bool :=
  match stripTermAt term with
  | .native _ => true
  | .cast .native value =>
    match stripTermAt value with
    | .native _ | .uint _ _ => true
    | _ => false
  | .castNominalField _ value =>
    match stripTermAt value with
    | .native _ => true
    | _ => false
  | _ => false

private def flatNativeIndexOrLiteral (index : String) (term : Term) : Bool :=
  flatIndexReference index term || flatNativeLiteral term ||
    match stripTermAt term with
    | .cast .native value => flatIndexReference index value
    | _ => false

private def directReference (name : String) (term : Term) : Bool :=
  match stripTermAt term with
  | .ref candidate => candidate == name
  | _ => false

partial def Internal.replaceFlatLoopIndex (index : String) (replacement : Term) : Term → Term
  | .at span value => .at span (replaceFlatLoopIndex index replacement value)
  | .ref name => if name == index then replacement else .ref name
  | .cast target value => .cast target (replaceFlatLoopIndex index replacement value)
  | .castNominalUInt target value =>
    .castNominalUInt target (replaceFlatLoopIndex index replacement value)
  | value => value

private partial def replaceFlatAliasReference (alias : String) (replacement : Term) :
    Term → Term
  | .at span value => .at span (replaceFlatAliasReference alias replacement value)
  | .ref name => if name == alias then replacement else .ref name
  | value => value

partial def Internal.preserveFlatCallSpans (template replacement : Term) : Term :=
  match template with
  | .at span value => .at span (preserveFlatCallSpans value replacement)
  | _ => replacement

partial def Internal.replaceFlatWitnessAssertion (alias index : String)
    (witnessValue indexValue : Term) : Term → Option Term
  | .at span condition =>
    (replaceFlatWitnessAssertion alias index witnessValue indexValue condition).map (.at span)
  | .eq left right =>
    if directReference alias left && flatNativeIndexOrLiteral index right then
      some (.eq (replaceFlatAliasReference alias witnessValue left)
        (replaceFlatLoopIndex index indexValue right))
    else if directReference alias right && flatNativeIndexOrLiteral index left then
      some (.eq (replaceFlatLoopIndex index indexValue left)
        (replaceFlatAliasReference alias witnessValue right))
    else none
  | _ => none

def Internal.flatFieldWitnessAssertion (program : Program) (index : String) :
    List Statement → Option (String × String × Term × Term × Term × Option String)
  | [.bind alias (.scalar .native) witnessValue, .assert condition message] =>
    match stripTermAt witnessValue with
    | .witnessCall _ name [argument] =>
      if alias != index && flatNativeWitnessProvider program name &&
          flatTypedIndexArgument program index name argument then
        match replaceFlatWitnessAssertion alias index (.native 0) (.native 0) condition with
        | some _ =>
          some (alias, name, argument, witnessValue, condition, message)
        | none => none
      else none
    | _ => none
  | _ => none

private def flatGeneratedIndexArgument (program : Program) (name : String)
    (argument : Term) : Option Nat := Id.run do
  let some signature := program.witnesses.find? (·.name == name) | return none
  let [parameter] := signature.parameters | return none
  match stripTermAt argument with
  | .native value =>
    if parameter.type == .scalar .native && parameter.sourceNominal.isNone &&
        parameter.sourceNominalField.isNone then return some value
  | .cast target value =>
    if parameter.type == .scalar target && flatScalarIndexType target &&
        parameter.sourceNominal.isNone && parameter.sourceNominalField.isNone then
      match stripTermAt value with
      | .native number => return some number
      | _ => pure ()
  | .castNominalUInt target value =>
    if parameter.type == .scalar (.uint target.maximum) &&
        parameter.sourceNominal == some target.name && parameter.sourceNominalField.isNone then
      match stripTermAt value with
      | .native number => return some number
      | _ => pure ()
  | _ => pure ()
  return none

private def flatGeneratedWitnessSide (program : Program) (witness peer : Term) :
    Option (String × String × Nat) := do
  let .witnessCall site name [argument] := stripTermAt witness | none
  let loopPrefix := "noctium.loop.call."
  if !site.startsWith loopPrefix || !flatNativeWitnessProvider program name ||
      !flatNativeLiteral peer then none
  let suffix := (site.drop loopPrefix.length).toString
  let ordinal ← suffix.toNat?
  if suffix != toString ordinal || ordinal ≥ UInt64.size then none
  let value ← flatGeneratedIndexArgument program name argument
  some (site, name, value)

private def flatGeneratedWitnessAssertionInfo (program : Program) (condition : Term) :
    Option (String × String × Nat) :=
  match stripTermAt condition with
  | .eq left right =>
    (flatGeneratedWitnessSide program left right).orElse fun _ =>
      flatGeneratedWitnessSide program right left
  | _ => none

def isGeneratedWitnessAssertion (program : Program) (statement : Statement) : Bool :=
  match statement with
  | .assert condition _ => (flatGeneratedWitnessAssertionInfo program condition).isSome
  | _ => false

partial def Internal.rejectLoopReturns (span : SourceSpan) (fuel : Nat)
    (body : List Statement) : Except Diagnostic Unit := go fuel body
where
  go : Nat → List Statement → Except Diagnostic Unit
    | _, [] => pure ()
    | 0, _ :: _ => resource span "finite range return scan"
    | fuel + 1, statement :: rest => match statement with
      | .return _ => fail span "return cannot escape a finite range body"
      | .branch _ yes no => go fuel (yes ++ no ++ rest)
      | .forRange _ _ _ nested => go fuel (nested ++ rest)
      | _ => go fuel rest

-- Generated iterations are unconditional lexical blocks. A user-written
-- lookalike with an early return must keep its original continuation.
def Internal.expandedRangeIterationBlock : Statement → Bool
  | .branch (.bool true) (.bind _ (.scalar .native) (.native _) :: body) [] =>
    (rejectLoopReturns {} ({} : Limits).maxSourceNodes body).isOk
  | _ => false

private partial def statementTreeCount : List Statement → Nat
  | [] => 0
  | .branch _ yes no :: rest => 1 + statementTreeCount yes + statementTreeCount no + statementTreeCount rest
  | .forRange _ _ _ body :: rest => 1 + statementTreeCount body + statementTreeCount rest
  | _ :: rest => 1 + statementTreeCount rest

-- The lowerer processes consecutive iterations in a loop and closes each
-- block before starting its sibling. Charge the deepest member of each run.
-- Source, expanded-node and execution budgets still count every copy.
partial def Internal.iterationDepthSavings (body : List Statement) : Nat := Id.run do
  let mut savings := 0
  let mut deepest := 0
  for statement in body do
    let nested := match statement with
      | .branch _ yes no => iterationDepthSavings yes + iterationDepthSavings no
      | .forRange _ _ _ children => iterationDepthSavings children
      | _ => 0
    savings := savings + nested
    if expandedRangeIterationBlock statement then
      let cost := statementTreeCount [statement] - nested
      savings := savings + min deepest cost
      deepest := max deepest cost
    else
      deepest := 0
  return savings

private def flatGeneratedWitnessCall (program : Program) (statement : Statement) :
    Option (String × String × Nat) :=
  match statement with
  | .evaluate (.witnessCall site name [.native value]) =>
    if !site.startsWith "noctium.loop.call." then none
    else
      match program.witnesses.find? (·.name == name) with
      | some signature =>
        if signature.result == .unit &&
            signature.parameters.map (·.type) == [.scalar .native] then
          some (site, name, value)
        else none
      | none => none
  | _ => none

def Internal.flatWitnessCallPrefix (program : Program) : List Statement →
    List (String × String × Nat) × List Statement
  | [] => ([], [])
  | statement :: rest =>
    match flatGeneratedWitnessCall program statement with
    | none => ([], statement :: rest)
    | some call =>
      let (calls, suffix) := flatWitnessCallPrefix program rest
      (call :: calls, suffix)

def Internal.flatWitnessAssertionPrefix (program : Program) : List Statement →
    List Term × List Statement
  | [] => ([], [])
  | statement :: rest =>
    match statement with
    | .assert condition _ =>
      match flatGeneratedWitnessAssertionInfo program condition with
      | none => ([], statement :: rest)
      | some _ =>
        let (assertions, suffix) := flatWitnessAssertionPrefix program rest
        (condition :: assertions, suffix)
    | _ => ([], statement :: rest)

partial def Internal.flatWitnessCallDepthSavings (program : Program) : List Statement → Nat
  | [] => 0
  | statements =>
    let (run, suffix) := flatWitnessCallPrefix program statements
    if !run.isEmpty then
      run.length - 1 + flatWitnessCallDepthSavings program suffix
    else
      let (assertions, suffix) := flatWitnessAssertionPrefix program statements
      if !assertions.isEmpty then
        assertions.length - 1 + flatWitnessCallDepthSavings program suffix
      else
        match statements with
        | [] => 0
        | statement :: rest =>
          let nested := match statement with
            | .branch _ yes no =>
              if expandedRangeIterationBlock statement then 0
              else flatWitnessCallDepthSavings program yes + flatWitnessCallDepthSavings program no
            | .forRange _ _ _ body => flatWitnessCallDepthSavings program body
            | _ => 0
          nested + flatWitnessCallDepthSavings program rest

end Noctium.Helpers
