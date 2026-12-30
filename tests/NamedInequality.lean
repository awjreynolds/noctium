import Noctium.Compiler

open scoped Noctium
open Noctium

namespace NamedInequality

noctium_uint_type Score := UInt 8
noctium_uint_type Level := UInt 8
noctium_field_type Amount := Field
noctium_field_type Weight := Field

noctium_circuit scoresDiffer where
  public a : Score
  public b : Score
  output answer : Bool := a != b
end

noctium_circuit scoresExpanded where
  public a : Score
  public b : Score
  output answer : Bool := (a == b) == false
end

noctium_circuit amountsDiffer where
  public a : Amount
  public b : Amount
  output answer : Bool := a != b
end

noctium_circuit amountsExpanded where
  public a : Amount
  public b : Amount
  output answer : Bool := (a == b) == false
end

noctium_witness_circuit secretsDiffer where
  private a : Score
  private b : Score
  output scores : Bool := disclose(a != b)
end

noctium_witness_circuit secretsExpanded where
  private a : Score
  private b : Score
  output scores : Bool := disclose((a == b) == false)
end

private def zkir (circuit : Circuit) : String :=
  match Backend.Zkir.lowerCircuit circuit with
  | .ok lowered => lowered.compress
  | .error message => s!"refused: {repr message}"

#guard (Backend.Zkir.lowerCircuit scoresDiffer).isOk && (Backend.Zkir.lowerCircuit amountsDiffer).isOk
#guard zkir {scoresDiffer with name := "same"} == zkir {scoresExpanded with name := "same"}
#guard zkir {amountsDiffer with name := "same"} == zkir {amountsExpanded with name := "same"}

#guard (Backend.Zkir.lowerCircuit secretsDiffer).isOk
#guard zkir {secretsDiffer with name := "same"} == zkir {secretsExpanded with name := "same"}

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

#guard match scoresDiffer.run ctx [("a", .uint 255 4), ("b", .uint 255 9)] with
  | .ok [("answer", .bool Bool.true)] => Bool.true
  | _ => Bool.false
#guard match scoresDiffer.run ctx [("a", .uint 255 4), ("b", .uint 255 4)] with
  | .ok [("answer", .bool Bool.false)] => Bool.true
  | _ => Bool.false

noctium_circuit scoreInputs where
  public a : Score
  public b : Score
end

noctium_circuit amountInputs where
  public a : Amount
  public b : Amount
end

noctium_contract Entries where
  entry scores uses scoreInputs where
    let r := a != b
    return answer : Bool := r
  end
  entry scoresLong uses scoreInputs where
    let r := (a == b) == false
    return answer : Bool := r
  end
  entry scoresCast uses scoreInputs where
    let r := cast(UInt 8, a) != cast(UInt 8, b)
    return answer : Bool := r
  end
  entry scoresCastLong uses scoreInputs where
    let r := (cast(UInt 8, a) == cast(UInt 8, b)) == false
    return answer : Bool := r
  end
  entry amounts uses amountInputs where
    let r := a != b
    return answer : Bool := r
  end
  entry amountsLong uses amountInputs where
    let r := (a == b) == false
    return answer : Bool := r
  end
end

private def lowered (operation : Entrypoint) : Except String (String × String) := do
  let operation := {operation with name := "same", circuit := {operation.circuit with name := "same"}}
  let .ok relation := Backend.Zkir.lowerEntrypoint Entries.state operation | throw "no relation"
  let .ok plan := Backend.Impact.lower Entries.state operation | throw "no plan"
  let written ← Compiler.nativePlanJsonChecked .current `Entries Entries.state Entries.constructor
    operation plan
  pure (relation.compress, written.compress)

#guard match Entries.entrypoints.map lowered with
  | [.ok scores, .ok scoresLong, .ok scoresCast, .ok scoresCastLong, .ok amounts, .ok amountsLong] =>
    scores == scoresLong && scoresCast == scoresCastLong && amounts == amountsLong
  | _ => Bool.false

/-- error: nominal UInt equality requires matching nominal operands -/
#guard_msgs in
noctium_circuit mixedScores where
  public a : Score
  public b : Level
  output answer : Bool := a != b
end

/-- error: nominal Field equality requires matching nominal operands -/
#guard_msgs in
noctium_circuit mixedAmounts where
  public a : Amount
  public b : Weight
  output answer : Bool := a != b
end

end NamedInequality
