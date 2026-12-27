import NamedEnumMembers

open Lean Noctium

/-- Print the aggregate schema that the compiler emits for one enum of `compareAcrossModules`. -/
def main : List String → IO Unit
  | [id] => do
    let plan ← match Control.compileTypedWithLimits {} NamedEnumMembers.compareAcrossModules.__program
        "noctium.witness-circuit.NamedEnumMembers.compareAcrossModules.v1" with
      | .ok plan => pure plan
      | .error diagnostic => throw (IO.userError diagnostic.message)
    for item in ← IO.ofExcept (plan.getObjValAs? (Array Json) "types") do
      let schema ← IO.ofExcept (item.getObjVal? "schema")
      if ((schema.getObjVal? "layout").bind (·.getObjValAs? String "id")).toOption == some id then
        return ← IO.println schema.compress
    throw (IO.userError s!"no schema for {id}")
  | _ => throw (IO.userError "expected the name of one enum")
