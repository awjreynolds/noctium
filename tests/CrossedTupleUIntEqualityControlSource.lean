import CrossedTupleUIntEquality

open Noctium

private def emitPlan (program : Helpers.Program) (name : String) : IO Unit := do
  let entryName := s!"noctium.witness-circuit.CrossedTupleUIntEquality.{name}.v1"
  match Control.compileTypedWithLimits {} program entryName with
  | .ok plan => IO.println plan.pretty
  | .error diagnostic => throw (IO.userError diagnostic.message)

def main : List String → IO Unit
  | ["narrowFirst"] => emitPlan CrossedTupleUIntEquality.narrowFirst.__program "narrowFirst"
  | ["wideFirst"] => emitPlan CrossedTupleUIntEquality.wideFirst.__program "wideFirst"
  | _ => throw (IO.userError "expected narrowFirst or wideFirst")
