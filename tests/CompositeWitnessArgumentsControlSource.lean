import CompositeWitnessArguments

open scoped Noctium

noctium_control compositeWitnessArgumentsHost from CompositeWitnessArguments.inspectLimits.__program
  entry "noctium.witness-circuit.CompositeWitnessArguments.inspectLimits.v1"

def main : IO Unit := IO.println compositeWitnessArgumentsHost.pretty
