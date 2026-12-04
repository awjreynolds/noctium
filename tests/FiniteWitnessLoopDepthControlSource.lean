import FiniteWitnessLoopDepth

open scoped Noctium

noctium_control witnessLoop32Host from witnessLoop32.__program
  entry "noctium.witness-circuit.witnessLoop32.v1"

def main : IO Unit := IO.println witnessLoop32Host.pretty
