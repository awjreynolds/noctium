import OpaqueWitnessDisclosure

open scoped Noctium

noctium_control opaqueWitnessDisclosureHost from OpaqueWitnessDisclosure.discloseLabel.__program
  entry "noctium.witness-circuit.OpaqueWitnessDisclosure.discloseLabel.v1"

def main : IO Unit := IO.println opaqueWitnessDisclosureHost.pretty
