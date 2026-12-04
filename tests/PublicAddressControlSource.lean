import PublicAddressProvider

open scoped Noctium

noctium_control publicAddressProviderHost from PublicAddressProvider.fromProvider.__program
  entry "noctium.witness-circuit.PublicAddressProvider.fromProvider.v1"

def main : IO Unit := IO.println publicAddressProviderHost.pretty
