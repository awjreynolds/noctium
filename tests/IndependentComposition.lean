import contracts.IndependentComposition

open scoped Noctium

#guard (IndependentCallee.constructor.getD {}).initializers.map (·.state) ==
  ["acceptedCredential", "balance"]
