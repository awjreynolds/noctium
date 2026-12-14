import proofs.OpaqueByteWitnessDisclosure
import proofs.OpaqueByteWitnessNative

open Lean
run_cmd do
  let env ← getEnv
  for root in [``OpaqueByteWitnessDisclosure.authorized, ``OpaqueByteWitnessDisclosure.two_run,
      ``OpaqueByteWitnessDisclosure.unauthorized_rejected,
      ``OpaqueByteWitnessDisclosure.trailing_zero_envelope,
      ``OpaqueByteWitnessDisclosure.trailing_zero,
      ``OpaqueByteWitnessNative.checked_roundtrip, ``OpaqueByteWitnessNative.native_iff,
      ``OpaqueByteWitnessNative.empty_binding, ``OpaqueByteWitnessNative.trailing_zero_binding,
      ``OpaqueByteWitnessNative.raw_substitution_rejected, ``OpaqueByteWitnessNative.altered_public_rejected] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing opaque witness theorem {root}"
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName == `proofs.OpaqueByteWitnessDisclosure || modName == `proofs.OpaqueByteWitnessNative then
      for info in mod.constants do
        if info.isTheorem || info.isAxiom then
          for ax in ← Lean.collectAxioms info.name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "unapproved axiom {ax} in {info.name}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected one artifact directory")
  OpaqueByteWitnessNative.run dir
