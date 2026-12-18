import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def roles : List (Name × Name) := [
  (`OpaqueByteWitnessPolicy.authorized, `OpaqueByteWitnessDisclosure.authorized),
  (`OpaqueByteWitnessPolicy.two_run, `OpaqueByteWitnessDisclosure.two_run),
  (`OpaqueByteWitnessPolicy.checked_roundtrip, `OpaqueByteWitnessNative.checked_roundtrip),
  (`OpaqueByteWitnessPolicy.write_read_roundtrip, `OpaqueByteCellRoundtrip.write_read_roundtrip)]

/-- Check each candidate against every anchor, including the twelve crossed
pairs. A kernel comparison error is never evidence of inequivalence. -/
private def check (env : Environment) (anchor proof : Name) : IO Json := do
  let some (.thmInfo term) := env.toKernelEnv.find? proof |
    throw (IO.userError s!"expected theorem {proof}")
  unless term.levelParams.isEmpty do
    throw (IO.userError s!"unexpected universe parameters for {proof}")
  for (name, _) in roles do
    let some (.defnInfo statement) := env.toKernelEnv.find? name |
      throw (IO.userError s!"expected definition {name}")
    unless statement.type == mkSort .zero && statement.levelParams.isEmpty do
      throw (IO.userError s!"expected a closed proposition at {name}")
    match Kernel.isDefEq env {} term.type statement.value with
    | .ok same =>
      unless same == (name == anchor) do
        throw (IO.userError s!"wrong statement pairing {proof} and {name}")
    | .error _ => throw (IO.userError s!"kernel comparison failed for {proof} and {name}")
  let axioms ← IO.ofExcept (Audit.axiomsIn env proof)
  return Json.mkObj [
    ("policy", toJson anchor.toString), ("proof", toJson proof.toString),
    ("axioms", toJson (axioms.map Name.toString)),
    ("proposition", toJson (toString term.type))]

def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
  let env ← GenericStateExportAudit.replayExports model candidate
    (roles.map Prod.fst) (roles.map Prod.snd)
  let rows ← roles.mapM fun (anchor, proof) => check env anchor proof
  IO.println (toJson rows).compress
