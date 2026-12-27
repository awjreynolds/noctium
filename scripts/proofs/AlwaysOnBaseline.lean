import ReuseBaseline
import examples.AggregateSerialization
import examples.openzeppelin.ConfidentialToken
import tests.NativeBytePacking

/-! Emit relations without the rewrites that run on every lowering. Generated
by replay-always-on-rewrites.py, `ReuseBaseline` is a copy of the lowerer with a
switch for each of them. The shipped compiler has no such switch. -/
open Noctium (StateDecl Entrypoint)
open Noctium.Backend OpenZeppelinPort

private def modes : List (String × ReuseBaseline.Reuse) := [
  ("same", {}), ("rows", {rows := false}), ("points", {points := false}),
  ("zeros", {zeros := false}), ("leaves", {leaves := false}),
  ("before", {rows := false, points := false, zeros := false, leaves := false})]

private def contracts : List (String × List StateDecl × List Entrypoint) := [
  ("OpenZeppelinPort.ConfidentialToken", ConfidentialToken.state, ConfidentialToken.entrypoints),
  ("AggregateSerialization.Codec", AggregateSerialization.Codec.state,
    AggregateSerialization.Codec.entrypoints),
  ("HashVectorFold", HashVectorFold.state, HashVectorFold.entrypoints)]

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected an output directory")
  for (mode, reuse) in modes do
    IO.FS.createDir s!"{directory}/{mode}"
    for (contract, state, entrypoints) in contracts do
      for operation in entrypoints do
        let name := s!"{contract}.{operation.name}"
        let lower := fun gated =>
          ReuseBaseline.lowerEntrypoint state operation .rangeAndAssertions reuse gated
        let .ok relation := lower false
          | throw (IO.userError s!"lowering rejected {name} for {mode}")
        IO.FS.writeFile s!"{directory}/{mode}/{name}.zkir" (relation.pretty ++ "\n")
        -- The producer check derives the shipped term, so it may refuse a baseline.
        let verdict := match lower true with
          | .ok _ => "accepted"
          | .error diagnostic => diagnostic.message
        IO.println s!"{mode}\t{name}\t{verdict}"
