import proofs.SDKRecoveryRead

open Noctium.SDKRecovery Noctium.SDKRecoveryRead

private def digest (c : Char) := String.ofList (List.replicate 64 c)

private def target : Target := ⟨digest 'e', digest 'f', digest '1'⟩
private def pin : Finality := ⟨7, digest 'a', digest 'b'⟩
private def initial : Session := ⟨1, some pin, true⟩

private def schedules : List (String × List RecoveryAction × List Cell) := [
  ("stable", [], [{name := "first"}, {name := "second"}]),
  ("before", [.begin], [{name := "first"}, {name := "second"}]),
  ("provider", [], [{name := "first", provider := [.begin]}, {name := "second"}]),
  ("decode", [], [{name := "first", decode := [.begin]}, {name := "second"}]),
  ("final-decode", [], [{name := "first"}, {name := "second", decode := [.begin]}])]

private def project : Observation → String
  | .dispatch name finalized => s!"dispatch:{name}:{finalized.stateHash}"
  | .decode name => s!"decode:{name}"
  | .unavailable => "unavailable_capability"
  | .release => "release"

def main : IO Unit := do
  for (name, before, cells) in schedules do
    IO.println (String.intercalate "\t" (name :: (run target initial before cells).map project))
