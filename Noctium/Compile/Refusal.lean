import Noctium.Backend.KeyGeneration
import Noctium.IR

namespace Noctium.Compile

inductive Refusal where
  | located (diagnostic : Diagnostic)
  | plain (text : String)
  deriving Repr

def Refusal.text : Refusal → String
  | .located {span, message} => s!"{span.file}:{span.line}:{span.column}: {message}"
  | .plain text => text

def located (result : Except Diagnostic α) : Except Refusal α :=
  result.mapError .located

def checkKeyGeneration (span : SourceSpan) (relation : Lean.Json) : Except Refusal Unit := do
  if let some message := Backend.KeyGeneration.refusalReason? relation then
    throw <| .located {span, message}

def orRefuse (context : String) (result : Except String α) : Except Refusal α :=
  result.mapError fun message => .plain (context ++ message)

end Noctium.Compile
