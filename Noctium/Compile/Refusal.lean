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

end Noctium.Compile
