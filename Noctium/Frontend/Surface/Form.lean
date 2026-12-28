import Noctium.Frontend.Surface.Bytes
import Noctium.Frontend.Surface.Number

namespace Noctium.Surface
open Lean

inductive Form (α : Type)
  | number (form : Number α)
  | bytes (form : ByteForm α)

def readForm (source : TSyntax `nlexpr) : Option (Form (TSyntax `nlexpr)) :=
  Form.number <$> readNumber source <|> Form.bytes <$> readBytes source

end Noctium.Surface
