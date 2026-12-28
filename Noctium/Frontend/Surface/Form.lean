import Noctium.Frontend.Surface.Aggregates
import Noctium.Frontend.Surface.Bytes
import Noctium.Frontend.Surface.Control
import Noctium.Frontend.Surface.Curves
import Noctium.Frontend.Surface.Hashes
import Noctium.Frontend.Surface.Number

namespace Noctium.Surface
open Lean

inductive Form (α : Type)
  | number (form : Number α)
  | bytes (form : ByteForm α)
  | curve (form : Curve α)
  | hash (form : Hash α)
  | aggregate (form : Aggregate α)
  | control (form : Control α)

def readForm (source : TSyntax `nlexpr) : Option (Form (TSyntax `nlexpr)) :=
  Form.number <$> readNumber source <|> Form.bytes <$> readBytes source <|>
    Form.curve <$> readCurves source <|> Form.hash <$> readHashes source <|>
    Form.aggregate <$> readAggregates source <|> Form.control <$> readControl source

end Noctium.Surface
