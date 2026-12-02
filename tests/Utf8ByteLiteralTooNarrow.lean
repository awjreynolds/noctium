import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit rejectUtf8LiteralWidth where
  output narrow : Bytes 1 := disclose(bytes(1, "é"))
end
