import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit rejectUtf8DestinationWidth where
  output narrow : Bytes 1 := disclose(bytes(2, "é"))
end
