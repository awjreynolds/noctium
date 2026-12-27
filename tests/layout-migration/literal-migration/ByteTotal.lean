import Noctium.Frontend

open scoped Noctium

noctium_migration ByteTotal where
  prior sum : UInt 16
  prior layout : UInt 9

  next sum : UInt 16 := sum
  next layout : UInt 16 := uint(512)
end
