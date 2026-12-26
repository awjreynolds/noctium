import Noctium.Frontend

open scoped Noctium

noctium_migration ByteTotal where
  prior low : UInt 8
  prior high : UInt 8

  next sum : UInt 16 := cast(UInt 16, add(low, mul(high, uint(256))))
  next layout : UInt 16 := uint(512)
end
