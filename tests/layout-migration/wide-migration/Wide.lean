import Noctium.Frontend

open scoped Noctium

noctium_migration Wide where
  prior c0 : UInt 8
  prior c1 : UInt 8
  prior c2 : UInt 8
  prior c3 : UInt 8
  prior c4 : UInt 8
  prior c5 : UInt 8
  prior c6 : UInt 8
  prior c7 : UInt 8
  prior c8 : UInt 8
  prior c9 : UInt 8
  prior c10 : UInt 8
  prior c11 : UInt 8
  prior c12 : UInt 8
  prior c13 : UInt 8
  prior c14 : UInt 8
  prior c15 : UInt 8
  prior layout : UInt 9

  next c0 : UInt 8 := c0
  next c1 : UInt 8 := c1
  next c2 : UInt 8 := c2
  next c3 : UInt 8 := c3
  next c4 : UInt 8 := c4
  next c5 : UInt 8 := c5
  next c6 : UInt 8 := c6
  next c7 : UInt 8 := c7
  next c8 : UInt 8 := c8
  next c9 : UInt 8 := c9
  next c10 : UInt 8 := c10
  next c11 : UInt 8 := c11
  next c12 : UInt 8 := c12
  next c13 : UInt 8 := c13
  next c14 : UInt 8 := c14
  next c15 : UInt 8 := c15
  next layout : UInt 16 := uint(512)
end
