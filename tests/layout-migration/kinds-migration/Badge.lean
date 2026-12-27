import Noctium.Frontend

open scoped Noctium

noctium_migration Badge where
  prior count : UInt 8
  prior active : Bool
  prior level : UInt 16
  prior owner : Native
  prior label : Bytes 32
  prior note : OpaqueBytes
  prior title : OpaqueString

  next count : UInt 16 := count
  next flags : UInt 8 := ite(active, uint(1), uint(0))
  next level : UInt 8 := cast(UInt 8, level)
  next owner : Bytes 32 := toBytes(owner, 32)
  next label : Bytes 32 := label
  next note : OpaqueBytes := note
  next title : OpaqueString := title
end
