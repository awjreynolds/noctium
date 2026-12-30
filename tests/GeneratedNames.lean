import Noctium.Frontend

open scoped Noctium

/--
error: tests/GeneratedNames.lean:9:1: undisclosed private control from parameter 'secret' at tests/GeneratedNames.lean:10:3 reaches public output 'result'; source path: helper folded; disclose the controlling value explicitly
-/
#guard_msgs in
noctium_witness_circuit folded where
  private secret : Bool
  output shown : UInt 8 := fold(cast(UInt 8, 0), [vector(secret, secret)],
    fun total item => ite(item, total, cast(UInt 8, 1)))
end
