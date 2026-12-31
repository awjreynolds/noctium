import Noctium.Installation
import Noctium.Target

private def source (body : String) : String :=
  "import Noctium.Frontend\nopen scoped Noctium\n" ++
  "noctium_circuit request where\n  public amount : UInt 16\nend\n" ++
  "noctium_contract Token where\n  cell reserve : UInt 16\n  entry claim uses request where\n" ++
  "    " ++ body ++ "\n  end\nend\n"

private def witness (value : String) : String :=
  "import Noctium.Frontend\nopen scoped Noctium\n" ++
  "noctium_witness_circuit request where\n  public amount : UInt 8\n" ++
  "  let v := " ++ value ++ "\n  output kept : UInt 8 := amount\nend\n" ++
  "noctium_circuit other where\n  public amount : UInt 8\nend\n"

private def otherChecked : String :=
  let target := Noctium.TargetProfile.current
  s!"\nchecked 1 circuit(s), 0 contract(s); target {target.name} ({target.qualification})"

private def cases : List (String × String × String) := [
  ("state", source "read reserv as left",
    "9:9: error: Unknown state 'reserv'.\nhelp: Did you mean 'reserve'?"),
  ("read", source "assert amount <= left, \"too much\"",
    "9:21: error: unknown Noctium value 'left'\nhelp: Check the spelling and scope of 'left'. To read a cell, write 'read CELL as left'."),
  ("assignment", source "write reserve = amount",
    "9:18: error: Use ':=' for assignment instead of '='."),
  ("assert", source "assert amount > 0\n    assert amount <= 10, \"too much\"",
    "9:4: error: assert needs a refusal text.\nhelp: Use assert amount > 0, \"empty claim\"."),
  ("reserved", source "read reserve as from",
    "9:20: error: 'from' is a reserved word. Choose another name."),
  ("type", (source "write reserve := amount").replace "amount : UInt 16" "amount : uint16",
    "4:18: error: Unknown type 'uint16'.\nhelp: Write UInt 16."),
  ("hash", source "assert hash(amount) == amount, \"different\"",
    "9:11: error: Unknown function 'hash'.\nhelp: For a hash of Bytes32 use persistentHash32(...)."),
  ("equal", source "assert eq(amount, amount), \"different\"",
    "9:11: error: Unknown function 'eq'.\nhelp: Write a == b."),
  ("subtract", source "write reserve := sub(reserve, amount)",
    "9:21: error: Unknown function 'sub'.\nhelp: Write a - b."),
  ("equal in a witness", witness "eq(amount, 3)",
    "5:11: error: no compatible helper overload 'eq'\nhelp: Write a == b." ++ otherChecked),
  ("subtract in a witness", witness "sub(amount, 3)",
    "5:11: error: no compatible helper overload 'sub'\nhelp: Write a - b." ++ otherChecked),
  ("own function named sub", (witness "sub(amount, 3)").replace "noctium_witness_circuit request"
      "noctium_function sub(x : UInt 8) : UInt 8 where\n  return x\nend\nnoctium_witness_circuit request with sub",
    "8:11: error: no compatible helper overload 'sub'" ++ otherChecked),
  ("function", source "assert mystery(amount), \"different\"",
    "9:11: error: Unknown function 'mystery'.")
]

private def contract (circuit state body : String) (types := "") : String :=
  "import Noctium\nopen scoped Noctium\n" ++ types ++ "noctium_circuit request where\n" ++ circuit ++
  "end\nnoctium_contract Example where\n" ++ state ++ "  entry run uses request where\n" ++
  body ++ "  end\nend\n"

private def commonMistakes : List (String × String × String) := [
  ("duplicate", contract "" "  cell c : Native\n  cell c : Native\n" "",
    "7:7: error: State 'c' is already declared at line 6.\nhelp: Give each state declaration a unique name and update its uses."),
  ("disclose", contract "  private a : Native\n" "  cell x : Native\n" "    write x := a\n",
    "9:4: error: {path}:9:5: undisclosed private parameter 'a' at {path}:4:3 reaches public cell write 'x'; use disclose(...) for the released value"),
  ("constructor-time", contract "" "  constructor() where\n    blockTimeBefore(100) as early\n  end\n" "",
    "6:21: error: unexpected token 'blockTimeBefore('; expected 'end'\n{path}:6:21: help: Only an entry can check the block time. Move this check out of the constructor or circuit."),
  ("dynamic-index", contract "  public vector : [Native, Native]\n  public index : UInt 8\n  output item : Native := tupleAt(vector, index)\n" "" "",
    "6:41: error: unexpected identifier; expected numeral\n{path}:6:41: help: A position must be a fixed number, for example tupleAt(values, 0). Choose between positions with ite(index == 0, tupleAt(values, 0), tupleAt(values, 1))."),
  ("bounds", contract "  public vector : [Native, Native]\n  output item : Native := tupleAt(vector, 10)\n" "" "",
    "5:42: error: tuple index 10 is out of bounds for 'vector' with 2 fields.\nhelp: Positions start at 0. The last one is 1."),
  ("sealed", contract "  public x : Native\n" "  sealed cell c : Native\n  constructor() where\n    initialize c := 0\n  end\n" "    write c := x\n",
    "12:4: error: {path}:12:5: sealed state 'c' cannot be written by an entrypoint\n{path}:12:4: help: Set a sealed state in the constructor. Remove 'sealed' if an entry must change it."),
  ("circuit-write", contract "  public a : Native\n  write total := a\n" "  cell total : Native\n" "",
    "4:19: error: unexpected token 'write'; expected 'end'\n{path}:4:19: help: A circuit only computes values. Put 'write' in an entry."),
  ("write-after-return", contract "" "  cell c : Native\n" "    return result : Native := 1\n    write c := 1\n",
    "8:31: error: unexpected token 'write'; expected 'end'"),
  ("branch-return", contract "  public enabled : Bool\n" "" "    if enabled then { return result : Native := 1 } else { }\n",
    "8:21: error: unexpected token 'return'; expected '}'\n{path}:8:21: help: Every call must return a value. Put 'return' after the closing '}', for example 'return result : Native := ite(enabled, 1, 0)'."),
  ("counter-write", contract "" "  counter count\n" "    write count := 0\n",
    "8:10: error: 'write' needs a cell. 'count' is a counter.\nhelp: Use 'increment count by 1', 'decrement count by 1' or 'reset count'."),
  ("unknown-type", contract "  public v : Missing\n" "" "", "4:13: error: Unknown type 'Missing'."),
  ("record-field", contract "  public a : Native\n  public b : Native\n" "  cell pair : struct Pair { first : Native second : Bool }\n" "    write pair := fields(a, b)\n",
    "10:28: error: Noctium expression type mismatch. Expected Bool, found Native.\nhelp: Use a Bool condition, for example value == 0 for a number."),
  ("sum", contract "  public x : UInt 8\n  public y : UInt 8\n  output total : UInt 8 := add(x, y)\n" "" "",
    "6:27: error: Noctium expression type mismatch; use an explicit narrowing cast. Expected UInt 8, found UIntRange 511.\nhelp: Widen the destination or check the range with cast(UInt 8, value)."),
  ("opaque-hash", contract "  private msg : OpaqueString\n  output digest : Bytes32 := disclose(persistentHash32(msg))\n" "" "",
    "5:55: error: persistentHash32 expects Bytes32, found OpaqueString.\nhelp: Pass the 32-byte value you want to hash."),
  ("helper-argument", contract "  public value : Native\n" "  noctium_function enabled(flag : Bool) : Unit where\n  end\n" "    enabled(value)\n",
    "10:12: error: Noctium expression type mismatch. Expected Bool, found Native.\nhelp: Use a Bool condition, for example value == 0 for a number."),
  ("angle-type", contract "  public x : Uint<64>\n" "" "",
    "4:17: error: unexpected token '<'; expected 'end'\n{path}:4:17: help: Write UInt 64."),
  ("angle-bytes", contract "" "  cell c : Bytes<32>\n" "",
    "6:16: error: unexpected token '<'; expected numeral\n{path}:6:16: help: Write Bytes32."),
  ("as-cast", contract "  public x : UInt 64\n  output y : UInt 8 := x as Uint<8>\n" "" "",
    "5:24: error: unexpected token 'as'; expected 'end'\n{path}:5:24: help: Write cast(UInt 8, value) to convert a value. A wider UInt needs no cast."),
  ("angle-hash", contract "  public x : Bytes32\n  output y : Bytes32 := persistentHash<Bytes<32>>(x)\n" "" "",
    "5:24: error: Choose the hash by its input: persistentHash32 for Bytes32 or persistentHashNative for Native."),
  ("const-entry", contract "  public limit : UInt 64\n" "  cell c : UInt 64\n" "    const max = limit;\n    write c := max\n",
    "9:4: error: Use let to name a value.\nhelp: let max := limit"),
  ("const-circuit", contract "  public limit : UInt 64\n  const max = limit;\n" "" "",
    "5:2: error: Use let and a type to name a value, for example let total : UInt 64 := 100."),
  ("const-typed", contract "" "  cell c : UInt 64\n" "    const max: Uint<64> = 1;\n    write c := max\n",
    "8:4: error: Use let to name a value.")
]

private def projectMessages (dir : System.FilePath) : IO Unit := do
  let install : Noctium.Installation := ⟨dir, "test"⟩
  let manifest := Lean.Json.mkObj [
    ("name", .str "Demo"), ("packages", .arr #[Lean.Json.mkObj [
      ("name", .str "noctium"), ("type", .str "path"), ("dir", .str ".lake/packages/noctium-test")]])]
  let toolchain := s!"leanprover/lean4:v{Lean.versionString}\n"
  IO.FS.writeFile (dir / "lakefile.toml") "3567190281"
  let check := fun (version json expected : String) => do
    IO.FS.writeFile (dir / "lean-toolchain") version
    IO.FS.writeFile (dir / "lake-manifest.json") json
    let result ← try
        install.check dir
        pure "unexpected success"
      catch e => pure e.toString
    unless result.contains expected && !result.contains "3567190281" do
      throw (IO.userError s!"expected project check at {expected}")
  check "3567190281" manifest.compress "lean-toolchain"
  check toolchain "{" "valid JSON"
  check toolchain "{}" "lake-manifest.json name"
  for packages in [Lean.Json.arr #[], .arr #[.null, .null]] do
    check toolchain (manifest.setObjVal! "packages" packages).compress "one package"
  for (key, value) in [("name", "noctium"), ("type", "path"), ("dir", ".lake/packages/noctium-test")] do
    check toolchain (manifest.compress.replace (Lean.toJson value).compress "3567190281") s!"packages[0].{key}"
  check toolchain manifest.compress "lakefile.toml"
  IO.println "PASS project files and package fields"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.isEmpty || args.contains "project" then projectMessages dir
  let path := (dir / "Example.lean").toString
  if args.isEmpty || args.contains "source" then
    IO.FS.writeBinFile path ⟨#[255]⟩
    for (input, expected) in [(path, "invalid UTF-8"), (dir.toString, "regular file"),
        ((dir / "missing.lean").toString, "file not found")] do
      let result ← IO.Process.output {cmd := ".lake/build/bin/noctium", args := #["check", input]}
      unless result.exitCode == 1 && result.stderr.contains expected do
        throw (IO.userError s!"expected {expected}, received {result.stderr}")
    IO.println "PASS source file errors"
  for (name, input, expected) in cases ++ commonMistakes do
    unless args.isEmpty || args.contains name do continue
    IO.FS.writeFile path input
    let result ← IO.Process.output {cmd := ".lake/build/bin/noctium", args := #["check", path]}
    let output := result.stdout ++ result.stderr
    let expected := expected.replace "{path}" path
    unless result.exitCode == 1 && output == s!"{path}:{expected}\n" do
      throw (IO.userError s!"{name} expected {expected}\nreceived {output}")
    IO.println s!"PASS {name}"

#eval main []
