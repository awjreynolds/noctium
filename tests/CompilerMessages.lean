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
  for (name, input, expected) in cases do
    unless args.isEmpty || args.contains name do continue
    IO.FS.writeFile path input
    let result ← IO.Process.output {cmd := ".lake/build/bin/noctium", args := #["check", path]}
    let output := result.stdout ++ result.stderr
    unless result.exitCode == 1 && output == s!"{path}:{expected}\n" do
      throw (IO.userError s!"{name} expected {expected}\nreceived {output}")
    IO.println s!"PASS {name}"
