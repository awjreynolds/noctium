import Lean

private def source (body : String) : String :=
  "import Noctium.Frontend\nopen scoped Noctium\n" ++
  "noctium_circuit request where\n  public amount : UInt 16\nend\n" ++
  "noctium_contract Token where\n  cell reserve : UInt 16\n  entry claim uses request where\n" ++
  "    " ++ body ++ "\n  end\nend\n"

private def cases : List (String × String × String) := [
  ("state", source "read reserv as left",
    "9:9: error: Unknown state 'reserv'.\nhelp: Did you mean 'reserve'?"),
  ("read", source "assert amount <= left, \"too much\"",
    "9:21: error: unknown Noctium value 'left'\nhelp: Read a cell first, for example 'read reserve as left'."),
  ("assignment", source "write reserve = amount",
    "9:18: error: Use ':=' for assignment instead of '='."),
  ("assert", source "assert amount > 0\n    assert amount <= 10, \"too much\"",
    "9:4: error: assert needs a refusal text.\nhelp: Use assert amount > 0, \"empty claim\"."),
  ("reserved", source "read reserve as from",
    "9:20: error: 'from' is a reserved word. Choose another name."),
  ("type", (source "write reserve := amount").replace "amount : UInt 16" "amount : uint16",
    "4:18: error: Unknown type 'uint16'.\nhelp: Write UInt 16."),
  ("hash", source "assert eq(hash(amount), amount), \"different\"",
    "9:14: error: Unknown function 'hash'.\nhelp: For a hash of Bytes32 use persistentHash32(...)."),
  ("function", source "assert mystery(amount), \"different\"",
    "9:11: error: Unknown function 'mystery'.")
]

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let path := (dir / "Example.lean").toString
  for (name, input, expected) in cases do
    unless args.isEmpty || args.contains name do continue
    IO.FS.writeFile path input
    let result ← IO.Process.output {cmd := ".lake/build/bin/noctium", args := #["check", path]}
    let output := result.stdout ++ result.stderr
    unless result.exitCode == 1 && output == s!"{path}:{expected}\n" do
      throw (IO.userError s!"{name} expected {expected}\nreceived {output}")
    IO.println s!"PASS {name}"
