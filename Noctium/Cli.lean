import Noctium.Installation
import Noctium.EntryPointHash
import Noctium.Verification
import Noctium.Target
import Noctium.Semantics
import Noctium.ArtifactRole

namespace Noctium.Cli

private def manifest : String := TargetProfile.currentManifest

def version : String := "0.1.0"

def usage : String := "Noctium " ++ version ++ "\n\
Usage: noctium --version\n\
       noctium new <project>\n\
       noctium test [project] [--match TEXT]\n\
       noctium cost <artifacts> [--save <new-file> | --baseline <file>]\n\
       noctium profiles\n\
       noctium check <file> [--target <manifest>] [--public [ENTRY]]\n\
       noctium compile <file> [--target <manifest>] [--emit <role>]... [--bindings rust|typescript]\n\
                       [--output <new-or-empty-directory>]\n\
Artifact roles: ledger, standalone, witness, control, specialization, observations.\n\
Omit --emit to generate all applicable roles.\n\
Default target: " ++ manifest ++ "\n\
Ordinary builds deduplicate range checks and repeated assertions.\n\
The target is a release candidate and unqualified.\n\
       noctium report <project> (--output <new-file> | --check <file>)\n\
       noctium localnet <project> [--witnesses FILE] [--test NAME | --save-evidence]\n\
       noctium node start | stop | status\n\
       noctium deploy [--new] --authority locked | <threshold> <key>...\n\
       noctium preview <operation>\n\
       noctium upgrade --authority 1 dev-owner\n\
       noctium call <operation>\n\
       noctium read"

def checkUsage : String := "Usage: noctium check <file> [--target <manifest>] [--public [ENTRY]]\n\
Options:\n\
  --public [ENTRY]     Show what a successful call reveals (default file Contract.lean)\n\
  --target <manifest>  Target profile\n\
                       (default: " ++ manifest ++ ")\n\
  -h, --help           Show check help"

def compileUsage : String := "Usage: noctium compile <file> [--target <manifest>] [--emit <role>]... [--bindings rust|typescript]\n\
                       [--output <new-or-empty-directory>]\n\
Options:\n\
  --target <manifest>             Target profile\n\
                                  (default: " ++ manifest ++ ")\n\
  --emit <role>                   Emit ledger, standalone, witness, control, specialization, or observations\n\
  --bindings typescript           Generate TypeScript bindings\n\
  --bindings rust                 Generate Rust bindings\n\
  --output <directory>            New or empty output directory (default: build/noctium)\n\
  -h, --help                      Show compile help"

structure Options where
  input : String
  publicEntry : Option String := none
  target : String := manifest
  output : String := "build/noctium"
  emit : List ArtifactRole := []
  bindings : String := ""
  deriving Repr

private def parseOptions (input : String) (args : List String) (compiling : Bool) :
    Except String Options := go { input } args false false
where
  go (opts : Options) (args : List String) (hasTarget hasOutput : Bool) :
      Except String Options :=
    match args with
    | [] => do
      ArtifactRole.validateSelection opts.emit (opts.bindings == "rust") (opts.bindings == "typescript")
      pure opts
    | "--public" :: rest =>
      if compiling then .error "--public is only supported by check"
      else if opts.publicEntry.isSome then .error "duplicate --public option"
      else if rest.isEmpty || (rest.head?.getD "").startsWith "--" then
        go {opts with publicEntry := some ""} rest hasTarget hasOutput
      else match rest with
        | entry :: tail => go {opts with publicEntry := some entry} tail hasTarget hasOutput
        | [] => .error "expected an entry name"
    | "--target" :: value :: rest =>
      if hasTarget then .error "duplicate --target option"
      else if value.startsWith "--" then .error "--target requires a manifest path"
      else go { opts with target := value } rest true hasOutput
    | "--output" :: value :: rest =>
      if !compiling then .error "--output is only supported by compile"
      else if hasOutput then .error "duplicate --output option"
      else if value.startsWith "--" then .error "--output requires a directory"
      else go { opts with output := value } rest hasTarget true
    | "--emit" :: value :: rest => do
      unless compiling do throw "--emit is only supported by compile"
      let role ← ArtifactRole.parse value
      if opts.emit.contains role then throw s!"duplicate artifact role '{value}'"
      go { opts with emit := role :: opts.emit } rest hasTarget hasOutput
    | "--bindings" :: value :: rest => do
      unless compiling do throw "--bindings is only supported by compile"
      unless value == "rust" || value == "typescript" do throw s!"unsupported binding target '{value}'"
      if opts.bindings == value then throw s!"duplicate binding target '{value}'"
      unless opts.bindings.isEmpty do throw "select one binding target"
      go { opts with bindings := value } rest hasTarget hasOutput
    | ["--target"] => .error "--target requires a manifest path"
    | ["--output"] => .error "--output requires a directory"
    | ["--emit"] => .error "--emit requires an artifact role"
    | ["--bindings"] => .error "--bindings requires a language target"
    | arg :: _ => .error s!"unexpected argument '{arg}'"

private def error (message : String) : IO UInt32 := do
  (← IO.getStderr).putStrLn s!"noctium: error: {message}"
  return 1

private abbrev Frontend := String × Array (String × Option String)

/-- Returns the current native library and Lake environment together, or neither. -/
private def checkoutFrontend (install : Option Installation) : IO (Option Frontend) := do
  if install.isSome then return none
  let result ← IO.Process.output {cmd := "lake", args := #["--no-build", "-J", "query", "noctiumFrontend"]}
  if result.exitCode != 0 then return none
  return (Lean.Json.parse result.stdout >>= Lean.fromJson?).toOption

private def runFrontend (install : Option Installation) (frontend : Option Frontend) (input source command : String)
    (extra : Array String := #[]) (paths : Array (String × Option String) := #[]) : IO IO.Process.Output := do
  if let some i := install then
    return ← IO.Process.output {
      cmd := i.lean.toString
      args := extra ++ #["-D", "Elab.async=false", "--stdin", input]
      env := #[("LEAN_PATH", some i.library.toString), ("LEAN_SYSROOT", none)] ++ paths
    } (some ("import Noctium.Compiler " ++ source ++ "\n" ++ command ++ "\n"))
  let isolated := (← IO.getEnv "NOCTIUM_USE_LEAN_PATH") == some "1" &&
    (← IO.getEnv "LEAN_PATH").getD "" != ""
  let (cmd, args, env) := match frontend with
    | some (path, env) =>
      let env := if isolated then env.filter (fun (k, _) => k != "LEAN_PATH" && k != "PATH") else env
      ("lean", #["--load-dynlib=" ++ path], env)
    | none => if isolated then ("lean", #[], #[]) else ("lake", #["env", "lean"], #[])
  let args := args ++ extra ++ #["-D", "Elab.async=false", "--stdin", input]
  IO.Process.output {cmd, args, env := env ++ paths}
    (some ("import Noctium.Compiler " ++ source ++ "\n" ++ command ++ "\n"))

private def compile (install : Option Installation) (frontend : Option Frontend)
    (opts : Options) (source profileLiteral : String) (extra : Array String) : IO IO.Process.Output := do
  let path : System.FilePath := opts.output
  let path := System.FilePath.mk
    ((path.normalize.toString.dropEndWhile (· == System.FilePath.pathSeparator)).toString)
  unless path.fileName.isSome do
    throw (IO.userError "--output requires a new or empty directory")
  if ← path.pathExists then
    unless (← path.isDir) && (← path.readDir).isEmpty do
      throw (IO.userError s!"output '{opts.output}' must be a new or empty directory")
  let parent := path.parent.getD "."
  IO.FS.createDirAll parent
  let stage := parent / s!".noctium-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir stage
  let result ← try
    let paths := #[("NOCTIUM_COMPILE_OUTPUT", some stage.toString),
      ("NOCTIUM_COMPILE_DISPLAY", some opts.output)]
    let roles := (Lean.toJson (Lean.toJson (opts.emit.map ArtifactRole.label)).compress).compress
    let bindings := reprStr opts.bindings
    let result ← runFrontend install frontend opts.input source
      s!"#noctium_compile_target \"\" {profileLiteral} \"\" {roles} {bindings}" extra paths
    if result.exitCode == 0 then
      unless ← (stage / "noctium.json").pathExists do
        throw (IO.userError "Lean exited before producing Noctium artifacts")
      -- Publish the complete bundle only after Lean has reported all source diagnostics.
      IO.FS.rename stage path
    pure result
  finally
    if ← stage.pathExists then IO.FS.removeDirAll stage
  return result

private def operatorWord (c : Char) := c.isAlphanum || c == '_'

private def operatorColumn (line : String) (column : Nat) : Nat := Id.run do
  let tail := (line.drop column).trimAsciiStart
  let pos := line.length - tail.toString.length
  let before := line.take pos
  let after := (tail.dropWhile operatorWord).trimAsciiStart
  if tail.startsWith "=" && before.endsWith "==" then return pos - 2
  if before.trimAsciiEnd.endsWith "!=" then return before.trimAsciiEnd.toString.length - 2
  if tail.startsWith "msg.sender" then return pos
  if after.startsWith "!=" || after.startsWith "-" then return line.length - after.toString.length
  return pos

private def comparisonAdvice (message : String) : Option String := do
  if let ["", types] := message.splitOn "== compares " then
    return "!= compares " ++ types ++ " Byte strings have no scalar cast."
  if message == "mixed Field and UInt equality requires an explicit Field cast" then
    return "!= compares Native with UInt. Cast the UInt operand to Native."
  let [_, types] := message.splitOn "Cannot combine " | none
  return "!= needs matching types, not " ++ types ++ " Cast one operand to the other type."

private def followsComparison (left : String) : Bool := Id.run do
  let mut depth := 0
  let mut next := ' '
  for c in left.toList.reverse do
    if c == ')' || c == ']' then depth := depth + 1
    else if c == '(' || c == '[' then
      if depth == 0 then return false
      depth := depth - 1
    else if depth == 0 then
      if c == ',' || (c == ':' && next == '=') then return false
      if c == '<' || c == '>' || (next == '=' && (c == '=' || c == '!')) then return true
    next := c
  return false

private def joinedAdvice (left right : String) : Option (String × Option String) := do
  let before := (left.dropEnd 1).toString
  let a := (before.takeEndWhile operatorWord).toString
  guard (left.endsWith "!" && !a.isEmpty && right.startsWith "=" && !right.startsWith "==")
  let b := (right.drop 1).trimAscii.toString
  let lhs := ((before.splitOn ":=").getLast?.getD "").trimAscii.toString
  let whole := (lhs == a || lhs == "assert " ++ a) && !b.isEmpty && b.toList.all operatorWord
  return ("Put a space before '!='. A name can end in '!'.", if whole then some s!"{a} != {b}" else none)

private def statementAdvice (code : String) : Option (String × Option String) := do
  if code.startsWith "require(" && code.endsWith ")" then
    return ("Unexpected 'require'.", some ("assert " ++ ((code.drop 8).dropEnd 1).toString))
  if code == "revert" then return ("Fail an assertion to stop the call.", some "assert false, \"reverted\"")
  if code.startsWith "const " then
    let body := ((code.drop 6).dropEndWhile (· == ';')).toString
    let proposal := match body.splitOn " = " with
      | [name, value] => if name.toList.all operatorWord then some s!"let {name} := {value}" else none
      | _ => none
    return ("Use let to name a value.", proposal)
  if code.startsWith "if (" && code.endsWith ") { }" then
    return ("A conditional block needs then and else.", some ("if " ++ ((code.drop 4).dropEnd 5).toString ++ " then { } else { }"))
  none

private def divisionAdvice (left right : String) : String :=
  let (a, b) := if left.isEmpty || right.isEmpty then ("a", "b") else (left, right)
  s!"Noctium has no division or remainder operator. Supply q and r as inputs, check r < {b} and add(mul(q, {b}), r) == {a}, and require r == 0 for exact division."

private def operatorTable (a b : String) : List (String × String × Option String) :=
  [("===", "Use == to compare two values.", some s!"{a} == {b}"),
   ("=", "Use == to compare two values.", some s!"{a} == {b}"),
   ("++", "Bind the sum to a new name.", some s!"let updated := add({a}, 1)"),
   ("+=", "Bind the sum to a new name.", some s!"let updated := add({a}, {b})"),
   ("+", "Use add instead of '+'.", some s!"add({a}, {b})"),
   ("**", "Noctium has no powers. Repeat mul for a fixed exponent.", none),
   ("*", "Use mul instead of '*'.", some s!"mul({a}, {b})"),
   ("/", divisionAdvice a b, none), ("%", divisionAdvice a b, none),
   ("&&", "Use andThen instead of '&&'.", some s!"andThen({a}, {b})"),
   ("||", "Use orElse instead of '||'.", some s!"orElse({a}, {b})"),
   ("!", "Use boolNot instead of '!'.", some s!"boolNot({b})"),
   ("&", "Noctium has no bit operations.", none),
   ("--", "'--' starts a comment. Put a space before a comment.", none),
   ("-", "Byte strings have no arithmetic.", none),
   ("\"", "Text literals only name an assertion.", none),
   ("msg.sender", "In an entry, use readCaller as (present, isContract, caller, user). Check present first, then use caller if isContract or user otherwise.", none)]

private def tableAdvice (op left rest a b : String) : Option (String × Option String) := do
  let some (_, reason, proposal) := (operatorTable a b).find? (·.1 == op) | none
  guard (proposal.isNone || ((!a.isEmpty || op == "!") && (op == "++" || !b.isEmpty)))
  let lhs := ((left.splitOn ":=").getLast?.getD "").trimAscii.toString
  let rhs := ((rest.splitOn ",").headD "").trimAscii.toString
  if proposal.isSome && ((op != "!" && lhs != a && lhs != "assert " ++ a) || (op != "++" && rhs != b)) then
    return (reason, none)
  return (reason, proposal)

private def operatorAdvice (op left right message : String) : Option (String × Option String) := do
  let a := (left.takeEndWhile operatorWord).toString
  let rest := (right.drop op.length).trimAsciiStart.toString
  let b := (rest.takeWhile operatorWord).toString
  if op == ";" then return ("Omit the trailing semicolon.", some left.trimAsciiStart.toString)
  if op == "//" then return ("Start a line comment with '--'.", some ("--" ++ (right.drop 2).toString))
  if op == "-" && left.endsWith "==" && b.toNat?.isSome then return ("Numbers of this type are never negative.", none)
  guard (op != "-" || message == "byte strings are not scalar values")
  if op == "!=" then
    if let some reason := comparisonAdvice message then return (reason, none)
  if op == "==" || op == "!=" then
    guard (followsComparison left)
    return ("Comparisons do not chain. Group each comparison with parentheses or boolAnd.", none)
  if op == "[" && rest == b ++ "]" && left.trimAsciiStart.startsWith "let " then
    let name := (((left.dropEnd a.length).trimAsciiEnd.dropEnd 2).trimAsciiEnd.takeEndWhile operatorWord).toString
    return ("Read a map into a local name first.", some s!"read {a}[{b}] as {name}")
  if op == "?" then
    let [_, condition] := left.splitOn ":=" | none
    let [yes, no] := rest.splitOn ":" | none
    return ("Use select for two evaluated values instead of '?'.", some s!"select({condition.trimAscii}, {yes.trimAscii}, {no.trimAscii})")
  tableAdvice op left rest a b

private def operatorHelp (message line : String) (column : Nat) : Option (Nat × String × Option String) := do
  let code := line.trimAscii.toString
  if message.startsWith "unexpected identifier" && code.startsWith "const " then
    return (line.length - line.trimAsciiStart.toString.length,
      "Use let and a type to name a value, for example let total : UInt 64 := 100.", none)
  if message.startsWith "unexpected token" || message == "Unexpected 'require'." then
    if let some advice := statementAdvice code then return (line.length - line.trimAsciiStart.toString.length, advice)
  if message.startsWith "unexpected token" then
    if let hash :: _ :: _ := line.splitOn "persistentHash<" then
      if hash.length <= column && !hash.contains "--" then
        return (hash.length, "Choose the hash by its input: persistentHash32 for Bytes32 or persistentHashNative for Native.", none)
  let pos := operatorColumn line column
  let right := (line.drop pos).toString
  let left := (line.take pos).trimAsciiEnd.toString
  if message.startsWith "unexpected token '='" then
    if let some advice := joinedAdvice left right then return (left.length - 1, advice)
  let ops := ["===", "==", "!=", "//", ";", "[", "?"] ++ (operatorTable "" "").map Prod.fst
  let some op := ops.find? (fun op => right.startsWith op) | none
  guard (!right.startsWith "/-")
  guard (message.startsWith "unexpected token" || ["!=", "--", "-", "msg.sender"].contains op)
  return (pos, ← operatorAdvice op left right message)

private def authorHelp (message line : String) : Option String := do
  let code := line.trimAscii.toString
  if message.startsWith "unknown module prefix '" then
    return "For a local helper, put its noctium_function above the circuit in this file. For a package rule, write 'import Proof' in Rules.lean and run noctium test."
  if message.startsWith "unexpected token 'set'" && code.startsWith "entry " then
    return "'set' is reserved. Rename the entry, for example to 'update'."
  if message == "unexpected identifier; expected command" && code.startsWith "noctium_" then
    return "Put 'import Noctium' at the top and 'open scoped Noctium' before this declaration."
  if message == "unsigned width exceeds target maximum" then
    return "Use UInt 248 or fewer bits for numbers. Use Bytes32 for 32 bytes of data."
  if message == "unsigned type exceeds target maximum" then
    return "Use an exclusive UIntRange bound of at most 2^248."
  if message == "ledger iteration budget exceeded" then
    return "Use at most 16384 ledger loop iterations in total. Count nested loops once per outer iteration."
  if message == "constructor collection action limit exceeded" then
    return "Use at most 64 collection actions in a constructor. Count repeated inserts separately."
  if message == "unsigned constant exceeds its type" then
    return "Lower the literal or widen its type. For example, 256 needs at least UInt 9."
  if message == "write requires a declared state cell" then
    return "Match the name after write to a cell declaration, for example 'cell total : Native' and 'write total := result'. Use insert for maps."
  if message.contains ": sealed state '" && message.endsWith "cannot be written by an entrypoint" then
    return "Set a sealed state in the constructor. Remove 'sealed' if an entry must change it."
  if message == "entrypoint requires a registered Noctium circuit" then
    return "Declare the name after uses above the contract, for example 'noctium_circuit request where ... end' and 'entry claim uses request where'."
  none

/-- Returns help that depends on the block around a parse error. -/
private def placeHelp (message before after : String) (above : List String) : Option String := do
  if message.startsWith "unexpected token '<'" then
    let size := ((after.trimAsciiStart.drop 1).takeWhile Char.isDigit).toString
    let type := (before.trimAsciiEnd.takeEndWhile Char.isAlphanum).toString
    if type == "Uint" || type == "UInt" then
      return s!"Write UInt {if size.isEmpty then "64" else size}."
    if type == "Bytes" then
      return if size == "32" then "Write Bytes32." else s!"Write Bytes {if size.isEmpty then "16" else size}."
  if message.startsWith "unexpected token 'as'" && before.contains ":=" then
    return "Write cast(UInt 8, value) to convert a value. A wider UInt needs no cast."
  if message.startsWith "unexpected token 'blockTime" then
    return "Only an entry can check the block time. Move this check out of the constructor or circuit."
  if message == "unexpected identifier; expected numeral" && before.contains "tupleAt(" then
    return "A position must be a fixed number, for example tupleAt(values, 0). Choose between positions with ite(index == 0, tupleAt(values, 0), tupleAt(values, 1))."
  if message == "unexpected token 'return'; expected '}'" then
    return "Every call must return a value. Put 'return' after the closing '}', for example 'return result : Native := ite(enabled, 1, 0)'."
  let ["unexpected token ", word, "; expected ", "end", ""] := message.splitOn "'" | none
  let block ← above.reverse.find? fun line =>
    ["noctium_", "entry ", "constructor"].any fun start => line.trimAsciiStart.toString.startsWith start
  guard (block.startsWith "noctium_circuit " &&
    ["write", "insert", "increment", "decrement", "remove", "reset", "read"].contains word)
  return s!"A circuit only computes values. Put '{word}' in an entry."

private def readHint (message : String) : Option String := do
  let ["unknown Noctium value ", name, ""] := message.splitOn "'" | none
  return s!"Check the spelling and scope of '{name}'. To read a cell, write 'read CELL as {name}'."

private def explainFirstError (input source output : String) : String := Id.run do
  let lines := output.splitOn "\n"
  let sourceLines := source.splitOn "\n"
  for (diagnostic, index) in lines.zipIdx do
    let [location, message] := diagnostic.splitOn ": error: " | continue
    unless location.startsWith (input ++ ":") do continue
    let [row, col] := (location.drop (input.length + 1)).toString.splitOn ":" | continue
    let some number := row.toNat? | continue
    let line := sourceLines[number - 1]?.getD ""
    if message.endsWith "expected ','" then
      for (text, n) in (sourceLines.take number).zipIdx.reverse do
        let code := text.trimAsciiStart.toString
        if code.isEmpty || code.startsWith "--" then continue
        if code.startsWith "assert " && !code.contains "\"" then
          return s!"{input}:{n + 1}:{text.length - code.length}: error: assert needs a refusal text.\nhelp: Use assert amount > 0, \"empty claim\".\n"
        break
    if message == "unexpected token '#noctium_check_target'; expected 'end'" ||
        message == "unexpected token '#noctium_compile_target'; expected 'end'" then
      return s!"{location}: error: Unclosed block. Add 'end' on a new line after the last declaration.\n"
    if let some column := col.toNat? then
      let rest := line.drop column
      let token := rest.trimAsciiStart
      let site := s!"{input}:{row}:{line.length - token.toString.length}"
      if message.startsWith "unexpected token '='; expected ':='" && token.startsWith "=" then
        return s!"{site}: error: Use ':=' for assignment instead of '='.\n"
      let prefixText := (line.take column).trimAscii.toString
      if prefixText.startsWith "when " && prefixText.contains " insert " then
        if message.startsWith "unexpected token 'emptyMap';" && prefixText.endsWith ":=" then
          return s!"{site}: error: Guard an empty inner map with 'when condition insertDefault limits[owner]'.\n"
        if message == "unexpected token ':='; expected 'end'" && prefixText.endsWith "]" &&
            prefixText.contains "][" then
          return site ++ ": error: For a nested insert with scalar keys, use 'if condition then { insert limits[owner][spender] := amount } else { }'.\n"
      let (n, text, offset) := if token.isEmpty && !message.startsWith "unexpected token 'end'" then
          (number + 1, sourceLines[number]?.getD "", 0)
        else (number, line, column)
      if let some (pos, reason, proposal) := operatorHelp message text offset then
        let help := proposal.map (fun text => s!"help: {text}\n")
        return s!"{input}:{n}:{pos}: error: {reason}\n" ++ help.getD ""
      if let ["unexpected token ", word, "; expected identifier"] := message.splitOn "'" then
        if word != "set" && word.toList.all Char.isAlphanum && token.startsWith word then
          return s!"{site}: error: '{word}' is a reserved word. Choose another name.\n"
    let first := String.intercalate "\n" (lines.take (index + 1)) ++ "\n"
    let column := col.toNat?.getD 0
    let before := (line.take column).toString
    let after := (line.drop column).toString
    if let some help := authorHelp message line <|> placeHelp message before after (sourceLines.take number) then
      return first ++ s!"{location}: help: {help}\n"
    if message.startsWith "unexpected " then return first
    unless (lines[index + 1]?.getD "").startsWith "help:" do
      if let some help := readHint message then
        return first ++ s!"help: {help}\n"
    return output
  return output

private def process (install : Option Installation) (opts : Options) (compiling : Bool) (extra : Array String := #[])
    (display : String := opts.input) (setup : IO (Option Frontend) := checkoutFrontend install) : IO UInt32 := do
  let path := match install with
    | some i => if opts.target == manifest then i.root / manifest else System.FilePath.mk opts.target
    | none => System.FilePath.mk opts.target
  let profile ← match ← TargetProfile.load path with
  | .error message => return ← error message
  | .ok profile => pure profile
  let profileJson := (Lean.toJson profile).compress
  let profileLiteral := (Lean.toJson profileJson).compress
  let unreadable := fun (reason : String) => error s!"cannot read source '{opts.input}': {reason}. Choose a readable UTF-8 Lean file."
  let bytes ← try IO.FS.readBinFile opts.input catch e =>
    return ← unreadable (match e with
      | .noFileOrDirectory .. => "file not found"
      | .permissionDenied .. => "permission denied"
      | .inappropriateType .. => "expected a regular file"
      | _ => "read failed")
  let some source := String.fromUTF8? bytes | return ← unreadable "invalid UTF-8"
  if source.trimAscii.toString.startsWith "module" then
    return ← error "Lean module-mode files are not part of the current Noctium source surface"
  -- Lean accepts a filename with --stdin. This keeps module identity and source diagnostics,
  -- avoids a temporary source file, and preserves line numbers by placing the extra import
  -- on the original first line. Inputs are trusted Lean source, like `lake env lean` itself.
  let result ← try
    let frontend ← setup
    if compiling then compile install frontend opts source profileLiteral extra
    else
      let check := s!"#noctium_check_target {profileLiteral}"
      match opts.publicEntry with
      | none => runFrontend install frontend opts.input source check
      | some entry =>
        let command := check ++ "\n#noctium_public " ++ (Lean.toJson entry).compress
        runFrontend install frontend opts.input ("import Noctium.PublicCheck " ++ source) command
  catch e => return ← error e.toString
  let output := if result.exitCode == 1 then explainFirstError opts.input source result.stdout else result.stdout
  (← IO.getStdout).putStr (output.replace opts.input display)
  (← IO.getStderr).putStr (result.stderr.replace opts.input display)
  if result.exitCode > 1 then
    return ← error (s!"Lean stopped with exit code {result.exitCode} in '{display}'. " ++
      "Check the Lean toolchain and system resource logs.")
  return result.exitCode

private def newUsage := "Usage: noctium new <project>\nCreate a SharedPrice project in a new directory. Use an uppercase initial and ASCII letters or digits."

private def newProject (install : Option Installation) (project : System.FilePath)
    (checkout : IO System.FilePath) : IO UInt32 := do
  let some name := project.fileName | return ← error newUsage
  unless name.toList.head?.any Char.isUpper && name.toList.all Char.isAlphanum do
    return ← error newUsage
  try
    if ← project.pathExists then return ← error s!"project already exists: {project}"
    let (template, briefFile) ← match install with
      | some i => pure (i.root / "template", i.root / "template/Brief.json")
      | none => do
        let root ← checkout
        pure (root / "examples/SharedPrice", root / "scripts/Brief.json")
    let contract ← IO.FS.readFile (template / "Contract.lean")
    let tests ← IO.FS.readFile (template / "Tests.lean")
    let brief ← IO.FS.readFile briefFile
    let pins := s!"noctium_require_source_api \"{sourceApiVersion}\"\nnoctium_require_target \"{TargetProfile.current.name}\"\n#guard Lean.versionString == \"{Lean.versionString}\""
    IO.FS.createDir project
    try
      IO.FS.writeFile (project / "Contract.lean") ((contract.replace "SharedPrice" name) ++ "\n" ++ pins ++ "\n")
      IO.FS.writeFile (project / "Brief.json") brief
      IO.FS.writeFile (project / "Tests.lean") (tests.replace "SharedPrice" name)
      if let some i := install then i.create project name
    catch e =>
      IO.FS.removeDirAll project
      throw e
    IO.println s!"Created {project}. Fill in Brief.json. Run noctium test {project}"
    return 0
  catch e => error e.toString

private def testUsage := "Usage: noctium test [project] [--match TEXT]\nBuild Contract.lean and run Tests.lean in a trusted project. With Dependency.json, also check the pinned package and Rules.lean. For Name.lean, use Name/Tests.lean. Replay typed calls against compiled circuits. Then change values in accepted calls, as a dishonest prover could. Say for each entry whether its circuit was compared with the contract."

private def comparisonModule := "proofs.EffectCallLine"

/-- Returns the start of the line about each entry that the compiler wrote. -/
private def comparedEntries (artifacts : String) : IO (List String) := do
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{artifacts}/noctium.json"))
  let mut entries := []
  for contract in ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "contracts") do
    let name ← IO.ofExcept (contract.getObjValAs? String "name")
    for entry in ← IO.ofExcept (contract.getObjValAs? (Array Lean.Json) "entrypoints") do
      let entry ← IO.ofExcept (entry.getObjValAs? String "name")
      entries := s!"{name}.{entry}: circuit compared with contract: " :: entries
  return entries.reverse

/-- Refuses lines that do not answer exactly once for each entry. -/
private def checkAnswers (entries lines : List String) : Except String Unit := do
  for entry in entries do
    let answers := lines.filter (·.startsWith entry)
    unless answers.length == 1 do throw s!"{entry}{answers.length} answers instead of one"
    unless answers.all fun line => ["yes", "no. "].any fun word => line.startsWith (entry ++ word) do
      throw s!"{entry}the answer is neither yes nor no"
  unless lines.length == entries.length do
    throw s!"the comparison printed {lines.length} lines for {entries.length} entries"

/-- Returns the name of the contract that a module of the comparison declares too. -/
private def takenName (line : String) : Option String :=
  match line.splitOn "import Contract failed, environment already contains '" with
  | [_, rest] => (rest.splitOn "' from ").head?
  | _ => none

/-- Compares the compiled files with the module `Contract` and returns one line for each entry. -/
private def comparison (install : Option Installation) (search artifacts : String)
    (entries : List String) : IO (List String) := do
  if entries.isEmpty then return []
  let all (reason : String) := entries.map (· ++ "no. Not compared: " ++ reason)
  if install.isSome then
    return all "the installed release does not contain the comparison. Use a source checkout."
  let current ← IO.Process.output {
    cmd := "lake", args := #["--no-build", "build", "+" ++ comparisonModule]}
  if current.exitCode != 0 then
    return all s!"the comparison is not built. Run lake build +{comparisonModule} in the checkout."
  let result ← IO.Process.output {
    cmd := "lean", args := #["-D", "Elab.async=false", "--stdin"]
    env := #[("LEAN_PATH", some search), ("LEAN_SYSROOT", none)]
  } (some s!"import {comparisonModule}\nimport Contract\n#compare_circuits {(Lean.toJson artifacts).compress} in Contract\n")
  if result.exitCode != 0 then
    let lines := (result.stdout ++ "\n" ++ result.stderr).splitOn "\n"
    if let some name := lines.findSome? takenName then
      return all s!"the comparison itself contains the name {name}. Rename it in the contract."
    let found := (lines.find? fun line => (line.splitOn "error").length > 1).getD "no message"
    throw (IO.userError s!"Lean exit {result.exitCode}: {found}")
  let lines := result.stdout.trimAscii.toString.splitOn "\n"
  IO.ofExcept (checkAnswers entries lines)
  return lines

namespace ContractPackage

open Lean Elab Command System

private structure Pin where
  name : String
  commit : String
  deriving FromJson

private structure Receipt where
  noctium : String
  contractSha256 : String
  deriving FromJson

/-- Checks each declaration in the current source file before Lean exports the module. -/
def checkRules (doneFile : String) : CommandElabM Unit := do
  let env ← getEnv
  checkSourceApiRequirements env
  let mod := env.mainModule
  let localDecls ← env.getLocalConstantInfos
  if mod != `Contract then
    let dependency := if mod == `Rules then `Proof else `Contract
    unless (env.getModuleIdx? dependency).isSome do throwError "missing import {dependency}"
    unless localDecls.any (·.kind == .thm) do throwError "{mod}.lean must prove a theorem"
  for decl in localDecls do
    for axiomName in ← collectAxioms decl.name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{mod}.lean declaration {decl.name} depends on {axiomName}"
  IO.FS.writeFile doneFile "ok"

private def git (repo : FilePath) (args : Array String) : IO String :=
  IO.Process.run {cmd := "git", cwd := some repo, args := #["--no-replace-objects"] ++ args}

private def pinnedFile (repo : FilePath) (rev file : String) : IO String := do
  let source ← git repo #["show", rev ++ ":" ++ file]
  unless source.toUTF8 == (← IO.FS.readBinFile (repo / file)) do
    throw (IO.userError s!"{file} differs from commit {rev}")
  return source

private def sources (loadFile : String → IO String) (version : String) : IO (String × String) := do
  let metadata ← loadFile "Proof.json"
  let receipt : Receipt ← IO.ofExcept (Json.parse metadata >>= fromJson?)
  unless receipt.noctium == version do
    throw (IO.userError s!"requires Noctium {receipt.noctium}, running {version}")
  let contract ← loadFile "Contract.lean"
  unless EntryPointHash.sha256Hex contract.toUTF8 == receipt.contractSha256 do
    throw (IO.userError "Contract.lean differs from the source recorded in Proof.json")
  return (contract, ← loadFile "Proof.lean")

private def pinnedSources (repo : FilePath) (pin : Pin) (version : String) : IO (String × String) := do
  unless ← (repo / ".git").pathExists do
    throw (IO.userError s!"expected a Git checkout at {repo}")
  let head := (← git repo #["rev-parse", "--verify", "HEAD"]).trimAscii.toString
  unless head == pin.commit do
    throw (IO.userError s!"expected commit {pin.commit}, found {head}")
  sources (pinnedFile repo head) version

private def build (lean search : String) (dir : FilePath) (name source : String) : IO Unit := do
  let input := dir / (name ++ ".lean")
  let doneFile := dir / (name ++ ".checked")
  let check := s!"run_cmd Noctium.Cli.ContractPackage.checkRules {(toJson doneFile.toString).compress}"
  IO.FS.writeFile input s!"import Noctium.Cli {source}\n{check}\n"
  let result ← IO.Process.output {
    cmd := lean
    args := #["-D", "Elab.async=false", s!"--root={dir}", "-o",
      (dir / (name ++ ".olean")).toString, input.toString]
    env := #[("LEAN_PATH", some search), ("LEAN_SYSROOT", none)]
  }
  unless result.exitCode == 0 do
    throw (IO.userError s!"Lean failed checking {name}.lean (Lean exit {result.exitCode})\n{result.stdout}{result.stderr}")
  unless ← doneFile.pathExists do
    throw (IO.userError s!"{name}.lean ended before checking its declarations")
  (← IO.getStdout).putStr result.stdout
  (← IO.getStderr).putStr result.stderr

/-- Rebuilds one pinned contract and its proofs apart from the project's own Contract module. -/
def check (project : FilePath) (lean library : String) : IO Unit := do
  let lock := project / "Dependency.json"
  let rules := project / "Rules.lean"
  let pinned ← lock.pathExists
  unless pinned || (← rules.pathExists) do return
  let pin : Option Pin ← if pinned then do
      let metadata ← IO.FS.readFile lock
      some <$> IO.ofExcept (Json.parse metadata >>= fromJson?)
    else pure none
  let label := pin.map (fun p => s!"package {p.name}") |>.getD "local package"
  try
    let (contract, proof) ← match pin with
      | some p => do
        unless p.name.toList.head?.any Char.isUpper && p.name.toList.all Char.isAlphanum do
          throw (IO.userError "use a package name with an uppercase initial and ASCII letters or digits")
        pinnedSources (project / p.name) p version
      | none => do
        unless ← (project / "Proof.json").pathExists do
          throw (IO.userError "Rules.lean needs Dependency.json")
        sources (fun file => IO.FS.readFile (project / file)) version
    IO.FS.withTempDir fun dir => do
      let search := SearchPath.toString (dir :: SearchPath.parse library.trimAscii.toString)
      let compile := build lean search dir
      compile "Contract" contract
      compile "Proof" proof
      compile "Rules" (← IO.FS.readFile rules)
    let revision := pin.map (fun p => s!" at {p.commit}") |>.getD ""
    IO.println s!"PASS {label}{revision} and Rules.lean"
  catch e => throw (IO.userError s!"{label}: {e}")

end ContractPackage

private def testProject (install : Option Installation) (path : System.FilePath)
    (matchText : Option String := none) : IO UInt32 := do
  try
    let standalone := path.extension == some "lean" && !(← path.isDir)
    let project := if standalone then path.withExtension "" else path
    if let some i := install then i.check project
    IO.FS.withTempDir fun dir => do
      let root := if standalone then dir else project
      let input := (root / "Contract.lean").toString
      if standalone then IO.FS.writeFile input (← IO.FS.readFile path)
      let tests := project / "Tests.lean"
      let source ← IO.FS.readFile tests
      let opts := { input, output := (dir / "artifacts").toString : Options }
      let start ← IO.monoMsNow
      let display := if standalone then path.toString else input
      let frontend ← checkoutFrontend install
      let status ← process install opts true #[s!"--root={root}", "-o", (dir / "Contract.olean").toString]
        display (pure frontend)
      if status != 0 then return ← error s!"build failed for {display}"
      IO.println s!"PASS build {display} ({(← IO.monoMsNow) - start} ms)"
      IO.println "Lean source tests and compiled circuit checks. Pairs are also checked against the offline ledger rules. No proof, key or node."
      let path ← match install with
        | some i => pure i.library.toString
        | none =>
          match frontend.bind (fun (_, env) => env.toList.lookup "LEAN_PATH" |>.join) with
          | some path => pure path
          | none => IO.Process.run {cmd := "lake", args := #["env", "printenv", "LEAN_PATH"]}
      unless standalone do
        ContractPackage.check project ((install.map (·.lean.toString)).getD "lean") path
      let search := System.SearchPath.toString (dir :: System.SearchPath.parse path.trimAscii.toString)
      let doneFile := dir / "passed"
      let native ← match install with
        | some i => pure i.runner
        | none => IO.FS.realPath "runtime/target/debug/noctium-replay"
      let runner := s!"#eval do\n  Noctium.Testing.run tests {(Lean.toJson opts.output).compress} {(Lean.toJson native.toString).compress} (matchText := {repr matchText})\n  IO.FS.writeFile {(Lean.toJson doneFile.toString).compress} \"ok\""
      let compared ← IO.asTask (comparison install search opts.output (← comparedEntries opts.output))
      let (library, env) := match frontend with
        | some (path, env) => (#["--load-dynlib=" ++ path], env)
        | none => (#[], #[])
      let result ← IO.Process.output {
        cmd := (install.map (·.lean.toString)).getD "lean"
        args := library ++ #["-D", "Elab.async=false", "--stdin", tests.toString]
        env := env.filter (fun entry : String × Option String => entry.1 != "PATH") ++
          #[("LEAN_PATH", some search), ("LEAN_SYSROOT", none)]
      } (some s!"{source}\n{runner}\n")
      let answers ← IO.wait compared
      if let .ok lines := answers then lines.forM (IO.println ·)
      (← IO.getStdout).putStr (result.stdout.replace input display)
      (← IO.getStderr).putStr (result.stderr.replace input display)
      if result.exitCode != 0 then return ← error s!"tests failed in {tests} (Lean exit {result.exitCode})"
      unless ← doneFile.pathExists do return ← error s!"{tests} exited before completing the suite"
      if let .error e := answers then return ← error s!"the comparison gave no answer: {e}"
      return 0
  catch e => error e.toString

private def hostCommand (cmd : String) (args : List String) : IO UInt32 := do
  try
    let child ← IO.Process.spawn { cmd, args := args.toArray }
    child.wait
  catch _ => error s!"cannot start {cmd}, check the project build instructions"

private def withInputs := "[ -p /dev/fd/3 ] || [ -f /dev/fd/3 ] || exec 3</dev/null; exec \"$0\" \"$@\""

private def checkoutRoot : IO System.FilePath := do
  let some root := (← IO.appPath).parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)
    | throw (IO.userError "missing Noctium checkout root")
  return root

private def sessionCommand (args : List String) (install : Option Installation) : IO UInt32 := do
  try
    if let some i := install then
      if args.head? != some "node" && !args.any (["-h", "--help"].contains ·) then i.check "."
    let (node, root) ← match install with
      | some i => pure ((i.root / "libexec/node").toString, i.root)
      | none => pure ("node", ← checkoutRoot)
    hostCommand "/bin/sh" (["-c", withInputs, node, (root / "scripts/project-report.ts").toString] ++ args)
  catch e => error e.toString

def run (args : List String) (install : Option Installation := none) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | ["new", "-h"] | ["new", "--help"] =>
    IO.println newUsage
    return 0
  | ["new", project] => newProject install project checkoutRoot
  | "new" :: _ => error newUsage
  | "localnet" :: rest | "report" :: rest =>
    try
      if let some i := install then
        if let project :: _ := rest then
          unless ["-h", "--help"].contains project do i.check project
      let node := (install.map (fun i => (i.root / "libexec/node").toString)).getD "node"
      let script := (install.map (fun i => (i.root / "scripts/project-report.ts").toString)).getD "scripts/project-report.ts"
      hostCommand node (script :: args)
    catch e => error e.toString
  | "node" :: _ | "deploy" :: _ | "upgrade" :: _ | "call" :: _ | "preview" :: _ | "read" :: _ => sessionCommand args install
  | ["test", "-h"] | ["test", "--help"] =>
    IO.println testUsage
    return 0
  | ["test"] => testProject install "."
  | ["test", "--match"] => error testUsage
  | ["test", "--match", text] => testProject install "." (some text)
  | ["test", project, "--match", text] => testProject install project (some text)
  | ["test", project] => testProject install project
  | "test" :: _ => error testUsage
  | ["cost", "-h"] | ["cost", "--help"] =>
    IO.println usage
    return 0
  | "cost" :: rest => hostCommand ((install.map (·.runner.toString)).getD "runtime/target/debug/noctium-replay") ("cost" :: rest)
  | ["--version"] =>
    IO.println s!"Noctium {version} (Lean {Lean.versionString})"
    return 0
  | ["profiles"] =>
    IO.println s!"{TargetProfile.current.name} {manifest} {TargetProfile.current.qualification}"
    return 0
  | ["check", "-h"] =>
    IO.println checkUsage
    return 0
  | ["check", "--help"] =>
    IO.println checkUsage
    return 0
  | ["compile", "-h"] =>
    IO.println compileUsage
    return 0
  | ["compile", "--help"] =>
    IO.println compileUsage
    return 0
  | "check" :: "--public" :: rest =>
    let (input, args) := match rest with
      | path :: args => if path.endsWith ".lean" then (path, args) else ("Contract.lean", rest)
      | [] => ("Contract.lean", [])
    match parseOptions input ("--public" :: args) false with
    | .error message => return ← error message
    | .ok opts => process install opts false
  | command :: input :: rest =>
    if command != "check" && command != "compile" then
      return ← error s!"unknown command '{command}'"
    if input.startsWith "--" then return ← error "expected a source path"
    match parseOptions input rest (command == "compile") with
    | .error message => return ← error message
    | .ok opts => process install opts (command == "compile")
  | ["check"] | ["compile"] => error "expected a source path"
  | command :: _ => error s!"unknown command '{command}'"

end Noctium.Cli
