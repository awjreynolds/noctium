import Lean

namespace Noctium.Testing

open Lean Elab Command

private def hidden (letter : Char) : Bool :=
  [(0, 0x1f), (0x7f, 0xa0), (0xad, 0xad), (0x300, 0x36f), (0x200b, 0x200f), (0x2028, 0x202f),
    (0x2060, 0x206f), (0xfe00, 0xfe0f), (0xfeff, 0xfeff)].any fun (first, last) =>
      first ≤ letter.toNat && letter.toNat ≤ last

private def shownLetter (letter : Char) : String :=
  if letter == '"' || letter == '\\' then s!"\\{letter}"
  else if hidden letter then
    let digits := String.ofList (Nat.toDigits 16 letter.toNat)
    "\\u" ++ "".pushn '0' (4 - digits.length) ++ digits
  else letter.toString

private def longestShown := 60

/-- Returns a quoted text with every invisible or combining character as an escape, cut after 60 characters. -/
def quoteText (text : String) : String :=
  let shown := String.join ((text.toList.take longestShown).map shownLetter)
  if text.length ≤ longestShown then s!"\"{shown}\""
  else s!"\"{shown}…\" ({text.utf8ByteSize} bytes)"

private def hasHalfSurrogate : List Char → Bool
  | '\\' :: 'u' :: first :: second :: rest =>
    ((first == 'd' || first == 'D') && "89abcdefABCDEF".contains second) || hasHalfSurrogate rest
  | '\\' :: _ :: rest => hasHalfSurrogate rest
  | _ :: rest => hasHalfSurrogate rest
  | [] => false

/-- Refuses a text or character literal that names half of a surrogate pair. -/
def refuseHalfSurrogates (command : Syntax) : CommandElabM Unit := do
  for part in command.topDown do
    let .node _ kind #[.atom _ raw] := part | continue
    unless [strLitKind, charLitKind, interpolatedStrLitKind].contains kind do continue
    unless !raw.startsWith "r" && hasHalfSurrogate raw.toList do continue
    logErrorAt part "half of a surrogate pair is not a character, and Lean would put a zero byte in \
its place. Write the whole character, for example 😀."

initialize addLinter {run := refuseHalfSurrogates}

end Noctium.Testing
