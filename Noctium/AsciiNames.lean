namespace Noctium

def nonAsciiName? (names : List String) : Option String :=
  names.find? fun name => name.any fun (letter : Char) => letter.toNat > 127

def nonAsciiMessage (name : String) : String :=
  s!"name '{name}' has a character outside ASCII; use ASCII letters, digits and '_'"

end Noctium
