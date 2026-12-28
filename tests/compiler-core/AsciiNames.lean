import Noctium.Compiler

open scoped Noctium
open Noctium

def asciiSource : Helpers.Program := {
  declarations := [{id := ⟨0, 0⟩, name := "go", body := [.return none]}]
  exports := [{name := "go", target := ⟨0, 0⟩}]}

def asciiGeneric : Helpers.Specialization.Program := {
  declarations := [{id := ⟨0, 0⟩, name := "go", body := [.return none]}]
  exports := [{name := "go", target := ⟨0, 0⟩}]}

noctium_circuit empty where
end

/-- error: name 'claimé' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit claimé where
end

/-- error: name 'une clé' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit «une clé» where
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit input1 where
  public é : Native
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit output1 where
  public a : Native
  output é : Native := a
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit local1 where
  public a : Native
  let é : Native := a
  output b : Native := é
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_helper_circuit é from asciiSource entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_component_circuit é from asciiSource entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_generic_circuit é from asciiGeneric entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_control é from asciiSource entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_witness_circuit é from asciiSource entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_witness_circuit é from generic(asciiGeneric) entry "go"

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_witness_circuit é where
  public a : Native
  output b : Native := a
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_witness_circuit witness1 where
  public é : Native
  output b : Native := é
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_function é(a : Native) : Native where
  return a
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_witness é(a : Native) : Native

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_private_state Wallet where
  cell é : Native
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract é where
  cell a : Native
  entry b uses empty where
    write a := 1
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract State1 where
  cell é : Native
  entry b uses empty where
    write é := 1
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract Entry1 where
  cell a : Native
  entry é uses empty where
    write a := 1
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract Entry2 where
  cell a : Native
  entry é from asciiSource entry "go" end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract Read1 where
  cell a : Native
  entry b uses empty where
    write a := 1
    read a as é
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract Return1 where
  cell a : Native
  entry b uses empty where
    write a := 1
    return é : Native := 1
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_contract Constructor1 where
  cell a : Native
  constructor(é : Native) where
    initialize a := é
  end
  entry b uses empty where
    write a := 1
  end
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_migration é where
  prior a : UInt 8
  next a : UInt 16 := a
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_migration Migration1 where
  prior é : UInt 8
  next é : UInt 16 := é
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_interface Interface1 where
  entry é accepts [] yields []
end

/-- error: name 'é' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_module_contract é from asciiSource

namespace Été
/-- error: name 'Été' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
noctium_circuit plain where
end
end Été

/-- info: checked 1 circuit(s), 0 contract(s); target integration unqualified -/
#guard_msgs in
#noctium_check

noctium_circuit «two words» where
end
/-- error: name '«two words»' has a character outside ASCII; use ASCII letters, digits and '_' -/
#guard_msgs in
#noctium_check
