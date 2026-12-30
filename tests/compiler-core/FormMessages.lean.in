elab "planted_warning " place:ident command:command : command => do
  Lean.logWarningAt place "planted"
  Lean.Elab.Command.elabCommand command

elab "planted_information " place:ident command:command : command => do
  Lean.logInfoAt place "planted"
  Lean.Elab.Command.elabCommand command

elab "planted_case " name:ident command:command : command => do
  FormCases.report name [← FormCases.caseRecord name 0 command]

planted_case plain noctium_circuit plain where
  output answer : Bool := true
end
planted_case warned planted_warning here noctium_circuit warned where
  output answer : Bool := true
end
planted_case moved planted_warning          here noctium_circuit moved where
  output answer : Bool := true
end
planted_case informed planted_information here noctium_circuit informed where
  output answer : Bool := true
end
