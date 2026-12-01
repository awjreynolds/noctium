import Noctium.Frontend

open scoped Noctium

syntax "byteWindow " ident " input " ident " returns " ident "<" num "," num ">" : command

macro_rules
  | `(byteWindow $name:ident input $inputName:ident returns $resultName:ident <$offset:num, $length:num>) => do
    let start := offset.getNat + 1
    let stop := start + length.getNat
    let startSyntax := Lean.Syntax.mkNumLit (toString start)
    let stopSyntax := Lean.Syntax.mkNumLit (toString stop)
    let inputExpr ← `(nlexpr| $inputName:ident)
    `(noctium_circuit $name where
      public $inputName : Bytes 5
      output $resultName : Bytes $length := disclose(sliceBytes($inputExpr:nlexpr, $startSyntax:num, $stopSyntax:num))
    end)

byteWindow invalidWindow input payload returns invalidValue<3, 2>
