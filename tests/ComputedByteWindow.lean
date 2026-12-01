import Noctium.Frontend

open scoped Noctium
open Noctium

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

byteWindow firstWindow input payload returns firstValue<1, 2>
byteWindow longerWindow input payload returns longerValue<0, 3>

noctium_contract ComputedByteWindow where
  entry first uses firstWindow where
    return result : Bytes 2 := firstValue
  end
  entry longer uses longerWindow where
    return result : Bytes 3 := longerValue
  end
end

private def windowContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by computed byte window"
}

#guard match firstWindow.run windowContext [("payload", .bytes 5 [0, 12, 128, 255, 4])] with
  | .ok [("firstValue", .bytes 2 [128, 255])] => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match longerWindow.run windowContext [("payload", .bytes 5 [0, 12, 128, 255, 4])] with
  | .ok [("longerValue", .bytes 3 [12, 128, 255])] => _root_.Bool.true
  | _ => _root_.Bool.false
