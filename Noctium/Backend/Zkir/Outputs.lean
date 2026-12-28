import Noctium.Backend.NativeProducer
import Noctium.Zkir.Row.Print

namespace Noctium.Backend.Zkir

open Lean
open Noctium.Zkir (WrittenRow)

private theorem written_list (names : List String) :
    ((toJson names).getArr?.toOption.map Array.size).getD 0 = names.length := by
  change (names.toArray.map toJson).size = names.length
  simp

theorem written_outputs (row : WrittenRow) :
    Native.outputDefinitionsInInstruction row.write = row.outputs.length := by
  cases row with
  | encode _ dsts => exact written_list dsts
  | bytesIntoNatives _ dsts => exact written_list dsts
  | intoCoordinates _ dsts => exact written_list [dsts.1, dsts.2]
  | input lane => cases lane <;> rfl
  | gate kind => cases kind <;> rfl
  | digest kind => cases kind <;> rfl
  | _ => rfl

end Noctium.Backend.Zkir
