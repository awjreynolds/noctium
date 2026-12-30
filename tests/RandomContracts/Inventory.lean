import Noctium.Frontend

namespace RandomContracts
open Lean Elab Command

elab "#random_inventory" : command => do
  let environment ← getEnv
  let categories := (Parser.parserExtension.getState environment).categories
  let own := categories.foldl (init := []) fun found category entry =>
    let named := category.toString.startsWith "nl" || category.toString.startsWith "noctium_"
    entry.kinds.foldl (init := found) fun found kind _ =>
      if named || (category == `command && (`Noctium).isPrefixOf kind) then
        (category.toString, kind.toString) :: found else found
  IO.println s!"inventory {(toJson own).compress}"

end RandomContracts
