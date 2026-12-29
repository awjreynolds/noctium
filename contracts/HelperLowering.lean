import Noctium.Compile.Witness
import Noctium.Frontend
import Noctium.Verification.HelperCertificate


open scoped Noctium
open Noctium Noctium.Helpers
open Noctium.Verification HelperCertificate

namespace HelperLowering

abbrev amount : Ty := .uint 65535
abbrev small : Ty := .uint 255

def nothing : Types.CompositeType := .structure "Nothing"
def maybeSmall : Types.CompositeType := .enumeration "Maybe"
def nativeOrFlag : Types.CompositeType := .enumeration "Either"
def order : Types.CompositeType := .structure "Order"


def shapes : Types.CompositeEnv := {
  structures := [
    {id := "Nothing", fields := [{name := "unit", type := .unit},
      {name := "items", type := .vector 0 (.scalar .native)}]},
    {id := "Order", fields := [{name := "count", type := .scalar small},
      {name := "empty", type := nothing}, {name := "bonus", type := maybeSmall},
      {name := "side", type := nativeOrFlag}]}],
  enumerations := [
    {id := "Maybe", variants := [{name := "none", fields := []},
      {name := "some", fields := [{name := "value", type := .scalar small}]}]},
    {id := "Either", variants := [
      {name := "left", fields := [{name := "value", type := .scalar .native}]},
      {name := "right", fields := [{name := "flag", type := .scalar .bool}]}]}]}

private def input (name : String) (ty : Ty) : Noctium.Input :=
  {name, ty, visibility := .public}


def program : Helpers.Program := {
  ledger := [{name := "balances", kind := .map .native amount},
    {name := "last", kind := .cell amount}],
  composites := shapes,
  declarations := [
    {id := ⟨0, 0⟩, name := "transfer",
      parameters := [⟨"from", .native⟩, ⟨"to", .native⟩, ⟨"value", amount⟩],
      result := .scalar amount,
      body := [
        .evaluate (.call "debit" [.ref "from", .ref "value"]),
        .return (some (.call "credit" [.ref "to", .ref "value"]))]},
    {id := ⟨0, 1⟩, name := "debit",
      parameters := [⟨"account", .native⟩, ⟨"value", amount⟩],
      result := .unit,
      body := [
        .bind "from" (.scalar amount) (.call "balanceOf" [.ref "account"]),
        .writeMap "balances" .native amount (.ref "account")
          (.binary .sub (.ref "from") (.ref "value"))]},
    {id := ⟨0, 2⟩, name := "credit",
      parameters := [⟨"account", .native⟩, ⟨"value", amount⟩],
      result := .scalar amount,
      body := [
        .bind "next" (.scalar amount) (.cast amount
          (.binary .add (.call "balanceOf" [.ref "account"]) (.ref "value"))),
        .writeMap "balances" .native amount (.ref "account") (.ref "next"),
        .return (some (.ref "next"))]},
    {id := ⟨0, 3⟩, name := "balanceOf", parameters := [⟨"account", .native⟩],
      result := .scalar amount,
      body := [
        .readMap "balances" "value" .native amount (.ref "account"),
        .return (some (.ref "value"))]},
    {id := ⟨0, 4⟩, name := "batch",
      parameters := [⟨"account", .native⟩, ⟨"parts", .native⟩],
      compositeParameters := [("parts", .vector 3 (.scalar small))],
      result := .scalar amount,
      body := [
        .forRange "i" 0 3 [
          .bind "part" (.scalar small) (.index (.ref "parts") (.ref "i")),
          .assert (.eq (.cast (.uint 200) (.ref "part")) (.ref "part")),
          .evaluate (.call "credit" [.ref "account", .ref "part"])],
        .forRange "i" 2 2 [.assert (.bool _root_.Bool.false)],
        .return (some (.call "balanceOf" [.ref "account"]))]},
    {id := ⟨0, 5⟩, name := "settle",
      parameters := [⟨"account", .native⟩, ⟨"order", .native⟩],
      compositeParameters := [("order", order)],
      result := .composite maybeSmall,
      body := [
        .assert (.eq (.project (.ref "order") (.field "empty")) (.composite nothing [])),
        .bind "bonus" (.composite maybeSmall) (.project (.ref "order") (.field "bonus")),
        .bind "side" (.composite nativeOrFlag) (.project (.ref "order") (.field "side")),
        .branch (.eq (.ref "bonus") (.composite maybeSmall [.native 0, .native 0]))
          [.writeCell "last" amount (.project (.ref "order") (.field "count"))]
          [.evaluate (.call "credit" [.ref "account",
              .project (.ref "bonus") (.enumField "some" "value")]),
            .writeCell "last" amount (.project (.ref "bonus") (.enumField "some" "value"))],
        .assert (.eq (.ite (.eq (.project (.ref "side") .enumTag) (.native 0))
          (.project (.ref "side") (.enumField "left" "value")) (.native 7)) (.native 7)),
        .return (some (.ref "bonus"))]}],
  exports := [
    {name := "transfer", target := ⟨0, 0⟩,
      inputs := [input "from" .native, input "to" .native, input "value" amount]},
    {name := "batch", target := ⟨0, 4⟩, inputs := [input "account" .native],
      compositeInputs := [
        {name := "parts", type := .vector 3 (.scalar small), visibility := .public}]},
    {name := "settle", target := ⟨0, 5⟩, inputs := [input "account" .native],
      compositeInputs := [{name := "order", type := order, visibility := .public}]}]}

noctium_contract Vault where
  map balances : Native => UInt 16
  cell last : UInt 16
  entry transfer from program entry "transfer" end
  entry batch from program entry "batch" end
  entry settle from program entry "settle" end
end

def compiled (name : String) : Entrypoint :=
  (Vault.entrypoints.find? (·.name == name)).getD {name := "", circuit := {name := ""}}

end HelperLowering
