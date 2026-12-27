import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Token

def tests : List Test := [
  unit "mint transfer and refused overdraft" do
    let start ← Token.deploy (cap_ := 100) (Wallet_nonce := 0)
    let minted ← call start (Token.mint (recipient := 7) (amount := 100) (sequence := 1))
    unless Token.cap minted == some 100 do throw "wrong constructor cap"
    unless Token.supply minted == some 100 do throw "wrong minted supply"
    unless Token.balances minted 7 == some 100 do throw "wrong minted balance"
    unless Token.Wallet_nonce minted == some 1 do throw "mint did not advance private state"
    let transferred ← call minted (Token.transfer (sender := 7) (recipient := 8) (amount := 35) (sequence := 2))
    unless Token.supply transferred == some 100 do throw "transfer changed supply"
    unless Token.balances transferred 7 == some 65 do throw "wrong sender balance"
    unless Token.balances transferred 8 == some 35 do throw "wrong recipient balance"
    unless Token.Wallet_nonce transferred == some 2 do throw "transfer did not advance private state"
    let refused ← refuse transferred "insufficient balance" (Token.transfer (sender := 7) (recipient := 9) (amount := 66) (sequence := 3))
    unless Token.balances refused 7 == some 65 do throw "overdraft changed sender balance"
    unless Token.balances refused 9 == none do throw "overdraft created recipient balance"
    unless Token.Wallet_nonce refused == some 2 do throw "overdraft changed private state"
    let missingSender ← refuse refused "sender has no balance" (Token.transfer (sender := 9) (recipient := 10) (amount := 1) (sequence := 3))
    unless Token.balances missingSender 9 == none do throw "missing sender was inserted"
    unless Token.balances missingSender 10 == none do throw "missing sender created recipient"
    unless Token.Wallet_nonce missingSender == some 2 do throw "missing sender changed private state"
]
