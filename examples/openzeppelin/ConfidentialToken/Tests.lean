import Contract
import Noctium.Testing

open Noctium.Testing OpenZeppelinPort
test_interface ConfidentialToken

private def account := List.replicate 32 7

#guard match (ConfidentialToken.deploy "Crédit\x00" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)).run' #[] with
  | .error reason => reason == "invalid opaque text"
  | .ok _ => false

def tests : List Test := [
  unit "deployment preserves UTF-8 metadata and starts with zero supply" do
    let s ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)
    unless ConfidentialToken.name s == some "Crédit" && ConfidentialToken.symbol s == some "CRD" &&
        ConfidentialToken.decimals s == some 6 do throw "wrong token metadata"
    let viewed ← call s ConfidentialToken.totalSupply
    unless ConfidentialToken.totalSupply.supply viewed == some 0 do throw "unexpected initial supply",
  unit "an unknown account has no registration or balance" do
    let s ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)
    let r ← call s (ConfidentialToken.isRegistered account)
    unless ConfidentialToken.isRegistered.value r == some false do throw "unexpected registration"
    let b ← call r (ConfidentialToken.balanceOf account)
    unless ConfidentialToken.balanceOf.c1 b == some (0, 1) &&
        ConfidentialToken.balanceOf.c2 b == some (0, 1) do throw "unexpected balance"
]
