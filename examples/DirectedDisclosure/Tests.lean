import Contract
import Noctium.Testing

open Noctium.Testing DirectedDisclosure
test_interface Inbox

private def receiver : Nat × Nat :=
  (47805549206756120863994733988949966563868680443409072344285414365387721651928,
   10883866336127360287053583923937114185802477515052223349661086820822299756070)

def tests : List Test := [
  unit "a packet for the registered key records both points" do
    let s ← call (← Inbox.deploy receiver) (Inbox.publish receiver 42 17)
    unless Inbox.lastEphemeral s == Inbox.publish.ephemeral s &&
        Inbox.lastCiphertext s == Inbox.publish.ciphertext s &&
        Inbox.lastEphemeral s != some (0, 1) do throw "wrong packet",
  unit "a packet for a different receiver leaves the inbox empty" do
    let s ← refuse (← Inbox.deploy (0, 1)) "recipient does not match authorized"
      (Inbox.publish receiver 42 17)
    unless Inbox.lastCiphertext s == some (0, 1) do throw "packet was recorded",
  unit "the identity is never a recipient" do
    discard (refuse (← Inbox.deploy (0, 1)) "recipient key is the identity"
      (Inbox.publish (0, 1) 42 17)),
  unit "a zero nonce is refused" do
    discard (refuse (← Inbox.deploy receiver) "nonce must be nonzero" (Inbox.publish receiver 42 0))
]
