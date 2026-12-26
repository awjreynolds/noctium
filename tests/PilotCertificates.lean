import Noctium.Verification.ShippedCertificate
import examples.EligibilityEscrowComposition
import examples.PrivateClaim

/-! Which pilot operations the certificate for default artifacts covers. An accepted file has the
equivalence of `ShippedCertificate.checked_bytes_accepted_iff`. The check needs no file from disk,
because it reads the bytes that the compiler writes. -/
namespace PilotCertificates

open Noctium Verification Backend

/-- The bytes that `compile --emit ledger` writes for an entrypoint. -/
private def written (state : List StateDecl) (call : Entrypoint) : Option ArtifactBytes.Bytes :=
  (Zkir.lowerEntrypoint state call .rangeAndAssertions).toOption.map fun json =>
    (json.pretty ++ "\n").toUTF8.data.toList

private def covered (state : List StateDecl) (call : Entrypoint) : _root_.Bool :=
  (written state call).any (ShippedCertificate.check state call)

private def only (entries : List Entrypoint) : Option Entrypoint :=
  match entries with
  | [call] => some call
  | _ => none

#guard (only PrivateClaim.entrypoints).any (covered PrivateClaim.state)
#guard (only EligibilityRegistry.entrypoints).any (covered EligibilityRegistry.state)

/-- The file of one operation does not pass for another. -/
private def exchanged : Option _root_.Bool := do
  let claim ← only PrivateClaim.entrypoints
  let authorize ← only EligibilityRegistry.entrypoints
  let bytes ← written PrivateClaim.state claim
  return ShippedCertificate.check EligibilityRegistry.state authorize bytes

#guard exchanged == some _root_.Bool.false

/-! The vault stores Bytes32 and claims a contract call. Its file has no certificate. -/
#guard (only EscrowVault.entrypoints).any fun call =>
  (written EscrowVault.state call).isSome && !covered EscrowVault.state call

end PilotCertificates
