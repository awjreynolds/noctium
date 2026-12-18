import proofs.ConfidentialTokenMintNativeObservers
import proofs.ConfidentialTokenMintProcessorCases

/-! Run immediately after ConfidentialTokenMintLinkedAgreement --pair, inside
the same private offline replay. Its Rust verifier and Lean reconstruction of
both statements supply the provenance of these cases. This comparison checks
the selected projection against their two tapes, not proof authenticity or
settlement. No witness, opening, hash input or statement is printed. -/

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open OpenZeppelinPort ConfidentialTokenMintNativeObservers
open ConfidentialTokenMintNativeRelease (mintOutputWidths splitGroupsByWidths)
open ConfidentialTokenMintProcessorAgreement (field fields bytes groups skips)
open ConfidentialTokenMintRelease (Release allowed)

private def parsePair (artifact : ArtifactBytes.Bytes) (caller mint : Json) :
    Except String (Frame × List Nat × List Scalar) := do
  let claimTape := fun key => caller.getObjVal? key >>= fields
  let mintTape := fun key => mint.getObjVal? key >>= fields
  -- Each call has its own binding field. Both bindings use the same 32-byte
  -- serialized intent parent. The preceding proof replay checks each binding.
  let parent ← bytes (← caller.getObjVal? "parentPedersen")
  unless parent.length == 32 && parent == (← bytes (← mint.getObjVal? "parentPedersen")) do
    throw "wrong intent parent"
  let callerAddress ← bytes (← caller.getObjVal? "address")
  let target ← bytes (← mint.getObjVal? "address")
  unless callerAddress.length == 32 && target.length == 32 &&
      (← bytes (← caller.getObjVal? "mintAddress")) == target &&
      (← bytes (← caller.getObjVal? "entryPoint")) == "claimMint".toUTF8.data.toList.map UInt8.toNat &&
      (← bytes (← mint.getObjVal? "entryPoint")) ==
        ConfidentialTokenMintSupply.mintEntry.name.toUTF8.data.toList.map UInt8.toNat do
    throw "crossed call identity"
  let pub ← claimTape "publicTape"
  let priv ← claimTape "privateTape"
  let active ← claimTape "activeTape"
  let some req := ConfidentialTokenClaimBinding.requestOf priv | throw "malformed private request"
  let digest ← field (← caller.getObjVal? "mintCommitment")
  let some out := ConfidentialTokenClaimProcessor.replay artifact pub priv active
      (req.preimage.map scalar) digest | throw "caller replay failed"
  let callerBinding ← field (← caller.getObjVal? "bindingInput")
  let callerCommitment ← field (← caller.getObjVal? "communicationsCommitment")
  let callerFields ← claimTape "proofPublicFields"
  unless callerFields.length == 43 && out.groups.length == 15 && out.skips.length == 15 &&
      out.skips.all Option.isNone && out.skips == (← skips (← caller.getObjVal? "proofSkips")) &&
      out.groups == (← groups (← caller.getObjVal? "activeGroups")) &&
      [callerBinding, callerCommitment] ++ out.groups.flatten == callerFields do
    throw "wrong caller fields"
  let verified ← mintTape "proofPublicFields"
  let binding ← field (← mint.getObjVal? "bindingInput")
  let commitment ← field (← mint.getObjVal? "communicationsCommitment")
  let opening ← field (← mint.getObjVal? "opening")
  let args ← mintTape "headerInputs"
  unless verified.length == 300 && verified.take 2 == [binding, commitment] &&
      args.length == 3 && opening != zero && (← claimTape "headerInputs").isEmpty do
    throw "wrong mint header"
  let f : Frame := ⟨callerAddress, target, callerCommitment, pub, out.groups, out.memory "%v120",
    ConfidentialTokenClaimBinding.operands out, opening.val, args, verified⟩
  return (f, req.recipient, ← mintTape "publicTape")

/-- PublicGuards locates the membership results at indices 15 and 16.
Check the entire padded membership fragment as well as its decoded bits. -/
private def matchesRelease (f : Frame) (recipient : List Nat) (tape : List Scalar) : _root_.Bool :=
  match tape[15]?, tape[16]?, f.stored, splitGroupsByWidths mintOutputWidths (f.fields.drop 2) with
  | some memo, some epoch, some digest, some padded =>
    let r : Release := ⟨recipient, memo == one, epoch == one⟩
    let expected : ConfidentialTokenMintCaller.Claim :=
      ⟨f.target, ConfidentialTokenMintCaller.mintSelector, digest.val⟩
    f.linked && tape.length == 19 && (memo == zero || memo == one) &&
      (epoch == zero || epoch == one) &&
      ConfidentialTokenMintRelease.observe padded == allowed r &&
      decide (f.selected = (some expected, some digest, some r))
  | _, _, _, _ => Bool.false

private def bumped (xs : List Scalar) (i : Nat) : List Scalar :=
  xs.set i (scalar ((xs[i]?.getD zero).val + 1))

private def flipped (xs : List Scalar) (i : Nat) : List Scalar :=
  xs.set i (if xs[i]? == some zero then one else zero)

private def check (artifact : ArtifactBytes.Bytes) (caller mint : Json) : Except String Unit := do
  let (f, recipient, tape) ← parsePair artifact caller mint
  unless matchesRelease f recipient tape do throw "selected release mismatch"
  let some claim := f.groups[7]? | throw "missing claim"
  let alteredClaim := fun i => {f with groups := f.groups.set 7 (bumped claim i)}
  let alterMint := fun group offset =>
    {f with fields := bumped f.fields (2 + (mintOutputWidths.take group).sum + offset)}
  for changed in [alteredClaim 7, alteredClaim 9, alteredClaim 10,
      {f with caller := f.target}, {f with callerCommitment := f.stored.getD zero},
      {f with fields := bumped f.fields 1}, {f with opening := f.opening + 1},
      {f with args := bumped f.args 1}, {f with args := bumped f.args 2},
      alterMint 30 5, alterMint 33 0, alterMint 42 0] do
    if matchesRelease changed recipient tape then throw "changed observation accepted"
  for changed in [flipped tape 15, flipped tape 16, tape.set 15 (scalar 2),
      tape.set 16 (scalar 2)] do
    if matchesRelease f recipient changed then throw "changed membership tape accepted"
  unless (parsePair artifact mint caller).toOption.isNone do throw "swapped cases accepted"
  let head :: rest := (← mint.getObjValAs? String "parentPedersen").toList | throw "empty parent"
  let crossed := String.ofList ((if head == '0' then '1' else '0') :: rest)
  let parent := fun (j : Json) (s : String) => j.setObjVal! "parentPedersen" (.str s)
  for (left, right) in [(caller, parent mint crossed), (parent caller "00", parent mint "00")] do
    unless (parsePair artifact left right).toOption.isNone do throw "invalid parent accepted"

def main (args : List String) : IO Unit := do
  let [artifact, cases] := args | throw (IO.userError "expected caller ZKIR and offline pair directory")
  let path := System.FilePath.mk cases
  let zkir := (← IO.FS.readBinFile artifact).data.toList
  let caller ← IO.FS.readFile (path / "claim-linked.json")
  let mint ← IO.FS.readFile (path / "mint-linked.json")
  let result := do check zkir (← Json.parse caller) (← Json.parse mint)
  unless result.toOption.isSome do
    throw (IO.userError "linked mint observer comparison or refusal control failed")
  IO.println "linked mint observers: 43 caller fields, 300 mint fields, 18 membership groups, 19 refusals"
