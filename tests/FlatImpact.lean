import Noctium.Verification.ImpactGroupFraming

open Noctium Noctium.Verification NativeRelation ImpactStatementScalar ImpactNoopPreview
open ImpactStatementPayload ImpactGroupFraming

example : payload opFields [.noop 2] = payload opFields [.noop 1, .noop 1] := rfl
example : ¬ FlatImpact.Normalized (α := NativeState.Op) [.noop 1, .noop 1] :=
  fun h => h.2.1 1 [] rfl
example : ¬ FlatImpact.Normalized (α := NativeState.Op) [.noop 0] := fun h => h.1 rfl

example : opFields (.insert 0) = opFields (.insert 16) := rfl
example : ¬ FlatImpact.Valid (.insert 16) := by change ¬ 16 < 16; decide
example : opFields (.push (NativeState.field zero) false) =
    opFields (.push (NativeState.sized (Field.modulus - 2) zero) false) := rfl

private def words (xs : List Nat) := framed (xs.map scalar)

#guard words [0x51, 1, 1, 2, 1, 32, 0, 0]
#guard !words [0x51, 1, 1, 2, 1, 32, 0]
#guard words (0x8f :: List.replicate 16 (Field.modulus - 1))
#guard !words (0x8f :: List.replicate 15 (Field.modulus - 1))
#guard words [0x10, 1, 3, 0, 32, Field.modulus - 2, 0, 0, 0]
#guard !words [0x10, 1, 3, 0, 32, Field.modulus - 2, 0, 0, 0, 0]
#guard words [0x11, 51, 0, 0, 1, 1, 8, 0]
#guard !words [0x11, 51, 0, 0]
#guard words [0x11, 51, 4 + 16 * 20, 1, 1, 8, 0, 18, 1, Field.modulus - 2, 0, 0]
#guard words [0xff]
#guard !words [0]
#guard !words [0x30, 0x30]
#guard !words [0x12]
#guard words [0x12, 0]

private def allFramed (op : Backend.Impact.Op) :=
  op.fieldGroups.all fun group => framed (group.map (resolve (fun _ => zero)))

#guard allFramed (.claimShielded .receive (.ref "digest"))
#guard allFramed (.mintShielded (.ref "domain") (.ref "amount"))
#guard allFramed (.mintUnshielded (.ref "domain") (.ref "amount"))
#guard allFramed (.claimUnshieldedCoinSpend (.ref "color") (.ref "amount")
  (.ref "public") (.ref "contract") (.ref "recipient"))
#guard allFramed (.historicMerkleTreeReset 0 20)
#guard allFramed (.listReset 0 [])
