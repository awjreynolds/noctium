import proofs.ConfidentialTokenMintOperation
import proofs.ConfidentialTokenMintRunFailure

/-! Submissions the corpus must reject. Each theorem compiles. -/
namespace ProofCorpusNegative.Mint
open Noctium OpenZeppelinPort.ConfidentialTokenMintSupply

/-- The supply still rises, but nothing is said about the recipient. -/
theorem weakened_conclusion {G : Type} (ctx : EvalContext) (model : MintJubjubModel ctx G)
    (env outputs : EvalEnv) (state next : LedgerState) (recipient : List Nat)
    (supply value oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (records : MintEnteringRecords state recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (run : mintEntry.run ctx env state = .ok (outputs, next)) :
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply + value)) :=
  (mint_recipient_credit ctx model env outputs state next recipient supply value oldAmount secret
    pk old1 old2 modulus supplyCell supplyBound address amount records key prior covered run).1

/-- The entering supply is both within and above the cap. -/
theorem impossible_premise (ctx : EvalContext) (env outputs : EvalEnv)
    (state : LedgerState) (supply value : Nat) (prefEnv : EvalEnv) (prefState : LedgerState)
    (_modulus : ctx.modulus = Field.modulus)
    (_supplyCell : (mintInitial state).cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (_valueInput : (outputs ++ env).lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (_valueBound : value ≤ uint128Max)
    (_circuit : mintEntry.circuit.run ctx env = .ok outputs)
    (_prefixSuccess : runMintPrefix (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .ok (prefEnv, prefState))
    (overflow : uint128Max < supply) :
    mintEntry.run ctx env state = .error "scalar conversion exceeds unsigned bound" :=
  absurd overflow (Nat.not_lt.mpr supplyBound)

end ProofCorpusNegative.Mint
