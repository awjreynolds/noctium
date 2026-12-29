import Noctium.Verification.HelperShipped
import contracts.HelperLowering

/-! Emitted relation files that follow their source helpers. `transfer` nests
helpers and can use one storage key twice. `batch` unrolls a loop over a vector.
Each theorem takes two executable checks as hypotheses, and the replay runs both
on the files a build wrote. The kernel evaluates the source runs of `transfer`. It
cannot evaluate the vector layout of `batch`, which has only the general statement. -/

namespace Noctium.HelperLoweringProof

open Backend Verification NativeRelation ScalarNormalization
open HelperCertificate (inspect)
open HelperLowering (compiled program Vault)
open HelperShipped (returnedLeaves)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open GenericStateEncoding (AdmittedState)
open ShippedCertificate (Accepted check)

/-- The bytes decode to a call whose accepted executions are the finished runs of
the source helper, for every hash, inputs and admitted state. -/
def Follows (name : String) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ call,
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (initial : LedgerState) (slots next : List NativeState.Slot)
        (returned : List Scalar),
        AdmittedState Vault.state initial slots →
        (Accepted (compiled name) call hash values slots next returned ↔
          ∃ value after,
            HelperSource.run program name ctx.poseidon2 values initial = .ok (value, after) ∧
            GenericStateEncoding.encodeState Vault.state after = some next ∧
            returned = returnedLeaves (compiled name) value.leaves)

theorem follows {name : String} {left : Nat} {bytes : ArtifactBytes.Bytes}
    (lowered : inspect program name (compiled name) = .ok left)
    (shipped : check Vault.state (compiled name) bytes = _root_.Bool.true) : Follows name bytes :=
  HelperShipped.bytes_follow_helper lowered shipped

/-- The bytes of the unrolled loop accept exactly the runs of the source loop. -/
theorem batch_follows {left : Nat} {bytes : ArtifactBytes.Bytes}
    (lowered : inspect program "batch" (compiled "batch") = .ok left)
    (shipped : check Vault.state (compiled "batch") bytes = _root_.Bool.true) :
    Follows "batch" bytes :=
  follows lowered shipped

private def slots (balances : List (Nat × Nat)) : List NativeState.Slot :=
  [.map (balances.map fun (key, value) =>
    (NativeState.field (scalar key), NativeState.sized 2 (scalar value))),
    .cell (NativeState.sized 2 (scalar 0))]

private def state (balances : List (Nat × Nat)) : LedgerState := {
  cells := [("last", .uint 65535 0)]
  maps := [("balances", balances.map fun (key, value) => (.native key, .uint 65535 value))]}

private def moving (source target value : Nat) : EvalEnv :=
  [("from", .native source), ("to", .native target), ("value", .uint 65535 value)]

/-- What the bytes accept for each transfer from `balances`. An entry with final
balances and a result is accepted with those and no others. An entry without them
is refused. -/
def Decides (bytes : ArtifactBytes.Bytes) (balances : List (Nat × Nat))
    (calls : List (EvalEnv × Option (List (Nat × Nat) × Nat))) : Prop :=
  ∃ call,
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ item ∈ calls, ∀ next returned,
        Accepted (compiled "transfer") call hash item.1 (slots balances) next returned ↔
          item.2.map (fun ran => (slots ran.1, [scalar ran.2])) = some (next, returned)

private theorem decides {left : Nat} {bytes : ArtifactBytes.Bytes}
    {balances : List (Nat × Nat)} {calls : List (EvalEnv × Option (List (Nat × Nat) × Nat))}
    (lowered : inspect program "transfer" (compiled "transfer") = .ok left)
    (shipped : check Vault.state (compiled "transfer") bytes = _root_.Bool.true)
    (admitted : AdmittedState Vault.state (state balances) (slots balances))
    (encoded : ∀ item ∈ calls, ∀ ran, item.2 = some ran →
      GenericStateEncoding.encodeState Vault.state (state ran.1) = some (slots ran.1))
    (runs : ∀ hash, ∀ item ∈ calls,
      (HelperSource.run program "transfer" hash item.1 (state balances)).toOption =
        item.2.map fun ran => (.scalar (.uint 65535) ran.2, state ran.1)) :
    Decides bytes balances calls := by
  obtain ⟨call, parsed, exact⟩ := follows lowered shipped
  refine ⟨call, parsed, fun ctx hash agreement item inside next returned => ?_⟩
  rw [exact ctx hash agreement item.1 _ _ next returned admitted]
  have ran := runs ctx.poseidon2 item inside
  have found : ∃ source declaration,
      HelperSource.exported program "transfer" = some (source, declaration) ∧
        declaration.result = .scalar (.uint 65535) :=
    ⟨_, _, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  obtain ⟨_, _, found, result⟩ := found
  have one := HelperShipped.returnedLeaves_scalar lowered found result
  cases source : HelperSource.run program "transfer" ctx.poseidon2 item.1 (state balances) with
  | error fault =>
    cases wanted : item.2 with
    | none => simp
    | some value => simp [source, wanted, Except.toOption] at ran
  | ok finished =>
    cases wanted : item.2 with
    | none => simp [source, wanted, Except.toOption] at ran
    | some value =>
      simp only [source, wanted, Except.toOption, Option.map_some, Option.some.injEq] at ran
      subst ran
      have stored := encoded item inside value wanted
      have number := one value.2
      constructor
      · rintro ⟨_, _, same, held, rfl⟩
        cases same
        rw [stored] at held
        cases held
        simp only [Option.map_some, HelperSource.Val.leaves, number]
        rfl
      · intro same
        cases same
        exact ⟨_, _, rfl, stored, number.symm⟩

set_option maxRecDepth 100000

/-- Different accounts, one account in both places, an overdraft that stops the
first helper, an overflow that stops the second one after the first has written,
and an account with no entry. -/
theorem transfer_decides {left : Nat} {bytes : ArtifactBytes.Bytes}
    (lowered : inspect program "transfer" (compiled "transfer") = .ok left)
    (shipped : check Vault.state (compiled "transfer") bytes = _root_.Bool.true) :
    Decides bytes [(1, 100), (2, 65500)] [
      (moving 1 2 30, some ([(2, 65530), (1, 70)], 65530)),
      (moving 1 1 60, some ([(1, 100), (2, 65500)], 100)),
      (moving 1 2 101, none),
      (moving 1 2 36, none),
      (moving 1 3 1, none)] := by
  refine decides lowered shipped ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  case refine_9 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ ⟨⟩ <;> with_unfolding_all rfl
  case refine_10 =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact fun hash => ⟨by with_unfolding_all rfl, by with_unfolding_all rfl,
      by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  all_goals first | decide | with_unfolding_all rfl

end Noctium.HelperLoweringProof
