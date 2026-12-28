import Proof
import proofs.EffectCallPlan

namespace Noctium.OwnedCalls

open Verification NativeRelation EffectCall Mine.Accounting

variable {circuit impact : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
  {state : LedgerState} {xs : List Node} {out : Outcome} {book : Book} {issued : Nat}

theorem transfer_bytes (checked : check Mine.state transfer circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state transfer circuit impact = Bool.true)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds `Mine Mine.constructor Mine.state transfer circuit impact ctx hash state xs out ∧
    ∃ env next a b n book', CalledWith Mine.state transfer ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ sender.eval ctx env = .ok a ∧
      receiver.eval ctx env = .ok b ∧ amount.eval ctx env = .ok n ∧ a ≠ b ∧
      n ≤ balance book a ∧ Sound next book' issued ∧ balance book' a = balance book a - n ∧
      balance book' b = balance book b + n ∧
      ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who := by
  refine ⟨accepted_builds checked planned encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨a, b, n, book', moves⟩ := transferMoves sound ran
  exact ⟨env, next, a, b, n, book', called, after, moves⟩

theorem mint_bytes (checked : check Mine.state mint circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state mint circuit impact = Bool.true)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds `Mine Mine.constructor Mine.state mint circuit impact ctx hash state xs out ∧
    ∃ env next s owner n book', CalledWith Mine.state mint ctx state env out ∧
      encodeState Mine.state next = some out.state ∧ secret.eval ctx env = .ok s ∧
      ctx.persistentHash32 s = .ok owner ∧
      state.cells.lookup "owner" = some (.bytes 32 owner) ∧ amount.eval ctx env = .ok n ∧
      Sound next book' (issued + n) := by
  refine ⟨accepted_builds checked planned encoded native, ?_⟩
  obtain ⟨env, called⟩ := to_called checked encoded native
  obtain ⟨made, final, results, next, log, ran, _, _, _, _, after, _⟩ := id called
  obtain ⟨s, owner, given, hashed, stored⟩ := mintAuthorized ran
  obtain ⟨book', n, asked, kept⟩ := mintSound sound ran
  exact ⟨env, next, s, owner, n, book', called, after, given, hashed, stored, asked, kept⟩

theorem transfer_run_bytes (checked : check Mine.state transfer circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state transfer circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    {env outputs : EvalEnv} {next : LedgerState}
    (order : env.map Prod.fst = transfer.circuit.inputs.map (·.name))
    (ran : transfer.run ctx env state = .ok (outputs, next)) :
    ∃ out, encodeState Mine.state next = some out.state ∧ Passes transfer env out.streams ∧
      Accepted circuit ctx hash xs state.events out ∧
      BuildsWith `Mine Mine.constructor Mine.state transfer circuit impact ctx hash state xs env
        out ∧
      ∃ a b n book', sender.eval ctx env = .ok a ∧ receiver.eval ctx env = .ok b ∧
        amount.eval ctx env = .ok n ∧ a ≠ b ∧ n ≤ balance book a ∧ Sound next book' issued ∧
        balance book' a = balance book a - n ∧ balance book' b = balance book b + n ∧
        ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who :=
  let ⟨out, after, passes, native, builds⟩ :=
    run_builds checked planned modulus law hash encoded order ran
  ⟨out, after, passes, native, builds, transferMoves sound ran⟩

theorem mint_run_bytes (checked : check Mine.state mint circuit = Bool.true)
    (planned : checkPlan `Mine Mine.constructor Mine.state mint circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (sound : Sound state book issued) (encoded : encodeState Mine.state state = some xs)
    {env outputs : EvalEnv} {next : LedgerState}
    (order : env.map Prod.fst = mint.circuit.inputs.map (·.name))
    (ran : mint.run ctx env state = .ok (outputs, next)) :
    ∃ out, encodeState Mine.state next = some out.state ∧ Passes mint env out.streams ∧
      Accepted circuit ctx hash xs state.events out ∧
      BuildsWith `Mine Mine.constructor Mine.state mint circuit impact ctx hash state xs env out ∧
      ∃ book' n, amount.eval ctx env = .ok n ∧ Sound next book' (issued + n) :=
  let ⟨out, after, passes, native, builds⟩ :=
    run_builds checked planned modulus law hash encoded order ran
  ⟨out, after, passes, native, builds, mintSound sound ran⟩

def alice : Account := List.replicate 32 1
def bob : Account := List.replicate 32 2

def doubled : LedgerState where
  cells := [("owner", .bytes 32 alice), ("supply", .uint 4294967295 12)]
  maps := [("balances", rows [(alice, 5), (alice, 7)])]

def aliceHashes : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
  persistentHash32 := fun _ => .ok alice

theorem doubled_encodes : (encodeState Mine.state doubled).isSome = Bool.true := by
  decide +kernel

theorem doubled_unsound (book : Book) (issued : Nat) : ¬ Sound doubled book issued := by
  intro sound
  have same : rows [(alice, 5), (alice, 7)] = rows book := Option.some.inj sound.balances
  have unique := sound.unique
  match book, same with
  | [(a, _), (b, _)], same =>
    simp only [rows, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
      Value.bytes.injEq, true_and] at same
    obtain ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩ := same
    simp at unique

theorem doubled_loses : total [(alice, 5), (alice, 7)] = 12 ∧
    ((transfer.run aliceHashes [("secret", .bytes 32 bob), ("sender", .bytes 32 alice),
      ("receiver", .bytes 32 bob), ("amount", .uint 4294967295 1)] doubled).toOption.bind
        fun run => run.2.maps.lookup "balances") = some (rows [(bob, 1), (alice, 4)]) ∧
    total [(bob, 1), (alice, 4)] = 5 := by
  decide +kernel

run_cmd do
  for root in [``transfer_bytes, ``mint_bytes, ``transfer_run_bytes, ``mint_run_bytes,
      ``doubled_encodes, ``doubled_unsound, ``doubled_loses] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throw (IO.userError "EFFECT_CALL_ARTIFACTS must name the artifact directory")
  for call in [transfer, mint] do
    let emitted (suffix : String) := return (← IO.FS.readBinFile
      (System.FilePath.mk directory / s!"Mine.{call.name}.{suffix}")).data.toList
    let circuit ← emitted "zkir"
    unless check Mine.state call circuit do
      throw (IO.userError s!"{call.name}: the circuit failed its check")
    unless checkPlan `Mine Mine.constructor Mine.state call circuit (← emitted "impact.json") do
      throw (IO.userError s!"{call.name}: the plan failed its check")
    IO.println s!"Owned {call.name}: both premises hold for the emitted files"

end Noctium.OwnedCalls
