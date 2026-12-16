import proofs.ConfidentialTokenBurnFromEpochWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CounterSetup

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (high low)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeDerivation (oh ol sh sl)
open PrivateInputs (Inputs)
open DebitWitness (Amount)
open CallerWitness (Digests)
open EpochWitness (Epoch)

inductive Presence where
  | missingOwner
  | missingSpender
  | existing
  deriving DecidableEq

def Presence.owner (p : Presence) := decide (p ≠ .missingOwner)
def Presence.spender (p : Presence) := decide (p = .existing)

def choose (present : _root_.Bool) (x : Scalar) := if present then zero else x

def fields (p : Presence) (owner : List Nat) (d : Digests) : List (String × Scalar) :=
  [(oh, scalar (high owner)), (ol, scalar (low owner)),
   (EpochOwner.flag, bit p.owner), ("%v299", bit p.owner),
   ("%v300", bit (!p.owner)), (EpochOwner.active, bit (!p.owner)),
   ("%v302", choose p.owner (scalar (low owner))), ("%v303", choose p.owner (scalar (high owner))),
   (EpochInit.flag, bit p.spender), ("%v304", bit p.spender),
   ("%v305", bit (!p.spender)), (EpochInit.active, bit (!p.spender)),
   ("%v307", choose p.spender (scalar (low owner))), ("%v308", choose p.spender (scalar (high owner))),
   ("%v309", choose p.spender (scalar (low d.caller))),
   ("%v310", choose p.spender (scalar (high d.caller)))]

def install (p : Presence) (owner : List Nat) (d : Digests) (base : Witness) :=
  {base with native := fun n => ((fields p owner d).lookup n).getD (base.native n)}

def build (i : Inputs) (s : Amount) (d : Digests) (req seen : Epoch)
    (p : Presence) (owner : List Nat) (base : Witness) :=
  EpochWitness.build i s d req seen (install p owner d base)

def Bound (p : Presence) (owner : List Nat) (d : Digests) (w : Witness) : Prop :=
  ∀ pair ∈ fields p owner d, w.native pair.1 = pair.2

def names := (fields .existing [] ⟨[],[]⟩).map Prod.fst

theorem built (i : Inputs) (s : Amount) (d : Digests) (req seen : Epoch)
    (p : Presence) (owner : List Nat) (base : Witness)
    (disjoint : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    Bound p owner d (build i s d req seen p owner base) := by
  intro pair mem
  have inside : pair.1 ∈ names :=
    (show pair.1 ∈ (fields p owner d).map Prod.fst from List.mem_map_of_mem mem)
  unfold build EpochWitness.build CallerWitness.build DebitWitness.build
  rw [PrivateInputs.frame (disjoint pair.1 inside)]
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

variable {p : Presence} {owner : List Nat} {d : Digests} {w : Witness}

private theorem boolean (b : _root_.Bool) : bit b = zero ∨ bit b = one := by
  cases b <;> decide

private theorem copied (b : _root_.Bool) : bit b = if bit b = one then one else zero := by
  cases b <;> decide

private theorem inverted (b : _root_.Bool) : bit (!b) = bit (decide (bit b = zero)) := by
  cases b <;> decide

private theorem selected (b : _root_.Bool) (x : Scalar) :
    choose b x = if bit (!b) = one then x else zero := by
  cases b <;> simp [choose, bit, zero_ne_one]

theorem owner_checks (b : Bound p owner d w) (hash : Hash) :
    ∀ r ∈ EpochOwner.fragment.instructions, r.Holds hash w.native := by
  simp only [Bound, fields, List.forall_mem_cons, List.not_mem_nil, false_implies] at b
  obtain ⟨hi, lo, flag, copy, test, active, l, h, _⟩ := b
  simp only [EpochOwner.fragment, List.forall_mem_cons, List.not_mem_nil, false_implies]
  have bool : w.native EpochOwner.flag = zero ∨ w.native EpochOwner.flag = one :=
    flag.symm ▸ boolean p.owner
  have guard : w.native EpochOwner.active = zero ∨ w.native EpochOwner.active = one :=
    active.symm ▸ boolean (!p.owner)
  refine ⟨trivial, bool, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    ⟨bool, ?_⟩, Or.inr rfl, ?_, ⟨Or.inr rfl, active.trans test.symm⟩, guard,
    ⟨guard, ?_⟩, ⟨guard, ?_⟩, guard, guard, guard, guard, fun _ => trivial⟩
  · change _ = (if w.native EpochOwner.flag = one then one else zero)
    rw [flag]
    exact copy.trans (copied _)
  · change _ = bit (decide (w.native EpochOwner.flag = zero))
    rw [flag]
    exact test.trans (inverted _)
  · change _ = (if w.native EpochOwner.active = one then w.native ol else zero)
    rw [active, lo]
    exact l.trans (selected _ _)
  · change _ = (if w.native EpochOwner.active = one then w.native oh else zero)
    rw [active, hi]
    exact h.trans (selected _ _)

theorem spender_checks (b : Bound p owner d w) (caller : CallerWitness.Bound d w) (hash : Hash) :
    ∀ r ∈ EpochInit.fragment.instructions, r.Holds hash w.native := by
  simp only [Bound, fields, List.forall_mem_cons, List.not_mem_nil, false_implies] at b
  obtain ⟨hi, lo, _, _, _, _, _, _, flag, copy, test, active, l, h, ls, hs, _⟩ := b
  have shi := caller.wires sh (scalar (high d.caller)) (List.mem_cons_self ..)
  have slo := caller.wires sl (scalar (low d.caller)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [EpochInit.fragment, List.forall_mem_cons, List.not_mem_nil, false_implies]
  have bool : w.native EpochInit.flag = zero ∨ w.native EpochInit.flag = one :=
    flag.symm ▸ boolean p.spender
  have guard : w.native EpochInit.active = zero ∨ w.native EpochInit.active = one :=
    active.symm ▸ boolean (!p.spender)
  refine ⟨trivial, bool, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    ⟨bool, ?_⟩, Or.inr rfl, ?_, ⟨Or.inr rfl, active.trans test.symm⟩,
    ⟨guard, ?_⟩, ⟨guard, ?_⟩, guard, ⟨guard, ?_⟩, ⟨guard, ?_⟩, guard, guard, guard, fun _ => trivial⟩
  · change _ = (if w.native EpochInit.flag = one then one else zero)
    rw [flag]
    exact copy.trans (copied _)
  · change _ = bit (decide (w.native EpochInit.flag = zero))
    rw [flag]
    exact test.trans (inverted _)
  · change _ = (if w.native EpochInit.active = one then w.native ol else zero)
    rw [active, lo]
    exact l.trans (selected _ _)
  · change _ = (if w.native EpochInit.active = one then w.native oh else zero)
    rw [active, hi]
    exact h.trans (selected _ _)
  · change _ = (if w.native EpochInit.active = one then w.native sl else zero)
    rw [active, slo]
    exact ls.trans (selected _ _)
  · change _ = (if w.native EpochInit.active = one then w.native sh else zero)
    rw [active, shi]
    exact hs.trans (selected _ _)

def addressRows : List Step :=
  [oh,ol,sh,sl].flatMap fun n => [Step.shared (.scalar (.input .public n)),
    Step.shared (.scalar (.bits (.reference n) (if n = oh ∨ n = sh then 8 else 248)))]

theorem addresses (b : Bound p owner d w) (caller : CallerWitness.Bound d w)
    (ownerValid : ValidDigest owner) (spenderValid : ValidDigest d.caller)
    (ctx : EvalContext) (hash : Hash) :
    ∀ r ∈ addressRows, Relation.Holds ctx hash w r := by
  have hi := b _ (List.mem_cons_self ..)
  have lo := b _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have shi := caller.wires sh (scalar (high d.caller)) (List.mem_cons_self ..)
  have slo := caller.wires sl (scalar (low d.caller)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨olow, ohigh, _⟩ := ConfidentialTokenMintSeedCompleteness.unpack ownerValid
  obtain ⟨slow, shigh, _⟩ := ConfidentialTokenMintSeedCompleteness.unpack spenderValid
  have a : (w.native oh).val < 256 := by rw [show w.native oh = _ from hi]; exact ohigh
  have c : (w.native ol).val < 2^248 := by rw [show w.native ol = _ from lo]; exact olow
  have e : (w.native sh).val < 256 := by rw [shi]; exact shigh
  have f : (w.native sl).val < 2^248 := by rw [slo]; exact slow
  simp only [addressRows, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨trivial, a, trivial, c, trivial, e, trivial, f, fun _ => trivial⟩

private theorem lifted {hash : Hash} {program : Program} (ctx : EvalContext)
    (h : ∀ r ∈ program.instructions, r.Holds hash w.native) :
    ∀ r ∈ program.instructions.map FullCircuit.lift, Relation.Holds ctx hash w r := by
  intro r mem
  obtain ⟨inst, inside, rfl⟩ := List.mem_map.mp mem
  have sat := h inst inside
  cases inst <;> try exact sat
  case impact g args => cases g <;> exact sat

def indices := List.range 8 ++ List.range' 513 2 ++ List.range' 619 15 ++
  List.range' 515 2 ++ List.range' 634 16

def covered := EpochWitness.covered ++ indices

def rows := addressRows ++ EpochOwner.fragment.instructions.map FullCircuit.lift ++
  EpochInit.fragment.instructions.map FullCircuit.lift

abbrev Layout :=
  (∀ n ∈ names, n ∉ PrivateInputs.nativeNames) ∧
  FullCircuit.pick NativeProgram.expected indices = rows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  EpochWitness.check bytes && decide Layout

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    EpochWitness.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(EpochWitness.check_sound part).1, part, of_decide_eq_true matchesRows⟩

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    {i : Inputs} {ctx : EvalContext} (ready : CallerWitness.Ready ctx i d)
    (s : Amount) (req seen : Epoch) (p : Presence) (valid : ValidDigest owner)
    (base : Witness) (hash : Hash) :
    let w := build i s d req seen p owner base
    (∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
    i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val ∧ seen = req := by
  obtain ⟨_, previous, disjoint, matched⟩ := check_sound checked
  have old := EpochWitness.construct_iff previous ready s req seen (install p owner d base) hash
  have b := built i s d req seen p owner base disjoint
  have caller : CallerWitness.Bound d (build i s d req seen p owner base) :=
    (CallerWitness.construct_iff (EpochWitness.check_sound previous).2.1 ready s
      (EpochWitness.install req seen (install p owner d base)) hash).2.1
  have holds : ∀ row ∈ rows, Relation.Holds ctx hash (build i s d req seen p owner base) row := by
    rw [rows, List.forall_mem_append, List.forall_mem_append]
    exact ⟨⟨addresses b caller valid ready.validCaller ctx hash,
      lifted (program := EpochOwner.fragment) ctx (owner_checks b hash)⟩,
      lifted (program := EpochInit.fragment) ctx (spender_checks b caller hash)⟩
  have split : FullCircuit.pick NativeProgram.expected covered =
      FullCircuit.pick NativeProgram.expected EpochWitness.covered ++ rows := by
    rw [← matched, covered, FullCircuit.pick, List.filterMap_append]
    rfl
  dsimp only
  rw [split, List.forall_mem_append]
  exact ⟨fun h => old.mp h.1, fun h => ⟨old.mpr h, holds⟩⟩

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong counter setup slice"
  unless covered.eraseDups.length == 457 do throw <| IO.userError "unexpected counter setup coverage"

def presence (previous : Option NativeEscrow.Entries) (key : List Nat) : Presence :=
  match previous with
  | none => .missingOwner
  | some entries => if (entries.lookup key).isSome then .existing else .missingSpender

theorem flags {previous : Option NativeEscrow.Entries} {prior : Option Nat}
    (stored : (previous.getD []).lookup d.caller = prior.map EpochInit.epochCell)
    (b : Bound (presence previous d.caller) owner d w) :
    w.native EpochOwner.flag = bit previous.isSome ∧
    w.native EpochInit.flag = bit prior.isSome := by
  simp only [Bound, fields, List.forall_mem_cons, List.not_mem_nil, false_implies] at b
  obtain ⟨_, _, ownerFlag, _, _, _, _, _, spenderFlag, _⟩ := b
  rw [ownerFlag, spenderFlag]
  cases previous with
  | none =>
    cases prior with
    | none => exact ⟨rfl,rfl⟩
    | some n => simp at stored
  | some entries =>
    change entries.lookup d.caller = _ at stored
    simp only [presence, stored]
    cases prior <;> exact ⟨rfl, rfl⟩

#eval show IO Unit from do
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let z := Vector.replicate 32 (0 : UInt8)
  let input : Inputs := ⟨0,z,z,0,z⟩
  let owner := List.range 32
  let caller := owner.reverse
  let d : Digests := ⟨caller, List.replicate 32 0⟩
  for (prior, outer, inner) in [(none, one, one), (some [], zero, one),
      (some [(caller, EpochInit.epochCell 7)], zero, zero),
      (some [(owner, EpochInit.epochCell 9)], zero, one)] do
    let w := build input 0 d 1 1 (presence prior caller) owner base
    unless w.native EpochOwner.active == outer && w.native EpochInit.active == inner &&
        w.native "%v302" == (if outer == one then scalar (low owner) else zero) &&
        w.native "%v309" == (if inner == one then scalar (low caller) else zero) do
      throw <| IO.userError "unexpected burnFrom counter setup"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CounterSetup
