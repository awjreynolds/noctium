import proofs.ConfidentialTokenMintAssignment
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintCandidate

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation ConfidentialTokenMintAssignment
open ConfidentialTokenMintRunExamples ConfidentialTokenMintSupply

/-- The recipient's high byte, its lower 31 bytes, then the private amount. -/
def capArguments : List Scalar := [zero, scalar 9, one]

/-- Inputs for the cap example. The public tape contains the key, previous
points, expected epoch, initialization and registration flags, registered key,
stored points, history presence flags, incremented epoch and entering supply.
The private tape contains the 32 bytes returned by freshSeed. -/
def capStreams : InputStreams where
  publicValues := [5, 7, 1, 5, 3, 4, 6, 1, 1, 5, 7, 1, 5, 3, 4, 1, 1, 6, uint128Max - 1].map scalar
  privateValues := scalar 17 :: List.replicate 31 zero

private def start (p : MintProgram) (args : List Scalar) (streams : InputStreams) : Witness :=
  let fields := p.arguments.zip args ++
    (inputNames p.rows .public).zip streams.publicValues ++
    (inputNames p.rows .private).zip streams.privateValues
  { native := fun name => (fields.lookup name).getD zero
    point := fun _ => (0, 0)
    digest := fun _ => []
    exponent := fun _ => ⟨0, by decide⟩ }

private def put {α : Type} (f : String → α) (dst : String) (value : α) : String → α :=
  fun name => if name == dst then value else f name

private def fieldRow (f : Assignment) : Instruction → Option (String × Scalar)
  | .add a b dst => some (dst, scalar ((a.read f).val + (b.read f).val))
  | .mul a b dst => some (dst, scalar ((a.read f).val * (b.read f).val))
  | .lessThan a b _ dst => some (dst, bit (decide ((a.read f).val < (b.read f).val)))
  | .testEq a b dst => some (dst, bit (decide (a.read f = b.read f)))
  | .select c a b dst => some (dst, if c.read f = one then a.read f else b.read f)
  -- All other decoded scalar rows are inputs, assertions or observations.
  | _ => none

private def pointRow (w : Witness) (dst : String) (result : Except String (Nat × Nat)) : Witness :=
  { w with point := put w.point dst (result.toOption.getD (0, 0)) }

private def assign (ctx : EvalContext) (w : Witness) : Row → Witness
  | .scalar inst =>
    match fieldRow w.native inst with
    | some (dst, value) => { w with native := put w.native dst value }
    | none => w
  | .guardedImpact .. => w
  | .fromCoordinates x y dst =>
    pointRow w dst (ctx.jubjub.fromCoordinates (x.read w.native).val (y.read w.native).val)
  | .intoCoordinates src x y =>
    let (a, b) := w.point src
    { w with native := put (put w.native x (scalar a)) y (scalar b) }
  | .scalarFromNative value dst =>
    let k := (value.read w.native).val % Jubjub.scalarOrder
    { w with exponent := put w.exponent dst ⟨k, Nat.mod_lt _ (by decide)⟩ }
  | .mulGenerator k dst => pointRow w dst (ctx.jubjub.mulGenerator (w.exponent k).val)
  | .pointMul p k dst => pointRow w dst (ctx.jubjub.mul (w.point p) (w.exponent k).val)
  | .pointAdd a b dst => pointRow w dst (ctx.jubjub.add (w.point a) (w.point b))
  | .persistentHash alignment operands dst =>
    let bytes := preimage alignment (operands.map (·.read w.native))
    let digest := bytes.bind fun bs => (ctx.persistentHash32 bs).toOption
    { w with digest := put w.digest dst (digest.getD []) }
  | .bytesIntoNatives src lo hi =>
    let bytes := w.digest src
    let low := scalar (NativeRelationJson.littleEndianValue (bytes.take 31))
    { w with native := put (put w.native lo low) hi (scalar (bytes[31]?.getD 0)) }
  | .encode k dst => { w with native := put w.native dst (scalar (w.exponent k).val) }

/-- Synthesize a candidate from the typed rows, oracles and input tapes.
No source execution or expected result supplies intermediate wires. Failed
oracles leave defaults and must fail the separate check of Holds. -/
def construct (ctx : EvalContext) (p : MintProgram) (args : List Scalar)
    (streams : InputStreams) : Witness :=
  p.rows.foldl (assign ctx) (start p args streams)

def candidate (p : MintProgram) : Witness := construct testContext p capArguments capStreams

/-- Recompute every destination and group after the input change. Check all
rows so a rejection at a different constraint cannot mask a missing guard. -/
private def rejectAt (p : MintProgram) (label : String) (streams : InputStreams)
    (index : Nat) (expected : Row) : IO Unit := do
  let w := construct testContext p capArguments streams
  let groups := p.rows.filterMap (impactFields w.native)
  if validAssignment testContext (fun _ => zero) p w capArguments streams groups then
    throw (IO.userError s!"accepted {label}")
  let failures := p.rows.zipIdx.filter fun (row, _) =>
    !decide (Holds testContext (fun _ => zero) w row)
  unless failures == [(expected, index)] do
    throw (IO.userError s!"{label} failed unexpected rows {failures.map Prod.snd}")

/-- The cap oracle selects a digest only by domain. In this control, vary
the balance and memo masks with the seed, preserving the original cap case. -/
private def seedContext : EvalContext :=
  { testContext with
    persistentHash32 := fun bytes => do
      let digest ← testContext.persistentHash32 bytes
      if bytes.length == 128 && bytes.head? == some 18 then
        return digest.modify 0 (· + 2)
      return digest }

private def changeSeed (p : MintProgram) : IO Unit := do
  let changed := { capStreams with privateValues := capStreams.privateValues.set 0 (scalar 18) }
  let old := construct seedContext p capArguments capStreams
  let new := construct seedContext p capArguments changed
  let before := p.rows.filterMap (impactFields old.native)
  let after := p.rows.filterMap (impactFields new.native)
  let valid := validAssignment seedContext (fun _ => zero) p
  unless valid old capArguments capStreams before && valid new capArguments changed after do
    throw (IO.userError "rejected a valid seed assignment")
  unless new.native "%v73" == scalar 18 && old.native "%v110" != new.native "%v110" &&
      old.native "%v114" != new.native "%v114" && old.native "%v137" == new.native "%v137" do
    throw (IO.userError "unexpected seed packing, ciphertext, memo or supply")
  if valid new capArguments capStreams after || valid new capArguments changed before then
    throw (IO.userError "accepted the original seed tape or stale Impact groups")

def run (zkirPath : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept (ArtifactBytes.parse (← IO.FS.readBinFile zkirPath).data.toList)
  let p ← IO.ofExcept (decode json)
  let changePublic := fun i value =>
    { capStreams with publicValues := capStreams.publicValues.set i (scalar value) }
  rejectAt p "first supply overflow" (changePublic 18 uint128Max) 313
    (.scalar (.bits (.reference "%v137") 128))
  rejectAt p "stale epoch" (changePublic 6 5) 224 (.scalar (.assert (.reference "%v125")))
  rejectAt p "mismatched key" (changePublic 0 6) 212 (.scalar (.assert (.reference "%v119")))
  rejectAt p "oversized seed byte"
    { capStreams with privateValues := capStreams.privateValues.set 0 (scalar 256) } 16
    (.scalar (.bits (.reference "%input_$helper8_byte_0") 8))
  changeSeed p
  IO.println "Mint inputs rejected at rows 313, 224, 212 and 16. Changed seed rejected stale tape and groups."

end OpenZeppelinPort.ConfidentialTokenMintCandidate
