import argparse
import json
import os
import re
import runpy
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

faults = {}
suites = {}


def fault(module, old, new, context=None, source=None):
    return source or module, old, new, context


def group(prefix, module, cases, suite=None):
    for i, case in enumerate(cases, 1):
        key = f"{prefix}{i}"
        suites[key] = suite or ("MigrationDeclaration" if module == "Migration" else module)
        faults[key] = fault(module, *case)


group("privacy", "Disclosure", [
    ("origins env value", "pure []", "| .bytesField value _ | .bytesAt value _ => «HERE»"),
    ("origins env value", "pure []", "| .reverseBytes value | .sliceBytes value .. => «HERE»"),
    ("merge (← origins env left) (← origins env right)", "← origins env right", "pure («HERE»)\n  | .sha256 value | .sha512 value | .keccak256 value"),
    ("merge (← origins env left) (← origins env right)", "← origins env left", "pure («HERE»)\n  | .sha256 value | .sha512 value | .keccak256 value"),
    ("origins env value", "pure []", "| .keccak256Secp256k1Point value => «HERE»"),
    ("origins env value", "pure []", "| .persistentHash32 value => «HERE»"),
    ("origins env value", "pure []", "| .toBytes32 value => «HERE»"),
    ("origins env value", "pure []", "| .fromBytes32 value => «HERE»"),
    ("pure result", "pure []", "| some result => «HERE»"),
    ("merge (← origins env a) (← origins env b)", "← origins env b"),
    ("origins env value", "pure []", "| .inv value => «HERE»"),
    ("merge (← origins env yes) (← origins env no)", "(← origins env no)"),
    ("discard (origins env value)", "pure ()"),
    ("input.visibility == .«private» || ", ""),
    ("checkConstraints env value.span value.constraints", "pure ()"),
    ("pure control", "pure []"),
])
group("claim", "Claim", [
    (", d.node", ""),
    (", d.nullifier", ""),
    ("d.leaf == d.node || ", ""),
    ("d.leaf == d.nullifier || ", ""),
    (" || d.node == d.nullifier", ""),
    ("c.depth == 0", "false"),
    (">", "≥", "if c.depth «HERE» c.maxDepth then throw \"claim Merkle depth exceeds compiler profile bound\""),
    ("c.maxDepth", "c.maxDepth + 1"),
    ("«private»", "«public»", "let pathInputs := (List.range c.depth).map fun level => nativeInput s!\"sibling{level}\" .«HERE»"),
    ("«private»", "«public»", "let directions := (List.range c.depth).map fun level => boolInput s!\"direction{level}\" .«HERE»"),
    ("«private»", "«public»", "inputs := publicInputs ++ [nativeInput \"secret\" .«HERE»] ++ pathInputs ++ directions"),
    (", .eq computedNullifier (.ref \"suppliedNullifier\")", ""),
    ("\"suppliedNullifier\"", "\"root\"", "outputs := [⟨\"nullifier\", .native, .ref «HERE», {}⟩]"),
    ("encode campaign", "encode root"),
])
group("coin", "Disclosure", [
    (".selector \"isContract\" sink tag", ""),
    (".selector \"nonce\" sink nonce, ", ""),
    (" .selector \"color\" sink color,", ""),
    (".payload \"amount\" sink amount, ", ""),
    (", .selector \"address\" sink address", ""),
    (".payload \"digest\" sink digest", ""),
    (".selector \"domain\" sink domain, ", "", "[«HERE».payload \"amount\" sink amount] []\n  | .mintUnshielded domain amount =>"),
    (", .payload \"amount\" sink amount", "", "[.selector \"domain\" sink domain«HERE»] []\n  | .mintUnshielded domain amount =>"),
    (".selector \"domain\" sink domain, ", "", "[«HERE».payload \"amount\" sink amount] []\n  | .incUnshieldedInputs color amount isUnshielded =>"),
    (", .payload \"amount\" sink amount", "", "[.selector \"domain\" sink domain«HERE»] []\n  | .incUnshieldedInputs color amount isUnshielded =>"),
    (".selector \"color\" sink color, ", "", ".publicEffect \"incUnshieldedInputs\" .asset .publicActivity sink\n      [«HERE».payload \"amount\" sink amount,"),
    (" .payload \"amount\" sink amount,", "", ".publicEffect \"incUnshieldedInputs\" .asset .publicActivity sink\n      [.selector \"color\" sink color,«HERE»"),
    (".selector \"color\" sink color, ", "", ".publicEffect \"incUnshieldedOutputs\" .asset .publicActivity sink\n      [«HERE».payload \"amount\" sink amount,"),
    (" .payload \"amount\" sink amount,", "", ".publicEffect \"incUnshieldedOutputs\" .asset .publicActivity sink\n      [.selector \"color\" sink color,«HERE»"),
    (".selector \"color\" sink color, ", "", "[«HERE».payload \"amount\" sink amount,\n       .selector \"isUnshielded\" sink isUnshielded, .selector \"isContract\" sink isContract,"),
    (" .payload \"amount\" sink amount,", "", "[.selector \"color\" sink color,«HERE»\n       .selector \"isUnshielded\" sink isUnshielded, .selector \"isContract\" sink isContract,"),
    (".selector \"isUnshielded\" sink isUnshielded, ", ""),
    (" .selector \"isContract\" sink isContract,", ""),
])
group("arithmetic", "ScalarPolicy", [
    ("≤", "<", "if maximum «HERE» maxUint then pure () else .error \"unsigned type exceeds target maximum\""),
    ("≤", "<", "if bits «HERE» maxBits then .ok (.uint (2 ^ bits - 1))"),
    ("exclusive == 0", "false"),
    ("exclusive - 1", "exclusive"),
    ("≤ 1", "≤ 2"),
    ("<", "≤", "| .native, value => value «HERE» Field.modulus"),
    ("value ≤ maximum", "value < maximum"),
    ("validate right", "validate left"),
    ("m + n", "max m n", "| .add => «HERE»"),
    ("=> m", "=> n", "| .sub «HERE»"),
    ("m * n", "m + n", "| .mul => «HERE»"),
    ("validate result", "pure ()", "«HERE»\n    return result"),
    ("right.validate", "left.validate"),
    (" % Field.modulus", "", "| .add => (a + b)«HERE»"),
    (" % Field.modulus", "", "| .mul => (a * b)«HERE»"),
    ("≤", "<", "if b «HERE» a then pure (a - b) else throw \"unsigned subtraction underflow\""),
    ("≤", "<", "let kind := if number «HERE» maxUint then Kind.uint number else .native"),
])
group("bounds", "Migration", [
    ("≤", "<", "| .uint maximum, number => if number «HERE» maximum then some (.uint maximum number) else none"),
    ("≤ maximum", "≤ maximum + 1"),
    ("≤", "<", "| .bool, number => if number «HERE» 1 then some (.bool (number == 1)) else none"),
    ("≤ 1", "≤ 2"),
    ("== 1", "== 0"),
    ("<", "≤", "if number «HERE» 256 ^ length then"),
    ("256", "255", "if number < «HERE» ^ length then"),
    ("% 256", "% 255"),
    ("256 ^ index", "256 ^ (index + 1)"),
    ("256 ^ index", "1"),
])
group("state", "Claim", [
    ("(.ref \"root\")", "(.ref \"storedRoot\")", ".require (.eq (.ref \"storedRoot\" : Expr .native) «HERE»),"),
    ("(.ref \"campaign\")", "(.ref \"storedCampaign\")", ".require (.eq (.ref \"storedCampaign\" : Expr .native) «HERE»),"),
    (".requireAbsent \"spent\" .native (.ref \"nullifier\"),", ""),
    ("true", "false", ".writeMap \"spent\" .native .bool (.ref \"nullifier\") (.bool «HERE»)]"),
    ("\"nullifier\"", "\"root\"", ".writeMap \"spent\" .native .bool (.ref «HERE») (.bool true)]"),
    (".native root", ".native campaign"),
    (".native campaign", ".native root"),
])
group("order", "Migration", [
    ("prior.map", "prior.reverse.map", "migration.«HERE» fun cell => .readCell cell.name cell.name cell.ty"),
    ("next.map", "next.reverse.map", "migration.«HERE» fun cell => .writeCell cell.name cell.ty cell.value"),
    ("migration.reads ++ migration.writes", "migration.writes ++ migration.reads"),
    ("next.mapM", "next.reverse.mapM"),
])
group("path", "Disclosure", [
    ("in keys", "in keys.drop 1"),
    ("in keys", "in keys.take 1"),
    (" keys]", " []]", "[.path s!\"public nested map read path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public nested map membership path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public map or set emptiness path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public map or set size path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public Counter read path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public List length path '{state}'\"«HERE» [destination]"),
    (" keys]", " []]", "[.path s!\"public nested MerkleTree path '{state}'\"«HERE» [destination]"),
    (".path sink keys,", "", "[«HERE» .selector \"threshold\" s!\"public Counter bound threshold '{state}'\" threshold] []"),
    (".path sink keys,", "", "[«HERE» .selector \"amount\" s!\"public Counter adjustment amount '{state}'\" amount] []"),
    (".path sink keys,", "", "[«HERE» .payload \"value\" s!\"public nested map write value '{state}'\" payload] []\n  | .writePath state keys _ payload =>"),
    (".path sink keys,", "", "[«HERE» .payload \"value\" s!\"public nested map write value '{state}'\" payload] []\n  | .readCompositePath state _ keys _ destinations =>"),
    ("[.path sink keys]", "[]", ".publicEffect \"counterReset\" .stateWrite .publicActivity sink «HERE» []"),
    ("[.path sink keys]", "[]", ".publicEffect \"listPopFront\" .stateWrite .publicActivity sink «HERE» []"),
    ("[.path sink keys]", "[]", ".publicEffect \"listReset\" .stateWrite .publicActivity sink «HERE» []"),
    ("[.path sink keys]", "[]", ".publicEffect \"merkleTreeResetHistoryAt\" .stateWrite .publicActivity sink «HERE» []"),
    ("[.path sink keys]", "[]", ".publicEffect \"emptyMapPath\" .stateWrite .publicActivity sink «HERE» []"),
])
group("call", "Disclosure", [
    (".selector \"address\" \"contract-call claim address\" address,", ""),
    (".selector \"entryPointHash\" \"contract-call claim entrypoint hash\" entryPointHash,", ""),
    (".payload \"commitment\" \"contract-call claim commitment\" commitment", ""),
    (".selector \"address\" sink address", "", ".publicEffect \"requireContractCaller\" .call .publicActivity sink [«HERE»] []"),
])
group("upgrade", "Migration", [
    ("written.storedAtoms = ty.storedAtoms", "True"),
    ("literal? value", "none"),
    ("some 1", "some 0"),
    ("prior.ty.storedAtoms != next.ty.storedAtoms", "false"),
    ("<", "≤", "| some maximum, some _, some value => maximum «HERE» value"),
    (".any", ".all", "(migration.prior.zip migration.next)«HERE» fun (prior, next) => marks prior next"),
    (", migration.nextState", ""),
    ("!migration.prior.isEmpty", "true"),
    ("migration.prior.length == migration.next.length", "true"),
    ("holdsOpaqueBytes migration.priorState == holdsOpaqueBytes migration.nextState", "true"),
])
for key in ("upgrade2", "upgrade4", "upgrade6"):
    suites[key] = "MigrationMarkers"

group("field", "Field", [
    (">=", ">", "if n «HERE» modulus then throw \"noncanonical Native field value\""),
    (">= modulus", ">= modulus - 1", "if n «HERE» then throw \"noncanonical Native field value\""),
    ("32", "31", "for _ in [0:«HERE»] do"),
    ("% 256", "% 255"),
    ("/ 256", "/ 255"),
    ("!=", "<"),
    ("!=", ">"),
    (".reverse", ""),
    ("* 256", "* 255"),
    (">=", ">", "if value «HERE» modulus then throw \"noncanonical Native field encoding\""),
    (">= modulus", ">= modulus - 1", "if value «HERE» then throw \"noncanonical Native field encoding\""),
])
group("vmwire", "Backend/Impact", [
    ("modulus - 2", "modulus - 1", "| .field value => [.native 1, .native (Field.«HERE»), value]"),
    ("(.native 1) (.native 0)", "(.native 0) (.native 1)", ".select value «HERE»]\n  | .bytes32 value => [.native 1, .native 32,"),
    ("value 0, .bytesField value 1", "value 1, .bytesField value 0"),
    ("+ 30", "+ 29"),
    ("length)).map", "length)).reverse.map", "(List.range (alignedByteChunkCount «HERE» (.bytesField value)\n  | .compress value => [.native 1, .native (Field.modulus - 1), .opaqueBytesProjection value]"),
    (".native 8", ".native 4", "| .counter value => [.native 1, «HERE», .cast .native value]"),
    (".native width", ".native 1", "| .sized width value => [.native 1, «HERE», value]"),
    ("values.flatMap ledgerFieldTags ++ values.flatMap ledgerFieldPayloads", "values.flatMap ledgerFieldPayloads ++ values.flatMap ledgerFieldTags"),
    ("count + ledgerFieldAtomCount value", "count + 1"),
    ("++ values", "++ values.reverse", "[.native values.length] ++ List.replicate values.length (.native (Field.modulus - 2)) «HERE»"),
    ("% 256", "% 255"),
    ("/ 256", "/ 255"),
    ("then []", "then [0]", "private def natBytes (n : Nat) : List Nat := if n == 0 «HERE» else go n (n.log2 / 8 + 1)"),
    ("values.toArray", "values.reverse.toArray", "pure (Lean.Json.arr #[Lean.Json.arr («HERE».map Lean.toJson)],\n        [bytesAlignmentJson length])"),
    ("length", "32", "[bytesAlignmentJson «HERE»])"),
], "ImpactVmGroups")
group("vmops", "Backend/Impact", [
    ("0x70 else 0x50", "0x50 else 0x70", "| .index slot pushPath => [.native (if pushPath then «HERE»)] ++"),
    ("(slotKey slot).fields ++ key.fields", "key.fields ++ (slotKey slot).fields"),
    ("0x11 else 0x10", "0x10 else 0x11", "| .push value storage => [.native (if storage then «HERE»), .native 1] ++ value.fields"),
    ("0x0c", "0x0d", "| .popeq value => [.native «HERE»] ++ value.fields"),
    ("0x90", "0xa0", "| .insert levels => [.native («HERE» + levels)]"),
    ("0x0f", "0x0e"),
    ("keys.flatMap", "keys.reverse.flatMap", "[.native ((if pushPath then 0x70 else 0x50) + keys.length)] ++\n    (slotKey slot).fields ++ «HERE» Aligned.fields"),
    ("+ keys.length", "+ keys.length + 1", "[.native ((if pushPath then 0x70 else 0x50) «HERE»)] ++"),
    ("operations.flatMap", "operations.reverse.flatMap", "plan.«HERE» Op.fieldGroups"),
], "ImpactVmGroups")
group("vmguards", "Backend/Impact", [
    ("some condition", "none", "let some read := result.reads[readIndex]? | throw \"guarded read did not append a read binding\"\n    let reads := result.reads.take readIndex ++ [{read with guard := «HERE»}]"),
    ("some condition", "none", "activityGuards := priorGuards ++ List.replicate added («HERE»)}\n  | some condition, .readContractAddress .. | some condition, .readPath .. | some condition, .readCompositePath .. |"),
    ("some condition", "none", "pure {result with activityGuards := priorGuards ++ List.replicate added («HERE»)}\n  | some condition, .requireContractCaller .. | some condition, .readCaller .. =>"),
    ("added none", "added (some (.bool false))"),
    (".native 0", ".native 1", "| .native, some guard => some (.eq (.ref read.name) (.select guard (.ref read.name) («HERE»)))"),
    ("read.guard", "none", "else read.components.map fun (name, ty) => {name, ty, guard := «HERE»}"),
    ("count - index - 1", "index"),
    ("nativeRead ty name", "nativeRead ty (if ty == .native then \"_noctium_\" ++ name else name)"),
    ("priorGuards ++ List.replicate added (some condition)", "List.replicate added (some condition) ++ priorGuards", "pure {result with activityGuards := «HERE»}\n  | some condition, .requireContractCaller .. | some condition, .readCaller .. =>"),
    ("native activity guard schedule", "effect guard metadata"),
    ("read.components.isEmpty != read.schema.isNone", "false", "if «HERE» then\n        throw \"native composite read schema/component metadata mismatch\""),
    ("uniqueNames (read.components.map Prod.fst)", "true", "unless «HERE» do\n          throw \"duplicate native composite read field binding\""),
], "ImpactEffectBoundaries")
group("vmgas", "Backend/Impact", [
    ("[.native 0x30], ", "", "[«HERE»indexPathFields slot false keys, [.native 0x04],\n        [.native 0x0c] ++ (Aligned.counter value).fields]"),
    ("false keys", "false []", "[[.native 0x30], indexPathFields slot «HERE», [.native 0x04],\n        [.native 0x0c] ++ (Aligned.counter value).fields]"),
    (", [.native 0x04]", "", "[[.native 0x30], indexPathFields slot false keys«HERE»,\n        [.native 0x0c] ++ (Aligned.counter value).fields]"),
    ("[.native 0x0c] ++ ", "", "«HERE»(Aligned.counter value).fields]\n  | .mapIsEmpty slot keys destination =>"),
    ("listIndexFields 2,", "", "[[.native 0x30], indexPathFields slot false keys, «HERE»"),
    ("[.native 0x30], indexPathFields slot false keys", "[.native 0x30] ++ indexPathFields slot false keys", "[«HERE», listIndexFields 2,"),
], "ImpactEffectBoundaries")
group("vmroot", "Backend/Impact", [
    ("then rootSegmentLength", "then 0"),
    ("slot < first", "slot ≤ first"),
    ("/ rootSegmentLength + 1", "/ rootSegmentLength"),
    ("rest.map slotKey ++ keys", "keys ++ rest.map slotKey"),
    ("slot false keys", "slot true keys", "pure (.indexPath «HERE»)"),
    ("levels + depth", "levels + 1", "pure (.insert («HERE»))"),
    ("rest.dropLast.map slotKey", "rest.map slotKey"),
    ("slotKey final", "slotKey first"),
    ("nested.map fun _ => guard", "[guard]"),
    ("operations.flatten", "operations.reverse.flatten"),
    (">", ">=", "if keys.length «HERE» maxNestedKeys then"),
    ("> maxNestedKeys", "> maxNestedKeys + 1"),
    (">", ">=", "if levels + depth «HERE» 15 then"),
    ("> 15", "> 16"),
    (">", ">=", "else if total «HERE» maxRootFields then"),
    ("> maxRootFields", "> maxRootFields + 1"),
    ("throw \"a root write does not start with its slot\"", "pure [[.insert 1]]"),
], "StateLayoutPaths")
group("zkops", "Backend/Zkir", [
    ("(\"a\", toJson a), (\"b\", toJson b)", "(\"a\", toJson b), (\"b\", toJson a)", "emit op [«HERE», (\"output\", toJson output)]"),
    ("(op, [a, b]", "(\"\", [a, b]"),
    ("[a, b]", "[a]"),
    ("toJson yes", "toJson no", "emit \"cond_select\" [(\"bit\", toJson bit), (\"a\", «HERE»),"),
    ("\"cond_select\"", "\"select\"", "emit «HERE» [(\"bit\", toJson bit), (\"a\", toJson yes),"),
    ("domain, a, b", "domain, b, a", "emit \"transient_hash\" [(\"inputs\", toJson [fieldImmediate «HERE»]),"),
    ("fieldImmediate domain, ", "", "let key : ExpressionKey := (\"transient_hash\", [«HERE»a, b], none)"),
    (", a, b]", ", a]", "let key : ExpressionKey := (\"transient_hash\", [fieldImmediate domain«HERE», none)"),
    ("fieldImmediate n", "fieldImmediate (n % 128)", "| .uint _ n => pure («HERE»)"),
    ("fieldImmediate domain, ", "", "emit \"transient_hash\" [(\"inputs\", toJson [«HERE»a, b]),"),
    ("toJson value", "toJson (\"0x01\" : String)", "emit \"assert\" [(\"cond\", «HERE»)]"),
    ("toJson values", "toJson values.reverse", "emit \"impact\" [(\"guard\", toJson (← lowerExpr guard)), (\"inputs\", «HERE»)]"),
    ("activityJson", "Json.null", "(\"guard\", «HERE»),\n            (\"type\", nativeType), (\"output\", toJson output)]\n          constrainType ty output"),
    ("values.reverse", "values", "(scalarRead.name, {values := «HERE», packed := true}) :: state.byteAliases}"),
], "Zkir")
group("zkbytes", "Backend/Zkir", [
    ("% 256", "% 255"),
    ("/ 256", "/ 255"),
    ("byte / 16", "byte % 16"),
    (".reverse", "", "pure value.values«HERE»[index]!"),
    ("length - 1 - index", "length - 1"),
    ("* 31", "* 30", "packBytes ((value.values.drop ((Noctium.bytesChunkCount length - 1 - index) «HERE»)).take 31)"),
    ("≥", ">", "if index «HERE» Noctium.bytesChunkCount length then"),
    ("!=", "<", "if value.values.length «HERE» Noctium.bytesChunkCount length then"),
    ("index ≥", "index + 1 ≥", "if «HERE» Noctium.bytesChunkCount length then"),
], "Zkir")
group("vmjson", "Backend/Impact", [
    ("slotValue :: keyValues", "keyValues ++ [slotValue]"),
    ("toJson pushPath", "toJson false", "(\"cached\", Lean.toJson false), (\"pushPath\", Lean.«HERE»),\n      (\"path\", Lean.Json.arr path.toArray)])])"),
    ("toJson false", "toJson true", "(\"cached\", Lean.«HERE»), (\"pushPath\", Lean.toJson pushPath),\n      (\"path\", Lean.Json.arr path.toArray)])])"),
    ("toJson storage", "toJson false", "pure (Lean.Json.mkObj [(\"push\", Lean.Json.mkObj [(\"storage\", Lean.«HERE»),"),
    ("toJson levels", "toJson (levels - 1)"),
    ("\"subi\"", "\"addi\""),
    ("operations.mapM", "operations.reverse.mapM"),
], "Impact")


frontend_suites = {}


def frontend_group(prefix, module, suite, cases):
    group(prefix, module, cases)
    for i in range(1, len(cases) + 1):
        frontend_suites[f"{prefix}{i}"] = suite


frontend_group("frontNames", "Helpers", "Helpers", [
    ("declaration.name == name", "true", "declaration.id.scope == scope && «HERE» &&"),
    ("declaration.id.scope == scope", "true"),
    ("arguments.length == declaration.parameters.length", "true", "declaration.id.scope == scope && declaration.name == name &&\n    «HERE» &&"),
    ("subtype actual target", "true"),
    ("resolveWithLimits {} program", "resolveWithLimits {} {program with scopes := program.scopes.map fun s => {s with values := []}}"),
])
frontend_group("frontState", "Frontend/Core", "Frontend", [
    ("startsWith \"sealed\" state", "_root_.Bool.false"),
    ("if isSealed", "if _root_.Bool.false"),
    ("schema.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    ("initializedNames.contains destination", "_root_.Bool.false", "| _ => throwErrorAt initializer \"unsupported constructor initializer\"\n      if «HERE» then"),
    ("entryNames.contains id.getId", "_root_.Bool.false", "| `(nlentry| entry $id:ident uses $circuit:ident where $statements:nlstatement* $returns:nlreturn* end) =>\n        if «HERE» then throwErrorAt id \"duplicate Noctium entrypoint\""),
])
frontend_group("frontTypes", "Frontend/Core", "Frontend", [
    ("env.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    ("inputInfo.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    ("m ≤ n", "_root_.Bool.true"),
])
frontend_group("frontLiteral", "Frontend/Core", "NumberLiterals", [
    ("value < Field.modulus", "_root_.Bool.true"),
])
frontend_group("frontEvents", "Frontend/Core", "GuardedSpendEvent", [
    ("EventKind.unshieldedSpend", "EventKind.unshieldedReceive"),
    ("concatenateEventFields encoded", "concatenateEventFields encoded.reverse"),
    ("(kind.fields.lookup key).isSome", "_root_.Bool.true"),
    ("(values.lookup key).isSome", "_root_.Bool.false"),
])
frontend_group("frontCalls", "Frontend/Core", "Frontend", [
    ("$address $entryPointHash", "$entryPointHash $address"),
    ("hash operation", "hash \"\""),
])
frontend_group("frontInterface", "Frontend/Core", "ContractInterfaces", [
    ("sameCallInterfaceShape expected actual", "_root_.Bool.true"),
    ("methods.any (·.operation == operationName)", "_root_.Bool.false"),
    ("argumentCount ≤ 256", "_root_.Bool.true"),
    ("resultCount ≤ maxEntrypointReturnFields", "_root_.Bool.true"),
])
frontend_group("frontTokens", "Frontend/Core", "Frontend", [
    ("mintShielded", "mintUnshielded", "let term ← `(Noctium.Effect.«HERE» $domain $amount)"),
    ("mintUnshielded", "mintShielded", "let term ← `(Noctium.Effect.«HERE» $domain $amount)"),
    ("Bool.true", "Bool.false", "(Noctium.Expr.bool «HERE»))\n      state := {state with terms := state.terms.push term}"),
    ("incUnshieldedInputs", "incUnshieldedOutputs", "let term ← `(Noctium.Effect.«HERE» $color $amount $isUnshielded)"),
    ("incUnshieldedOutputs", "incUnshieldedInputs", "let term ← `(Noctium.Effect.«HERE» $color $amount $isUnshielded)"),
    ("ClaimKind.nullifier", "ClaimKind.spend"),
    ("ClaimKind.receive", "ClaimKind.spend", "| \"receive\" => `(Noctium.Shielded«HERE»)"),
    ("ClaimKind.spend", "ClaimKind.receive"),
])
frontend_group("frontCoin", "Frontend/Core", "Coins", [
    ("$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)", "Noctium.ShieldedAction.receive «HERE» $(coin.amount) $self))\n  state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true"),
    ("$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)", "pure (state.pushEffect span guard (← `(Noctium.Effect.shielded Noctium.ShieldedAction.input\n    «HERE» $(coin.amount) $self)))"),
    ("shieldedOutputNonce", "shieldedChangeNonce", "⟨← `(Noctium.Wire.«HERE» $(coin.nonce)), coin.color, amount, .raw,"),
    ("shieldedChangeNonce", "shieldedOutputNonce"),
    ("$(coin.amount) $amount", "$amount $(coin.amount)"),
    ("$(b.amount)", "$(a.amount)"),
])


frontend_group("frontOwnership", "Frontend/Core", "CoinRefusals", [
    ("binding.owned", "_root_.Bool.true"),
    ("binding.discarded", "_root_.Bool.false", "if «HERE» then throwErrorAt name \"coin '{key}' was discarded\""),
    ("state.presentCoins.contains present", "_root_.Bool.true"),
    ("mentionsValue state.callerValues expected", "_root_.Bool.false"),
    ("first.getId == second.getId", "_root_.Bool.false"),
])
frontend_group("frontReadable", "Authoring", "Frontend", [
    ("m ≤ n", "_root_.Bool.true"),
])
frontend_group("frontOrder", "Authoring", "UIntOrder", [
    ("left.nominalUInt == right.nominalUInt", "_root_.Bool.true", "unless «HERE» do\n      throwErrorAt stx \"order comparison requires matching nominal UInt operands\""),
])
frontend_group("frontInitialize", "Frontend/Core", "Initialization", [
    ("constructorSyntax?.isSome", "_root_.Bool.false"),
    ("actual.type == input.ty", "_root_.Bool.true"),
])


frontend_group("frontSeals", "Helpers", "Initialization", [
    ("write && state.sealed", "false", "if «HERE» then fail span s!\"sealed state '{name}' cannot be written\"\n  | _ => fail span s!\"state '{name}' is not a scalar cell\""),
])
frontend_group("frontMapSeal", "Helpers", "SealedMapConstructor", [
    ("write && state.sealed", "false", "fail span s!\"ledger map '{name}' type mismatch\"\n  if «HERE» then fail span s!\"sealed state '{name}' cannot be written\""),
])
frontend_group("frontCheckpoint", "Frontend/Core", "CoinRefusals", [
    ("(state.coins.lookup name.getId.toString).any (·.beforeCheckpoint)", "_root_.Bool.false"),
    ("coin.beforeCheckpoint || coin.created", "coin.beforeCheckpoint"),
    ("names.getLast?", "(none : Option (TSyntax `ident))"),
])


frontend_group("frontRegistry", "Frontend/Core", "EnumState", [
    ("(noctiumNominalEnumTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    ("(noctiumNominalUIntTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    ("(noctiumNominalFieldTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false", "throwErrorAt name s!\"invalid fieldless enum identity '{fullName}'\"\n    if «HERE» then"),
])
frontend_group("frontImport", "Frontend/Core", "modules/ImportedModuleTypes", [
    ("(noctiumImportedModuleTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false", "throwErrorAt name s!\"duplicate nominal UInt type '{name.getId}'\"\n    if «HERE» then"),
    ("sourceTypeDeclared (← getEnv) aliasName.toString", "_root_.Bool.false"),
])
frontend_group("frontAlias", "Authoring", "EnumState", [
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false"),
    ("duplicate Noctium source type", "duplicate nominal Field type"),
])


def frontend_messages(prefix, module, cases):
    for i, (suite, message, *site) in enumerate(cases, 1):
        key = f"{prefix}{i}"
        faults[key] = fault(module, message, "invalid declaration", *site)
        frontend_suites[key] = suite


frontend_messages("frontCoreMsg", "Frontend/Core", [
    ("CoinRefusals", "unknown nominal UInt type '{name}'"),
    ("EnumState", "duplicate Noctium source type '{name.getId}'", "throwErrorAt name s!\"«HERE»\"\n    let variants := members.toList.map fun variant =>"),
    ("WidePublicBytes", "byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}"),
    ("NestedStateBounds", "unsupported Noctium type", "| _ => throwErrorAt stx \"«HERE»\""),
    ("OrdinaryAliasSerialization", "nominal Field alias '{name.getId}' is not supported here; use Native"),
    ("ContractInterfaces", "duplicate contract interface value '{label}'"),
    ("ContractInterfaces", "duplicate contract interface field"),
    ("ContractInterfaces", "contract interface fields must have unique names"),
    ("TypedCallArguments", "callCommitment {role} count does not match the callee", "throwErrorAt site \"«HERE»\"\n  ordered.mapM fun (name, _) => do"),
    ("OrdinaryNominalField", "nominal Field interface values are unsupported in callCommitment"),
    ("Frontend", "Noctium expression type mismatch; use an explicit narrowing cast"),
    ("Frontend", "Noctium expression type mismatch", "throwErrorAt stx s!\"«HERE». Expected {diagnosticType target}, found {diagnosticType found}.\\nhelp: {help}\""),
    ("NumberLiterals", "Native literal is not canonical"),
    ("NumberLiterals", "the literal {value} exceeds every UInt; use cast(Native, {value})"),
    ("BoundedScalars", "unsigned constant exceeds its type"),
    ("ScalarJoins", "mixed Field and UInt equality requires an explicit Field cast"),
    ("ScalarJoins", "mixed Field and UInt conditional arms require an explicit Field cast"),
    ("Frontend", "serialize requires a byte length from {width} through {maxByteOperationLength}"),
    ("UIntOrder", "order comparison requires UInt operands"),
    ("Frontend", "unknown Noctium value '{id.getId}'", "| none => throwErrorAt id s!\"«HERE»{spellingHint id.getId.toString (env.map Prod.fst)}\""),
    ("ForeignTransport", "curve values require explicit typed conversions", "throwErrorAt stx \"«HERE»\"\n    if target.isBytes || source.isBytes then"),
    ("ByteCastBoundary", "byte strings do not support scalar casts", "throwErrorAt stx \"«HERE»\"\n    pure (target, ← `(Noctium.Expr.cast $(← tyTerm target) $value))"),
    ("ReadableDefaults", "byte default exceeds the materialization budget", "throwErrorAt stx \"«HERE»\""),
    ("FrontendDiagnostics", "byte string length exceeds the maximum of {Noctium.maxBytesLength}", "throwErrorAt stx s!\"«HERE»\"\n    unless index.getNat < length do"),
    ("LazyBoolean", "andThen requires a Bool right operand"),
    ("ByteHashes", "sha512 requires a Bytes expression"),
    ("ByteHashes", "keccak256 requires a Bytes, Native, or Secp256k1Point expression"),
    ("SignatureChecks", "ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"),
    ("WidePublicBytes", "byte literal exceeds the materialization budget"),
    ("FixedByteSlice", "byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}"),
    ("ContractInterfaces", "contract '{contract}' does not implement interface '{interfaceName}'"),
    ("ContractInterfaces", "interface '{interfaceName}' has no entry '{entrypoint.getString}'"),
    ("ContractInterfaces", "callCommitment requires a declared callee contract"),
    ("ScalarTransientHash", "transientHashValue requires Native, Bool or UInt"),
    ("ForeignOperations", "foreignAdd requires matching curve and role"),
    ("ForeignOperations", "foreignInv does not accept point values"),
    ("TypedContractReference", "nominal UInt interface values require a typed contract reference"),
    ("EnumState", "cast an enum to UInt before arithmetic or order comparison"),
    ("NominalUInt", "nominal UInt values require an explicit cast before this operation", "| throwErrorAt stx \"«HERE»\""),
    ("UIntOrder", "order comparison requires matching nominal UInt operands"),
    ("NominalUInt", "nominal UInt equality requires matching nominal operands"),
    ("NominalUInt", "nominal UInt arithmetic requires matching nominal operands"),
    ("EnumState", "enum values must match the declared enum type. Use an explicit cast to store an ordinal"),
    ("NominalUInt", "nominal UInt values require an explicit cast and must match the target type"),
    ("OrdinaryNominalField", "nominal Field arithmetic requires matching nominal operands"),
    ("OrdinaryNominalField", "nominal Field values require an explicit cast and must match the target type"),
    ("ContractInterfaceWidth", "contract reference must match the declared interface"),
    ("AggregateState", "ledger record field count does not match its checked layout"),
    ("NestedStateBounds", "nested map path continues through a Counter value"),
    ("CoinRefusals", "List paths support at most 13 map keys", "throwErrorAt path \"«HERE»\"\n  let treeSchema ← treeStateSchema schema storage"),
    ("Frontend", "duplicate Noctium value '{id.getId}'"),
    ("CoinRefusals", "state '{decl.name}' uses a Map or Set key unsupported by the native runtime"),
    ("Frontend", "duplicate Noctium output '{id.getId}'"),
    ("SourceFormCoverage", "a `when` form needs its condition directly after `when`"),
    ("AddressOutputTypes", "{operation} cannot determine one address type for this value"),
    ("FrontendDiagnostics", "{operation} expects {expected.displayName}, got {actual.displayName}"),
    ("AddressTypeForms", "PublicAddress.{branch} requires a nominal {expected.displayName} value"),
    ("TypedPublicAddress", "PublicAddress.{branch} expects {expected.displayName}, got {actual.displayName}"),
    ("AddressOutputTypes", "claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient"),
    ("AddressOutputTypes", "claimUnshieldedCoinSpend tag must be {expectedBranch}"),
    ("EnumHistoricMerkleLeaf", "MerkleTree enum leaf type mismatch", "| throwErrorAt value \"«HERE»\""),
    ("NestedStateBounds", "nested map read must select a scalar or composite value"),
    ("NativeCellReset", "cell reset does not accept a key path", "unless sourceKeys.isEmpty do throwErrorAt path \"«HERE»\"\n    let fields ← match LedgerValueType.cellRecordFields environment type with"),
    ("NumberedMembers", "keepingNumber requires a NumberedSet"),
    ("GuardedSpendEvent", "unknown standard event"),
    ("GuardedSpendEvent", "unknown field '{key}' for event '{event.getId}'"),
    ("GuardedSpendEvent", "duplicate event field '{key}'"),
    ("GuardedSpendEvent", "missing event field '{name}'"),
    ("CoinRefusals", "'{key}' is not a Coin. A Coin comes from receiveCoin, sendCoin, mergeCoins, mintCoin or a declared Coin state"),
    ("CoinRefusals", "'{key}' was paid out. The contract does not hold it"),
    ("CoinRefusals", "coin '{key}' was discarded"),
    ("CoinRefusals", "the contract may not hold coin '{key}'. Use it inside `if {present} then`, or in a `when {present}` form"),
    ("CoinRefusals", "coin '{name.getId}' is from before the checkpoint. A call can spend a coin that it received, minted or got as change only in the same part. Send or merge it before the checkpoint, or in a later call"),
    ("CoinRefusals", "coin '{name.getId}' has no record at this checkpoint. If the rest of the call fails, the contract keeps the coin and loses its record. Store it before the checkpoint, and read it back after the checkpoint if you need it there. You can also send, merge or discard it before the checkpoint"),
    ("CoinRefusals", "coin '{name.getId}' is not used on every path. Store, send, merge or return it on each one, or write `discard {name.getId}`"),
    ("CoinRefusals", "this value already has an address type. Give it as the recipient"),
    ("AddressTypeForms", "a UserAddress cannot hold a shielded coin. Use the user's ZswapCoinPublicKey"),
    ("CoinRefusals", "a coin recipient must be a ContractAddress or a ZswapCoinPublicKey. For raw bytes use contractOrUser(isContract, bytes)"),
    ("CoinRefusals", "receiveCoin takes an OfferedCoin input or fields(nonce, color, value)", "throwErrorAt name \"«HERE»\""),
    ("CoinRefusals", "'anyColor' is also the name of a value. Rename the value"),
    ("CoinRefusals", "the caller chooses this color, so every color passes. Name a constant, a color from the state or a token of this contract, or write anyColor"),
    ("CoinRefusals", "a coin cannot be merged with itself"),
    ("CoinRefusals", "this is the contract's own address. Use mintCoin, which gives a Coin"),
    ("TypedContractReference", "use call target.method(arguments) for a typed scalar call"),
    ("TypedCallArguments", "two-argument claimContractCall requires callCommitment, optionally wrapped in disclose"),
    ("TypedContractReference", "typed contract references require the interface-based claimContractCall form"),
    ("Frontend", "missing requires a declared state map"),
    ("CoinRefusals", "'{store.storage.getId}' stores a Coin. Give the name of a coin that the contract holds"),
    ("CoinRefusals", "a member of '{storage.getId}' is a Coin. Give the name of a coin that the contract holds"),
    ("CoinRefusals", "a Coin state supports insert, write, pushFront, read, head, member, remove, popFront, reset and size tests. Read a coin under a condition inside `if`"),
    ("CoinRefusals", "unknown statement '{word.getId}'"),
    ("CoinRefusals", "'{key}' is not a Coin", "let some binding := state.coins.lookup key | throwErrorAt coin \"«HERE»\""),
    ("LedgerLoops", "finite range start exceeds its stop"),
    ("ConstructorLoops", "ledger iteration budget exceeded", "if state.iterations + count > limit then throwErrorAt statement \"«HERE»\""),
    ("ConstructorLoops", "unsupported constructor operation", "| _ => throwErrorAt source \"«HERE»\""),
    ("SourceFunctions", "ledger function argument count mismatch"),
    ("NestedNominalFieldRecordSet", "nominal Field effects require a direct scalar Cell write"),
    ("RecordListHeadMaybe", "returnMaybe payload must reference a scalar binding"),
    ("OneOwnerNestedRecordList", "nested named records require a root List or one-owner Bytes32 List"),
    ("NamedCompositeConstructor", "unknown constructor record pattern field '{key}'"),
    ("Initialization", "constructor witness result type mismatch", "throwErrorAt source \"«HERE»\"\n  unless exported.compositeInputs.isEmpty && exported.inputs.length == declaration.parameters.length do"),
    ("Initialization", "constructor witness requires matching public scalar parameters", "throwErrorAt source \"«HERE»\"\n  let compiled ← match Witness.compile program info.exportName circuitName.toString info.outputName with"),
    ("ConstructorCaller", "duplicate constructor binding '{name}'"),
    ("ConstructorMerkle", "insertField requires a Native MerkleTree leaf", "throwErrorAt id \"«HERE»\""),
    ("ConstructorBytePattern", "byte constructor patterns require a fixed Bytes parameter", "| throwErrorAt parameter \"«HERE»\""),
    ("ConstructorBytePattern", "byte constructor pattern requires exactly {length} items"),
    ("ConstructorBytePattern", "duplicate constructor parameter '{name}'"),
    ("ConstructorBytePattern", "duplicate constructor parameter or byte binding '{binding}'"),
    ("Initialization", "duplicate constructor witness binding"),
    ("OrderedConstructorCounterRead", "counter snapshot requires a plain UInt64 Cell"),
    ("Frontend", "duplicate constructor initializer for '{destination}'", "throwErrorAt initializer s!\"«HERE»\"\n      if orderedActionTerms.any fun term => (cellReads term.raw).contains destination then"),
    ("AggregateState", "ledger vector length must be between 1 and {Types.defaultLimits.maxExpandedLeaves}"),
    ("AggregateState", "ledger tuples require at least one element"),
    ("AggregateState", "root {label} length must be between 1 and {Types.defaultLimits.maxVectorLength}"),
    ("NominalUInt", "use 'entry from' to bind a structured nominal UInt circuit to its contract"),
    ("SourceFunctions", "nested ledger function calls are unsupported"),
    ("Initialization", "duplicate constructor declaration"),
    ("OneOwnerNestedRecordList", "nested record Lists below one owner require a Bytes32 key"),
    ("OneOwnerNestedRecordList", "one-owner record Lists support one nested named field"),
    ("Frontend", "duplicate Noctium state"),
    ("Frontend", "duplicate Noctium entrypoint", "| `(nlentry| entry $id:ident uses $circuit:ident where $statements:nlstatement* $returns:nlreturn* end) =>\n        if entryNames.contains id.getId then throwErrorAt id \"«HERE»\""),
    ("CoinRefusals", "a constructor cannot store a coin"),
    ("ContractInterfaces", "duplicate contract interface entry '{operationName}'"),
    ("ContractInterfaces", "contract interface ABI exceeds 256 fields"),
    ("ContractInterfaces", "'{contractName}' is not a declared Noctium contract"),
    ("ContractInterfaces", "contract '{contractName}' already implements '{interfaceName}'"),
    ("ContractInterfaces", "contract '{contractName}' has no entry '{expected.operation}' required by '{interfaceName}'"),
    ("ContractInterfaces", "entry '{expected.operation}' does not match interface '{interfaceName}'"),
    ("InterfaceEligibility", "entry '{expected.operation}' depends on a witness or private state"),
])
frontend_messages("frontAuthorMsg", "Authoring", [
    ("Frontend", "byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}", None, "Frontend/Core"),
    ("Frontend", "readable witness type narrowing needs an explicit cast"),
    ("Frontend", "readable witness expression type mismatch", "| _, _ => throwErrorAt stx \"«HERE»\""),
    ("NominalField", "nominal Field values require an explicit cast and must match the target type"),
    ("NominalUInt", "nominal UInt values require an explicit cast and must match the target type"),
    ("NominalField", "nominal Field values require an explicit cast to Native before {boundary}"),
    ("CompositeDefaults", "add codec '{name.getId}' to the circuit's using clause"),
    ("SequenceAssignment", "Payload arguments cannot erase nominal UInt fields"),
    ("NamedEnumMembers", "expected a checked fieldless enum"),
    ("ReadableDefaults", "byte default exceeds the materialization budget"),
    ("ReadableRecordConstruction", "slice requires start ≤ stop ≤ sequence length"),
    ("ReadableRecordConstruction", "expected a tuple, vector, fixed Bytes or Unit"),
    ("ReadableRecordConstruction", "vector element count does not match its declared length"),
    ("ReadableRecordConstruction", "vector element has an incompatible declared type"),
    ("Frontend", "packBytes element requires an unsigned type within UInt8", "| throwErrorAt site \"«HERE»\""),
    ("ReadableIteration", "empty map has no element type. Use a typed result context at its definition"),
    ("ReadableIteration", "empty tuple item '{parameter.surfaceName}' has multiple inferred types. Use a typed binding"),
    ("ReadableLazyConditional", "unknown readable witness value '{id.getId}'"),
    ("EitherBranchConstruction", "Either branch does not match the declared arm type"),
    ("ReadableRecordConstruction", "record spread must appear once, before named fields"),
    ("ReadableRecordConstruction", "duplicate record field '{key}'"),
    ("ReadableRecordConstruction", "unknown record field '{key}'"),
    ("ReadableRecordConstruction", "record spread requires the same nominal Payload type"),
    ("PublicAddressValue", "record field '{key}' has the wrong Payload type"),
    ("ReadableRecordConstruction", "missing record field '{key}'"),
    ("NamedEnumMembers", "enum casts require a Native or UInt value", "throwErrorAt stx \"«HERE»\"\n        pure (.project source.term .enumTag)"),
    ("ByteCastBoundary", "byte strings do not support scalar casts"),
    ("UIntOrder", "order comparison requires UInt operands"),
    ("UIntOrder", "order comparison requires matching nominal UInt operands"),
    ("MixedSequenceJoin", "eq aggregate operands must have compatible checked types", "throwErrorAt stx \"«HERE»\"\n      modify fun state => {state with requiresOutputViews := _root_.Bool.true}"),
    ("ReadableLazyConditional", "short-circuit operands require Bool"),
    ("NominalField", "conditional branches require the same nominal Field type"),
    ("MixedSequenceJoin", "conditional branches require the same nominal UInt fields", "throwErrorAt stx \"«HERE»\"\n    match yesValue.type, noValue.type with"),
    ("Frontend", "mixed Field and UInt conditional arms require an explicit Field cast"),
    ("MixedSequenceJoin", "conditional branches require a common type"),
    ("Frontend", "byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}", "throwErrorAt stx s!\"«HERE»\"\n    let bytes := literal.getString.toUTF8.data.toList.map UInt8.toNat"),
    ("Frontend", "byte literal exceeds the materialization budget"),
    ("Frontend", "transientHashValue requires Native, Bool or UInt"),
    ("Frontend", "toBytes requires Native or UInt"),
    ("TypedTokenAddress", "encode requires the payload type of codec '{name.getId}'"),
    ("NamedEnumMembers", "unknown enum member '{variantName.getId}'"),
    ("SourceFunctions", "nominal UInt helper arguments require the declared alias or an explicit cast"),
    ("ReadableLinkedHelpers", "nominal Field helper arguments require the declared alias or an explicit cast"),
    ("CompositeWitnessArguments", "witness callback aggregate argument must use the declared Payload codec", "| throwErrorAt argument \"«HERE»\""),
    ("ReadableUnitBindings", "witness callback argument type mismatch"),
    ("FrontendDiagnostics", "{operation.operationName} argument count mismatch", "| .error message => throwErrorAt stx message\n    unless arguments.length == expected.length do\n      throwErrorAt stx s!\"«HERE»\""),
    ("FrontendDiagnostics", "{operation.operationName} argument type mismatch", "throwErrorAt stx s!\"«HERE»\"\n    let term := Noctium.Helpers.Term.bytes operation (values.map (·.term))"),
    ("Frontend", "ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"),
    ("NominalField", "nominal Field arithmetic requires matching nominal operands", "throwErrorAt stx \"«HERE»\"\n      let some nominalField := left.nominalField"),
    ("NominalUInt", "nominal UInt arithmetic requires matching nominal operands", "throwErrorAt stx \"«HERE»\"\n      let some nominalUInt := left.nominalUInt"),
    ("PrivateStateMixed", "add codec '{privateToUserName codec}' to the circuit's using clause"),
    ("ReadableBindPatterns", "duplicate readable witness value '{name}'"),
    ("Frontend", "positional pattern requires {length} positions"),
    ("Frontend", "positional pattern requires a tuple, vector or fixed bytes"),
    ("ReadableBindPatterns", "positional pattern requires {types.length} positions"),
    ("ReadableBindPatterns", "duplicate record pattern field '{key}'"),
    ("SequenceAssignment", "assignment requires a compatible Payload type"),
    ("PrivateStateMixed", "private stage value does not match its declared Payload type"),
    ("Frontend", "duplicate readable witness value '{valueName}'"),
    ("TypedWitnessResultCodec", "witness result '{signature.name}' requires codec '{required.codec}' in this circuit's using clause"),
    ("TypedWitnessResultCodec", "witness result '{signature.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"),
    ("CompositeWitnessArguments", "witness parameter '{signature.name}.{parameter.name}' requires codec '{required.codec}' in this circuit's using clause"),
    ("FrontendDiagnostics", "witness parameter '{signature.name}.{parameter.name}' codec payload identity mismatch"),
    ("CompositeWitnessArguments", "witness parameter '{signature.name}.{parameter.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"),
    ("SourceFunctions", "function inputs and result belong in the signature"),
    ("ReadableIteration", "cannot infer the type of empty tuple item '{surfaceName}'. Use a typed binding or loop annotation"),
    ("ReadableRecordConstruction", "packBytes element requires an unsigned type within UInt8", "throwErrorAt site \"«HERE»\"\n    pure (1, .bytes (.encode (.uint maximum) 1) [item.term])"),
    ("CompositeWitnessArguments", "witness callback aggregate argument must use the declared Payload codec", "throwErrorAt argument \"«HERE»\"\n          pure value"),
])
frontend_messages("frontHelperMsg", "Helpers", [
    ("Helpers", "requested {name} exceeds hard policy"),
    ("ReadableBindPatterns", "unknown aggregate struct field '{name}'"),
    ("Helpers", "ambiguous helper overload '{name}'"),
    ("Helpers", "no compatible helper overload '{name}'", "return s!\"«HERE»\""),
    ("Helpers", "no compatible helper overload '{name}' for ({supplied}); declared candidates: {declared}"),
    ("Helpers", "helper lexical scope cycle", "| 0, _, _ => fail span \"«HERE»\""),
    ("Helpers", "helper '{name}' is hidden by a value binding", "if group.values.contains name then fail span s!\"«HERE»\""),
    ("Initialization", "sealed state '{name}' cannot be written", "if write && state.sealed then fail span s!\"«HERE»\"\n  | _ => fail span s!\"state '{name}' is not a scalar cell\""),
    ("CoinRefusals", "state '{name}' is not a scalar cell"),
    ("CoinRefusals", "ledger map '{name}' type mismatch"),
    ("SealedMapConstructor", "sealed state '{name}' cannot be written", "fail span s!\"ledger map '{name}' type mismatch\"\n  if write && state.sealed then fail span s!\"«HERE»\""),
    ("Helpers", "helper return type mismatch"),
    ("Helpers", "helper fall-through returns unit, incompatible with declared result"),
    ("Helpers", "declared-pure helper '{declaration.name}' has transitive effects", "if impureCallers.contains declaration.id then\n      fail declaration.span s!\"«HERE»\""),
    ("Helpers", "reachable recursive helper call cycle"),
    ("Helpers", "duplicate helper declaration identity"),
    ("Helpers", "duplicate monomorphic helper entrypoint name"),
    ("Helpers", "helper entrypoint input signature mismatch", "fail entry.span \"«HERE»\"\n    unless scalarInputs.isEmpty && aggregateInputs.isEmpty do"),
    ("Helpers", "native helper capability unavailable: {repr effect}"),
])


frontend_messages("frontOpeningMsg", "Frontend/Core", [
    ("disclosure/fresh-opening", "assumeFreshOpening requires a persistent or transient FAB commitment"),
    ("disclosure/fresh-opening", "fresh opening requires a direct private input", "| throwErrorAt opening \"«HERE»\""),
    ("disclosure/fresh-opening", "fresh opening requires a direct private input", "throwErrorAt opening \"«HERE»\"\n  -- Avoid implicit UInt-to-Native widening of a low-entropy opening."),
    ("disclosure/fresh-opening", "fresh opening requires the exact opening type without coercion"),
    ("disclosure/fresh-opening", "fresh opening must have a single use in the circuit"),
    ("disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs", "| throwErrorAt payload \"«HERE»\""),
    ("disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs", "throwErrorAt payload \"«HERE»\"\n  withRef value `(nlexpr| disclose($commitment))"),
])
frontend_messages("frontTypeMsg", "Frontend/Core", [
    ("EnumState", "duplicate Noctium source type '{name.getId}'", "throwErrorAt name s!\"«HERE»\"\n    let maximum ← match ScalarPolicy.sized bits.getNat with"),
    ("modules/ImportedModuleTypes", "duplicate imported type name '{aliasName}'"),
])


frontend_messages("frontStateMsg", "Frontend/Core", [
    ("EnumHistoricMerkleLeaf", "MerkleTree enum leaf type mismatch", "throwErrorAt value \"«HERE»\"\n      pure [(enumeration.valueType,"),
    ("NativeCellReset", "cell reset does not accept a key path", "unless sourceKeys.isEmpty do throwErrorAt path \"«HERE»\"\n    let type ← tyTerm ty"),
])


frontend_messages("frontDirectMsg", "Helpers", [
    ("StaticAssertionRanges", "helper resource limit exceeded: {kind}"),
    ("FiniteRangeWitness", "return cannot escape a finite range body"),
    ("FiniteRangeWitness", "unknown helper value '{name}'"),
    ("StructuredTypedCells", "ledger cell '{name}' type mismatch"),
    ("HelperLoweringPure", "duplicate helper value '{name}'"),
    ("StaticAssertionRanges", "native helper capability unavailable: witness-dependent guarded control (CF-02)"),
    ("HostedLedgerWitness", "native ledger helper capability unavailable: {repr effect}"),
    ("Initialization", "constructor helper must return Unit"),
    ("Helpers", "helper assertion failed", "unless condition.number == 1 do liftM (fail declaration.span \"«HERE»\")"),
    ("StaticAssertionRanges", "helper assertion failed", "liftM (fail declaration.span \"«HERE»\")\n          | _ => liftM (fail declaration.span \"unprepared finite range reached helper trace\")"),
])
frontend_messages("frontConstructorMsg", "Frontend/Core", [
    ("OrderedConstructorCounterRead", "counter snapshot requires a UInt64 Cell"),
    ("SealedRootSetConstructor", "constructor collection action limit exceeded", "throwErrorAt initializer \"«HERE»\"\n      let destination := stateName.getId.toString\n      match schema.find? (·.1 == destination) with\n      | some (_, .tree (.set keyTy)) => do"),
])


def mutate(module, old, new, context=None):
    source = Path(f"Noctium/{module}.lean").read_text()
    before, marker, after = ("«HERE»" if context is None else context).partition("«HERE»")
    if not marker or "«HERE»" in after or not old:
        raise ValueError(f"{module}: invalid mutation context {context!r}")
    target = before + old + after
    start = source.find(target)
    if start < 0:
        raise ValueError(f"{module}: missing mutation target {target!r}")
    if source.find(target, start + 1) >= 0:
        raise ValueError(f"{module}: ambiguous mutation target {target!r}")
    offset = start + len(before)
    line = source.count("\n", 0, offset) + 1
    return line, source[:offset] + new + source[offset + len(old):]


MIN_FREE_GIB = 60
OVERLAY = runpy.run_path(str(Path(__file__).with_name("lean_mutation_overlay.py")))


def lean(*args, cwd=None):
    if shutil.disk_usage(".").free < MIN_FREE_GIB * 2**30:
        raise RuntimeError(f"less than {MIN_FREE_GIB} GiB free")
    return subprocess.run(["lean", *args], capture_output=True, text=True, timeout=180, cwd=cwd)


def build_dependencies(tests, base):
    missing = {module: needed for module, needed in OVERLAY["library"](tests).items()
               if not (base / module.with_suffix(".olean")).exists()}

    def compile_module(module):
        target = base / module.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        return lean("-o", target, module.with_suffix(".lean"))

    needing = {module: [found for found in needed if found in missing]
               for module, needed in missing.items()}
    for module, result in OVERLAY["rebuild"](needing, compile_module).items():
        raise RuntimeError(f"{module}\n{result.stdout + result.stderr}")


def load_checks(path):
    checks = {}
    for row in path.read_text().splitlines():
        key, anchor, reason = row.split("\t")
        if not anchor or not reason or key in checks:
            raise ValueError(f"invalid detector: {row}")
        checks[key] = (anchor, reason.replace(r"\n", "\n"))
    if checks.keys() != faults.keys():
        raise ValueError(f"missing or extra detectors: {checks.keys() ^ faults.keys()}")
    return checks


checks = load_checks(Path(__file__).with_name("lean-mutations.tsv"))


def load_secondary(path):
    secondary = {key: {} for key in faults}
    for row in path.read_text().splitlines():
        keys, anchor, reason = row.split("\t")
        for key in keys.split(","):
            if not anchor or not reason or anchor == checks[key][0] or anchor in secondary[key]:
                raise ValueError(f"invalid secondary detector: {row}")
            secondary[key][anchor] = reason.replace(r"\n", "\n")
    return secondary


secondary = load_secondary(Path(__file__).with_name("lean-mutation-secondary.tsv"))


def load_library(path):
    library = {}
    for row in path.read_text().splitlines():
        key, module, anchor, step, message = row.split("\t")
        found, errors = library.setdefault(key, (Path(module), []))
        if key not in faults or found != Path(module) or not step or not message or not re.match(
                r"(?:private )?theorem \S+$", anchor):
            raise ValueError(f"invalid library detector: {row}")
        errors.append((anchor, step, message.replace(r"\n", "\n")))
    return library


library = load_library(Path(__file__).with_name("lean-mutation-library.tsv"))
proof_checks = {
    "order3": ("theorem entrypoint_effects", "Tactic `rfl` failed: The left-hand side Step.ByteTotal.entrypoint.effects is not definitionally equal"),
}
PROOF = "ByteTotalMigration"
EXECUTABLES = {"Field", "Zkir", "ImpactVmGroups", "Impact"}
MISMATCH = "❌️ Docstring on `#guard_msgs` does not match generated message:"


def location(source, anchor):
    pattern = "^" + re.escape(anchor).replace(r"\ ", r"\s+") + r"(?=\s|$)"
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        raise ValueError(f"expected one check named {anchor!r}, found {len(matches)}")
    return source.count("\n", 0, matches[0].start()) + 1


def diagnostics(result, path):
    errors = []
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] == "error":
            if message["fileName"] != path:
                raise RuntimeError(line)
            data = re.sub(rf"(?m)^(error: )?(?:{re.escape(path)}:\d+:\d+|:1:1): ", r"\1", message["data"].strip())
            data = re.sub(rf"{re.escape(path)}:\d+:\d+", path, data)
            errors.append((message["pos"]["line"], data))
    return errors


def classify(result, path, source, expected, permitted=None):
    output = result.stdout + result.stderr
    if not result.returncode:
        if path.endswith("/Field.lean") and "canonical Native encoding checks passed" not in output:
            raise RuntimeError(output)
        return "pass"
    if result.returncode != 1 or expected is None:
        raise RuntimeError(output)
    anchor, reason = expected
    line = location(source, anchor)
    errors = diagnostics(result, path)
    if result.stderr or not errors:
        if not errors and anchor == "def main" and result.stderr.strip() == "uncaught exception: " + reason:
            return reason
        raise RuntimeError(output)
    lines = source.splitlines()
    found = False
    allowed = {line: reason}
    for site, text in (permitted or {}).items():
        number = location(source, site)
        if number in allowed:
            raise ValueError(f"duplicate detector at {path}:{number}")
        allowed[number] = text
    reported = Counter()
    actual_errors = Counter()
    for number, message in errors:
        command = lines[number - 1]
        if anchor.startswith("theorem "):
            owner = next((text for text in reversed(lines[:number]) if text and not text[0].isspace()), "")
            if not owner.startswith(anchor + " ") or not " ".join(message.split()).startswith(reason):
                raise RuntimeError(output)
            found = True
            continue
        if (command.startswith("#guard ") and message.startswith("Expression\n")
                and message.endswith("\ndid not evaluate to `true`")):
            actual = "false"
        elif command.startswith("#guard_msgs") and message.startswith(MISMATCH):
            actual = message.removeprefix(MISMATCH).strip() or "accepted"
            if actual.startswith("error: "):
                reported[actual.removeprefix("error: ")] += 1
        else:
            actual_errors[message] += 1
            continue
        if allowed.pop(number, None) != actual:
            raise RuntimeError(f"unexpected failure at {path}:{number}: {actual}\n{output}")
        if number == line:
            found = True
    if reported != actual_errors:
        raise RuntimeError(output)
    if not found:
        raise RuntimeError(f"{path}: expected {anchor} ({reason})\n{output}")
    return f"{path}:{line} {anchor} ({reason})".replace("\n", " ").replace("|", "∣")


def check(test, directory="tests", expected=None, permitted=None):
    path = f"{directory}/{test}.lean"
    args = ["--json", "-Dguard_msgs.diff=false"]
    if test in EXECUTABLES:
        args.append("--run")
    source = Path(path).read_text()
    if directory not in ("tests", "proofs") and test in frontend_suites.values():
        with tempfile.TemporaryDirectory(dir="build/experiments") as root:
            (Path(root) / "tests").symlink_to(Path(directory).resolve())
            path = f"tests/{test}.lean"
            result = lean(*args, path, cwd=root)
    else:
        result = lean(*args, path)
    return classify(result, path, source, expected, permitted)


def require_proof(proof, stage):
    result = check(proof, "proofs")
    print(stage, proof, result, flush=True)
    if result != "pass":
        raise RuntimeError(result)


def caught(key, detector, evidence):
    if detector in ("pass", "-"):
        return False
    return key not in proof_checks or evidence not in ("pass", "-")


def library_stop(key, failures):
    if not failures:
        raise RuntimeError(f"{library[key][0]} accepts the fault")
    recorded, expected = library.get(key, (None, []))
    output = "\n".join(f"{module} stops the fault\n{result.stdout + result.stderr}"
                       for module, result in failures.items())
    if [*failures] != [recorded]:
        raise RuntimeError(output)
    result = failures[recorded]
    if result.returncode != 1 or result.stderr:
        raise RuntimeError(output)
    path = str(recorded.with_suffix(".lean"))
    lines = Path(path).read_text().splitlines()
    actual = []
    for number, message in diagnostics(result, path):
        owner = next((text for text in reversed(lines[:number]) if text and not text[0].isspace()), "")
        anchor = re.match(r"(?:private )?theorem \S+|", owner)[0]
        actual.append((anchor, lines[number - 1].strip(), re.sub(r"\?m\.\d+", "?m", message)))
    if Counter(actual) != Counter(expected):
        raise RuntimeError(output)
    anchor, _, message = expected[0]
    return f"{path} {anchor} ({message.splitlines()[0]})".replace("|", "∣")


def run(base, selected, work, original, fresh):
    os.environ["LEAN_PATH"] = str(base)
    suite_for = suites | frontend_suites
    tests = sorted({suite_for[key] for key in selected})
    proof = PROOF
    compare_order = proof_checks.keys() & set(selected)
    if fresh:
        needed = [Path(f"tests/{test}.lean") for test in tests]
        build_dependencies([*needed, Path(f"proofs/{proof}.lean")] if compare_order else needed, base)
    if compare_order:
        require_proof(proof, "control")
    for test in tests:
        if original and check(test, original) != "pass":
            raise RuntimeError(f"original {test} failed")
        result = check(test)
        print("control", test, result, flush=True)
        if result != "pass":
            raise RuntimeError(result)
    print("fault | module:line | change | original | detector | proof", flush=True)
    missed = []
    for key in selected:
        module, old, new, context = faults[key]
        line, mutated = mutate(module, old, new, context)
        with tempfile.TemporaryDirectory(dir=work) as directory:
            root = Path(directory).resolve()
            changed = Path("Noctium", module)
            suite = suite_for[key]
            tests_of_fault = [Path(f"tests/{suite}.lean")]
            if original:
                tests_of_fault.append(Path(original, f"{suite}.lean"))
            if key in compare_order:
                tests_of_fault.append(Path(f"proofs/{proof}.lean"))
            needing = OVERLAY["between"](changed, tests_of_fault)
            OVERLAY["overlay"](base, root, {changed, *needing})
            source = root / changed.with_suffix(".lean")
            source.write_text(mutated)
            result = lean("-R", root, "-o", root / changed.with_suffix(".olean"), source)
            if result.returncode:
                print(key, "invalid", result.stdout + result.stderr, flush=True)
                missed.append(key)
                continue
            os.environ["LEAN_PATH"] = os.pathsep.join([str(root), str(base)])
            failed = OVERLAY["rebuild"](needing, lambda needed: lean(
                "--json", "-o", root / needed.with_suffix(".olean"), needed.with_suffix(".lean")))
            change = f"{old!r} -> {new!r}".replace("|", "∣")
            if failed or key in library:
                os.environ["LEAN_PATH"] = str(base)
                try:
                    detector = library_stop(key, failed)
                except (ValueError, RuntimeError) as error:
                    print(key, "unexpected library result", error, flush=True)
                    missed.append(key)
                    continue
                print(f"{key} | {module}:{line} | {change} | - | {detector} | -", flush=True)
                continue
            try:
                before = check(suite, original, checks[key], secondary[key]) if original else "-"
                detector = check(suite, expected=checks[key], permitted=secondary[key])
                evidence = check(proof, "proofs", proof_checks[key]) if key in compare_order else "-"
            except (ValueError, RuntimeError) as error:
                print(key, "unexpected failure", error, flush=True)
                missed.append(key)
                break
            finally:
                os.environ["LEAN_PATH"] = str(base)
            print(f"{key} | {module}:{line} | {change} | {before} | {detector} | {evidence}", flush=True)
            if not caught(key, detector, evidence):
                missed.append(key)
    for test in tests:
        result = check(test)
        print("restored", test, result, flush=True)
        if result != "pass":
            raise RuntimeError(result)
    if compare_order:
        require_proof(proof, "restored")
    if missed:
        raise SystemExit("Uncaught or invalid: " + " ".join(missed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Run from the repository root via heavy.py, one named compiler fault at a time")
    parser.add_argument("--original", help="compare unmodified tests with identical suite layout, assignments and check names")
    parser.add_argument("--field-smoke", action="store_true", help="run only field1 in isolation with a 1 GiB reserve")
    parser.add_argument("--lib", help="matching compiled dependencies, default build from source in isolation")
    parser.add_argument("names", nargs="*", help="fault names or groups, default all")
    args = parser.parse_args()
    if args.field_smoke:
        if args.names or args.lib or args.original:
            parser.error("--field-smoke runs alone")
        args.names = ["field1"]
        MIN_FREE_GIB = 1
    selected = []
    for name in args.names:
        matches = [key for key in faults if key == name or key.rstrip("0123456789") == name]
        if not matches:
            parser.error(name)
        selected.extend(matches)
    for key in selected or faults:
        try:
            mutate(*faults[key])
        except ValueError as error:
            parser.error(f"{key}: {error}")
    work = Path("build/experiments")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as cache:
        base = Path(args.lib or cache).resolve()
        run(base, selected or list(faults), work, args.original, not args.lib)
