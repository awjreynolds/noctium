import argparse
import json
import os
import runpy
import tempfile
from pathlib import Path

import frontend_message_cases
import helper_mutations
import impact_mutation_cases
import zkir_mutation_cases
import lean_answer
import lean_mutation_parts as parts
from lean_mutation_result import classify, library_stop, load_checks, load_library, load_secondary, load_silent


class Catalogue(dict):
    """The faults by name. A name that exists already is refused, because the first fault would be lost."""

    def __setitem__(self, key, value):
        if key in self:
            raise ValueError(f"two planted faults have the name {key}")
        super().__setitem__(key, value)


faults = Catalogue()
suites = {}


def fault(module, old, new, context=None, source=None):
    return source or module, old, new, context


def group(prefix, module, cases, suite=None):
    for i, case in enumerate(cases, 1):
        key = f"{prefix}{i}"
        faults[key] = fault(module, *case)
        suites[key] = suite or ("MigrationDeclaration" if module == "Migration" else module)


def divided(parts):
    """Name the part of a divided module that holds each case."""
    return [(old, new, context, part) for part, cases in parts
            for old, new, context in ((*case, None)[:3] for case in cases)]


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
for prefix, (suite, module, cases) in impact_mutation_cases.CASES.items():
    group(prefix, module, cases, suite)
group("zkops", "Backend/Zkir", divided(zkir_mutation_cases.OPERATIONS), "Zkir")
group("zkbytes", "Backend/Zkir", divided(zkir_mutation_cases.BYTES), "Zkir")


frontend_suites = {}


def frontend_group(prefix, module, suite, cases):
    group(prefix, module, cases)
    for i in range(1, len(cases) + 1):
        frontend_suites[f"{prefix}{i}"] = suite


frontend_group("frontState", "Frontend/Core", "Frontend", [
    ("startsWith \"sealed\" state", "_root_.Bool.false", None, "Frontend/Core/StateDeclarations"),
    ("if isSealed", "if _root_.Bool.false", None, "Frontend/Core/LongList"),
    ("schema.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false", None, "Frontend/Core/StateDeclarations"),
    ("initializedNames.contains destination", "_root_.Bool.false", "| _ => throwErrorAt initializer \"unsupported constructor initializer\"\n      if «HERE» then", "Frontend/Core/Constructor"),
    ("entryNames", "[]", "      | `(nlentry| entry $id:ident uses $circuit:ident where $statements:nlstatement* $returns:nlreturn* end) =>\n        checkEntryName «HERE» id", "Frontend/Core/Contract"),
])
frontend_group("frontTypes", "Frontend/Core", "Frontend", [
    ("env.any (fun p => p.1 == id.getId.toString || p.1.startsWith (id.getId.toString ++ \".\"))", "_root_.Bool.false", None, "Frontend/Core/Circuits"),
    ("inputInfo.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false", None, "Frontend/Core/Circuits"),
    ("m ≤ n", "_root_.Bool.true", None, "Frontend/Core/Expression/Shared"),
])
frontend_group("frontLiteral", "Frontend/Core", "NumberLiterals", [
    ("value < Field.modulus", "_root_.Bool.true", None, "Frontend/Core/Expression/Shared"),
])
frontend_group("frontEvents", "Frontend/Core", "GuardedSpendEvent", [
    ("EventKind.unshieldedSpend", "EventKind.unshieldedReceive", None, "Frontend/Core/Events"),
    ("concatenateEventFields encoded", "concatenateEventFields encoded.reverse", None, "Frontend/Core/Events"),
    ("(kind.fields.lookup key).isSome", "_root_.Bool.true", None, "Frontend/Core/Events"),
    ("(values.lookup key).isSome", "_root_.Bool.false", None, "Frontend/Core/Events"),
])
frontend_group("frontTokens", "Frontend/Core", "Frontend", [
    ("mintShielded", "mintUnshielded", "let term ← `(Noctium.Effect.«HERE» $domain $amount)", "Frontend/Core/Effects"),
    ("mintUnshielded", "mintShielded", "let term ← `(Noctium.Effect.«HERE» $domain $amount)", "Frontend/Core/Effects"),
    ("Bool.true", "Bool.false", "(Noctium.Expr.bool «HERE»))\n      state := {state with terms := state.terms.push term}", "Frontend/Core/Effects"),
    ("incUnshieldedInputs", "incUnshieldedOutputs", "let term ← `(Noctium.Effect.«HERE» $color $amount $isUnshielded)", "Frontend/Core/Effects"),
    ("incUnshieldedOutputs", "incUnshieldedInputs", "let term ← `(Noctium.Effect.«HERE» $color $amount $isUnshielded)", "Frontend/Core/Effects"),
    ("ClaimKind.nullifier", "ClaimKind.spend", None, "Frontend/Core/Effects"),
    ("ClaimKind.receive", "ClaimKind.spend", "| \"receive\" => `(Noctium.Shielded«HERE»)", "Frontend/Core/Effects"),
    ("ClaimKind.spend", "ClaimKind.receive", None, "Frontend/Core/Effects"),
])
frontend_group("frontCoin", "Frontend/Core", "Coins", [
    ("$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)", "Noctium.ShieldedAction.receive «HERE» $(coin.amount) $self))\n  state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true", "Frontend/Core/Coins"),
    ("$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)", "pure (state.pushEffect span guard (← `(Noctium.Effect.shielded Noctium.ShieldedAction.input\n    «HERE» $(coin.amount) $self)))", "Frontend/Core/Coins"),
    ("shieldedOutputNonce", "shieldedChangeNonce", "⟨← `(Noctium.Wire.«HERE» $(coin.nonce)), coin.color, amount, .raw,", "Frontend/Core/Coins"),
    ("shieldedChangeNonce", "shieldedOutputNonce", None, "Frontend/Core/Coins"),
    ("$(coin.amount) $amount", "$amount $(coin.amount)", None, "Frontend/Core/Coins"),
    ("$(b.amount)", "$(a.amount)", None, "Frontend/Core/Coins"),
])


frontend_group("frontOwnership", "Frontend/Core", "CoinRefusals", [
    ("binding.owned", "_root_.Bool.true", None, "Frontend/Core/Coins"),
    ("binding.discarded", "_root_.Bool.false", "if «HERE» then throwErrorAt name \"coin '{key}' was discarded\"", "Frontend/Core/Coins"),
    ("state.presentCoins.contains present", "_root_.Bool.true", None, "Frontend/Core/Coins"),
    ("mentionsValue state.callerValues expected", "_root_.Bool.false", None, "Frontend/Core/Coins"),
    ("first.getId == second.getId", "_root_.Bool.false", None, "Frontend/Core/Coins"),
])
frontend_group("frontReadable", "Authoring", "Frontend", [
    ("m ≤ n", "_root_.Bool.true", None, "Authoring/Expression/Shared"),
])
frontend_group("frontOrder", "Authoring", "UIntOrder", [
    ("right.nominalUInt", "left.nominalUInt", "requireMatchingUInt site left.nominalUInt «HERE»\n    \"order comparison requires matching nominal UInt operands\"", "Authoring/Expression/Number"),
])
frontend_group("frontInitialize", "Frontend/Core", "Initialization", [
    ("constructorSyntax?.isSome", "_root_.Bool.false", None, "Frontend/Core/StateDeclarations"),
    ("actual.type == input.ty", "_root_.Bool.true", None, "Frontend/Core/ConstructorInputs"),
])


frontend_group("frontCheckpoint", "Frontend/Core", "CoinRefusals", [
    ("(state.coins.lookup name.getId.toString).any (·.beforeCheckpoint)", "_root_.Bool.false", None, "Frontend/Core/Coins"),
    ("coin.beforeCheckpoint || coin.created", "coin.beforeCheckpoint", None, "Frontend/Core/Coins"),
    ("names.getLast?", "(none : Option (TSyntax `ident))", None, "Frontend/Core/Coins"),
])


frontend_group("frontRegistry", "Frontend/Core", "EnumState", [
    ("(noctiumNominalEnumTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false", None, "Frontend/Core/Expressions"),
    ("(noctiumNominalUIntTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false", None, "Frontend/Core/Expressions"),
    ("(noctiumNominalFieldTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false", None, "Frontend/Core/Expressions"),
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false", "throwErrorAt name s!\"invalid fieldless enum identity '{fullName}'\"\n    if «HERE» then", "Frontend/Core/Expressions"),
])
frontend_group("frontImport", "Frontend/Core", "modules/ImportedModuleTypes", [
    ("(noctiumImportedModuleTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false", None, "Frontend/Core/Expressions"),
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false", "throwErrorAt name s!\"duplicate nominal UInt type '{name.getId}'\"\n    if «HERE» then", "Frontend/Core/Expressions"),
    ("sourceTypeDeclared (← getEnv) aliasName.toString", "_root_.Bool.false", None, "Frontend/Core/ModuleCommands"),
])
frontend_group("frontAlias", "Authoring", "EnumState", [
    ("sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false"),
    ("duplicate Noctium source type", "duplicate nominal Field type"),
])


def frontend_messages(prefix, module, cases):
    for i, (suite, message, *site) in enumerate(cases, 1):
        key = f"{prefix}{i}"
        change = message if isinstance(message, tuple) else (message, "invalid declaration")
        faults[key] = fault(module, *change, *site)
        frontend_suites[key] = suite


frontend_messages("frontCoreMsg", "Frontend/Core", frontend_message_cases.CORE)
frontend_messages("frontAuthorMsg", "Authoring", frontend_message_cases.AUTHORING)


frontend_messages("frontOpeningMsg", "Frontend/Core", [
    ("disclosure/fresh-opening", "assumeFreshOpening requires a persistent or transient FAB commitment", None, "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh opening requires a direct private input", "| throwErrorAt opening \"«HERE»\"", "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh opening requires a direct private input", "throwErrorAt opening \"«HERE»\"\n  -- Avoid implicit UInt-to-Native widening of a low-entropy opening.", "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh opening requires the exact opening type without coercion", None, "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh opening must have a single use in the circuit", None, "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs", "| throwErrorAt payload \"«HERE»\"", "Frontend/Core/Circuits"),
    ("disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs", "throwErrorAt payload \"«HERE»\"\n  withRef value `(nlexpr| disclose($(commitment.source)))", "Frontend/Core/Circuits"),
])
frontend_messages("frontTypeMsg", "Frontend/Core", [
    ("EnumState", "duplicate Noctium source type '{name.getId}'", "throwErrorAt name s!\"«HERE»\"\n    let maximum ← match ScalarPolicy.sized bits.getNat with", "Frontend/Core/Expressions"),
    ("modules/ImportedModuleTypes", "duplicate imported type name '{aliasName}'", None, "Frontend/Core/ModuleCommands"),
])


frontend_messages("frontStateMsg", "Frontend/Core", [
    ("EnumHistoricMerkleLeaf", "MerkleTree enum leaf type mismatch", "throwErrorAt value \"«HERE»\"\n      pure [(enumeration.valueType,", "Frontend/Core/MerkleLeaves"),
    ("NativeCellReset", "cell reset does not accept a key path", "unless sourceKeys.isEmpty do throwErrorAt path \"«HERE»\"\n    let type ← tyTerm ty", "Frontend/Core/Operations"),
])


frontend_messages("frontConstructorMsg", "Frontend/Core", [
    ("OrderedConstructorCounterRead", "counter snapshot requires a UInt64 Cell", None, "Frontend/Core/Constructor"),
    ("SealedRootSetConstructor", "constructor collection action limit exceeded", "throwErrorAt initializer \"«HERE»\"\n      let destination := stateName.getId.toString\n      match schema.find? (·.1 == destination) with\n      | some (_, .tree (.set keyTy)) => do", "Frontend/Core/Constructor"),
])
for entry in json.loads(Path(__file__).with_name("lean-call-mutations.json").read_text()):
    if "messages" in entry:
        frontend_messages(entry["prefix"], entry["module"], entry["messages"])
    else:
        frontend_group(entry["prefix"], entry["module"], entry["suite"], entry["changes"])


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
    return lean_answer.lean(*args, cwd=cwd, free_gib=MIN_FREE_GIB)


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


for key, suite, module, old, new, *site in helper_mutations.CASES:
    faults[key] = fault(module, old, "invalid declaration" if new is None else new, *site)
    frontend_suites[key] = suite


checks = load_checks(Path(__file__).with_name("lean-mutations.tsv"), faults)


secondary = load_secondary(Path(__file__).with_name("lean-mutation-secondary.tsv"), faults, checks)


library = load_library(Path(__file__).with_name("lean-mutation-library.tsv"), faults)
silent = load_silent(Path(__file__).with_name("lean-mutation-silent.tsv"), faults)
proof_checks = {
    "order3": ("theorem entrypoint_effects", "Tactic `rfl` failed: The left-hand side Step.ByteTotal.entrypoint.effects is not definitionally equal"),
}
PROOF = "ByteTotalMigration"
HEADER = "fault | module:line | change | original | detector | proof"
EXECUTABLES = {"Field", "Zkir", "ImpactVmGroups", "Impact"}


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
    if key in silent:
        return detector == "pass"
    if detector in ("pass", "-"):
        return False
    return key not in proof_checks or evidence not in ("pass", "-")


def answer_of(key, base, work, original):
    """Plant one fault in a copy of the library. Return whether its own check stops it, and the row that says so."""
    module, old, new, context = faults[key]
    suite = (suites | frontend_suites)[key]
    line, mutated = mutate(module, old, new, context)
    change = f"{old!r} -> {new!r}".replace("|", "∣")
    with tempfile.TemporaryDirectory(dir=work) as directory:
        root = Path(directory).resolve()
        changed = Path("Noctium", module)
        tests_of_fault = [Path(f"tests/{suite}.lean")]
        if original:
            tests_of_fault.append(Path(original, f"{suite}.lean"))
        if key in proof_checks:
            tests_of_fault.append(Path(f"proofs/{PROOF}.lean"))
        needing = OVERLAY["between"](changed, tests_of_fault)
        OVERLAY["overlay"](base, root, {changed, *needing})
        source = root / changed.with_suffix(".lean")
        source.write_text(mutated)
        result = lean("-R", root, "-o", root / changed.with_suffix(".olean"), source)
        if result.returncode:
            return False, f"{key} invalid {result.stdout + result.stderr}".replace(str(root), "COPY")
        os.environ["LEAN_PATH"] = os.pathsep.join([str(root), str(base)])
        try:
            failed = OVERLAY["rebuild"](needing, lambda needed: lean(
                "--json", "-o", root / needed.with_suffix(".olean"), needed.with_suffix(".lean")))
            if failed or key in library:
                detector = library_stop(key, failed, library)
                return True, f"{key} | {module}:{line} | {change} | - | {detector} | -"
            before = check(suite, original, checks[key], secondary[key]) if original else "-"
            detector = check(suite, expected=checks[key], permitted=secondary[key])
            evidence = check(PROOF, "proofs", proof_checks[key]) if key in proof_checks else "-"
        except (ValueError, RuntimeError) as error:
            return False, f"{key} unexpected failure {error}".replace(str(root), "COPY")
        finally:
            os.environ["LEAN_PATH"] = str(base)
    row = f"{key} | {module}:{line} | {change} | {before} | {detector} | {evidence}"
    return caught(key, detector, evidence), row


def selected_tests(selected):
    """Return the tests of the faults, and all files that they need compiled modules for."""
    suite_for = suites | frontend_suites
    tests = sorted({suite_for[key] for key in selected})
    needed = [Path(f"tests/{test}.lean") for test in tests]
    if proof_checks.keys() & set(selected):
        needed.append(Path(f"proofs/{PROOF}.lean"))
    return tests, needed


def outcome(key, stopped):
    if not stopped:
        return parts.MISSED
    return parts.NO_EFFECT if key in silent else parts.CAUGHT


def run(base, selected, work, original, record=None):
    os.environ["LEAN_PATH"] = str(base)
    tests, needed = selected_tests(selected)
    compare_order = proof_checks.keys() & set(selected)
    build_dependencies(needed, base)
    if compare_order:
        require_proof(PROOF, "control")
    for test in tests:
        if original and check(test, original) != "pass":
            raise RuntimeError(f"original {test} failed")
        result = check(test)
        print("control", test, result, flush=True)
        if result != "pass":
            raise RuntimeError(result)
    print(HEADER, flush=True)
    missed = []
    for key in selected:
        stopped, row = answer_of(key, base, work, original)
        print(row, flush=True)
        if record:
            record.fault(key, outcome(key, stopped), row)
        if not stopped:
            missed.append(key)
    for test in tests:
        result = check(test)
        print("restored", test, result, flush=True)
        if result != "pass":
            raise RuntimeError(result)
        if record:
            record.suite(test)
    if compare_order:
        require_proof(PROOF, "restored")
    if record:
        record.finish()
    report_missed(missed)


def report_missed(missed):
    if missed:
        raise SystemExit("Uncaught or invalid: " + " ".join(missed))


def selection(names):
    """Return the faults that the names stand for, in the order of the catalogue."""
    chosen = set()
    for name in names:
        matches = [key for key in faults if key == name or key.rstrip("0123456789") == name]
        if not matches:
            raise ValueError(name)
        chosen.update(matches)
    return [key for key in faults if key in chosen] if names else list(faults)


def join(directory, count, names, selected):
    """Print the answer that one run gives, or refuse the parts by name."""
    rows, problems = parts.join(Path(directory), parts.divide(selected, count), names, silent, suites | frontend_suites)
    print(HEADER)
    for key in selected:
        if key in rows:
            print(rows[key]["answer"])
    missed = [key for key in selected if key in rows and rows[key]["result"] == parts.MISSED]
    if problems:
        print("NOT ONE RUN", *problems, sep="\n")
        raise SystemExit("The parts are not one run. Uncaught or invalid so far: " + (" ".join(missed) or "none"))
    print(f"{len(selected)} faults in {count} parts, {len(missed)} not caught")
    report_missed(missed)


def prepare(base, selected):
    """Compile once what the tests of all parts import."""
    if base.exists():
        raise parts.Refused(f"{base} exists already")
    base.mkdir(parents=True)
    os.environ["LEAN_PATH"] = str(base)
    build_dependencies(selected_tests(selected)[1], base)
    parts.write_library(base)


def arguments():
    parser = argparse.ArgumentParser(description="Run from the repository root via heavy.py, one named compiler fault at a time")
    parser.add_argument("--original", help="compare unmodified tests with identical suite layout, assignments and check names")
    parser.add_argument("--field-smoke", action="store_true", help="run only field1 in isolation with a 1 GiB reserve")
    parser.add_argument("--lib", help="matching compiled dependencies, which gain what a test needs and they lack, default build from source in isolation")
    parser.add_argument("--reserve", type=int, default=MIN_FREE_GIB, metavar="GIB", help="free disk space below which nothing starts")
    parser.add_argument("--prepare", metavar="DIR", help="compile the library for all parts into a new folder, and stop")
    parser.add_argument("--part", metavar="I/N", help="run part I of N with a library of --prepare, and write --record")
    parser.add_argument("--record", metavar="FILE", help="the result of the part, for --join")
    parser.add_argument("--join", nargs=2, metavar=("N", "DIR"), help="join the records of N parts into the answer of one run")
    parser.add_argument("names", nargs="*", help="fault names or groups, default all")
    args = parser.parse_args()
    ways = [args.field_smoke, args.prepare, args.part, args.join]
    if sum(map(bool, ways)) > 1 or (any(ways) and args.original):
        parser.error("--field-smoke, --prepare, --part, --join and --original exclude each other")
    if args.field_smoke and (args.names or args.lib):
        parser.error("--field-smoke runs alone")
    if bool(args.part) != bool(args.record) or (args.part and not args.lib):
        parser.error("--part needs --lib and --record")
    return parser, args


def main():
    global MIN_FREE_GIB
    parser, args = arguments()
    MIN_FREE_GIB = 1 if args.field_smoke else args.reserve
    try:
        selected = selection(["field1"] if args.field_smoke else args.names)
    except ValueError as error:
        parser.error(str(error))
    for key in selected:
        try:
            mutate(*faults[key])
        except ValueError as error:
            parser.error(f"{key}: {error}")
    try:
        dispatch(args, selected)
    except parts.Refused as error:
        raise SystemExit(f"refused: {error}") from error


def dispatch(args, selected):
    if args.join:
        count, directory = args.join
        return join(directory, parts.parse_part(f"1/{count}")[1], args.names, selected)
    if args.prepare:
        return prepare(Path(args.prepare).resolve(), selected)
    record = None
    if args.part:
        number, count = parts.parse_part(args.part)
        selected = parts.divide(selected, count)[number - 1]
        parts.check_library(Path(args.lib), OVERLAY["library"](selected_tests(selected)[1]))
        record = parts.Record(Path(args.record), number, count, args.names)
    work = Path("build/experiments")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as cache:
        run(Path(args.lib or cache).resolve(), selected, work, args.original, record)


if __name__ == "__main__":
    main()
