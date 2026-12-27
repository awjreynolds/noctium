import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

faults = {}
suites = {}


def group(prefix, module, cases, suite=None):
    for i, (line, old, new) in enumerate(cases, 1):
        key = f"{prefix}{i}"
        suites[key] = suite or ("MigrationDeclaration" if module == "Migration" else module)
        faults[key] = (module, line, old, new)


group("privacy", "Disclosure", [
    (45, "origins env value", "pure []"),
    (49, "origins env value", "pure []"),
    (51, "merge (← origins env left) (← origins env right)", "← origins env right"),
    (51, "merge (← origins env left) (← origins env right)", "← origins env left"),
    (53, "origins env value", "pure []"),
    (55, "origins env value", "pure []"),
    (73, "origins env value", "pure []"),
    (74, "origins env value", "pure []"),
    (99, "pure result", "pure []"),
    (103, "merge (← origins env a) (← origins env b)", "← origins env b"),
    (104, "origins env value", "pure []"),
    (107, "merge (← origins env yes) (← origins env no)", "(← origins env no)"),
    (116, "discard (origins env value)", "pure ()"),
    (168, "input.visibility == .«private» || ", ""),
    (194, "checkConstraints env value.span value.constraints", "pure ()"),
    (489, "pure control", "pure []"),
])
group("claim", "Claim", [
    (13, ", d.node", ""), (13, ", d.nullifier", ""),
    (15, "d.leaf == d.node || ", ""), (15, "d.leaf == d.nullifier || ", ""),
    (15, " || d.node == d.nullifier", ""),
    (29, "c.depth == 0", "false"), (30, ">", "≥"), (30, "c.maxDepth", "c.maxDepth + 1"),
    (51, "«private»", "«public»"), (52, "«private»", "«public»"),
    (58, "«private»", "«public»"), (59, ', .eq computedNullifier (.ref "suppliedNullifier")', ""),
    (60, '"suppliedNullifier"', '"root"'), (86, "encode campaign", "encode root"),
])
group("coin", "Disclosure", [
    (260, '.selector "isContract" sink tag', ""),
    (262, '.selector "nonce" sink nonce, ', ""),
    (262, ' .selector "color" sink color,', ""),
    (263, '.payload "amount" sink amount, ', ""),
    (263, ', .selector "address" sink address', ""),
    (267, '.payload "digest" sink digest', ""),
    *[(line, old, "") for line in (271, 275) for old in
      ('.selector "domain" sink domain, ', ', .payload "amount" sink amount')],
    *[(line, old, "") for line in (279, 284, 289) for old in
      ('.selector "color" sink color, ', ' .payload "amount" sink amount,')],
    (290, '.selector "isUnshielded" sink isUnshielded, ', ""),
    (290, ' .selector "isContract" sink isContract,', ""),
])
group("arithmetic", "ScalarPolicy", [
    (46, "≤", "<"), (54, "≤", "<"), (58, "exclusive == 0", "false"),
    (59, "exclusive - 1", "exclusive"), (64, "≤ 1", "≤ 2"), (65, "<", "≤"),
    (66, "value ≤ maximum", "value < maximum"), (73, "validate right", "validate left"),
    (79, "m + n", "max m n"), (80, "=> m", "=> n"), (81, "m * n", "m + n"),
    (83, "validate result", "pure ()"), (104, "right.validate", "left.validate"),
    (111, " % Field.modulus", ""), (113, " % Field.modulus", ""),
    (118, "≤", "<"), (144, "≤", "<"),
])
group("bounds", "Migration", [
    (54, "≤", "<"), (54, "≤ maximum", "≤ maximum + 1"),
    (55, "≤", "<"), (55, "≤ 1", "≤ 2"), (55, "== 1", "== 0"),
    (57, "<", "≤"), (57, "256", "255"), (58, "% 256", "% 255"),
    (58, "256 ^ index", "256 ^ (index + 1)"),
    (58, "256 ^ index", "1"),
])
group("state", "Claim", [
    (75, '(.ref "root")', '(.ref "storedRoot")'),
    (77, '(.ref "campaign")', '(.ref "storedCampaign")'),
    (78, '.requireAbsent "spent" .native (.ref "nullifier"),', ""),
    (79, "true", "false"), (79, '"nullifier"', '"root"'),
    (88, ".native root", ".native campaign"), (88, ".native campaign", ".native root"),
])
group("order", "Migration", [
    (102, "prior.map", "prior.reverse.map"), (105, "next.map", "next.reverse.map"),
    (114, "migration.reads ++ migration.writes", "migration.writes ++ migration.reads"),
    (196, "next.mapM", "next.reverse.mapM"),
])
group("path", "Disclosure", [
    (153, "in keys", "in keys.drop 1"), (153, "in keys", "in keys.take 1"),
    *[(line, " keys]", " []]") for line in (316, 319, 340, 343, 346, 384, 418)],
    *[(line, ".path sink keys,", "") for line in (357, 361, 368, 372)],
    *[(line, "[.path sink keys]", "[]") for line in (364, 395, 398, 437, 440)],
])
group("call", "Disclosure", [
    (253, '.selector "address" "contract-call claim address" address,', ""),
    (254, '.selector "entryPointHash" "contract-call claim entrypoint hash" entryPointHash,', ""),
    (255, '.payload "commitment" "contract-call claim commitment" commitment', ""),
    (294, '.selector "address" sink address', ""),
])
group("upgrade", "Migration", [
    (67, "written.storedAtoms = ty.storedAtoms", "True"),
    (120, "literal? value", "none"), (124, "some 1", "some 0"),
    (130, "prior.ty.storedAtoms != next.ty.storedAtoms", "false"),
    (132, "<", "≤"), (138, ".any", ".all"),
    (142, ", migration.nextState", ""), (144, "!migration.prior.isEmpty", "true"),
    (146, "migration.prior.length == migration.next.length", "true"),
    (152, "holdsOpaqueBytes migration.priorState == holdsOpaqueBytes migration.nextState", "true"),
])
group("field", "Field", [
    (11, ">=", ">"), (11, ">= modulus", ">= modulus - 1"),
    (14, "32", "31"), (15, "% 256", "% 255"), (16, "/ 256", "/ 255"),
    (20, "!=", "<"), (20, "!=", ">"), (22, ".reverse", ""),
    (23, "* 256", "* 255"), (24, ">=", ">"), (24, ">= modulus", ">= modulus - 1"),
])
group("vmwire", "Backend/Impact", [
    (224, "modulus - 2", "modulus - 1"),
    (229, "(.native 1) (.native 0)", "(.native 0) (.native 1)"),
    (231, "value 0, .bytesField value 1", "value 1, .bytesField value 0"),
    (44, "+ 30", "+ 29"),
    (234, "length)).map", "length)).reverse.map"),
    (238, ".native 8", ".native 4"),
    (239, ".native width", ".native 1"),
    (94, "values.flatMap ledgerFieldTags ++ values.flatMap ledgerFieldPayloads", "values.flatMap ledgerFieldPayloads ++ values.flatMap ledgerFieldTags"),
    (93, "count + ledgerFieldAtomCount value", "count + 1"),
    (59, "++ values", "++ values.reverse"),
    (115, "% 256", "% 255"),
    (115, "/ 256", "/ 255"),
    (111, "then []", "then [0]"),
    (3455, "values.toArray", "values.reverse.toArray"),
    (3456, "length", "32"),
], "ImpactVmGroups")
group("vmops", "Backend/Impact", [
    (531, "0x70 else 0x50", "0x50 else 0x70"),
    (534, "(slotKey slot).fields ++ key.fields", "key.fields ++ (slotKey slot).fields"),
    (539, "0x11 else 0x10", "0x10 else 0x11"),
    (541, "0x0c", "0x0d"),
    (547, "0x90", "0xa0"),
    (549, "0x0f", "0x0e"),
    (258, "keys.flatMap", "keys.reverse.flatMap"),
    (257, "+ keys.length", "+ keys.length + 1"),
    (849, "operations.flatMap", "operations.reverse.flatMap"),
], "ImpactVmGroups")
group("vmguards", "Backend/Impact", [
    (2396, "some condition", "none"),
    (2401, "some condition", "none"),
    (2423, "some condition", "none"),
    (2456, "added none", "added (some (.bool false))"),
    (798, ".native 0", ".native 1"),
    (805, "read.guard", "none"),
    (812, "count - index - 1", "index"),
    (1251, "nativeRead ty name", 'nativeRead ty (if ty == .native then "_noctium_" ++ name else name)'),
    (2423, "priorGuards ++ List.replicate added (some condition)", "List.replicate added (some condition) ++ priorGuards"),
    (1102, "native activity guard schedule", "effect guard metadata"),
    (1137, "read.components.isEmpty != read.schema.isNone", "false"),
    (1140, "uniqueNames (read.components.map Prod.fst)", "true"),
], "ImpactEffectBoundaries")
group("vmgas", "Backend/Impact", [
    (659, "[.native 0x30], ", ""),
    (659, "false keys", "false []"),
    (659, ", [.native 0x04]", ""),
    (660, "[.native 0x0c] ++ ", ""),
    (656, "listIndexFields 2,", ""),
    (656, "[.native 0x30], indexPathFields slot false keys", "[.native 0x30] ++ indexPathFields slot false keys"),
], "ImpactEffectBoundaries")
group("vmroot", "Backend/Impact", [
    (864, "then rootSegmentLength", "then 0"),
    (865, "slot < first", "slot ≤ first"),
    (866, "/ rootSegmentLength + 1", "/ rootSegmentLength"),
    (885, "rest.map slotKey ++ keys", "keys ++ rest.map slotKey"),
    (897, "slot false keys", "slot true keys"),
    (908, "levels + depth", "levels + 1"),
    (1004, "rest.dropLast.map slotKey", "rest.map slotKey"),
    (1004, "slotKey final", "slotKey first"),
    (1036, "nested.map fun _ => guard", "[guard]"),
    (1037, "operations.flatten", "operations.reverse.flatten"),
    (886, ">", ">="),
    (886, "> maxNestedKeys", "> maxNestedKeys + 1"),
    (905, ">", ">="),
    (905, "> 15", "> 16"),
    (1030, ">", ">="),
    (1030, "> maxRootFields", "> maxRootFields + 1"),
    (1022, 'throw "a root write does not start with its slot"', 'pure [[.insert 1]]'),
], "StateLayoutPaths")
group("zkops", "Backend/Zkir", [
    (362, '("a", toJson a), ("b", toJson b)', '("a", toJson b), ("b", toJson a)'),
    (359, "(op, [a, b]", '("", [a, b]'),
    (359, "[a, b]", "[a]"),
    (581, "toJson yes", "toJson no"),
    (581, '"cond_select"', '"select"'),
    (3465, "domain, a, b", "domain, b, a"),
    (3462, "fieldImmediate domain, ", ""),
    (3462, ", a, b]", ", a]"),
    (3184, "fieldImmediate n", "fieldImmediate (n % 128)"),
    (3465, "fieldImmediate domain, ", ""),
    (5295, "toJson value", 'toJson ("0x01" : String)'),
    (5238, "toJson values", "toJson values.reverse"),
    (5608, "activityJson", "Json.null"),
    (5620, "values.reverse", "values"),
], "Zkir")
group("zkbytes", "Backend/Zkir", [
    (161, "% 256", "% 255"),
    (164, "/ 256", "/ 255"),
    (163, "byte / 16", "byte % 16"),
    (3244, ".reverse", ""),
    (3249, "length - 1 - index", "length - 1"),
    (3249, "* 31", "* 30"),
    (3237, "≥", ">"),
    (3241, "!=", "<"),
    (3237, "index ≥", "index + 1 ≥"),
], "Zkir")
group("vmjson", "Backend/Impact", [
    (3504, "slotValue :: keyValues", "keyValues ++ [slotValue]"),
    (3507, "toJson pushPath", "toJson false"),
    (3507, "toJson false", "toJson true"),
    (3510, "toJson storage", "toJson false"),
    (3527, "toJson levels", "toJson (levels - 1)"),
    (3532, '"subi"', '"addi"'),
    (3595, "operations.mapM", "operations.reverse.mapM"),
], "Impact")


frontend_suites = {}


def frontend_group(prefix, module, suite, cases):
    group(prefix, module, cases)
    for i in range(1, len(cases) + 1):
        frontend_suites[f"{prefix}{i}"] = suite


frontend_group("frontNames", "Helpers", "Helpers", [
    (1633, "declaration.name == name", "true"),
    (1633, "declaration.id.scope == scope", "true"),
    (1634, "arguments.length == declaration.parameters.length", "true"),
    (1643, "subtype actual target", "true"),
    (1732, "resolveWithLimits {} program", "resolveWithLimits {} {program with scopes := program.scopes.map fun s => {s with values := []}}"),
])
frontend_group("frontState", "Frontend/Core", "Frontend", [
    (8580, 'startsWith "sealed" state', "_root_.Bool.false"),
    (8583, "if isSealed", "if _root_.Bool.false"),
    (8578, "schema.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    (7567, "initializedNames.contains destination", "_root_.Bool.false"),
    (8728, "entryNames.contains id.getId", "_root_.Bool.false"),
])
frontend_group("frontTypes", "Frontend/Core", "Frontend", [
    (2756, "env.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    (3144, "inputInfo.any (fun p => p.1 == id.getId.toString)", "_root_.Bool.false"),
    (1318, "m ≤ n", "_root_.Bool.true"),
])
frontend_group("frontLiteral", "Frontend/Core", "NumberLiterals", [
    (1328, "value < Field.modulus", "_root_.Bool.true"),
])
frontend_group("frontEvents", "Frontend/Core", "GuardedSpendEvent", [
    (4497, "EventKind.unshieldedSpend", "EventKind.unshieldedReceive"),
    (4548, "concatenateEventFields encoded", "concatenateEventFields encoded.reverse"),
    (4540, "(kind.fields.lookup key).isSome", "_root_.Bool.true"),
    (4542, "(values.lookup key).isSome", "_root_.Bool.false"),
])
frontend_group("frontCalls", "Frontend/Core", "Frontend", [
    (5006, "$address $entryPointHash", "$entryPointHash $address"),
    (4993, "hash operation", 'hash ""'),
])
frontend_group("frontInterface", "Frontend/Core", "ContractInterfaces", [
    (8968, "sameCallInterfaceShape expected actual", "_root_.Bool.true"),
    (8919, "methods.any (·.operation == operationName)", "_root_.Bool.false"),
    (8927, "argumentCount ≤ 256", "_root_.Bool.true"),
    (8927, "resultCount ≤ maxEntrypointReturnFields", "_root_.Bool.true"),
])
frontend_group("frontTokens", "Frontend/Core", "Frontend", [
    (5020, "mintShielded", "mintUnshielded"),
    (5025, "mintUnshielded", "mintShielded"),
    (5031, "Bool.true", "Bool.false"),
    (5037, "incUnshieldedInputs", "incUnshieldedOutputs"),
    (5043, "incUnshieldedOutputs", "incUnshieldedInputs"),
    (5010, "ClaimKind.nullifier", "ClaimKind.spend"),
    (5011, "ClaimKind.receive", "ClaimKind.spend"),
    (5012, "ClaimKind.spend", "ClaimKind.receive"),
])
frontend_group("frontCoin", "Frontend/Core", "Coins", [
    (4865, "$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)"),
    (4871, "$(coin.nonce) $(coin.color)", "$(coin.color) $(coin.nonce)"),
    (4885, "shieldedOutputNonce", "shieldedChangeNonce"),
    (4889, "shieldedChangeNonce", "shieldedOutputNonce"),
    (4887, "$(coin.amount) $amount", "$amount $(coin.amount)"),
    (4915, "$(b.amount)", "$(a.amount)"),
])


frontend_group("frontOwnership", "Frontend/Core", "CoinRefusals", [
    (4673, "binding.owned", "_root_.Bool.true"),
    (4675, "binding.discarded", "_root_.Bool.false"),
    (4680, "state.presentCoins.contains present", "_root_.Bool.true"),
    (4859, "mentionsValue state.callerValues expected", "_root_.Bool.false"),
    (4905, "first.getId == second.getId", "_root_.Bool.false"),
])
frontend_group("frontReadable", "Authoring", "Frontend", [
    (1118, "m ≤ n", "_root_.Bool.true"),
])
frontend_group("frontOrder", "Authoring", "UIntOrder", [
    (2326, "left.nominalUInt == right.nominalUInt", "_root_.Bool.true"),
])
frontend_group("frontInitialize", "Frontend/Core", "Initialization", [
    (8016, "constructorSyntax?.isSome", "_root_.Bool.false"),
    (6920, "actual.type == input.ty", "_root_.Bool.true"),
])


frontend_group("frontSeals", "Helpers", "Initialization", [
    (2259, "write && state.sealed", "false"),
])
frontend_group("frontMapSeal", "Helpers", "SealedMapConstructor", [
    (2276, "write && state.sealed", "false"),
])
frontend_group("frontCheckpoint", "Frontend/Core", "CoinRefusals", [
    (4692, "(state.coins.lookup name.getId.toString).any (·.beforeCheckpoint)", "_root_.Bool.false"),
    (4701, "coin.beforeCheckpoint || coin.created", "coin.beforeCheckpoint"),
    (4704, "names.getLast?", "(none : Option (TSyntax `ident))"),
])


frontend_group("frontRegistry", "Frontend/Core", "EnumState", [
    (854, "(noctiumNominalEnumTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    (855, "(noctiumNominalUIntTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    (856, "(noctiumNominalFieldTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    (865, "sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false"),
])
frontend_group("frontImport", "Frontend/Core", "modules/ImportedModuleTypes", [
    (857, "(noctiumImportedModuleTypeRegistry.getState env).any (·.1 == name)", "_root_.Bool.false"),
    (889, "sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false"),
    (9419, "sourceTypeDeclared (← getEnv) aliasName.toString", "_root_.Bool.false"),
])
frontend_group("frontAlias", "Authoring", "EnumState", [
    (514, "sourceTypeDeclared (← getEnv) fullName", "_root_.Bool.false"),
    (515, "duplicate Noctium source type", "duplicate nominal Field type"),
])


def frontend_messages(prefix, module, cases):
    for i, (line, suite, message, *source) in enumerate(cases, 1):
        key = f"{prefix}{i}"
        faults[key] = (source[0] if source else module, line, message, "invalid declaration")
        frontend_suites[key] = suite


frontend_messages("frontCoreMsg", "Frontend/Core", [
    (844, "CoinRefusals", "unknown nominal UInt type '{name}'"),
    (866, "EnumState", "duplicate Noctium source type '{name.getId}'"),
    (920, "WidePublicBytes", 'byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}'),
    (935, "NestedStateBounds", 'unsupported Noctium type'),
    (1003, "OrdinaryAliasSerialization", "nominal Field alias '{name.getId}' is not supported here; use Native"),
    (1074, "ContractInterfaces", "duplicate contract interface value '{label}'"),
    (1077, "ContractInterfaces", 'duplicate contract interface field'),
    (1079, "ContractInterfaces", 'contract interface fields must have unique names'),
    (1279, "TypedCallArguments", 'callCommitment {role} count does not match the callee'),
    (1292, "OrdinaryNominalField", 'nominal Field interface values are unsupported in callCommitment'),
    (1318, "Frontend", 'Noctium expression type mismatch; use an explicit narrowing cast'),
    (1321, "Frontend", 'Noctium expression type mismatch'),
    (1328, "NumberLiterals", 'Native literal is not canonical'),
    (1331, "NumberLiterals", 'the literal {value} exceeds every UInt; use cast(Native, {value})'),
    (1332, "BoundedScalars", 'unsigned constant exceeds its type'),
    (1355, "ScalarJoins", 'mixed Field and UInt equality requires an explicit Field cast'),
    (1357, "ScalarJoins", 'mixed Field and UInt conditional arms require an explicit Field cast'),
    (1398, "Frontend", 'serialize requires a byte length from {width} through {maxByteOperationLength}'),
    (1518, "UIntOrder", 'order comparison requires UInt operands'),
    (1529, "Frontend", "unknown Noctium value '{id.getId}'"),
    (1558, "ForeignTransport", 'curve values require explicit typed conversions'),
    (1560, "ByteCastBoundary", 'byte strings do not support scalar casts'),
    (1566, "ReadableDefaults", 'byte default exceeds the materialization budget'),
    (1623, "WidePublicBytes", 'byte string length exceeds the maximum of {Noctium.maxBytesLength}'),
    (1682, "LazyBoolean", 'andThen requires a Bool right operand'),
    (1731, "ByteHashes", 'sha512 requires a Bytes expression'),
    (1770, "ByteHashes", 'keccak256 requires a Bytes, Native, or Secp256k1Point expression'),
    (1807, "SignatureChecks", 'ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes'),
    (1823, "WidePublicBytes", 'byte literal exceeds the materialization budget'),
    (1844, "FixedByteSlice", 'byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}'),
    (1955, "ContractInterfaces", "contract '{contract}' does not implement interface '{interfaceName}'"),
    (1959, "ContractInterfaceWidth", "interface '{interfaceName}' has no entry '{entrypoint.getString}'"),
    (1965, "ContractInterfaces", 'callCommitment requires a declared callee contract'),
    (1985, "ScalarTransientHash", 'transientHashValue requires Native, Bool or UInt'),
    (2074, "ForeignOperations", 'foreignAdd requires matching curve and role'),
    (2106, "ForeignOperations", 'foreignInv does not accept point values'),
    (2195, "TypedContractReference", 'nominal UInt interface values require a typed contract reference'),
    (2277, "EnumState", 'cast an enum to UInt before arithmetic or order comparison'),
    (2312, "NominalUInt", 'nominal UInt values require an explicit cast before this operation'),
    (2360, "UIntOrder", 'order comparison requires matching nominal UInt operands'),
    (2366, "NominalUInt", 'nominal UInt equality requires matching nominal operands'),
    (2396, "NominalUInt", 'nominal UInt arithmetic requires matching nominal operands'),
    (2423, "EnumState", 'enum values must match the declared enum type. Use an explicit cast to store an ordinal'),
    (2424, "NominalUInt", 'nominal UInt values require an explicit cast and must match the target type'),
    (2485, "NominalField", 'nominal Field arithmetic requires matching nominal operands'),
    (2540, "InitializationScopes", 'nominal Field values require an explicit cast and must match the target type'),
    (2578, "ContractInterfaceWidth", 'contract reference must match the declared interface'),
    (2593, "AggregateState", 'ledger record field count does not match its checked layout'),
    (2613, "NestedStateBounds", 'nested map path continues through a Counter value'),
    (2733, "CoinRefusals", 'List paths support at most 13 map keys'),
    (2757, "Frontend", "duplicate Noctium value '{id.getId}'"),
    (2797, "CoinRefusals", "state '{decl.name}' uses a Map or Set key unsupported by the native runtime"),
    (3146, "Frontend", "duplicate Noctium output '{id.getId}'"),
    (3352, "SourceFormCoverage", 'a `when` form needs its condition directly after `when`'),
    (3427, "AddressOutputTypes", '{operation} cannot determine one address type for this value'),
    (3435, "TypedPublicAddress", '{operation} expects {expected.displayName}, got {actual.displayName}'),
    (3442, "AddressTypeForms", 'PublicAddress.{branch} requires a nominal {expected.displayName} value'),
    (3445, "TypedPublicAddress", 'PublicAddress.{branch} expects {expected.displayName}, got {actual.displayName}'),
    (3460, "AddressOutputTypes", 'claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient'),
    (3469, "AddressOutputTypes", 'claimUnshieldedCoinSpend tag must be {expectedBranch}'),
    (3569, "EnumHistoricMerkleLeaf", 'MerkleTree enum leaf type mismatch'),
    (3781, "NestedStateBounds", 'nested map read must select a scalar or composite value'),
    (4000, "NativeCellReset", 'cell reset does not accept a key path'),
    (4137, "NumberedMembers", 'keepingNumber requires a NumberedSet'),
    (4504, "GuardedSpendEvent", 'unknown standard event'),
    (4541, "GuardedSpendEvent", "unknown field '{key}' for event '{event.getId}'"),
    (4543, "GuardedSpendEvent", "duplicate event field '{key}'"),
    (4546, "GuardedSpendEvent", "missing event field '{name}'"),
    (4672, "CoinRefusals", "'{key}' is not a Coin. A Coin comes from receiveCoin, sendCoin, mergeCoins, mintCoin or a declared Coin state"),
    (4674, "CoinRefusals", "'{key}' was paid out. The contract does not hold it"),
    (4675, "CoinRefusals", "coin '{key}' was discarded"),
    (4681, "CoinRefusals", "the contract may not hold coin '{key}'. Use it inside `if {present} then`, or in a `when {present}` form"),
    (4693, "CoinRefusals", "coin '{name.getId}' is from before the checkpoint. A call can spend a coin that it received, minted or got as change only in the same part. Send or merge it before the checkpoint, or in a later call"),
    (4699, "CoinRefusals", "coin '{name.getId}' has no record at this checkpoint. If the rest of the call fails, the contract keeps the coin and loses its record. Store it before the checkpoint, and read it back after the checkpoint if you need it there. You can also send, merge or discard it before the checkpoint"),
    (4705, "CoinRefusals", "coin '{name.getId}' is not used on every path. Store, send, merge or return it on each one, or write `discard {name.getId}`"),
    (4789, "CoinRefusals", 'this value already has an address type. Give it as the recipient'),
    (4803, "AddressTypeForms", "a UserAddress cannot hold a shielded coin. Use the user's ZswapCoinPublicKey"),
    (4805, "CoinRefusals", 'a coin recipient must be a ContractAddress or a ZswapCoinPublicKey. For raw bytes use contractOrUser(isContract, bytes)'),
    (4817, "CoinRefusals", 'receiveCoin takes an OfferedCoin input or fields(nonce, color, value)'),
    (4853, "CoinRefusals", "'anyColor' is also the name of a value. Rename the value"),
    (4860, "CoinRefusals", 'the caller chooses this color, so every color passes. Name a constant, a color from the state or a token of this contract, or write anyColor'),
    (4906, "CoinRefusals", 'a coin cannot be merged with itself'),
    (4928, "CoinRefusals", "this is the contract's own address. Use mintCoin, which gives a Coin"),
    (4979, "TypedContractReference", 'use call target.method(arguments) for a typed scalar call'),
    (4990, "TypedCallArguments", 'two-argument claimContractCall requires callCommitment, optionally wrapped in disclose'),
    (5000, "TypedContractReference", 'typed contract references require the interface-based claimContractCall form'),
    (5423, "Frontend", 'missing requires a declared state map'),
    (5731, "CoinRefusals", "'{store.storage.getId}' stores a Coin. Give the name of a coin that the contract holds"),
    (5769, "CoinRefusals", "a member of '{storage.getId}' is a Coin. Give the name of a coin that the contract holds"),
    (5858, "CoinRefusals", 'a Coin state supports insert, write, pushFront, read, head, member, remove, popFront, reset and size tests. Read a coin under a condition inside `if`'),
    (5885, "CoinRefusals", "unknown statement '{word.getId}'"),
    (5887, "CoinRefusals", "'{key}' is not a Coin"),
    (5928, "LedgerLoops", 'finite range start exceeds its stop'),
    (5931, "ConstructorLoops", 'ledger iteration budget exceeded'),
    (5992, "ConstructorLoops", 'unsupported constructor operation'),
    (6089, "SourceFunctions", 'ledger function argument count mismatch'),
    (6114, "NestedNominalFieldRecordSet", 'nominal Field effects require a direct scalar Cell write'),
    (6358, "RecordListHeadMaybe", 'returnMaybe payload must reference a scalar binding'),
    (6787, "OneOwnerNestedRecordList", 'nested named records require a root List or one-owner Bytes32 List'),
    (6863, "NamedCompositeConstructor", "unknown constructor record pattern field '{key}'"),
    (6912, "Initialization", 'constructor witness result type mismatch'),
    (6924, "Initialization", 'constructor witness requires matching public scalar parameters'),
    (6947, "ConstructorCaller", "duplicate constructor binding '{name}'"),
    (6990, "ConstructorMerkle", 'insertField requires a Native MerkleTree leaf'),
    (7057, "ConstructorBytePattern", 'byte constructor patterns require a fixed Bytes parameter'),
    (7061, "ConstructorBytePattern", 'byte constructor pattern requires exactly {length} items'),
    (7107, "ConstructorBytePattern", "duplicate constructor parameter '{name}'"),
    (7121, "ConstructorBytePattern", "duplicate constructor parameter or byte binding '{binding}'"),
    (7140, "Initialization", 'duplicate constructor witness binding'),
    (7365, "OrderedConstructorCounterRead", 'counter snapshot requires a plain UInt64 Cell'),
    (7568, "Frontend", "duplicate constructor initializer for '{destination}'"),
    (7721, "AggregateState", 'ledger vector length must be between 1 and {Types.defaultLimits.maxExpandedLeaves}'),
    (7724, "AggregateState", 'ledger tuples require at least one element'),
    (7919, "AggregateState", 'root {label} length must be between 1 and {Types.defaultLimits.maxVectorLength}'),
    (7973, "NominalUInt", "use 'entry from' to bind a structured nominal UInt circuit to its contract"),
    (7981, "SourceFunctions", 'nested ledger function calls are unsupported'),
    (8016, "Initialization", 'duplicate constructor declaration'),
    (8477, "OneOwnerNestedRecordList", 'nested record Lists below one owner require a Bytes32 key'),
    (8479, "OneOwnerNestedRecordList", 'one-owner record Lists support one nested named field'),
    (8578, "Frontend", 'duplicate Noctium state'),
    (8728, "Frontend", 'duplicate Noctium entrypoint'),
    (8850, "CoinRefusals", 'a constructor cannot store a coin'),
    (8920, "ContractInterfaces", "duplicate contract interface entry '{operationName}'"),
    (8928, "ContractInterfaces", 'contract interface ABI exceeds 256 fields'),
    (8950, "ContractInterfaces", "'{contractName}' is not a declared Noctium contract"),
    (8962, "ContractInterfaces", "contract '{contractName}' already implements '{interfaceName}'"),
    (8967, "ContractInterfaces", "contract '{contractName}' has no entry '{expected.operation}' required by '{interfaceName}'"),
    (8969, "ContractInterfaces", "entry '{expected.operation}' does not match interface '{interfaceName}'"),
    (8978, "InterfaceEligibility", "entry '{expected.operation}' depends on a witness or private state"),
])
frontend_messages("frontAuthorMsg", "Authoring", [
    (920, "Frontend", 'byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}', "Frontend/Core"),
    (1118, "Frontend", 'readable witness type narrowing needs an explicit cast'),
    (1121, "Frontend", 'readable witness expression type mismatch'),
    (1126, "NominalField", 'nominal Field values require an explicit cast and must match the target type'),
    (1128, "NominalUInt", 'nominal UInt values require an explicit cast and must match the target type'),
    (1135, "NominalField", 'nominal Field values require an explicit cast to Native before {boundary}'),
    (1220, "CompositeDefaults", "add codec '{name.getId}' to the circuit's using clause"),
    (1233, "SequenceAssignment", 'Payload arguments cannot erase nominal UInt fields'),
    (1304, "NamedEnumMembers", 'expected a checked fieldless enum'),
    (1333, "ReadableDefaults", 'byte default exceeds the materialization budget'),
    (1501, "ReadableRecordConstruction", 'slice requires start ≤ stop ≤ sequence length'),
    (1530, "ReadableRecordConstruction", 'expected a tuple, vector, fixed Bytes or Unit'),
    (1616, "ReadableRecordConstruction", 'vector element count does not match its declared length'),
    (1618, "ReadableRecordConstruction", 'vector element has an incompatible declared type'),
    (1637, "Frontend", 'packBytes element requires an unsigned type within UInt8'),
    (1728, "ReadableIteration", 'empty map has no element type. Use a typed result context at its definition'),
    (1735, "ReadableIteration", "empty tuple item '{parameter.surfaceName}' has multiple inferred types. Use a typed binding"),
    (1738, "ReadableLazyConditional", "unknown readable witness value '{id.getId}'"),
    (1767, "EitherBranchConstruction", 'Either branch does not match the declared arm type'),
    (1894, "ReadableRecordConstruction", 'record spread must appear once, before named fields'),
    (1899, "ReadableRecordConstruction", "duplicate record field '{key}'"),
    (1901, "ReadableRecordConstruction", "unknown record field '{key}'"),
    (1912, "ReadableRecordConstruction", 'record spread requires the same nominal Payload type'),
    (1931, "PublicAddressValue", "record field '{key}' has the wrong Payload type"),
    (1938, "ReadableRecordConstruction", "missing record field '{key}'"),
    (2267, "NamedEnumMembers", 'enum casts require a Native or UInt value'),
    (2301, "ByteCastBoundary", 'byte strings do not support scalar casts'),
    (2325, "UIntOrder", 'order comparison requires UInt operands'),
    (2327, "UIntOrder", 'order comparison requires matching nominal UInt operands'),
    (2359, "MixedSequenceJoin", 'eq aggregate operands must have compatible checked types'),
    (2416, "ReadableLazyConditional", 'short-circuit operands require Bool'),
    (2456, "NominalField", 'conditional branches require the same nominal Field type'),
    (2460, "MixedSequenceJoin", 'conditional branches require the same nominal UInt fields'),
    (2464, "Frontend", 'mixed Field and UInt conditional arms require an explicit Field cast'),
    (2467, "MixedSequenceJoin", 'conditional branches require a common type'),
    (2554, "Frontend", 'byte string length exceeds the maximum of {Types.defaultLimits.maxBytesLength}'),
    (2559, "Frontend", 'byte literal exceeds the materialization budget'),
    (2594, "Frontend", 'transientHashValue requires Native, Bool or UInt'),
    (2756, "Frontend", 'toBytes requires Native or UInt'),
    (2818, "TypedTokenAddress", "encode requires the payload type of codec '{name.getId}'"),
    (2859, "NamedEnumMembers", "unknown enum member '{variantName.getId}'"),
    (2955, "SourceFunctions", 'nominal UInt helper arguments require the declared alias or an explicit cast'),
    (2957, "ReadableLinkedHelpers", 'nominal Field helper arguments require the declared alias or an explicit cast'),
    (2995, "CompositeWitnessArguments", 'witness callback aggregate argument must use the declared Payload codec'),
    (3002, "ReadableUnitBindings", 'witness callback argument type mismatch'),
    (3050, "SourceFunctions", '{operation.operationName} argument count mismatch'),
    (3058, "ReadableUnitBindings", '{operation.operationName} argument type mismatch'),
    (3159, "Frontend", 'ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes'),
    (3270, "NominalField", 'nominal Field arithmetic requires matching nominal operands'),
    (3286, "NominalUInt", 'nominal UInt arithmetic requires matching nominal operands'),
    (3859, "PrivateStateMixed", "add codec '{privateToUserName codec}' to the circuit's using clause"),
    (3875, "ReadableBindPatterns", "duplicate readable witness value '{name}'"),
    (3893, "Frontend", 'positional pattern requires {length} positions'),
    (3905, "Frontend", 'positional pattern requires a tuple, vector or fixed bytes'),
    (3907, "ReadableBindPatterns", 'positional pattern requires {types.length} positions'),
    (3920, "ReadableBindPatterns", "duplicate record pattern field '{key}'"),
    (4035, "SequenceAssignment", 'assignment requires a compatible Payload type'),
    (4108, "PrivateStateMixed", 'private stage value does not match its declared Payload type'),
    (4359, "Frontend", "duplicate readable witness value '{valueName}'"),
    (4431, "TypedWitnessResultCodec", "witness result '{signature.name}' requires codec '{required.codec}' in this circuit's using clause"),
    (4439, "TypedWitnessResultCodec", "witness result '{signature.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"),
    (4445, "CompositeWitnessArguments", "witness parameter '{signature.name}.{parameter.name}' requires codec '{required.codec}' in this circuit's using clause"),
    (4448, "CompositeWitnessArguments", "witness parameter '{signature.name}.{parameter.name}' codec payload identity mismatch"),
    (4455, "CompositeWitnessArguments", "witness parameter '{signature.name}.{parameter.name}' has conflicting codecs '{required.codec}' and '{candidateName}' in this circuit's using clause"),
    (4863, "SourceFunctions", 'function inputs and result belong in the signature'),
    (656, "ReadableIteration", "cannot infer the type of empty tuple item '{surfaceName}'. Use a typed binding or loop annotation"),
    (1639, "ReadableRecordConstruction", 'packBytes element requires an unsigned type within UInt8'),
    (2997, "CompositeWitnessArguments", 'witness callback aggregate argument must use the declared Payload codec'),
])
frontend_messages("frontHelperMsg", "Helpers", [
    (597, "Helpers", 'requested {name} exceeds hard policy'),
    (1128, "ReadableBindPatterns", "unknown aggregate struct field '{name}'"),
    (1648, "Helpers", "ambiguous helper overload '{name}'"),
    (1672, "Helpers", "no compatible helper overload '{name}'"),
    (1674, "Helpers", "no compatible helper overload '{name}' for ({supplied}); declared candidates: {declared}"),
    (1692, "Helpers", 'helper lexical scope cycle'),
    (1696, "Helpers", "helper '{name}' is hidden by a value binding"),
    (2259, "Initialization", "sealed state '{name}' cannot be written"),
    (2260, "CoinRefusals", "state '{name}' is not a scalar cell"),
    (2275, "CoinRefusals", "ledger map '{name}' type mismatch"),
    (2276, "SealedMapConstructor", "sealed state '{name}' cannot be written"),
    (2319, "Helpers", 'helper return type mismatch'),
    (2481, "Helpers", 'helper fall-through returns unit, incompatible with declared result'),
    (2519, "Helpers", "declared-pure helper '{declaration.name}' has transitive effects"),
    (2616, "Helpers", 'reachable recursive helper call cycle'),
    (2649, "Helpers", 'duplicate helper declaration identity'),
    (2650, "Helpers", 'duplicate monomorphic helper entrypoint name'),
    (2698, "Helpers", 'helper entrypoint input signature mismatch'),
    (4217, "Helpers", 'native helper capability unavailable: {repr effect}'),
])


frontend_messages("frontOpeningMsg", "Frontend/Core", [
    (2846, "disclosure/fresh-opening", "assumeFreshOpening requires a persistent or transient FAB commitment"),
    (2848, "disclosure/fresh-opening", "fresh opening requires a direct private input"),
    (2851, "disclosure/fresh-opening", "fresh opening requires a direct private input"),
    (2854, "disclosure/fresh-opening", "fresh opening requires the exact opening type without coercion"),
    (2857, "disclosure/fresh-opening", "fresh opening must have a single use in the circuit"),
    (2860, "disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs"),
    (2862, "disclosure/fresh-opening", "fresh commitment payload requires direct circuit inputs"),
])
frontend_messages("frontTypeMsg", "Frontend/Core", [
    (890, "EnumState", "duplicate Noctium source type '{name.getId}'"),
    (9420, "modules/ImportedModuleTypes", "duplicate imported type name '{aliasName}'"),
])


frontend_messages("frontStateMsg", "Frontend/Core", [
    (3571, "EnumHistoricMerkleLeaf", "MerkleTree enum leaf type mismatch"),
    (4013, "NativeCellReset", "cell reset does not accept a key path"),
])


frontend_messages("frontDirectMsg", "Helpers", [
    (568, "StaticAssertionRanges", 'helper resource limit exceeded: {kind}'),
    (802, "FiniteRangeWitness", 'return cannot escape a finite range body'),
    (1994, "FiniteRangeWitness", "unknown helper value '{name}'"),
    (2257, "StructuredTypedCells", "ledger cell '{name}' type mismatch"),
    (2292, "HelperLoweringPure", "duplicate helper value '{name}'"),
    (4147, "StaticAssertionRanges", 'native helper capability unavailable: witness-dependent guarded control (CF-02)'),
    (4266, "HostedLedgerWitness", 'native ledger helper capability unavailable: {repr effect}'),
    (4514, "Initialization", 'constructor helper must return Unit'),
    (4722, "Helpers", 'helper assertion failed'),
    (4747, "StaticAssertionRanges", "helper assertion failed"),
])
frontend_messages("frontConstructorMsg", "Frontend/Core", [
    (7359, "OrderedConstructorCounterRead", 'counter snapshot requires a UInt64 Cell'),
    (7400, "SealedRootSetConstructor", 'constructor collection action limit exceeded'),
])


def mutate(module, line, old, new):
    lines = Path(f"Noctium/{module}.lean").read_text().splitlines(keepends=True)
    if lines[line - 1].count(old) != 1:
        raise ValueError((module, line, old, lines[line - 1]))
    lines[line - 1] = lines[line - 1].replace(old, new)
    return "".join(lines)


def lean(*args, cwd=None):
    if shutil.disk_usage(".").free < 60 * 2**30:
        raise RuntimeError("less than 60 GiB free")
    return subprocess.run(["lean", *args], capture_output=True, text=True, timeout=180, cwd=cwd)


def build_dependencies(source, base):
    for module in re.findall(r"^import (Noctium[.\w]*)", source.read_text(), re.M):
        path = Path(module.replace(".", "/"))
        target = base / path.with_suffix(".olean")
        if target.exists():
            continue
        dependency = path.with_suffix(".lean")
        build_dependencies(dependency, base)
        target.parent.mkdir(parents=True, exist_ok=True)
        result = lean("-o", target, dependency)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)


def check(test, directory="tests", frontend=False):
    path = f"{directory}/{test}.lean"
    executable = test in {"Field", "Zkir", "ImpactVmGroups", "Impact"}
    if directory not in ("tests", "proofs") and test in frontend_suites.values():
        with tempfile.TemporaryDirectory(dir="build/experiments") as root:
            (Path(root) / "tests").symlink_to(Path(directory).resolve())
            path = f"tests/{test}.lean"
            result = lean(path, cwd=root)
    else:
        result = lean(*(["--run"] if executable else []), path)
    output = result.stdout + result.stderr
    if not result.returncode:
        if test == "Field" and "canonical Native encoding checks passed" not in output:
            raise RuntimeError(output)
        return "pass"
    if executable and "uncaught exception:" in output:
        return output.split("uncaught exception:")[-1].strip()
    errors = [s for s in output.splitlines() if ": error" in s]
    if errors and all(s.startswith(path + ":") for s in errors):
        if frontend:
            mismatches = []
            for error in errors:
                if "Docstring on `#guard_msgs`" not in error:
                    continue
                diff = output.split(error, 1)[1].splitlines()
                actual = next((line for line in diff[:5] if line.startswith("+")), None)
                if actual == "+":
                    return error + " accepted"
                if actual and actual.startswith("+ error: "):
                    mismatches.append(error + " " + actual[9:].replace("|", "∣"))
            if mismatches:
                return mismatches[0]
        first = errors[0]
        if directory == "proofs" or any(marker in first for marker in (
            ": error: Expression", "Docstring on `#guard_msgs`", "this migration could run on its own result"
        )):
            return first
    raise RuntimeError(output)


def require_proof(proof, stage):
    result = check(proof, "proofs")
    print(stage, proof, result, flush=True)
    if result != "pass":
        raise RuntimeError(result)


def run(base, selected, work, original, fresh):
    os.environ["LEAN_PATH"] = str(base)
    suite_for = suites | frontend_suites
    tests = sorted({suite_for[key] for key in selected})
    proof = "ByteTotalMigration"
    compare_order = {"order3", "order4"}.intersection(selected)
    if fresh:
        for test in tests:
            build_dependencies(Path(f"tests/{test}.lean"), base)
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
        module, line, old, new = faults[key]
        with tempfile.TemporaryDirectory(dir=work) as directory:
            root = Path(directory).resolve()
            path = Path("Noctium", module + ".lean")
            (root / path.parent).mkdir(parents=True)
            (root / path).write_text(mutate(module, line, old, new))
            target = root / path.with_suffix(".olean")
            for parent in path.parents:
                if parent == Path("."):
                    break
                for item in (base / parent).iterdir():
                    link = root / parent / item.name
                    if link != target and not link.exists():
                        link.symlink_to(item)
            result = lean("-R", root, "-o", target, root / path)
            if result.returncode:
                print(key, "invalid", result.stdout + result.stderr, flush=True)
                missed.append(key)
                continue
            os.environ["LEAN_PATH"] = os.pathsep.join([str(root), str(base)])
            try:
                suite = suite_for[key]
                before = check(suite, original, key in frontend_suites) if original else "-"
                detector = check(suite, frontend=key in frontend_suites)
                evidence = check(proof, "proofs") if key in compare_order else "-"
            finally:
                os.environ["LEAN_PATH"] = str(base)
            change = f"{old!r} -> {new!r}".replace("|", "∣")
            print(f"{key} | {module}:{line} | {change} | {before} | {detector} | {evidence}", flush=True)
            if detector == "pass":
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
    parser.add_argument("--original", help="optional directory of unmodified test files")
    parser.add_argument("--lib", help="matching compiled dependencies, default build from source in isolation")
    parser.add_argument("names", nargs="*", help="fault names or groups, default all")
    args = parser.parse_args()
    for fault in faults.values():
        mutate(*fault)
    selected = []
    for name in args.names:
        matches = [key for key in faults if key == name or key.rstrip("0123456789") == name]
        if not matches:
            parser.error(name)
        selected.extend(matches)
    work = Path("build/experiments")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as cache:
        base = Path(args.lib or cache).resolve()
        run(base, selected or list(faults), work, args.original, not args.lib)
