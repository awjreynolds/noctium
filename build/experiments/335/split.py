import argparse
import ast
from collections import Counter
from difflib import unified_diff
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path("Noctium/Frontend/Core.lean")
DIR = ROOT.with_suffix("")
NS = "Frontend.Core.Internal"


ROOTS = ("Contract", "Commands", "ModuleCommands")
OPENS = "open Lean Elab Command\nopen Noctium.Frontend.Core.Internal Noctium.Surface\n"
SCOPES = {"sourceTypeDeclared", "elabHelperCircuit", "elabGenericHelperCircuit", "elabControlPlan", "elabModuleSource"}


def declarations(source):
    header, marker, body = source.partition("namespace Noctium\n")
    if not marker or any(line and not line.startswith("import ") for line in header.splitlines()):
        raise SystemExit("expected only imports before namespace Noctium")
    if not body.endswith("end Noctium\n"):
        raise SystemExit("expected final end Noctium")
    body = body.removesuffix("end Noctium\n")
    body = body.replace(f"namespace {NS}\n\nstructure ContractState", "structure ContractState")
    body = body.replace(f"end {NS}\n\n@[command_elab contractCommand]", "@[command_elab contractCommand]")
    if not body.startswith(OPENS):
        raise SystemExit("review namespace prefix")
    body = body.removeprefix(OPENS)
    matches = list(re.finditer(r"^\S.*", re.sub(r"/--.*?-/", lambda m: " " * len(m[0]), body, flags=re.S), re.M))
    starts = []
    pending = None
    for match in matches:
        line = match[0]
        if pending and (match.start() != pending.end() + (2 if pending[0] == "open scoped Noctium" else 1)
                        or line.startswith(("open ", "set_option ", "--", "where", "termination_by "))):
            raise SystemExit(f"unsupported declaration prefix: {pending[0]}")
        if line == "open scoped Noctium" or (line.startswith("set_option ") and line.endswith(" in")):
            pending = match
            continue
        if line.startswith(("open ", "set_option ")):
            raise SystemExit(f"unsupported declaration prefix: {line}")
        if line.startswith(("--", "where", "termination_by ")):
            continue
        decl = re.match(r"(?:@\[.*?\] )?(?:private )?(?:partial |unsafe )?(?:structure|inductive|def|initialize|abbrev|declare_syntax_cat) ([^ :]+)", line)
        if decl:
            name = decl[1]
        elif line.startswith("scoped syntax "):
            named = re.match(r"scoped syntax \(name := (\S+?)\)", line)
            rule = re.match(r"[^\n]*(?:\n +[^\n]+)*", body[match.start():])[0]
            name = named[1] if named else "syntax." + hashlib.sha256(rule.encode()).hexdigest()[:12]
        else:
            raise SystemExit(f"unrecognized top-level command: {line}")
        if pending and pending[0] == "open scoped Noctium" and name not in SCOPES:
            raise SystemExit(f"unexpected scope prefix before {name}")
        pending = None
        pos = match.start()
        prefix = re.search(r"(?:^/--(?:(?!-/).)*?-/\n|(?:^--[^\n]*\n)+|^set_option [^\n]+\n)\Z", body[:pos], re.M | re.S)
        starts.append((name, prefix.start() if prefix else pos))
    if pending:
        raise SystemExit(f"trailing declaration prefix: {pending[0]}")
    return [(key, body[start:end]) for (key, start), (_, end) in zip(starts, starts[1:] + [("", len(body))])]


PARTS = {
    "Registry": ("", "Store circuit, witness, migration, control and module registrations.", """
        CircuitInfo circuitRegistry migrationRegistry
        controlRegistry WitnessInfo ModuleSourceInfo ModuleBuildInfo
        ModuleCircuitBuildInfo ModuleBuildOutput witnessRegistry moduleSourceRegistry
        moduleBuildRegistry
    """),
    "Grammar": ("Registry", "Define contract syntax, state forms, statements and command spellings.", """
        noctiumEnumTypeCommand noctiumUIntTypeCommand +isNamedType
        nlcstmt syntax.697ec688af82 syntax.3134f9b6ee79 syntax.931c453d3778
        circuitCallWithMessage syntax.0aca7a9b1714 syntax.4a3342fb7eb2 circuitCommand
        nlstate syntax.30cf51c297b8 syntax.72ae948cdd36 syntax.c65d1a9b88b6
        syntax.89d75ffe7524 nlconstructorparam syntax.e8ba8427e274 syntax.c69391043b40
        noctium_bind_pattern noctium_bind_field syntax.0c77d3bb37d0 syntax.2fde18e06e31
        syntax.6fe3e14da2cb syntax.dce6a48f1059 syntax.f7446de402f5 syntax.09fbd4b6d7d2
        nlconstructorinit syntax.442b2d18701f syntax.22aa69f1ad72 syntax.9dc069e54451
        syntax.02ddc4c98328 syntax.65ccb441e1fc syntax.c55dc339fd56 syntax.4369f99c7898
        syntax.58bec9e3077d syntax.95c4249bf3e8 syntax.f025d3ed3445 syntax.5cea381c35b3
        syntax.0c747f9cbbbe syntax.79f698245132 syntax.2c015930abac syntax.1fd8d04e8fb7
        syntax.fbd3e79ed81d syntax.d1fb2f3a7e2e unclosedConstructor syntax.7f2918d84afe
        syntax.27df3cf68a59 syntax.99e57b672799 syntax.225410b86f16 syntax.196b191da2ce
        nlcompositefield syntax.fc4acbec0374 syntax.95b52095e325 nlmerkleafield
        syntax.e19ea1c32b1d syntax.9a6b7a55c860 nlmaprecordtail syntax.fcdd568f5071
        syntax.66cf0ed961e7 syntax.90aec160116a syntax.b616c51eb1e2 syntax.d24e0687e4c9
        nlrecordmaptail syntax.e68a6eeb0832 syntax.f583a7cb9fbb syntax.e78ad83c5b85
        syntax.c11d59dc5342 nlmapsettail syntax.1ebe81d6c415 syntax.93163107282d
        syntax.8c410c200e90 syntax.21a191c30ae2 syntax.d7428728fe76 syntax.7fbd4aad5320
        syntax.86ec00bb2ddd nlmerklespec syntax.f0bb6ff1513d syntax.ec00daacd870
        syntax.ab581b23f981 syntax.a9fe0048e259 syntax.589ff8f66d5c syntax.fe76212ff81e
        syntax.e4b66b020bb0 syntax.a77f2580ae56 syntax.c4ac98500368 syntax.52f8e1a11316
        syntax.c58601fb5c64 syntax.6890ca44f8ab syntax.8b0b11d4cca9 syntax.e13eeea98e5b
        syntax.b1fbb152b840 syntax.20cc86e165da syntax.683ed9fed9be syntax.106d3b909b22
        syntax.3baf221e258d syntax.cd478bdd5f1c syntax.ef0afbc6a8a3 syntax.3e62f065bb8d
        syntax.5b59dac7060c syntax.c2539030600b syntax.9a2fc21aa9d2 syntax.9a4a0b58fc41
        syntax.fed7286109d0 syntax.ca6adcec43e5 syntax.6c6e5711cf31 syntax.216431705a75
        syntax.48e69f8229eb syntax.840184690ee9 nlleaves syntax.4e04512210e3
        syntax.e5d8c26635ff syntax.28abb50929c5 syntax.dfa123734dcb syntax.f4ced64ea273
        syntax.9631a10180e6 syntax.874d81b268d2 syntax.5a2132d231ca syntax.74277ec0e674
        syntax.7462a73935da syntax.25fb14926e59 syntax.0716554f5ef7 nlledgervalue
        syntax.3dcc6b571508 syntax.d3df34c462f8 nlpath syntax.5d015c4a9a1b
        syntax.6a3f3fabc5fd nlrecordmapkeysteps syntax.7527241b0548 syntax.16e5a80e33b3
        nlrecordmapkeypath syntax.587159573df4 nlupdate syntax.2b222e5e726b
        syntax.b1ffd4753476 syntax.1b586b79d85f syntax.6f92720db9f4 syntax.cbdbbe027896
        syntax.0010f09ae33f syntax.bcbc585b8c1a syntax.f248e28070bf syntax.f867b73c7a27
        syntax.4d8b880b95e1 syntax.b6717560195b syntax.f96566d2690c nleventfield
        syntax.f495b7739a8d syntax.84d0405e3766 syntax.82f1b09d999a nleffect
        syntax.d2e2de14ff60 syntax.7b60744e6e88 syntax.c1aaed57939e syntax.7692758210cf
        syntax.5400f58a0ca4 syntax.caace2208bc6 syntax.12651c93aa56 syntax.ab3b7d95ddee
        syntax.d5f02892ca0e syntax.f7e588017841 syntax.8681d69f4855 syntax.cecf2ee81dd9
        syntax.3ce82d721e55 syntax.4f3ee58f918a syntax.976f1e09cc56 syntax.4a16713f1625
        syntax.a98c801ccdc3 syntax.64f5ea003ac3 syntax.d29c6f79a367 syntax.515f87ccabb1
        syntax.60ac908af10e syntax.2bd90db89233 syntax.4becff5c85ab syntax.9906f6849002
        syntax.b804c4e27702 syntax.b0b3f6d26675 syntax.ecad1754459c syntax.401296d131f3
        syntax.a36980d71fae syntax.42949d82dd7a syntax.04aa9aee2a1e syntax.77bf3befce08
        syntax.53b33228db04 syntax.54c5fa631273 syntax.fedc2622f813 syntax.0223ee51495f
        syntax.7c31112f54c5 syntax.0b5d2be3c9c5 syntax.e8a7ad5368c2 syntax.3d5880678063
        syntax.ce52467f1bf3 syntax.53123d6d634f syntax.4658fceb68ca syntax.01e7291376f4
        syntax.18b02c981ccc syntax.a1a26c0eefdc syntax.7728e92fd4d0 syntax.de58ffff4c8d
        syntax.c73a10dc762d syntax.c24dfb25423a syntax.79a3a7eeecc6 syntax.258b14c44ed6
        syntax.576c929a27ec syntax.aafea16b0893 syntax.4ecb5afa7b08 syntax.d561b5b5133e
        syntax.6900c0fb2ef4 syntax.8db3803b77b5 syntax.0e1f23d40af9 syntax.61d5e69df040
        syntax.8716864d89c9 syntax.1017b86e195f syntax.1544a4de9835 syntax.315cbd719386
        syntax.05f9648c2217 syntax.af548dc25062 syntax.995509fa2cdf syntax.9c9f706a8232
        syntax.2545df138a21 syntax.62b351227ea6 syntax.3e14cd12178a syntax.db5332833814
        syntax.636a5176c9aa syntax.1c080a084c27 syntax.4ded844eace2 syntax.5c960bd77be1
        syntax.094c90767461 syntax.dbd0c0911893 syntax.e89d5b88626f syntax.38fee5a68f5d
        syntax.62f6106c140c syntax.ea05b139e312 syntax.42bb7bd98517 syntax.570b4631f39e
        syntax.29139631b2e8 syntax.9c9e7f68cf77 syntax.e53deca92f56 syntax.aaee2b2aaf0b
        syntax.2ba119046ab6 syntax.086d2bf82cc1 syntax.f2ce8df3e27d syntax.b159d9ba3373
        syntax.e1ef5cb24d92 syntax.d469c3dc5ac7 syntax.4f5dbd8068e7 syntax.528dcfb56721
        syntax.9720b2ac5d68 syntax.51785957f104 syntax.d36c7b1ff6c3 syntax.8508eadc3e8b
        syntax.1400db0ae7d4 syntax.45a62e9048f7 syntax.53c80dd805b5 syntax.3e8e65986b36
        syntax.3ef45d1108ab syntax.057e57db236d syntax.095d7295136f syntax.ff9557fc227a
        syntax.9d6b2a0cde97 syntax.7f9742aa790f syntax.9f3e52022cc2 syntax.ab96c4813a6c
        syntax.e0b7d05be05c syntax.9d0b81d6baf9 syntax.680ec74b463e syntax.46731f2524e5
        syntax.b0f12bfdb8f7 syntax.c013c66118c5 syntax.489e875591f9 syntax.2317a6696ef4
        syntax.f96c2e34235a syntax.1b917e23364d syntax.60d397f0cbd8 syntax.d6080e886517
        syntax.df4649761316 syntax.601d5e6e92ec syntax.b5eaa4d9f86b syntax.2d20a06cb77b
        syntax.73696ef057f3 syntax.65a1f2568c7f syntax.a257531bea9b syntax.dae67d10e669
        syntax.a563a04fa9fc nlcoinrecipient syntax.3af2f130b9db syntax.de018468753f
        syntax.94766774ce61 syntax.8db8e035f9c0 syntax.d5247a86fea3 syntax.63919bda9bce
        syntax.d149d2450a23 syntax.e0d50fe0bf90 syntax.ed49e4a0623a syntax.9094e50082b6
        nlstatement syntax.f15a72cdc8ec syntax.1a0c80264b47 syntax.c0e77dbb1261
        syntax.c3bfa5cf2f22 syntax.ea0cd1ecb29d syntax.ab1973c898d6 syntax.a1b2f40fcecb
        entryCallWithMessage syntax.2a8f3198d713 syntax.bc00ce8bd891 syntax.ef798fe0247c
        syntax.de9b3cbe1b00 syntax.f33037ae0587 constructorCallWithMessage syntax.6e220902b5c9
        syntax.8cf0a4f42c43 syntax.1c5ee4618d45 syntax.8a86f3808509 syntax.453879eb5afc
        syntax.13f2249f1908 syntax.152a106e1cbf syntax.2c64b92bd1a6 nlreturn
        syntax.80d03a782809 syntax.3ce55bfd67be syntax.38a0808d6aca syntax.e959ffc8d3e2
        nlfunctionparam syntax.f2cc87b6e32d nlentry syntax.069a970c5789
        syntax.803d8e95ab25 syntax.c8b6ff23835a syntax.a6962782fd7d contractCommand
        nlmigrationcell syntax.9bfdc0bd5c70 syntax.275bfb497d6a migrationCommand
        nlinterfacefield syntax.d2c860393bdb nlinterfacevalue syntax.cb0d43d9f7ed
        syntax.284a9a8d76e4 nlinterfaceentry syntax.2153f2976482 interfaceCommand
        implementsCommand
    """),
    "Expressions": ("Grammar", "Check source types, tuples, interface values and circuit expressions.", """
        sourceTypeDeclared elabNoctiumEnumType elabNoctiumUIntType +CircuitTupleInput
        +circuitTupleInputFields? +resolveCircuitTupleProjections +elaborateInterfaceValues
        +syntaxIdentifiers +walk +checkedPlainly +checkedIn
        +checkedExpression +CircuitNominalEnv +circuitNominalEnvironment +bindCircuitNominal
        +bindNominalEnum +nominalEnumForSourceExpression

        +bindContractRef +checkedContractRef +checkedValue
        +checkedSourceValue
    """),
    "Paths": ("Expressions", "Check ledger payloads and lower tree, collection and Merkle paths.", """
        +checkedLedgerFieldValues +lowerTreePath +pathKeysTerm +lowerCollectionEntryPath
        +sourcePathParts recordMapKeySteps +recordMapPathParts +lowerMerkleTreePath
        +treeStateSchema +statePathSchema +numberedComponent
    """),
    "Circuits": ("Expressions", "Check circuit disclosure, address traces and assertions and elaborate circuit declarations.", """
        +ensureFresh +failDisclosure +checkGeneratedCircuit isCompactKey
        supportsCompactKeys hasCompactTreeKey warnUninitializedCells +checkGeneratedContract
        authorizeCommitmentOutput +withContractAddresses
        assertionRegistry circuitScope +LedgerFunction sourceAssertion? +sourceAssertions
        +registerAssertions failedDeclarations hasFailedDeclaration checkContractSyntax
        +elaborateDeclaration elabCircuit
    """),
    "Entry": ("Paths Circuits", "Own EntryEffects, CoinBinding, entry scopes, guards and nominal path adapters.", """
        +CircuitInfo.readableInputs +addReferences quoteSourceExpression +addLogicalReferences
        +addReferenceAs +MerkleLeafType +OptionalRecordHead +CollectionNominals
        +CollectionNominals.isEmpty +directNominalUIntMaps +directNominalFieldMapLabels +CoinBinding
        +CoinBinding.condition +EntryEffects +EntryEffects.addressTraces +EntryEffects.scope +EntryEffects.plainScope +elaborateLedgerFieldValues
        firstToken? +startsWith +whenCondition? +constructorGuardTerm
        +elaborateConstructorRecordListPush +elaborateRecordMapKeyFields +EntryEffects.collectionNominals +checkedRootMapKey
        +lowerMapPath +lowerListPath +counterPathTerm +lowerMapEntryPath
        +checkedMapValue +nominalBytes32Of +requireNominalBytes32Argument +boolLiteralValue?
        +checkUnshieldedRecipientTag +addNominalBytes32Binding +effectGuardTerm
    """),
    "MerkleLeaves": ("Entry", "Encode Merkle leaf values and lower typed tree writes.", """
        merkleForeignFieldWidths +merkleLeafWidth concatMerkleLeafBytes encodeMerkleLeafScalar
        +merkleLeafHash +merkleLeafValues +merkleWriteTerm +elaborateTypedMerkleWrite
    """),
    "Operations": ("MerkleLeaves", "Bind ledger reads and lower counters, lists, token mints and resets.", """
        +chooseBranchLocalName +freshReadName +bindReadName +bindLedgerRecordFields
        +elaborateTokenBalanceRead +elaborateBlockTimeRead +elaborateUnshieldedMintTo +elaborateCounterLessThan
        +bindMapRead +elaborateTreeRead +elaborateCounterBound +elaborateCounterAdjust
        +elaborateListLength listElementTypeTerm +elaborateListHead +listLengthIsZero
        +elaborateListHeadOrDefault +elaborateListPushFront +elaborateListPopFront +collectionResetTerm
        +zeroLedgerFieldValues +elaborateReset
    """),
    "Records": ("Operations", "Lower defaults, sets, composite writes and named record lookups.", """
        +elaborateMapDefault +elaborateRecordMapDefault +elaborateCompositePathWrite +elaborateMapRemove
        +elaborateSetInsert +recordSetKeyValuesAt recordSetKeyValues +elaborateRecordSetMember
        +elaborateRecordSetMutation +elaborateNestedRecordSetMember +elaborateNestedRecordSetMutation recordMapFieldsAt
        recordMapKeyValuesAt +nestedRecordMapAt +nestedRecordMapCompositeAt +elaborateRecordMapMember
        +elaborateRecordMapRead recordMapCompositeFieldsAt +elaborateRecordMapCompositeRead +elaborateRecordMapCompositeWrite
        +elaborateRecordMapWrite +elaborateRecordMapRemove +mapError +elaborateNamedPathRead
    """),
    "Events": ("Operations", "Resolve commitment claims and encode event payloads.", """
        +claimedCommitment +claimsByReference +wrapClaimDisclosures eventKind
        serializeEventField concatenateEventFields +elaborateEvent
    """),
    "Coins": ("Operations", "Track shielded coin ownership, checkpoints, spending, merging and minting.", """
        +ShieldedCoinTerms
        +shieldedReturn shieldedAddress +mentionsValue EntryEffects.isOwnAddress
        coinMaximum coinFieldNames coinField +coinPayload
        ShieldedCoinTerms.bindings +EntryEffects.addCoin +EntryEffects.bindCoin +EntryEffects.dropUnused
        +EntryEffects.takeCoin EntryEffects.takeSpendable +EntryEffects.passCheckpoint +unusedCoinError
        +EntryEffects.pushEffect guardWithin bytes32Equal claimOwnCoin
        payOwnCoin CoinRecipient CoinRecipient.isOwn EntryEffects.settlesOwn
        payCoin coinRecipient offeredCoinFields +plainCoinTerms
        +leafExpressions +elaborateReceiveCoin spendCoin +elaborateSendCoin
        +elaborateMergeCoins +elaborateMintCoin
    """),
    "Effects": ("Records Events Coins", "Lower ledger effects, commitment claims and event emissions.", """
        +elaborateEffect
    """),
    "NominalPositions": ("Entry", "Check nominal field positions in map paths, set keys and effects.", """
        hasNominalFieldRootRecordMapKey hasNominalFieldRecordSetKey hasNominalFieldRootScalarSetKey hasNominalFieldRootScalarSetPath
        +isRootScalarMap isTwoKeyScalarMap hasNominalFieldRootScalarMapPath hasNominalFieldTwoKeyScalarMapPath
        hasNominalFieldTwoKeyScalarMapParentPath +hasOnlyCheckedNominalFieldPosition
    """),
    "CoinState": ("Effects", "Read and update stored coins and dispatch entry effects.", """
        CoinStore indexedPath
        keyedCoinStore coinStore? requireUnusedKey elaborateCoinStore
        CoinSetOperation coinSetOperation? elaborateCoinSet coinRead?
        keepsCoinType elaborateCoinState +elaborateEntryEffect
    """),
    "Statements": ("CoinState NominalPositions", "Thread entry state through local bindings, loops, calls and statement recursion.", """
        bindLedgerLocal ledgerLoop? bindLedgerIteration
        elaborateCall +elaborateStatements
    """),
    "Returns": ("Coins", "Build Maybe, Either, coin and ordinary entry returns.", """
        maybeReturnBinding sourceSpanValueTerm maybeCompositeTypeTerm returnMaybeListFieldTySupported
        flatMaybeRecordId maybeRecordTypeId recordMaybeEnvironment elaborateRecordMaybeReturn
        elaborateMaybeReturn scalarDefault elaborateEitherReturn returnCoin
        +elaborateReturns
    """),
    "Fields": ("Operations", "Decode ledger records and composite Merkle fields.", """
        +readMerkleCompositeField elaborateTypedLedgerFields +nestedRecordFieldCount +elaborateTypedLedgerRecord
        +elaborateNamedRecord
    """),
    "ConstructorInputs": ("Fields", "Read constructor patterns, scalar list declarations, witnesses and initializer operands.", """
        +ConstructorPatternProjection constructorPatternLeaf +constructorPatternProjections
        +elaborateScalarListDecl +constructorWitnessTerm +constructorCallerBindings? +constructorStatement?
        +constructorMerkleAction? +cellReads +duplicateInitializer
    """),
    "Constructor": ("Statements ConstructorInputs", "Check constructor inputs and elaborate state initialization.", """
        +elaborateConstructor
    """),
    "Storage": ("ConstructorInputs", "Expand Merkle, aggregate and coin state schemas and imported map types.", """
        checkMerkleLeafWidth +readMerkleSpec +merkleDeclaration? +elaborateMerkleState
        coinRecordFields expandCoinRecordTail expandCoinSetTail expandCoinKeyTail
        ledgerAggregateFields +expandLedgerAggregate +expandCoinState +nestedRecordSetSchema
        +readMapRecordTail +RecordMapTailValue +readRecordMapTail +readCollectionScalarSourceType
        +readMapSetTail +checkedRootNativeVectorKeyLayout importedModuleTypeInfo? +importedRecordSetSchema?
    """),
    "EntryChecks": ("Grammar", "Check names, resolve entry circuits and restrict ledger function bodies.", """
        +checkEntryName +entryCircuit +checkLedgerFunctionBody
    """),
    "StateDeclarations": ("Storage", "Resolve state declarations into schema, field types and constructor syntax.", """
        ContractState readContractState
    """),
    "Contract": ("Returns Constructor EntryChecks StateDeclarations", "Bind helpers, entries and constructor and register the checked contract.", """
        elabContract
    """),
    "Commands": ("Operations", "Register migration, interface, helper, control and witness commands.", """
        bindPriorCell checkGeneratedMigration elabMigration elabContractInterface
        elabContractImplementation helperCircuitCommand elabHelperCircuit genericHelperCircuitCommand
        elabGenericHelperCircuit componentCircuitCommand elabComponentCircuit controlPlanCommand
        elabControlPlan witnessCircuitCommand genericWitnessCircuitCommand registerWitnessCircuit
        elabWitnessCircuit elabGenericWitnessCircuit
    """),
    "ModuleCommands": ("Circuits", "Rebuild module sources and emit specialized declarations.", """
        moduleProgramDeclName moduleCircuitDeclName circuitDeclaration moduleCapabilities
        moduleRegistryForBuild rebuildModuleBuild nameTerm moduleRegistryTerm
        moduleSourceProgramsTerm moduleSpecializeTerm moduleProgramBodyTerm moduleCircuitBodyTerm
        moduleSourceCommand elabModuleSource moduleTypeCommand elabModuleType
        moduleContractCommand elabModuleContract
    """),
}


def validate(actual, expected):
    problems = []
    for label, entries in [("two parts or repeated table entry", expected), ("duplicate declaration", actual)]:
        problems.extend(f"{label}: {k}" for k, n in Counter(entries).items() if n > 1)
    problems.extend(f"in no part: {k}" for k in sorted(set(actual) - set(expected)))
    problems.extend(f"does not exist: {k}" for k in sorted(set(expected) - set(actual)))
    if actual != expected or problems:
        diff = unified_diff(expected, actual, "table", "Core", n=1, lineterm="")
        raise SystemExit("\n".join(problems + ["check declaration order", *diff]))


def split(source, parts=PARTS):
    pending = list(ROOTS)
    reached = set()
    while pending:
        name = pending.pop()
        if name not in parts:
            raise SystemExit(f"unknown part: {name}")
        if name not in reached:
            reached.add(name)
            pending.extend(parts[name][0].split())
    if missing := sorted(parts.keys() - reached):
        raise SystemExit("unreachable parts: " + ", ".join(missing))
    rows = declarations(source)
    table = [name for _, _, names in parts.values() for name in names.split()]
    validate([k for k, _ in rows], [k.removeprefix("+") for k in table])
    bodies = dict(rows)
    moved = {k[1:] for k in table if k.startswith("+")}
    files = {}
    for part, (deps, _, keys) in parts.items():
        content = "".join(f"import Noctium.Frontend.Core.{d}\n" for d in deps.split())
        content = content or source.split("namespace Noctium")[0].rstrip() + "\n"
        content += "\nnamespace Noctium\nopen Lean Elab Command\nopen Noctium.Frontend.Core.Internal Noctium.Surface\n"
        if deps:
            content += "open scoped Noctium\n"
        content += "\n"
        internal = False
        for key in keys.split():
            name = key.removeprefix("+")
            block = bodies[name]
            inside = name.split(".")[0] in moved or name in moved or part == "StateDeclarations"
            if inside != internal:
                content += ("namespace " if inside else "end ") + NS + "\n\n"
                internal = inside
            if name in moved:
                block, count = re.subn("^private ", "", block, count=1, flags=re.M)
                if not count:
                    raise SystemExit(f"expected private declaration: {name}")
            if name == "MerkleLeafType":
                if not block.endswith("  deriving BEq\n\n"):
                    raise SystemExit("review the public MerkleLeafType equality instance")
                block = block.removesuffix("  deriving BEq\n\n")
                block += f"\nend {NS}\n\nderiving instance BEq for MerkleLeafType\n\nnamespace {NS}\n\n"
            if name == "elabContract":
                block = block.replace("info.readableInputs", NS + ".CircuitInfo.readableInputs info")
            content += block
        if internal:
            content += f"end {NS}\n\n"
        content += "end Noctium\n"
        if len(content.encode()) > 50000:
            raise SystemExit(f"{part} exceeds 50000 bytes")
        files[DIR / f"{part}.lean"] = content
    return files


def target(case, message, files):
    if len(case) == 4:
        return None
    old = case[int(message)]
    if isinstance(old, tuple):
        old = old[0]
    needle = case[2].replace("«HERE»", old) if len(case) == 3 and case[2] else old
    matches = [p for p, content in files.items() for _ in range(content.count(needle))]
    if len(matches) != 1:
        raise SystemExit(f"expected one mutation site for {needle!r}, found {matches}")
    return str(matches[0].with_suffix("")).removeprefix("Noctium/")


def mutations(files):
    for path in [Path("scripts/lean-mutations.py"), Path("scripts/frontend_message_cases.py")]:
        if not path.exists():
            continue
        lines = path.read_text().splitlines(keepends=True)
        for node in ast.parse("".join(lines)).body:
            if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
                call = node.value
                if not isinstance(call.func, ast.Name) or call.func.id not in ("frontend_group", "frontend_messages"):
                    continue
                if ast.literal_eval(call.args[1]) != "Frontend/Core" or not isinstance(call.args[-1], ast.List):
                    continue
                cases = call.args[-1]
                message = call.func.id == "frontend_messages"
            elif isinstance(node, ast.Assign) and path.stem == "frontend_message_cases" and ast.unparse(node.targets[0]) == "CORE":
                cases, message = node.value, True
            else:
                continue
            for item in cases.elts:
                case = ast.literal_eval(item)
                if site := target(case, message, files):
                    i = item.end_lineno - 1
                    offset = item.end_col_offset - 1
                    line = lines[i].encode()
                    extra = (", None" if len(case) == 2 else "") + ', "' + site + '"'
                    lines[i] = (line[:offset] + extra.encode() + line[offset:]).decode()
        text = "".join(lines)
        if path.name == "lean-mutations.py" and len(text.encode()) > 50000:
            other = path.with_name("frontend_message_cases.py")
            start = 'frontend_messages("frontCoreMsg", "Frontend/Core", '
            if other.exists() or start + "[" not in text:
                raise SystemExit("review oversized mutation reader")
            before, cases = text.split(start, 1)
            entries, rest = cases.split("\n])", 1)
            yield other, "CORE = " + entries + "\n]\n"
            text = before.replace("import helper_mutations", "import frontend_message_cases\nimport helper_mutations")
            text += start + "frontend_message_cases.CORE)" + rest
        yield path, text
    path = Path("scripts/lean-call-mutations.json")
    text = path.read_text()
    for group in json.loads(text):
        if group["module"] != "Frontend/Core":
            continue
        for case in group.get("changes", group.get("messages")):
            if site := target(case, "messages" in group, files):
                old = json.dumps(case, ensure_ascii=False)
                if text.count(old) != 1:
                    raise SystemExit(f"ambiguous JSON entry: {old}")
                text = text.replace(old, old[:-1] + (", null" if len(case) == 2 else "") + ', "' + site + '"]')
    yield path, text


def coverage():
    path = Path("tests/SyntaxFormCoverage.lean")
    text = path.read_text()
    owners = {k.removeprefix("+"): part for part, (_, _, keys) in PARTS.items() for k in keys.split()}

    def route(match):
        return f"file := `Noctium.Frontend.Core.{owners[match[2]]}{match[1]}{match[2]}"

    text = re.sub(r"file := `Noctium\.Frontend\.Core(,?\s+function := `)(\w+)", route, text)
    before = """private def inFile (file walk : Name) : Name :=
  Name.num (`_private ++ file) 0 ++ `Noctium ++ walk"""
    after = """private def inFile (file walk : Name) : MetaM Name := do
  let env ← getEnv
  let some idx := env.getModuleIdx? file | throwError "missing module {file}"
  if file == `Noctium.Authoring then
    return Name.num (`_private ++ file) 0 ++ `Noctium ++ walk
  let mut pending := #[``Noctium.elabContract, ``Noctium.elabCircuit]
  let mut seen : NameSet := {}
  let mut candidates := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some owner := env.getModuleIdxFor? name | continue
    unless (`Noctium.Frontend.Core).isPrefixOf env.header.moduleNames[owner.toNat]! do continue
    if owner == idx && name == name.getPrefix ++ walk then candidates := candidates.push name
    let some info := env.find? name | continue
    pending := pending.push (Compiler.mkUnsafeRecName name)
    if let some value := info.value? (allowOpaque := Bool.true) then
      pending := pending ++ value.getUsedConstants
  let #[found] := candidates | throwError "expected one {walk} in {file}, found {candidates}"
  return found"""
    if before not in text or "let core := inFile `Noctium.Frontend.Core" not in text:
        raise SystemExit("review syntax form coverage readers")
    text = text.replace(before, after).replace("(inFile walk.file walk.function)", "(← inFile walk.file walk.function)")
    text = text.replace("let function := if walk.file.isAnonymous then walk.function else inFile",
                        "let function ← if walk.file.isAnonymous then pure walk.function else inFile")
    text = text.replace("let core := inFile `Noctium.Frontend.Core",
                        "let core := fun name => inFile (if name == `elaborateEffect then\n"
                        f"    `Noctium.Frontend.Core.{owners['elaborateEffect']} else `Noctium.Frontend.Core.{owners['elaborateCoinState']}) name")
    text = text.replace("(core outer)", "(← core outer)").replace("(core inner)", "(← core inner)")
    return path, text


def readers(files):
    yield coverage()
    rows = "".join(f"| [`{name}.lean`]({name}.lean) | {purpose} Imports {imports or 'the original dependencies'}. |\n"
                   for name, (imports, purpose, _) in PARTS.items())
    edits = {
        "CONTRIBUTING.md": [("[Core.lean](Noctium/Frontend/Core.lean) | The syntax", "[Grammar.lean](Noctium/Frontend/Core/Grammar.lean) | The syntax")],
        str(DIR / "README.md"): [
            ("Core.lean elaborates the direct form of a contract. The expression families stand here. Their grammar is in `Frontend/Syntax`, their readers are in `Frontend/Surface/`.", "[`../Core.lean`](../Core.lean) imports Contract, Commands and ModuleCommands.\n\n"
             "Follow `Circuits` to [the disclosure checks](../../Disclosure.lean). "
             "For coin rules, see `Storage` for declarations, `Coins` for ownership, `CoinState` for storage and `Returns` for returns.\n\n"
             "Add a statement to `nlstatement` in `Grammar` and lower the statement in `Statements`. "
             "For a new expression, add grammar in `Frontend/Syntax/`, a reader in `Frontend/Surface/` and lowering in the matching `Expression/` family."),
            ("| `../Core.lean` | Entries, state, effects and the expressions that no family file holds |\n", rows)],
        "docs/review/core-promises.txt": [("Core.lean#entryCircuit", "Core/EntryChecks.lean#entryCircuit"),
                                          ("Core.lean#elaborateCompositePathWrite", "Core/Records.lean#elaborateCompositePathWrite")],
        "docs/review/core/lines.json": [("Core.lean#elaborateCompositePathWrite", "Core/Records.lean#elaborateCompositePathWrite")],
        "docs/review/reading-path.md": [("In Noctium/Frontend/Core.lean read the insert branches near 5414, then elaborateCompositePathWrite at 4189. Follow lowerTreePath and elaborateLedgerFieldValues.",
                                         "In Noctium/Frontend/Core/ read the insert branches in Effects.lean, then elaborateCompositePathWrite in Records.lean. Follow lowerTreePath in Paths.lean and elaborateLedgerFieldValues in Entry.lean.")],
        "docs/compiler.md": [("[Core.lean](../Noctium/Frontend/Core.lean)", "[Core elaboration](../Noctium/Frontend/Core/README.md)")],
        "docs/designs/code-map.md": [("Frontend/Core.lean turns syntax into typed terms.", "[Frontend/Core](../../Noctium/Frontend/Core/README.md) turns syntax into typed terms. Start with Grammar for syntax, StateDeclarations for storage and Contract for entries.")],
        "docs/development/module-quotation.md": [("Frontend/Core.lean)", "Frontend/Core/ModuleCommands.lean)")],
        "docs/designs/source-file-parts.md": [("- `Frontend/Core.lean`: Syntax with the registries 28 to 841. Commands for helpers, witnesses and modules 9227 to the end", "- [Frontend/Core](../../Noctium/Frontend/Core/README.md) has 25 parts for grammar, elaboration and commands."),
                                              ("`Frontend/Core.lean` reads both through it. Give `Core.lean` a direct import when it divides.", "`Frontend/Core/Registry.lean` reads both through it.")],
        "docs/designs/source-file-size.md": [("| `Frontend/Core.lean`, 578 KB | 318 | 207 → 149 | `Syntax` and `Commands` leave now (7 names). The rest by effect family, later |",
                                             "| [Frontend/Core](../../Noctium/Frontend/Core/README.md) | 25 parts | Under 50 KB each | Core.lean imports the three command modules |")],
        "scripts/check-language.py": [("Frontend/Core.lean", "Frontend/Core/Events.lean")],
    }
    for path, old, part, name in [
        ("docs/research/contract-interface-width.md", "8113", "Commands", "elabContractImplementation"),
        ("docs/designs/source-to-circuit-proof.md", "7776", "Contract", "elabContract"),
    ]:
        lines = files[DIR / f"{part}.lean"].splitlines()
        line, = [i for i, s in enumerate(lines, 1) if f"def {name} " in s]
        edits[path] = [(f"Core.lean#L{old}", f"Core/{part}.lean#L{line}")]
    if "frontend_message_cases.py" not in Path("scripts/README.md").read_text():
        edits["scripts/README.md"] = [("`lean-mutations.py`", "`lean-mutations.py`, `frontend_message_cases.py`")]
    for path, changes in edits.items():
        text = Path(path).read_text()
        for old, new in changes:
            if text.count(old) != 1:
                raise SystemExit(f"{path}: review changed reader: {old}")
            text = text.replace(old, new)
        yield Path(path), text


def inventory(files):
    sys.path.insert(0, str(Path("scripts").resolve()))
    from code_rules.families import walk_hits
    from code_rules.lean import lean_hits
    path = Path("scripts/code_rules/known-hits.json")
    known = json.loads(path.read_text())
    old = known.pop(str(ROOT))
    if "scripts/lean-mutations.py" in known:
        known["scripts/lean-mutations.py"].pop("oversized-file", None)
        if not known["scripts/lean-mutations.py"]:
            del known["scripts/lean-mutations.py"]
    totals = Counter()
    with tempfile.TemporaryDirectory() as temp:
        for file, text in files.items():
            copy = Path(temp) / file
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_text(text)
        walks = list(walk_hits(Path(temp), list(map(str, files))))
    for file, text in files.items():
        counts = Counter()
        for hit in [*lean_hits(str(file), text), *(hit for hit in walks if hit.path == str(file))]:
            counts[hit.rule] += hit.count
        if counts:
            known[str(file)] = dict(sorted(counts.items()))
            totals.update(counts)
    for rule in sorted((old.keys() | totals.keys()) - {"oversized-file"}):
        exported = rule == "private-doc" and totals[rule] < old.get(rule, 0)
        if totals[rule] != old.get(rule, 0) and not exported:
            raise SystemExit(f"review changed {rule}: {old.get(rule, 0)} to {totals[rule]}")
    rows = [f"{json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(known.items())]
    return path, "{\n" + ",\n".join(rows) + "\n}\n"


def support(files):
    pins = {str(p): hashlib.sha256(text.encode()).hexdigest() for p, text in sorted(files.items())}
    path = Path("docs/review/core/sources.json")
    sources = json.loads(path.read_bytes())
    if pins.keys() & sources.keys():
        raise SystemExit("review existing split source pins")
    yield path, json.dumps(dict(sorted((sources | pins).items())), indent=2) + "\n"
    path = Path("scripts/proofs/reviewed-inputs.json")
    catalog = json.loads(path.read_bytes())
    holders = [row[3] for row in catalog if row[:2] == ["R6-i0", str(ROOT)]]
    if len(holders) != 2:
        raise SystemExit("review R6-i0 readers")
    for holder in holders:
        reader = Path(holder)
        text = reader.read_text()
        start = f'    "{ROOT}":'
        if text.count(start) != 1:
            raise SystemExit(f"review support in {reader}")
        end = text.index("\n", text.index(",", text.index(start))) + 1
        extra = "".join(f'    "{p}":\n        "{digest}",\n' for p, digest in pins.items())
        yield reader, text[:end] + extra + text[end:]
    index = max(i for i, row in enumerate(catalog) if row[1] == str(ROOT)) + 1
    catalog[index:index] = [["R6-i0", p, digest, holder] for p, digest in pins.items() for holder in holders]
    yield path, "[\n" + ",\n".join("  " + json.dumps(row) for row in catalog) + "\n]\n"


def evidence():
    sys.path.insert(0, str(Path("scripts").resolve()))
    from pending_evidence import LIST, source_digest
    path = Path(LIST)
    doc = json.loads(path.read_bytes())
    from subprocess import check_output
    parts = [str(DIR / f"{name}.lean") for name in PARTS]
    holders = ["docs/review/core/sources.json", "scripts/proofs/check-sdk-scalar-compiler-agreement.py",
               "scripts/proofs/check-sdk-scalar-source-reconstruction.py"]
    for name in [*parts, *holders, str(ROOT), "scripts/proofs/reviewed-inputs.json"]:
        if check_output(["git", "show", f"HEAD:{name}"]) != Path(name).read_bytes():
            raise SystemExit(f"commit the split before updating the inventory: {name}")
    existing = {item["record"] for item in doc["pending"]}
    for holder in holders:
        step = "R6-core" if holder.endswith(".json") else "R6-i0"
        for part in sorted(parts):
            digest = hashlib.sha256(Path(part).read_bytes()).hexdigest()
            if digest not in Path(holder).read_text():
                raise SystemExit(f"review {part} in {holder}")
            key = f"pin:{holder}#{part}@{digest[:12]}"
            if key not in existing:
                doc["pending"].append({"record": key, "step": step,
                                       "reason": "Replay the source checks after dividing Frontend/Core.",
                                       "digest": digest})
    doc["sources"] = source_digest(Path.cwd(), "HEAD")
    for name in ("docs/designs/code-map.md", "docs/development/module-quotation.md",
                 "docs/research/contract-interface-width.md", "docs/review/core-promises.txt",
                 "docs/review/reading-path.md", "scripts/code_rules/known-hits.json"):
        digest = hashlib.sha256(Path(name).read_bytes()).hexdigest()
        if name in doc["reviewed"]:
            doc["reviewed"][name] = digest
        for item in doc["pending"]:
            if name == item["record"]:
                item["digest"] = digest
    path.write_text(json.dumps(doc, ensure_ascii=False, indent=2) + "\n")


def check_stops(source):
    def refused(text, parts, reason):
        try:
            split(text, parts)
        except SystemExit as error:
            if reason in str(error):
                return
            raise
        raise SystemExit(f"splitter accepted a fault: {reason}")

    for before, addition in [
        ("private def checkEntryName ", "set_option maxRecDepth 2000"),
        ("private partial def readMerkleCompositeField ", "open Lean.Meta in"),
        ("set_option maxHeartbeats 1000000 in", "set_option maxRecDepth 2000 in"),
        ("private unsafe def elaborateConstructor ", "/-- Constructor. -/"),
    ]:
        if source.count(before) != 1:
            raise SystemExit(f"review prefix test site: {before}")
        refused(source.replace(before, addition + "\n" + before), PARTS, "prefix")
    parts = {}
    for part, (deps, purpose, names) in PARTS.items():
        if part == "Circuits":
            parts[part] = (deps, purpose, names.replace("elabCircuit", ""))
            parts["Orphan"] = (part, "", "elabCircuit")
        else:
            parts[part] = (deps, purpose, names)
    refused(source, parts, "unreachable parts: Orphan")
    print("PASS four declaration prefix faults and an unreachable part")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--inventory", action="store_true", help="after committing and reviewing the generated paths, refresh their inventory digests")
    args = parser.parse_args()
    if args.inventory:
        if any(not (DIR / f"{name}.lean").exists() for name in PARTS):
            raise SystemExit("commit the split before updating the inventory")
        evidence()
        return
    source = ROOT.read_text()
    files = split(source)
    check_stops(source)
    for file in files:
        if file.exists():
            raise SystemExit(f"refusing to overwrite {file}")
    changes = dict(mutations(files))
    for file, text in changes.items():
        if len(text.encode()) > 50000:
            raise SystemExit(f"{file} exceeds 50000 bytes")
    changes.update(readers(files))
    changes.update(support(files))
    path, text = inventory(files)
    changes[path] = text
    changes.update(files)
    changes[ROOT] = "".join(f"import Noctium.Frontend.Core.{part}\n" for part in ROOTS)
    print(f"{len(files)} parts, {len(changes)} files, largest part {max(len(s.encode()) for s in files.values())} bytes")
    if args.write:
        for path, text in changes.items():
            path.write_text(text)


if __name__ == "__main__":
    main()
