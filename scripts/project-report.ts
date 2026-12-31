import { createHash } from "node:crypto"
import { spawnSync } from "node:child_process"
import { copyFileSync, existsSync, lstatSync, realpathSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { basename, delimiter, dirname, join, relative, resolve, sep } from "node:path"

import { answeredSource, deploymentEvidence, missing } from "./project-deployment.ts"
import { finalizedRows, parseReplay } from "./project-receipts.mjs"
import { openProject, sessionDirectory } from "../sdk/node/project.mjs"
import type { Bundles } from "../sdk/node/project.mjs"
import { bin, cli, lean as leanCmd, library, release, releaseDigest, root, runnerPath, scratch, scripts } from "./project-host.ts"
const notPacked = "not a pack, other files in the directory are unchecked"
const summary = "Verification report. Recomputed local source, front executable and artifact hashes, theorem dependencies and available tests. This is not an audit or approval. Source proofs cover neither emitted circuits nor ledger execution."
const warning = "The project's own Lean files and imported packages run during compilation with your user rights. " +
  "They choose the contract, the calls and the source test results. Replay counts come from a separate check of those calls. " +
  "Theorem facts come from the compiled modules without a fresh kernel check. This command is no sandbox for untrusted code. Read the sources first."
const digest = (file: string) => createHash("sha256").update(readFileSync(file)).digest("hex")
function fail(message: string): never { throw new Error(message) }

function read(file: string) {
  return exact(readFileSync(file, "utf8"), file)
}

function exact(text: string, file: string) {
  const data = JSON.parse(text, (_: string, value: unknown, context?: { source: string }) => {
    if (typeof value === "number" && (!Number.isSafeInteger(value) || !/^-?\d+$/.test(context?.source ?? "")))
      fail("expected an exact integer in " + file)
    return value
  })
  const objects: Set<string>[] = []
  for (const [token] of text.matchAll(/"(?:[^"\\]|\\.)*"\s*:?|[{}]/g)) {
    if (token === "{") objects.push(new Set())
    else if (token === "}") objects.pop()
    else if (token.endsWith(":")) {
      const key = JSON.parse(token.slice(0, -1))
      const keys = objects.at(-1)!
      if (keys.has(key)) fail("duplicate field " + key)
      keys.add(key)
    }
  }
  return data
}

function briefFields() {
  return Object.keys(read(join(root, release ? "template/Brief.json" : "scripts/Brief.json")))
}

function brief(project: string) {
  const data = read(join(project, "Brief.json"))
  const fields = briefFields()
  for (const key of fields) {
    if (typeof data?.[key] !== "string" || !data[key].trim()) fail("unfilled Brief.json field " + key)
  }
  if (Object.hasOwn(data, "ruleDescriptions")) {
    const rules = data.ruleDescriptions
    if (!rules || typeof rules !== "object" || Array.isArray(rules) ||
        Object.values(rules).some(text => typeof text !== "string" || !text.trim()))
      fail("expected plain sentences in Brief.json ruleDescriptions")
    fields.push("ruleDescriptions")
  }
  return Object.fromEntries(fields.map(key => [key, data[key]]))
}

function receipt(file: string) {
  if (!existsSync(file)) return missing
  return { sha256: digest(file), ...finalizedRows(readFileSync(file, "utf8")) }
}

function execute(cmd: string, args: string[], env = process.env, input?: string) {
  const { error, status, signal, stdout, stderr } = spawnSync(cmd, args, { env, input, encoding: "utf8", maxBuffer: 64 << 20 })
  if (error) throw error
  if (status !== 0) fail([basename(cmd) + " failed with " + (signal ?? "exit " + status), stdout.trim(), stderr.trim()]
    .filter(Boolean).join("\n"))
  return { stdout, stderr }
}

const run = (cmd: string, args: string[], env = process.env, input?: string) => execute(cmd, args, env, input).stdout.trim()

function checkCompiler(imports: Set<string>) {
  if (release) return
  const targets = [...imports].filter(name => name.startsWith("Noctium."))
  try {
    run("lake", ["build", "--no-build", "--rehash", "Noctium", "noctium", ...targets])
  } catch {
    fail("missing or stale compiler modules, rebuild Noctium, noctium and imported Lean modules")
  }
}

type Files = Map<string, Buffer | string>
type Counts = { accepted: number, refused: number, refusedBeforeCircuit: number }
type Call = { operation: string, contract?: string, refused: boolean, preparationRefusal?: string, invalidPoint?: boolean, walletRule?: string }
type ReplayRecord = Call | { refusedDeployment: string, constructor: object, reason?: string } | { deployed: string, constructor: object, after: object }
type Span = { file: string, line: number, column: number }
type Assertion = { message: string, span: Span }
type AssertionRefusal = { contract?: string | null, operation: string, message: string, preparation?: string | null, invalidPoint?: boolean, wallet?: boolean }
type Kept = { alone: number, withOthers: number }
type Sample = { calls: number, tried: number, trials: number, refused: number, notRefused: Record<string, Record<string, Kept>> }

function snapshot(directory: string) {
  const files: Files = new Map()
  for (const entry of readdirSync(directory, { recursive: true, withFileTypes: true })) {
    const path = join(entry.parentPath, entry.name)
    if (entry.isFile()) files.set(relative(directory, path), readFileSync(path))
    else if (!entry.isDirectory()) fail("expected regular artifact " + relative(directory, path))
  }
  return files
}

function compileModules(project: string, work: string, deps: Record<string, string[]>, search: string) {
  const env = { ...process.env, LEAN_PATH: work + delimiter + search, NOCTIUM_USE_LEAN_PATH: "1" }
  const source: Record<string, string> = Object.create(null)
  const visiting = new Set<string>()
  let artifacts: Files = new Map()
  function build(name: string) {
    const local = name.replaceAll(".", sep)
    const file = local + ".lean"
    if (!Object.hasOwn(deps, name) || Object.hasOwn(source, file)) return
    if (visiting.has(name)) fail("import cycle at " + name)
    visiting.add(name)
    for (const dep of deps[name]) build(dep)
    const path = join(project, file)
    source[file] = digest(path)
    const output = join(work, local + ".olean")
    mkdirSync(dirname(output), { recursive: true })
    if (name === "Contract") {
      const compiled = join(work, "compiled")
      run(cli, ["compile", path, "--output", compiled], env)
      artifacts = snapshot(compiled)
    }
    run(leanCmd, ["--root=" + project, "-D", "Elab.async=false", "-o", output, path], env)
  }
  build("Contract")
  for (const name of Object.keys(deps).sort()) if (name !== "Tests") build(name)
  build("Tests")
  return { source, artifacts }
}

export const suiteCommand = (output: string) => `import Tests
import Noctium.Testing
#eval show IO Unit from do
  let some runner ← IO.getEnv "NOCTIUM_TEST_RUNNER" | throw (IO.userError "missing test runner")
  if tests.isEmpty then throw (IO.userError "empty test suite")
  let session ← Noctium.Testing.hashSession runner
  let mut rows := #[]
  let mut calls := #[]
  let mut pairs := #[]
  for test in tests do
    let label := test.kind ++ " " ++ test.name
    let (outcome, recorded) ← test.records session
    match outcome with
    | .error reason => throw (IO.userError ("suite did not pass, " ++ label ++ ": " ++ reason))
    | .ok () =>
      if recorded.any (·.isPair) then
        pairs := pairs.push (Lean.Json.mkObj [("test", .str test.name), ("trace", .arr (← Noctium.Testing.pairSteps recorded session))])
      else calls := calls ++ recorded
      let mut row := Lean.Json.mkObj [("kind", .str test.kind), ("name", .str test.name), ("result", .str "pass")]
      if let some sequence := test.sequenceResult then row := row.setObjVal! "sequence" (Lean.toJson sequence)
      rows := rows.push row
  let (changes, notices) ← Noctium.Testing.changedCallsWithNotices calls session
  IO.FS.writeFile ${JSON.stringify(output)} (Lean.Json.mkObj [("tests", .arr rows),
    ("refusals", .arr (calls.filterMap fun row => do
      let message ← row.refusalMessage
      let op ← (row.json.getObjVal? "operation").toOption
      guard ((row.json.getObjVal? "refused").toOption == some (.bool true))
      return Lean.Json.mkObj [("contract", Lean.toJson row.contractName), ("operation", op), ("message", .str message),
        ("preparation", (row.json.getObjVal? "preparationRefusal").toOption.getD .null),
        ("invalidPoint", (row.json.getObjVal? "invalidPoint").toOption.getD (.bool false)),
        ("wallet", .bool (row.json.getObjVal? "walletRule").isOk)])),
    ("pairs", .arr pairs), ("calls", .arr changes), ("unjudgedDuplicateRules", Lean.toJson notices)]).compress
`

type PairTrace = { test: string, trace: { expected?: string, left?: Call, right?: Call }[] }
type PairCounts = { accepted: number, refusedByCircuit: number, refusedBeforeCircuit: number, refusedByLedger: number }
type PairChanges = { pairs: number, refusedByLedger: number, valid: number, withoutCall: number, notTried: number,
  conditions: Record<string, { tried: number, valid: number }>, sameClaimOtherBook: string[],
  otherValidPairs: string[], notTriedNames: string[], leftOut: Record<string, { calls: number, names: string[] }> }
type Alone = Record<string, "judged" | "castFailed">
type RefusedAlone = Record<string, Alone>
type PairResult = { test: string, operations: Record<string, PairCounts & { changed?: PairChanges }>, legs: Record<string, Sample>, refusedAlone: RefusedAlone }

function sourceTests(work: string, search: string):
    { tests: object[], calls: ReplayRecord[], unjudgedDuplicateRules: string[], pairs: PairTrace[], refusals: AssertionRefusal[] } {
  const output = join(work, "calls.json")
  run(leanCmd, ["-D", "Elab.async=false", "--stdin", "source tests"],
    { ...process.env, LEAN_PATH: work + delimiter + search, NOCTIUM_TEST_RUNNER: runnerPath }, suiteCommand(output))
  return parseReplay(readFileSync(output, "utf8"))
}

function moduleFacts(project: string, modules: string[], work: string, search: string) {
  return modules.map(name => {
    const lines = run(leanCmd, ["--run", join(scripts, "ProjectAxioms.lean"), work, name, ...modules],
      { ...process.env, LEAN_PATH: search, NOCTIUM_REPORT_PROJECT: project }).split("\n")
    if (lines.length !== 3) fail("expected three rows of module facts for " + name)
    const [constructorRules, proved, read] = lines.map(line => exact(line, "module facts"))
    return { name, ...proved, ...read, constructorRules }
  })
}

export function replayCounts(calls: Call[], operation: string, contract?: string): Counts {
  const selected = calls.filter(call => call.operation === operation && (call.contract === undefined || call.contract === contract))
  const refused = selected.filter(call => call.refused).length
  const refusedBeforeCircuit = selected.filter(call => call.preparationRefusal).length
  return { accepted: selected.length - refused, refused: refused - refusedBeforeCircuit, refusedBeforeCircuit }
}

export function pairRefusals(traces: PairTrace[]): AssertionRefusal[] {
  return traces.flatMap(({ trace }) => trace).flatMap(({ expected, left, right }) =>
    [left, right].flatMap(call => {
      if (!call?.refused) return []
      const name = call.contract + "." + call.operation + ": "
      if (!expected?.startsWith(name)) return []
      return [{ contract: call.contract, operation: call.operation, message: expected.slice(name.length),
        preparation: call.preparationRefusal, invalidPoint: call.invalidPoint, wallet: Boolean(call.walletRule) }]
    }))
}

export function pairCounts(results: PairResult[], operation: string): PairCounts | undefined {
  const rows = results.flatMap(result => Object.entries(result.operations))
    .filter(([name]) => name.split(" + ").includes(operation)).map(([, row]) => row)
  if (!rows.length) return
  const total = (key: keyof PairCounts) => rows.reduce((sum, row) => sum + row[key], 0)
  return { accepted: total("accepted"), refusedByCircuit: total("refusedByCircuit"),
    refusedBeforeCircuit: total("refusedBeforeCircuit"), refusedByLedger: total("refusedByLedger") }
}

function replay(artifacts: Files, records: ReplayRecord[], callCount: number, runnerSha256: string, traces: PairTrace[]):
    { checked: Record<string, Sample>, pairs: PairResult[], alone: RefusedAlone[] } {
  const directory = mkdtempSync(join(scratch, "replay-"))
  try {
    const runner = join(directory, "noctium-replay")
    copyFileSync(runnerPath, runner)
    if (digest(runner) !== runnerSha256) fail("replay runner changed")
    const compiled = join(directory, "compiled")
    writePack(compiled, artifacts)
    run(runner, ["check-tests", compiled])
    const pairs = traces.map(({ test, trace }) => ({ test,
      ...exact(execute(runner, ["replay-pairs", compiled], process.env, JSON.stringify(trace)).stderr, "pair summary") }))
    const alone = pairs.map(pair => pair.refusedAlone)
    if (!callCount && pairs.length) return { checked: {}, pairs, alone }
    const { stdout, stderr } = execute(runner, ["replay", compiled, "--summary"], process.env, JSON.stringify(records))
    const deployed = records.filter(row => "deployed" in row).length
    const deployments = records.length - callCount - deployed
    const early = records.filter(row => "operation" in row && row.preparationRefusal).length
    const prefix = (deployed ? `PASS native constructor replay (${deployed} accepted)\n` : "") +
      (deployments ? `PASS native constructor replay (${deployments} refused)\n` : "")
    if (!stdout.startsWith(prefix + "PASS compiled circuit replay (" + (callCount - early) + " calls)."))
      fail("replay call total differs from the suite")
    const { changedValues, refusedAlone } = exact(stderr, "replay summary")
    return { checked: changedValues, pairs, alone: [...alone, refusedAlone] }
  } finally {
    rmSync(directory, { recursive: true, force: true })
  }
}

function inspect(project: string, work: string) {
  const deps = JSON.parse(run(leanCmd, ["--run", join(scripts, "ProjectImports.lean"), project]))
  if (!Object.hasOwn(deps, "Contract")) fail("missing source Contract.lean")
  if (Object.keys(deps).some(name => name === "Noctium" || name.startsWith("Noctium.")))
    fail("project shadows a Noctium module")
  const tested = Object.hasOwn(deps, "Tests")
  if (tested && !existsSync(runnerPath)) fail("missing noctium-replay, " + (release ? "reinstall the matching Noctium release" :
    "build with cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-replay"))
  const frontExecutableSha256 = digest(cli)
  const replayRunnerSha256 = tested ? digest(runnerPath) : missing
  const search = library()
  const { source, artifacts } = compileModules(project, work, deps, search)
  const { tests, calls: records, unjudgedDuplicateRules, pairs: traces, refusals } = tested ? sourceTests(work, search) :
    { tests: [], calls: [], unjudgedDuplicateRules: [], pairs: [], refusals: [] }
  const facts = moduleFacts(project, Object.keys(source).map(file => file.slice(0, -5).replaceAll(sep, ".")), work, search)
  for (const [file, sha256] of Object.entries(source))
    if (digest(join(project, file)) !== sha256) fail("source changed during the report: " + file)
  if (digest(cli) !== frontExecutableSha256) fail("front executable changed during the report")
  const calls = records.filter((record): record is Call => "operation" in record)
  const { checked, pairs, alone } = tested ? replay(artifacts, records, calls.length, replayRunnerSha256, traces) :
    { checked: {}, pairs: [], alone: [] }
  const imports = new Set<string>(facts.flatMap(row => row.imports))
  checkCompiler(imports)
  const policies = registeredRules(facts)
  const axioms: Record<string, string[]> = Object.create(null)
  const theoremStatements: Record<string, { module: string, statement: string, registration: string }> = Object.create(null)
  for (const { name: module, axioms: rows } of facts) for (const row of rows) {
    const name = module + "." + row.theorem
    if (Object.hasOwn(axioms, name)) fail("ambiguous theorem name " + name)
    axioms[name] = row.axioms.sort()
    const entries = policies.byProof.get(JSON.stringify([module, row.theorem]))
    theoremStatements[name] = { module, statement: row.statement,
      registration: entries ? "registered for " + [...entries].sort().join(", ") : "not registered" }
  }
  const { target, operations, gaps } = operationRows(project, artifacts, facts, policies, calls, pairs, [...refusals, ...pairRefusals(traces)], alone)
  const refusedBeforeCircuit = calls.filter(call => call.preparationRefusal).length
  const suite = tested ? { tests, ...(unjudgedDuplicateRules.length ? { unjudgedDuplicateRules } : {}),
    replay: "pass", calls: calls.length - refusedBeforeCircuit, refusedBeforeCircuit, refusedDeployments: records.filter(row => "refusedDeployment" in row).length,
    ...(pairs.length ? { pairs } : {}) } : missing
  return { artifacts, gaps, source, replayRunnerSha256, packages: packages(imports, deps, search), frontExecutableSha256,
    target, operations: Object.keys(operations).length ? operations : missing,
    suite, changedValues: changedValues(operations, checked, calls.length), theoremStatements,
    theoremAxioms: Object.keys(axioms).length ? axioms : missing }
}

function registeredRules(facts) {
  const registered = new Map<string, Set<string>>()
  const rules = new Map<string, Map<string, string>>()
  const byProof = new Map<string, Set<string>>()
  for (const { operation, functional, proof, proofModule, policy, description } of facts.flatMap(row => row.registered)) {
    if (!description.trim()) fail("missing rule description for " + proof)
    const key = JSON.stringify([proofModule, proof])
    if (!byProof.has(key)) byProof.set(key, new Set())
    byProof.get(key)!.add(operation + (functional ? " (functional)" : " (privacy)"))
    if (!registered.has(operation)) registered.set(operation, new Set())
    if (!rules.has(operation)) rules.set(operation, new Map())
    rules.get(operation)!.set((functional ? "functional " : "privacy ") + proof + " for " + policy, description)
    if (functional) registered.get(operation)!.add(proof + " for " + policy)
  }
  return { registered, rules, byProof }
}

type Operations = Record<string, {
  planSha256: string, circuitSha256: string, sourceRules: string[], verifierKeySha256: string,
  documentation?: string | null, policyDescriptions: Record<string, string>, compiled: Counts, pairs?: PairCounts
}>

const missed = "Rules without a test"
const unavailable = "Rules the test tool cannot check"
const ambiguous = "Same message, several rules: at least one was tested, the report cannot tell which"
const callGaps = "Operations without an accepted test call"
const scope = "The report counts all unit, property and scenario calls and one run of each sequence. The source test gives the reason. For a refusal by the circuit, compiled replay checks only the outcome. A rule can also be listed because an earlier rule stops every input first, or because another rule is false in each call that it refused."

function location(project: string, span: Span) {
  const path = relative(project, resolve(project, span.file))
  const file = path.startsWith(".." + sep) ? basename(path) : path.split(sep).join("/")
  return (file || "unknown file") + ":" + span.line + ":" + span.column
}

function find(value: unknown, wanted: RegExp): string | undefined {
  if (!value || typeof value !== "object") return
  for (const [key, child] of Object.entries(value)) {
    if ((key === "tag" || key === "op") && typeof child === "string" && wanted.test(child)) return child
    const found = find(child, wanted)
    if (found) return found
  }
}

function testLimit(parts: unknown[]) {
  const stop = find(parts, /^(curve$|hashToCurve|keccak256|sha512|opaqueBytesCompress)/)
  if (stop) return " Tests of this operation stop at " + stop + ", so only a refusal before that point can be tested."
  return find(parts, /^(readContractAddress|claimContractCall|requireContractCaller)$/i) ?
    " This operation runs only in a pair. Test it with callPair and refusePair." : ""
}

type Sites = { circuit: Assertion[], named: Span[], entry: Assertion[], guards: Span[], declaration: Span, operation: Span }
type Rule = { span: Span, message?: string, reason?: string }

export function ruleList(sites: Sites, constraints: {tag: string, left?: unknown, right?: unknown, name?: string}[]) {
  const rules: Rule[] = []
  const retained = constraints.filter(c => (c.tag === "eq" && !difference(c.left, c.right)) ||
    (c.tag === "let" && c.name?.startsWith("$byteRetain"))).length
  const unknown = "the test tool sees the refusal but not which rule caused it"
  const same = (a: Span, b: Span) => a.line === b.line && a.column === b.column && a.file === b.file
  const silent = sites.guards.filter(span => !sites.entry.some(rule => same(rule.span, span)))
  const hidden = (rule: Assertion) => silent.length > 0 && rule.message === "state transition guard failed"
  for (const rule of sites.circuit)
    rules.push({ ...rule, reason: !hidden(rule) && sites.named.some(s => same(s, rule.span)) ? undefined : unknown })
  for (let i = sites.circuit.length + retained; i < constraints.length; i++)
    rules.push({ span: sites.declaration, reason: "the calculation has no refusal message" })
  for (const rule of sites.entry)
    rules.push({ ...rule, reason: !hidden(rule) && sites.guards.some(s => same(s, rule.span)) ? undefined : unknown })
  for (const span of silent) rules.push({ span, reason: "this rule has no refusal message" })
  return rules
}

export function findings() {
  return { [missed]: [] as string[], [unavailable]: [] as string[], [ambiguous]: [] as string[], [callGaps]: [] as string[] }
}

export function namedRefusal({ preparation, invalidPoint }: AssertionRefusal) {
  return !invalidPoint && (!preparation || preparation === "duplicateKey")
}

export function refusedTogether(refusals: AssertionRefusal[], alone: Alone[] = []) {
  const known = (message: string, verdict: Alone[string]) => alone.some(row => row[message] === verdict)
  const apart = refusals.filter(({ message, preparation, wallet }) => preparation || wallet || known(message, "judged"))
  const separate = new Set(apart.map(({ message }) => message))
  return new Map(refusals.filter(({ message }) => !separate.has(message))
    .map(({ message }) => [message, known(message, "castFailed") ? "cast" as const : "rule" as const]))
}

export function describeRules(result: ReturnType<typeof findings>, project: string, name: string, sites: Rule[],
    reasons: Set<string>, limitation = "", together: ReturnType<typeof refusedTogether> = new Map(), judged = true) {
  const rules = [...new Map(sites.map(rule => {
    const { file, line, column } = rule.span
    return [JSON.stringify([file, line, column, rule.message]), rule] as const
  })).values()]
  for (const rule of rules) {
    const label = name + " (" + location(project, rule.span) + ")" +
      (rule.message === undefined ? "" : " " + JSON.stringify(rule.message))
    if (!rule.reason && rule.message !== undefined && reasons.has(rule.message)) {
      if (together.has(rule.message) && !judged) {
        result[unavailable].push(label + ": it refused a test call, but the report cannot tell whether another rule or a cast failed too.")
        continue
      }
      if (together.has(rule.message)) {
        const cast = together.get(rule.message) === "cast"
        result[cast ? unavailable : missed].push(label + ": it refused a test call, but " + (cast
          ? "a cast failed in that call too, and the circuit refuses both in the same words"
          : "the report knows no call where it was the only false rule") +
          `. The tests do not notice if ${cast ? "only the circuit loses this rule" : "this rule is lost"}. Add a \`refuse\` test where every other rule holds${cast ? " and every cast fits" : ""}. ` +
          "If there is no such call, the other rules and the casts refuse every call that this rule refuses.")
        continue
      }
      const matches = rules.filter(other => !other.reason && other.message === rule.message)
      if (matches.length > 1) {
        if (matches[0] === rule) result[ambiguous].push(name + " " + JSON.stringify(rule.message) +
          " was triggered at one or more of these locations: " + matches.map(r => location(project, r.span)).join(", "))
      }
      continue
    }
    if (rule.reason) result[unavailable].push(label + ": " + rule.reason + ".")
    else result[missed].push(label + ": no test call was refused by this rule. Add a `refuse` test for this message." + limitation)
  }
}

function operationRows(project: string, artifacts: Files, facts, { registered, rules }: ReturnType<typeof registeredRules>,
    calls: Call[], pairs: PairResult[],
    refusals: AssertionRefusal[], alone: RefusedAlone[]) {
  const entries = new Map()
  const gaps = findings()
  const module = facts.find(row => row.name === "Contract")
  for (const { name, ...row } of module.operations) {
    if (entries.has(name)) fail("duplicate operation " + name)
    entries.set(name, row)
  }
  const metadata = exact(String(artifacts.get("noctium.json")), "noctium.json")
  const operations: Operations = Object.create(null)
  for (const contract of metadata.contracts) {
    const span = module.constructors[contract.name]
    const actions = contract.constructor?.actions ?? []
    const count = actions.filter(a => a.effect?.op === "require").length
    if (module.constructorRules.incomplete && contract.constructor)
      gaps[unavailable].push(contract.name + ".constructor (" + location(project, span) +
        "): the report could not read all constructor rules. Check the source for additional assertions.")
    const constructors: Rule[] = module.constructorRules.rules.filter(rule => rule.owner === span.line && rule.ownerColumn === span.column)
    while (constructors.length < count) constructors.push({ span })
    describeRules(gaps, project, contract.name + ".constructor", constructors.map(rule =>
      ({ ...rule, reason: "deployment refusals do not identify the rule" })), new Set())
  }
  for (const contract of metadata.contracts) for (const entry of contract.entrypoints) {
    const name = contract.name + "." + entry.name
    if (!entries.has(name)) fail("unknown or repeated operation " + name)
    const key = join(project, "keys", name + ".verifier")
    const plan = JSON.parse(String(artifacts.get(entry.nativePlanFile)))
    const { sites, ...fields } = entries.get(name)
    const compiled = replayCounts(calls, entry.name, contract.name)
    const paired = pairCounts(pairs, name)
    const assertions = ruleList(sites, plan.circuit.constraints)
    const limitation = testLimit([plan.circuit, plan.guards, entry.effects, entry.returns, plan.constructor])
    const named = refusals.filter(r => r.operation === entry.name && (r.contract ?? contract.name) === contract.name && namedRefusal(r))
    const judged = alone.filter(entries => Object.hasOwn(entries, name))
    describeRules(gaps, project, name, assertions, new Set(named.map(r => r.message)), limitation,
      refusedTogether(named, judged.map(entries => entries[name])), judged.length > 0)
    if (!compiled.accepted && !paired?.accepted)
      gaps[callGaps].push(name + " has no accepted call among the calls selected for this report." + limitation)
    const row = { ...fields, compiled, ...(paired ? { pairs: paired } : {}), theoremRegistered: registered.has(name),
      policyDescriptions: Object.fromEntries(rules.get(name) ?? []),
      sourceRules: [...(registered.get(name) ?? [])].sort(),
      verifierKeySha256: existsSync(key) ? digest(key) : missing }
    for (const kind of ["Plan", "Circuit"]) {
      const bytes = artifacts.get(entry["native" + kind + "File"])
      if (!bytes) fail(name + " invalid filename")
      const actual = sha256(bytes)
      if (actual !== entry["native" + kind + "Sha256"]) fail(name + " " + kind + " digest")
      row[kind.toLowerCase() + "Sha256"] = actual
    }
    operations[name] = row
    entries.delete(name)
  }
  if (entries.size) fail("unlisted operation " + entries.keys().next().value)
  return { target: metadata.targetProfile, operations, gaps }
}

export function validSample({ calls, tried, trials, refused, notRefused }: Sample, accepted: number) {
  const kept = Object.values(notRefused ?? {}).flatMap(values => Object.values(values))
  return [calls, tried, trials, refused, ...kept.flatMap(row => [row.alone, row.withOthers])]
    .every(count => Number.isSafeInteger(count) && count >= 0) &&
    calls >= 1 && calls <= Math.min(4, accepted) && tried >= 1 && trials >= tried && refused <= tried &&
    kept.every(row => row.alone + row.withOthers > 0) && (refused === tried || kept.length > 0)
}

export function keptText(values: Record<string, Kept>) {
  return Object.entries(values).map(([name, { alone, withOthers }]) =>
    name + " (" + alone + (withOthers ? ", with others " + withOthers : "") + ")").join(", ")
}

function changedValues(operations: Operations, checked: Record<string, Sample>, calls: number) {
  const total = Object.values(operations).reduce((sum, { compiled }) => sum + compiled.accepted + compiled.refused + compiled.refusedBeforeCircuit, 0)
  if (total !== calls) fail("operation counts differ from replay call total")
  const notChecked = Object.keys(operations).filter(name => !Object.hasOwn(checked, name))
  for (const [name, sample] of Object.entries(checked)) {
    const accepted = operations[name]?.compiled.accepted
    if (!accepted || !validSample(sample, accepted)) fail("invalid changed-value counts for " + name)
  }
  if (notChecked.some(name => operations[name].compiled.accepted))
    fail("missing changed-value checks for accepted operation")
  return { checked, notChecked }
}

type Dependency = { name: string, type: string, rev?: string, dir: string, subDir?: string }

function packages(imports: Set<string>, local: object, search: string) {
  if (release) {
    const files: Record<string, string> = Object.create(null)
    for (const mod of [...imports].sort()) {
      if (mod === "ProjectAxioms" || Object.hasOwn(local, mod)) continue
      const path = mod.replaceAll(".", sep) + ".olean"
      const file = [search, join(root, "toolchain/lib/lean")].map(dir => join(dir, path)).find(existsSync)
      if (!file) fail("unlisted package for " + mod)
      files[relative(root, file)] = digest(file)
    }
    return { noctium: { releaseSha256: releaseDigest, files } }
  }
  const manifest = read("lake-manifest.json")
  const lean = run(leanCmd, ["--print-prefix"])
  const roots = [
    { name: manifest.name, dir: resolve("."), revision: run("git", ["rev-parse", "HEAD"]) },
    ...manifest.packages.map((p: Dependency) => ({ name: p.name, revision: p.rev,
      dir: resolve(p.type === "path" ? p.dir : join(manifest.packagesDir, p.name, p.subDir ?? "")) })),
    { name: "lean", dir: lean, revision: run(leanCmd, ["--githash"]) }
  ]
  const paths = [...search.split(delimiter), join(lean, "lib/lean")].map(p => resolve(p))
  const sources = run("lake", ["env", "printenv", "LEAN_SRC_PATH"]).split(delimiter)
  const groups = new Map<string, { revision: string, files: Record<string, string> }>()
  for (const mod of [...imports].sort()) {
    if (mod === "ProjectAxioms" || Object.hasOwn(local, mod)) continue
    const stem = mod.replaceAll(".", sep)
    const lib = paths.find(p => existsSync(join(p, stem + ".olean")))
    const pkg = roots.find(p => lib === join(p.dir, p.dir === lean ? "lib/lean" : ".lake/build/lib/lean"))
    if (!pkg) fail("unlisted package for " + mod)
    if (!groups.has(pkg.name)) {
      const revision = pkg.dir === lean ? pkg.revision : run("git", ["-C", pkg.dir, "rev-parse", "HEAD"])
      if (!/^[a-f0-9]{40}$/.test(revision) || (pkg.revision && pkg.revision !== revision))
        fail("unresolved revision for " + pkg.name)
      groups.set(pkg.name, { revision, files: Object.create(null) })
    }
    const file = [pkg.dir, ...sources, join(lean, "src/lean")].map(dir => resolve(dir, stem + ".lean"))
      .find(path => path.startsWith(pkg.dir + sep) && existsSync(path))
    if (!file) fail("missing imported source " + mod)
    groups.get(pkg.name)!.files[relative(pkg.dir, file)] = digest(file)
  }
  const workspace = groups.get(manifest.name)
  if (!workspace) fail("missing compiler package")
  for (const file of ["scripts/ProjectAxioms.lean", "scripts/ProjectImports.lean", "scripts/project-report.ts", "scripts/project-deployment.ts",
    "scripts/project-host.ts", "scripts/project-receipts.mjs"])
    workspace.files[file] = digest(file)
  return Object.fromEntries([...groups].map(([name, { revision, files }]) => [name, {
    revision, sourcesSha256: createHash("sha256").update(JSON.stringify(files)).digest("hex"),
    ...(name === manifest.name ? { files } : {})
  }]))
}

export function difference(a: unknown, b: unknown, path = "report"): string | undefined {
  if (Object.is(a, b)) return
  if (!a || !b || typeof a !== "object" || typeof b !== "object" ||
      Array.isArray(a) !== Array.isArray(b) || (Array.isArray(a) && Array.isArray(b) && a.length !== b.length)) return path
  for (const key of new Set([...Object.keys(a), ...Object.keys(b)])) {
    const child = path + (Array.isArray(a) ? "[" + key + "]" : "." + key)
    if (!Object.hasOwn(a, key) || !Object.hasOwn(b, key)) return child
    const mismatch = difference(Reflect.get(a, key), Reflect.get(b, key), child)
    if (mismatch) return mismatch
  }
}

function publicFile(project: string, name: string) {
  const path = join(project, name)
  if (realpathSync(path) !== join(realpathSync(project), name) || !lstatSync(path).isFile())
    fail("expected regular public file " + name)
  return readFileSync(path)
}

const sha256 = (bytes: Buffer | string) => createHash("sha256").update(bytes).digest("hex")

export function packListing(project: string, report: string) {
  const listing: Record<string, string> = Object.create(null)
  const directories = [project]
  for (const directory of directories) {
    for (const entry of readdirSync(directory, { withFileTypes: true })) {
      const path = join(directory, entry.name)
      const name = relative(project, path)
      if (entry.isDirectory()) {
        directories.push(path)
        continue
      }
      if (release && entry.isSymbolicLink() && name === ".lake/packages/noctium-" + releaseDigest &&
          realpathSync(path) === realpathSync(join(root, "noctium"))) continue
      if (!entry.isFile()) fail("expected regular public file " + name)
      if (name !== "report.json") listing[name] = digest(path)
      else if (!readFileSync(path).equals(readFileSync(report))) fail("report.json differs from the checked report")
    }
  }
  return listing
}

export function savedReport(project: string, file: string) {
  const saved = read(file)
  if (typeof saved.packFiles !== "object") return { saved, packFiles: notPacked }
  const packFiles = packListing(project, file)
  const changed = difference(packFiles, saved.packFiles, "report.packFiles")
  if (changed) fail("mismatch: " + changed)
  return { saved, packFiles }
}

export function savedCheck(project: string, file: string) {
  const { saved, packFiles } = savedReport(project, file)
  return { packFiles, compare(report: object) {
    const changed = difference(report, saved)
    if (changed) fail("mismatch: " + changed)
  } }
}

export function stagePack(project: string, work: string, sources: string[]) {
  const stage = join(work, "Review")
  const files: Files = new Map()
  if (release) {
    run(cli, ["new", stage])
    for (const name of ["lean-toolchain", "lakefile.toml", "lake-manifest.json"])
      files.set(name, publicFile(stage, name))
    rmSync(stage, { recursive: true })
  }
  for (const name of sources) {
    if (!/^(?:[A-Za-z_][A-Za-z0-9_']*\/)*[A-Za-z_][A-Za-z0-9_']*\.lean$/.test(name) || files.has(name))
      fail("invalid public Lean source " + name)
    files.set(name, publicFile(project, name))
  }
  publicFile(project, "Brief.json")
  files.set("Brief.json", JSON.stringify(brief(project), null, 2) + "\n")
  if (existsSync(join(project, "localnet.txt"))) {
    const { Deploy, Call, additionalCalls } = finalizedRows(publicFile(project, "localnet.txt").toString())
    files.set("localnet.txt", [Deploy, Call, ...additionalCalls].map(({ height, transactionId }, i) =>
      (i ? "Call" : "Deploy") + " finalized height=" + height + " transactionId=" + transactionId + "\n").join(""))
  }
  writePack(stage, files)
  return { stage, files }
}

function writePack(path: string, files: Files) {
  mkdirSync(path, { mode: 0o700 })
  try {
    for (const [name, contents] of files) {
      mkdirSync(dirname(join(path, name)), { recursive: true })
      writeFileSync(join(path, name), contents, { flag: "wx" })
    }
  } catch (error) {
    rmSync(path, { recursive: true, force: true })
    throw error
  }
}

async function equalSource(project: string, work: string) {
  const { assemble, client, compile } = await import("./project-build.ts")
  const { buildForComparison } = await import("./project-session.ts")
  const ask = (bundles: Bundles) =>
    JSON.parse(run(client, ["--project-source", sessionDirectory(project), project], process.env, JSON.stringify({ bundles }) + "\n"))
  const stage = mkdtempSync(join(work, "comparison-"))
  return answeredSource(ask, () => buildForComparison(async () => assemble(stage, await compile(project, stage))))
}

function localDeployment(project: string) {
  const journal = sessionDirectory(project)
  if (existsSync(journal)) {
    try {
      return JSON.parse(run(join(bin, release ? "native_client" : "examples/native_client"), ["--project-record", journal]))
    } catch { fail("Cannot validate local deployment record") }
  }
  return undefined
}

export function recordedDeployment(project: string, checking: boolean, local = localDeployment(project)) {
  const exported = join(project, "deployment.json")
  if (checking && lstatSync(exported, {throwIfNoEntry:false})) {
    publicFile(project, "deployment.json")
    const portable = read(exported)
    if (local !== undefined && difference(local, portable)) fail("Deployment copy differs from local journal")
    return portable
  }
  return local ?? null
}

function printPairs({ test, operations, legs }: PairResult) {
  for (const [name, { changed, ...row }] of Object.entries(operations)) {
    console.log("pair test " + test + ", " + name + ": " + row.accepted + " accepted, " + row.refusedByCircuit +
      " refused by a circuit, " + row.refusedBeforeCircuit + " refused before a circuit, " + row.refusedByLedger + " refused by the offline ledger")
    if (!changed) continue
    console.log("changed pairs: " + changed.refusedByLedger + " refused by the offline ledger, " + changed.valid + " valid, " +
      changed.withoutCall + " without a call and without a changed book, " + changed.notTried + " not tried")
    for (const [condition, { tried, valid }] of Object.entries(changed.conditions))
      console.log(condition + ": " + tried + " tried, " + valid + " valid")
    for (const same of changed.sameClaimOtherBook) console.log("one claim for different values, with another book: " + same)
    for (const other of changed.otherValidPairs) console.log("valid with another value: " + other)
    for (const [reason, { calls, names }] of Object.entries(changed.leftOut))
      console.log("child calls left out: " + calls + " (" + reason + "): " + names.join(", "))
    for (const skipped of changed.notTriedNames) console.log("changed pairs NOT TRIED: " + skipped)
  }
  printSamples(legs)
}

function printSamples(checked: Record<string, Sample>) {
  for (const name of Object.keys(checked)) {
    const sample = checked[name]
    console.log(name + " changed values: " + sample.tried + " different changes to " + sample.calls +
      " accepted calls, " + sample.refused + " refused by the circuit, " + sample.trials + " trials (sample only)")
    for (const [reason, values] of Object.entries(sample.notRefused))
      console.log(name + " changed values not refused, " + reason + ": " + keptText(values))
  }
}

export function checkAssemblyInputs(evidence: Pick<ReturnType<typeof inspect>, "source" | "target" | "operations">,
    compiled: Awaited<ReturnType<typeof import("./project-build.ts").compile>>) {
  const operations = evidence.operations
  if (operations === missing || digest(compiled.source) !== evidence.source["Contract.lean"])
    fail("Source changed during recheck. Restore the reported source and retry.")
  const metadata = read(compiled.metadata)
  if (difference(metadata.targetProfile, evidence.target)) fail("Assembly target differs from report.")
  const names = new Set(Object.keys(operations))
  for (const { entry, label } of compiled.operations) {
    if (!names.delete(label)) fail("Unexpected operation in assembly " + label)
    if (digest(compiled.artifact(entry.nativePlanFile)) !== operations[label].planSha256 ||
        digest(compiled.artifact(entry.nativeCircuitFile)) !== operations[label].circuitSha256)
      fail("Assembly plan or circuit differs from report for " + label)
  }
  if (names.size) fail("Missing operation in assembly " + names.values().next().value)
}

export async function main([project, action, file, ...rest]: string[]) {
  const usage = "Usage: noctium report <project> (--output <new-file> | --check <file> | --pack <new-directory> --public Contract.lean [Tests.lean] [other.lean ...])"
  if (project === "--help" || project === "-h") return console.log(usage)
  const packing = action === "--pack"
  if (!project || !file || (packing ? rest.shift() !== "--public" || !rest.includes("Contract.lean") ||
      (existsSync(join(project, "Tests.lean")) && !rest.includes("Tests.lean")) : !["--output", "--check"].includes(action) || rest.length)) fail(usage)
  project = resolve(project)
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "report-"))
  try {
    const original = project
    const pack = packing ? stagePack(original, work, rest) : undefined
    if (pack) project = pack.stage
    const checked = action === "--check" ? savedCheck(project, file) : undefined
    const contractBrief = brief(project)
    const { artifacts, gaps, ...evidence } = inspect(project, work)
    for (const theorem of Object.keys(contractBrief.ruleDescriptions ?? {}))
      if (evidence.theoremAxioms === missing || !Object.hasOwn(evidence.theoremAxioms, theorem))
        fail("Brief.json ruleDescriptions names unknown theorem " + theorem)
    if (pack) {
      for (const name of rest) if (!Object.hasOwn(evidence.source, name)) fail("unused public source " + name)
      if (evidence.operations !== missing) for (const [name, row] of Object.entries(evidence.operations)) {
        if (!/^[A-Za-z0-9_.']+$/.test(name)) fail("invalid verifier name " + name)
        const key = "keys/" + name + ".verifier"
        if (existsSync(join(original, key))) {
          const bytes = publicFile(original, key)
          pack.files.set(key, bytes)
          row.verifierKeySha256 = sha256(bytes)
        }
      }
    }
    const deployment = recordedDeployment(original, action === "--check")
    const source = evidence.source["Contract.lean"]
    const changed = deployment && deployment.revisions?.at(-1)?.source !== source
    const equal = changed && !pack && existsSync(sessionDirectory(original)) ? await equalSource(original, work) : null
    const maintenanceAuthority = deploymentEvidence(deployment, source, equal, pack !== undefined)
    if (pack && deployment) pack.files.set("deployment.json", JSON.stringify(deployment, null, 2) + "\n")
    const packFiles = pack ? Object.fromEntries([...pack.files].map(([name, bytes]) => [name, sha256(bytes)])) :
      checked?.packFiles ?? notPacked
    const lists = Object.fromEntries(Object.entries(gaps).filter(([, lines]) => lines.length))
    const report = { summary, ...lists, ...(Object.keys(lists).length ? { scope } : {}), warning, schema: 6, packFiles,
      leanVersion: run(leanCmd, ["--version"]),
      repeat: release ? "From the project directory with the same installed release, run noctium report . --check report.json" :
        "From the same built checkout, run noctium report <project> --check <report.json>",
      assumptions: "Compiled theorem types show full names and implicit arguments without project notation. Definitions stay folded. " +
        "Check theoremAxioms for assumptions beyond propext, Classical.choice and Quot.sound. A dependency on sorryAx stops the report. " +
        "Review policy descriptions against Lean source. Registration is provisional pending independent model pin and export replay. Compiled modules are trusted. Optional key files and historical transactions are unchecked. A deployed report requires a separate finalized comparison during --check.",
      maintenanceAuthority, contractBrief, ...evidence,
      localnetReceipt: receipt(join(project, "localnet.txt")) }
    console.log(summary)
    console.log(warning)
    console.log(report.assumptions)
    for (const [theorem, sentence] of Object.entries(contractBrief.ruleDescriptions ?? {}))
      console.log(theorem + " author description: " + sentence)
    console.log("Recorded replacement authority", maintenanceAuthority.choice)
    if (maintenanceAuthority.equalSource)
      console.log("Contract.lean changed since the deployment. Its build equals the deployed contract.")
    for (const field of ["suite", "theoremAxioms", "localnetReceipt", "operations"] as const)
      if (report[field] === missing) console.log(field + ": missing")
    if (report.suite !== missing) {
      for (const notice of report.suite.unjudgedDuplicateRules ?? []) console.log(notice)
      console.log("Refused deployments: " + report.suite.refusedDeployments)
      console.log("Calls checked by the circuit: " + report.suite.calls + ", refused before the circuit: " + report.suite.refusedBeforeCircuit)
      for (const result of report.suite.pairs ?? []) printPairs(result)
    }
    if (report.operations !== missing) {
      const undocumented: string[] = []
      for (const [name, row] of Object.entries(report.operations)) {
        if (row.documentation === undefined) continue
        const sentence = row.documentation?.trim().replace(/\s+/g, " ")
        if (sentence) console.log(name + " entry documentation: " + sentence)
        else undocumented.push(name)
      }
      if (undocumented.length) console.log("Entries without documentation: " + undocumented.join(", "))
    }
    if (report.operations !== missing) for (const [name, row] of Object.entries(report.operations)) {
      console.log(name + " source rule proved: " + (row.sourceRules.join(", ") || "none registered"))
      for (const [rule, sentence] of Object.entries(row.policyDescriptions))
        console.log(name + " policy description " + rule + ": " + sentence)
      console.log(name + " verifierKey: " + (row.verifierKeySha256 === missing ? missing : "derivation unchecked"))
      console.log(name + " compiled replay: " + row.compiled.accepted + " accepted, " + row.compiled.refused +
        " refused by the circuit, " + row.compiled.refusedBeforeCircuit + " refused before the circuit" +
        (row.pairs ? " alone, see its pairs" : ""))
    }
    for (const name of report.changedValues.notChecked) console.log(name + " changed values: NOT CHECKED")
    printSamples(report.changedValues.checked)
    console.log("frontExecutableSha256: executable bytes only, build provenance unchecked")
    let incomplete = false
    if (report.theoremAxioms !== missing) {
      console.log("theoremAxioms: compiled modules trusted, theorem scope unchecked")
      for (const [name, axioms] of Object.entries(report.theoremAxioms)) {
        const { module, statement, registration } = report.theoremStatements[name]
        console.log(name + " (module " + module + "): " + registration)
        console.log("  " + statement.replaceAll("\n", "\n  "))
        if (axioms.length) console.log(name + " depends on " + axioms.join(", "))
        const extra = axioms.filter(axiom => !["propext", "Classical.choice", "Quot.sound", "sorryAx"].includes(axiom))
        if (extra.length) console.log("  additional axioms: " + extra.join(", "))
        if (axioms.includes("sorryAx")) incomplete = true
      }
    }
    if (report.suite !== missing) console.log("source tests: " + report.suite.tests.length + " passed as reported by the project")
    if (report.localnetReceipt !== missing)
      console.log("localnetReceipt: saved deployment and " + (1 + report.localnetReceipt.additionalCalls.length) +
        " call(s), finality and deployment identity unchecked")
    if (incomplete) fail("incomplete theorem depends on sorryAx")
    console.log("pack files: " + (typeof packFiles === "string" ? packFiles : Object.keys(packFiles).length + " listed besides report.json"))
    if (!checked) {
      const text = JSON.stringify(report, null, 2).replace(/^\{\n  /, "{ ")
      if (pack) pack.files.set("report.json", text + "\n")
      else writeFileSync(file, text + "\n", { flag: "wx" })
    } else {
      checked.compare(report)
      if (deployment) {
        const { assemble, client, prepareArtifacts, installedParameters } = await import("./project-build.ts")
        const stage = mkdtempSync(join(work, "revision-"))
        const directory = join(stage, "compiled")
        writePack(directory, artifacts)
        const source = join(stage, "Contract.lean")
        copyFileSync(join(project, "Contract.lean"), source)
        const compiled = await prepareArtifacts(stage, source, directory)
        checkAssemblyInputs(evidence, compiled)
        const bundles = assemble(stage, compiled)
        const session = openProject({ project, client, parameters: await installedParameters() })
        const head = await session.verifyReport(deployment.address, deployment.revisions.at(-1).authority, bundles)
        console.log("Operations, authority and counter match finalized local block", head.height, head.hash)
      }
      console.log("Verification report matches local evidence.")
    }
    if (Object.keys(lists).length) console.log(scope)
    for (const [heading, lines] of Object.entries(lists)) {
      console.log(heading)
      for (const line of lines) console.log("  " + line)
    }
    if (pack) {
      writePack(file, pack.files)
      console.log("Review public sources and brief before sharing. " + report.repeat)
    }
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
}

if (import.meta.main) try {
  const [command, project, ...args] = process.argv.slice(2)
  if (command === "localnet") {
    const { localnet } = await import("./project-localnet.ts")
    await localnet(project, args)
  } else if (command === "report") await main([project, ...args])
  else if (["node", "deploy", "upgrade", "preview", "call", "read"].includes(command)) {
    const { session } = await import("./project-session.ts")
    await session(process.argv.slice(2))
  } else fail("expected localnet, report, node, deploy, upgrade, preview, call or read")
} catch (error) {
  console.error(error instanceof Error ? error.message : "report failed")
  process.exitCode = 1
}
