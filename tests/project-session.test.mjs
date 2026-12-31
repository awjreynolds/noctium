import { test } from "node:test"
import assert from "node:assert/strict"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { ChildProcess, spawnSync } from "node:child_process"
import { openProject, sessionDirectory } from "../sdk/node/project.mjs"
mkdirSync("build/experiments", { recursive: true })
const source = file => readFileSync(new URL("../" + file, import.meta.url), "utf8")

test("only deployment chooses replacement authority", () => {
  for (const file of ["Noctium/Cli.lean","scripts/project-report.ts","scripts/project-host.ts",
    "scripts/project-localnet.ts","docs/guide/localnet.md","docs/guide/audit.md","examples/README.md"]) {
    assert.doesNotMatch(source(file), /noctium authority|authority\.txt|\bauthority\(project|command === "authority"|"authority"\s*::/,file)
  }
  const result = spawnSync(process.execPath, ["scripts/project-report.ts","authority","--help"], {encoding:"utf8"})
  assert.equal(result.status, 1)
  assert.match(result.stderr, /expected localnet, report, node, deploy, upgrade, preview, call or read/)
})

test("an upgrade names a changed interface, and always says that it compares no rules", async () => {
  const { quoteText } = await import("../scripts/project-session.ts")
  const change = { operation: "mint", priorVerifierSha256: "old", nextVerifierSha256: "new" }
  const text = callers => quoteText({ account: "dev-genesis", authority: { threshold: 1, committee: ["k"], counter: 1 },
    changes: callers && [change], callers, transaction: "t", dust: "1", cap: "2" })
  const named = "mint input amount: UInt 32 became UInt 16"
  assert.ok(text([named]).includes("\nCALLER INTERFACE CHANGED. Check every program that calls this contract.\n" + named + "\n"))
  const rules = "\nThis check compares inputs and answers, not rules. A call that passed before can be refused now.\n"
  for (const upgrade of [[named], []]) assert.ok(text(upgrade).includes(rules))
  for (const none of [[], null]) assert.doesNotMatch(text(none), /INTERFACE/)
  assert.ok(!text(null).includes(rules))
})

test("smoke inputs go through a pipe with an independent prompt", () => {
  const script = source("scripts/persistent-local-smoke.sh")
  assert.doesNotMatch(script,/<<|--seed/)
  assert.equal(script.split("\n").filter(line => /\| noctium (deploy|call) .*3<&0 <\/dev\/tty$/.test(line)).length,3)
})

test("project config, supervision and writer ownership have one location", () => {
  const design = source("docs/designs/persistent-local.md")
  for (const term of ["noctium.networks.json","One node serves all projects","~/.noctium/projects/","independent lock","deploy --new"]) assert.ok(design.includes(term), term)
  assert.doesNotMatch(design,/--network|--account/)
})

test("replacement carries current balances and still checks operation identity", () => {
  const staged = source("runtime/src/proof/staged_calls.rs")
  assert.doesNotMatch(staged,/state.balance [!=]= (expected|self.ready_state).balance/)
  assert.match(staged,/state.operations == expected.operations/)
  assert.match(source("runtime/src/proof/maintenance.rs"),/let mut expected = current.state.clone\(\);\s*expected.operations = expected.operations.insert/)
})

test("audit reports a public revision without copying journal contents", async () => {
  const { deploymentEvidence } = await import("../scripts/project-deployment.ts")
  const pin = "a".repeat(64)
  const revision = {source:pin, bundle:pin, authority:{threshold:1,committee:[],counter:0},
    transaction:pin, block:{height:"21",hash:pin}}
  const deployment = {address:pin,revisions:[revision]}
  assert.equal(deploymentEvidence(deployment,pin).choice,"locked at counter 0")
  assert.throws(() => deploymentEvidence({...deployment,context:"sensitive"},pin), /invalid deployment record/)
  assert.throws(() => deploymentEvidence(deployment,"b".repeat(64)), /Deployment source differs/)
  assert.throws(() => deploymentEvidence({...deployment,revisions:[]},pin), /invalid deployment record/)
  assert.equal(deploymentEvidence(null,pin).choice,"missing")
  const text = "b".repeat(64)
  assert.equal(deploymentEvidence(deployment,text,text).equalSource,text)
  assert.equal(Object.hasOwn(deploymentEvidence(deployment,pin,null),"equalSource"),false)
  for (const other of [null, undefined, pin, "c".repeat(64)])
    assert.throws(() => deploymentEvidence(deployment,text,other), /^Error: Deployment source differs\. Use deploy --new/)
  assert.throws(() => deploymentEvidence(deployment,text,null,true),
    /^Error: Deployment source differs\. Make the pack from the unedited contract, or upgrade first\.$/)
})

test("a report builds only for a text that the session does not know", async () => {
  const { comparedSource } = await import("../scripts/project-deployment.ts")
  const seen = []
  const compare = answers => bundles => { seen.push(bundles); return answers.shift() }
  const build = async () => ["built"]
  assert.equal(await comparedSource(compare(["known"]), async () => { throw Error("built") }), "known")
  assert.equal(await comparedSource(compare([null, "equal"]), build), "equal")
  assert.equal(await comparedSource(compare([null, null]), build), null)
  assert.equal(await comparedSource(compare([null, "never"]), async () => { throw Error("failed") }), null)
  assert.deepEqual(seen, [[], [], ["built"], [], ["built"], []])
})

test("a report names another compiler instead of a fresh deployment", async () => {
  const { answeredSource } = await import("../scripts/project-deployment.ts")
  const answers = rows => () => rows.shift()
  const build = async () => ["built"]
  const reason = "The deployed contract comes from another compiler."
  await assert.rejects(answeredSource(answers([{ equal: null }, { refusal: reason }]), build), { message: reason })
  assert.equal(await answeredSource(answers([{ equal: null }, { equal: "equal" }]), build), "equal")
  assert.equal(await answeredSource(answers([{ equal: null }, { equal: null }]), build), null)
})

function* faults(value, path = "record") {
  if (!value || typeof value !== "object") return
  const array = Array.isArray(value)
  const added = structuredClone(value)
  if (array) added.push(null)
  else added.unexpected = true
  yield [path + " added", added]
  for (const [key, item] of Object.entries(value)) {
    const removed = structuredClone(value)
    if (array) removed.splice(Number(key), 1)
    else delete removed[key]
    yield [path + "." + key + " removed", removed]
    const changed = structuredClone(value)
    changed[key] = null
    yield [path + "." + key + " changed", changed]
    for (const [location, fault] of faults(item, path + "." + key)) {
      const nested = structuredClone(value)
      nested[key] = fault
      yield [location, nested]
    }
  }
}

test("each public record field and list entry is checked or changes the report", async () => {
  const { deploymentEvidence } = await import("../scripts/project-deployment.ts")
  const { difference } = await import("../scripts/project-report.ts")
  const pin = "b".repeat(64)
  const revisions = [0,1].map(counter => ({source:pin, bundle:pin, transaction:String(counter).repeat(64),
    block:{height:String(21 + counter),hash:pin},authority:{threshold:2,counter,committee:[
      "schnorr:" + "1".repeat(64), "schnorr:" + "2".repeat(64), "schnorr:" + "3".repeat(64)]}}))
  const record = {address:pin, revisions}
  const expected = deploymentEvidence(record,pin)
  for (const [path, faulty] of faults(record)) {
    let actual
    try { actual = deploymentEvidence(faulty,pin) } catch { continue }
    assert.ok(difference(expected,actual),path)
  }
})

test("the native client and the supervisor name one relay image", () => {
  const pinned = source("scripts/development_chain.py").match(/RELAY_IMAGE = "([^"]+)"/)[1]
  assert.ok(source("runtime/src/localnet/image.rs").includes('"' + pinned + '"'))
  assert.ok(source("runtime/src/localnet_store/live_project.rs").includes('const CHAIN_VOLUME: &str = "noctium-local-chain"'))
  assert.ok(source("scripts/project-local-node.mjs").includes('const name = "noctium-local"'))
})

test("local host and node Ledger builds match their own release pins", () => {
  const { releases } = JSON.parse(source("midnight-releases.json"))
  const pin = name => releases.find(release => release.name === name)
  const design = source("docs/designs/persistent-local.md")
  const local = JSON.parse(design.match(/\{"networks":[\s\S]*?\}\}\}/)[0]).networks.local
  for (const name of ["ledger", "zkir"]) {
    const { repository, version, tag, commit } = pin(name)
    assert.equal(local[name], version)
    assert.ok(source("runtime/Cargo.lock").includes('source = "git+' + repository + '?tag=' + tag + '#' + commit + '"'))
  }
  assert.ok(source("runtime/src/localnet_store/config.rs").includes('ledger: "' + local.ledger + '".into()'))
  assert.ok(source("runtime/src/profile.rs").includes('const RELEASE: &str = "' + local.zkir + '"'))
  assert.ok(design.includes("uses Ledger " + pin("node").ledger + "."))
})

test("a local deployment cannot mask changes to the portable record", async () => {
  const { recordedDeployment } = await import("../scripts/project-report.ts")
  const project = mkdtempSync("build/experiments/report-copy-")
  const pin = "a".repeat(64)
  const local = {address:pin, revisions:[{source:pin, bundle:pin, transaction:pin,
    block:{height:"23",hash:pin},authority:{threshold:1,counter:0,committee:["schnorr:" + pin]}}]}
  try {
    const save = value => writeFileSync(project + "/deployment.json", JSON.stringify(value))
    save(local)
    assert.deepEqual(recordedDeployment(project,true,local),local)
    assert.throws(() => recordedDeployment(project,true,null), /Deployment copy differs from local journal/)
    for (const [path, changed] of faults(local)) {
      save(changed)
      assert.throws(() => recordedDeployment(project,true,local), /Deployment copy differs from local journal/, path)
    }
  } finally { rmSync(project,{recursive:true,force:true}) }
})

function scriptedClient(body) {
  const folder = mkdtempSync(join(process.cwd(), "build/experiments/client-"))
  const client = join(folder, "client")
  writeFileSync(client, "#!" + process.execPath + "\nconst lines=require('node:readline').createInterface({input:process.stdin})[Symbol.asyncIterator]();" +
    "const next=async()=>(await lines.next()).value;const say=row=>console.log(JSON.stringify(row));(async()=>{" + body + ";process.stdin.destroy()})()", { mode: 0o755 })
  return { folder, open: () => openProject({ project: folder, client, parameters: folder }) }
}

test("the SDK sends inputs on a pipe and returns the approved view", async () => {
  const { folder, open } = scriptedClient("const request=JSON.parse(await next());say({quote:{transaction:'t'}});" +
    "say({view:{request,answer:await next(),words:process.argv.slice(2)}})")
  try {
    for (const inputs of [{ amount: "1" }, '{"amount":"1"}', Buffer.from('{"amount":"1"}')]) {
      const seen = []
      const { request, answer, words } = await open().call("mint", { inputs, approve: async quote => { seen.push(quote); return true } })
      assert.deepEqual([request.arguments, request.inputs, answer, words], [["call", "mint"], '{"amount":"1"}', '{"approved":true}', ["--project"]])
      assert.equal(request.session, sessionDirectory(folder))
      assert.deepEqual(seen, [{ transaction: "t" }])
    }
    for (const inputs of ['{"name":"\\ud83d\\ude00"}', '{"name":"\\\\ud800"}']) {
      const { request } = await open().deploy({ authority: "locked", inputs, approve: () => true })
      assert.equal(request.inputs, inputs)
    }
    const { request } = await open().deploy({ authority: "1 dev-owner", archive: true, bundles: [], approve: () => true })
    assert.deepEqual(request.arguments, ["deploy", "--new", "--authority", "1", "dev-owner"])
  } finally { rmSync(folder, { recursive: true }) }
})

test("the SDK sends nothing without an exact approval", async () => {
  const { folder, open } = scriptedClient("await next();say({quote:{}});say({refusal:'answer '+(await next()??'none')})")
  try {
    for (const answer of [false, undefined, "yes", 1])
      await assert.rejects(open().call("mint", { approve: () => answer }), /^Error: answer {"approved":false}$/)
    await assert.rejects(open().call("mint", { approve: () => { throw Error("no terminal") } }), /^Error: no terminal$/)
    await assert.rejects(open().call("mint", {}), /^TypeError: approve must be a function$/)
    await assert.rejects(open().deploy({ authority: "locked", bundles: [] }), /^TypeError: approve must be a function$/)
  } finally { rmSync(folder, { recursive: true }) }
})

test("the SDK reports a killed, silent, absent or confused client", async () => {
  const cases = [["process.kill(process.pid,'SIGKILL');await next()", /stopped without a result\. Run read/],
    ["await next()", /stopped without a result\. Run read/],
    ["await next();say({refusal:'No deployment.'})", /^Error: No deployment\.$/],
    ["await next();say({view:{},refusal:'x'})", /Unknown message/], ["await next();say({other:1})", /Unknown message/]]
  for (const [body, expected] of cases) {
    const { folder, open } = scriptedClient(body)
    try { await assert.rejects(open().read(), expected) } finally { rmSync(folder, { recursive: true }) }
  }
  const absent = openProject({ project: process.cwd(), client: "/absent/client", parameters: "/" })
  await assert.rejects(absent.read(), /ENOENT/)
  assert.throws(() => openProject({ project: ".", client: "/x", parameters: "/" }), /absolute paths/)
})

test("the SDK answers an identity question from its supervisor", async () => {
  const { folder } = scriptedClient("await next();say({identify:true});say({refusal:await next()})")
  const project = identify => openProject({ project: folder, client: join(folder, "client"), parameters: folder }, identify)
  try {
    await assert.rejects(project(async () => ({ node: "one" })).read(), /^Error: {"identity":{"node":"one"}}$/)
    await assert.rejects(project(async () => { throw Error("absent") }).read(), /^Error: {"unmanaged":"absent"}$/)
  } finally { rmSync(folder, { recursive: true }) }
})

test("the SDK builds only when the client asks, and a failed build gives no bundle", async () => {
  const { folder, open } = scriptedClient("await next();if(process.env.ASK)say({build:true});" +
    "say(process.env.ASK?{refusal:await next()}:{view:{}})")
  const options = { approve: () => true }
  let builds = 0
  const build = async () => { builds += 1; return [{ bundle: "/built", manifestSha256: "a" }] }
  try {
    await open().call("mint", { ...options, build })
    assert.equal(builds, 0)
    process.env.ASK = "1"
    for (const run of [() => open().call("mint", { ...options, build }), () => open().preview("mint", { build }),
      () => open().read({ build })])
      await assert.rejects(run(), /^Error: {"bundles":\[{"bundle":"\/built","manifestSha256":"a"}\]}$/)
    assert.equal(builds, 3)
    await assert.rejects(open().call("mint", options), /^Error: {"bundles":\[\]}$/)
    const failure = Error("unknown name")
    await assert.rejects(open().call("mint", { ...options, build: async () => { throw failure } }),
      error => error.message === '{"bundles":[],"failed":true}' && error.cause === failure)
    await assert.rejects(open().call("mint", { ...options, build: "yes" }), /^TypeError: build must be a function$/)
  } finally { delete process.env.ASK; rmSync(folder, { recursive: true }) }
})

test("a comparison says in one line why it builds, and names a failed build", async t => {
  const { buildForComparison } = await import("../scripts/project-session.ts")
  const said = []
  t.mock.method(console, "error", line => said.push(line))
  const reason = "Contract.lean changed since the deployment. Comparing its build with the deployed contract."
  assert.deepEqual(await buildForComparison(async () => ["bundle"]), ["bundle"])
  assert.deepEqual(said, [reason])
  await assert.rejects(buildForComparison(async () => { throw Error("unknown name") }), /^Error: unknown name$/)
  assert.deepEqual(said, [reason, reason, "unknown name"])
})

for (const [name, body, expected] of [
  ["nonzero exit", "say({view:{}});process.exitCode=1", /stopped without a result/],
  ["signal", "say({view:{}});process.kill(process.pid,'SIGTERM')", /stopped without a result/],
  ["native refusal", "say({refusal:'declined'});process.exitCode=1", /^Error: declined$/],
  ...["view", "refusal"].flatMap(first => ["quote", "identify", "build", "view", "refusal"].map(next =>
    [first + " then " + next, "say({" + first + ":'first'});say({" + next + ":'second'})", /after a terminal reply/])),
]) test("project client terminal response, " + name, async () => {
  const { folder, open } = scriptedClient("await next();" + body)
  try { await assert.rejects(open().read(), expected) } finally { rmSync(folder, { recursive: true }) }
})

test("preview prints only the height and public changes and never approves a call", async () => {
  const { previewText } = await import("../scripts/project-session.ts")
  const markers = ["8716201", "8716202", "8716203", "8716204"]
  const preview = {
    height: "32", tokens: [], inputs: { secret: markers[0] }, wallet: { nonce: markers[1] },
    staged: { nonce: markers[2] }, changes: { supply: { before: "0", after: "7", witness: markers[3] } },
  }
  const output = previewText(preview)
  for (const marker of markers) assert.ok(!output.includes(marker))
  assert.equal(output, 'finalized height 32\nsupply "0" -> "7"')
  assert.equal(previewText({ height: "32", changes: {}, tokens: [] }), "finalized height 32\nNo public changes.")
  const project = openProject({ project: process.cwd(), client: "/absent/client", parameters: "/" })
  await assert.rejects(project.call("mint", preview), /^TypeError: approve must be a function$/)
  await assert.rejects(project.call("mint", { approve: preview }), /^TypeError: approve must be a function$/)
})

test("preview needs exactly one operation and takes no approval flags", () => {
  for (const words of [[], ["mint", "--yes"], ["mint", "8716201"]]) {
    const result = spawnSync(process.execPath, ["scripts/project-report.ts", "preview", ...words], { encoding: "utf8" })
    assert.equal(result.status, 1)
    assert.match(result.stderr, /noctium preview <operation>/)
    assert.doesNotMatch(result.stdout + result.stderr, /8716201/)
  }
})

test("a self mint with no field changes prints its mint, claim and balance", async () => {
  const { previewText } = await import("../scripts/project-session.ts")
  const tokens = ["Guaranteed mint: 17 of unshielded token abc", "Guaranteed spend claim: 17 of unshielded token abc to this contract",
    "Contract balance for unshielded token abc: 0 -> 17"]
  assert.equal(previewText({ height: "33", changes: {}, tokens }), ["finalized height 33", ...tokens].join("\n"))
})

test("preview names unchecked steps in the CLI and SDK declarations", async () => {
  const { previewLimits } = await import("../sdk/node/project.mjs")
  assert.equal(previewLimits, "Not checked: proof, fee, transaction limits and acceptance by the node.")
  assert.ok(source("sdk/node/project.d.mts").includes(previewLimits))
  assert.match(source("scripts/project-session.ts"), /console.log\(previewLimits\)/)
})

test("upgrade requires one explicit development owner and never forwards deployment options", async () => {
  const { folder, open } = scriptedClient("const request=JSON.parse(await next());say({view:request})")
  try {
    const bundles = [{bundle:"public",manifestSha256:"1".repeat(64)}]
    const options = { bundles, approve: () => true, archive: true, inputs: {unexpected:1} }
    for (const authority of [undefined, "", "locked", "1 dev-owner --new", "2 dev-owner", "1 dev-owner dev-owner"])
      await assert.rejects(open().upgrade({ ...options, authority }), /upgrade --authority 1 dev-owner/)
    const request = await open().upgrade({ ...options, authority:"1 dev-owner" })
    assert.deepEqual(request.arguments, ["upgrade","--authority","1","dev-owner"])
    assert.deepEqual(request.bundles, bundles)
    assert.equal(request.inputs, "")
    const authority = {counter:2,threshold:1,committee:[]}
    const check = await open().verifyReport("a".repeat(64), authority, bundles)
    assert.deepEqual(check.arguments, ["verify-report","a".repeat(64), JSON.stringify(authority)])
    assert.deepEqual(check.bundles, bundles)
  } finally { rmSync(folder, { recursive: true }) }
})

test("the chain recheck refuses different assembly inputs for the same source", async () => {
  const { checkAssemblyInputs } = await import("../scripts/project-report.ts")
  const { createHash } = await import("node:crypto")
  const hash = data => createHash("sha256").update(data).digest("hex")
  const folder = mkdtempSync("build/experiments/rebuilt-")
  try {
    const artifact = name => join(folder, name)
    const target = { ledger:"local", proof:{version:4} }
    const operations = ["first","second"].map(name => ({label:"Test."+name,
      entry:{nativePlanFile:name+".plan",nativeCircuitFile:name+".circuit"}}))
    const compiled = {source:artifact("Contract.lean"), metadata:artifact("noctium.json"), operations, artifact}
    writeFileSync(compiled.source, "same")
    writeFileSync(compiled.metadata, JSON.stringify({targetProfile:target}))
    const rows = {}
    for (const {entry,label} of operations) {
      writeFileSync(artifact(entry.nativePlanFile),label+" plan")
      writeFileSync(artifact(entry.nativeCircuitFile),label+" circuit")
      rows[label]={planSha256:hash(label+" plan"), circuitSha256:hash(label+" circuit")}
    }
    const evidence = {source:{"Contract.lean":hash("same")},target,operations:rows}
    checkAssemblyInputs(evidence, compiled)
    for (const [path, changed] of faults(target))
      assert.throws(() => checkAssemblyInputs({...evidence,target:changed},compiled), /target/, path)
    for (const row of operations) {
      for (const file of Object.values(row.entry)) {
        const original = readFileSync(artifact(file))
        writeFileSync(artifact(file),"other")
        assert.throws(() => checkAssemblyInputs(evidence,compiled), /plan or circuit/)
        writeFileSync(artifact(file),original)
      }
      for (const altered of [operations.filter(other => other !== row), [...operations,row],
          [...operations,{...row,label:"Test.extra"}]])
        assert.throws(() => checkAssemblyInputs(evidence,{...compiled,operations:altered}), /operation/)
    }
    writeFileSync(compiled.source,"different")
    assert.throws(() => checkAssemblyInputs(evidence,compiled), /Source changed/)
  } finally { rmSync(folder,{recursive:true,force:true}) }
})

test("messages of the child end only at a newline", async () => {
  const text = "one\u2028two\u2029three\r\u0085" + "四".repeat(100000)
  const { folder, open } = scriptedClient("await next();say({view:{text:'one\\u2028two\\u2029three\\r\\u0085'+'四'.repeat(100000)}})")
  try { assert.equal((await open().read()).text, text) }
  finally { rmSync(folder, { recursive: true }) }
})

test("child exit ends a pending approval", {timeout: 2000}, async () => {
  const { folder, open } = scriptedClient("await next();say({quote:{}});setTimeout(()=>process.exit(1),100)")
  let asked = false
  try {
    await assert.rejects(open().call("mint", { approve() {
      asked = true
      return new Promise(() => {})
    } }), /stopped without a result.*Run read/)
    assert.equal(asked, true)
  } finally { rmSync(folder, { recursive: true }) }
})

test("a terminal view closes input before waiting for child exit", {timeout: 2000}, async () => {
  const { folder, open } = scriptedClient("await next();say({view:{done:true}});" +
    "const timer=setTimeout(()=>process.exit(1),3000);await next();clearTimeout(timer)")
  try { assert.deepEqual(await open().read(), { done: true }) }
  finally { rmSync(folder, { recursive: true }) }
})

test("a terminal view requires a timely successful child exit", {timeout: 5000}, async t => {
  const { folder, open } = scriptedClient("await next();say({view:{}});setTimeout(()=>process.exit(0),3000)")
  const kill = t.mock.method(ChildProcess.prototype, "kill")
  const armed = Promise.withResolvers()
  t.mock.timers.enable({ apis: ["setTimeout"] })
  const schedule = globalThis.setTimeout
  const start = t.mock.method(globalThis, "setTimeout", (...args) => {
    const timer = schedule(...args)
    armed.resolve()
    return timer
  })
  try {
    const stopped = assert.rejects(open().read(), /stopped without a result.*Run read/)
    await armed.promise
    t.mock.timers.tick(9999)
    const early = kill.mock.callCount()
    t.mock.timers.tick(1)
    await stopped
    assert.equal(early, 0)
    assert.deepEqual(kill.mock.calls.map(call => call.arguments), [["SIGKILL"]])
  } finally {
    start.mock.restore()
    rmSync(folder, { recursive: true })
  }
})

test("local deploy and call refuse invalid UTF-8 and lone surrogates before starting the client", async () => {
  const session = openProject({ project: process.cwd(), client: "/absent/client", parameters: "/" })
  const approve = () => assert.fail("unexpected approval")
  for (const [inputs, reason] of [[Buffer.from([0xed, 0xa0, 0x80]), /UTF-8/i],
    ['{"name":"\ud800"}', /surrogate/], [Buffer.from('{"name":"\\ud800"}'), /surrogate/], [{text: {kind: "opaqueString", value: "\udfff"}}, /surrogate/]]) {
    await assert.rejects(session.deploy({ authority: "locked", inputs, approve }), reason)
    await assert.rejects(session.call("store", { inputs, approve }), reason)
  }
})
