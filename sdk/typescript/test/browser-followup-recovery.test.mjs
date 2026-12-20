import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {test} from "node:test"
import {mkdtemp, readFile, rm, writeFile} from "node:fs/promises"
import {tmpdir} from "node:os"
import {join} from "node:path"
import {pathToFileURL} from "node:url"

const source = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const sdk = new URL("../dist/index.js", import.meta.url).href
const host = new URL("../dist/transaction-host.js", import.meta.url).href
const k7 = new URL("./proof/k7.mjs", import.meta.url).href
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const digest = letter => letter.repeat(64)
const [deployId, firstId, secondId, deployTx, firstTx, secondTx, contractAddress] = "abcdef0".split("").map(digest)
const runId = "1".repeat(32)
const workerURL = "http://localhost/witness-smoke.js?runId=" + runId
const receipt = {attemptId: secondId, transactionId: secondTx, contractAddress, finalizedHeight: 5n,
  finalizedHash: digest("2"), contractStateSha256: digest("3")}
const observed = {event: "Call", transactionId: secondTx, contractAddress, height: "5", blockHash: digest("2"),
  finalizedHeight: "6", finalizedHash: digest("4"), extrinsicHash: digest("5"), extrinsicIndex: 2,
  contractStateSha256: digest("3")}
const deployment = {...observed, event: "Deploy", transactionId: deployTx, height: "2", blockHash: digest("6")}

async function loadWorker(t, mockResume = false) {
  const dir = await mkdtemp(join(tmpdir(), "noctium-followup-"))
  t.after(() => rm(dir, {recursive: true, force: true}))
  let sourceText = await readFile(source, "utf8")
  const launch = "run().then(post => postMessage(post), () => postMessage({passed: false, error: failure}))"
  assert.ok(sourceText.includes(launch))
  if (mockResume) {
    const entry = "async function resume(descriptor, journal, dropAck) {"
    assert.ok(sourceText.includes(entry))
    sourceText = sourceText.replace(entry, "const resume = (...args) => globalThis.fixture.resume(...args)\n" +
      "async function realResume(descriptor, journal, dropAck) {")
  }
  const modules = {
    "package.json": '{"type":"module"}',
    "worker.mjs": sourceText.replace(launch, "export {checkFollowupWorker, committedJournal, run, runRecoveredFollowup}"),
    "k7.mjs": `export * from ${JSON.stringify(k7)}`,
    "noctium_witness.js": `export default function init() { globalThis.fixture.effects.push("init") }
      export const AuthenticatedWitness = null, BrowserClient = null
      export const BrowserContractTarget = {restoreDeployment(...args) { return globalThis.fixture.restore(...args) }}`,
    "browser-localnet.js": `export const Journal = {open(id) { return globalThis.fixture.open(id) }}
      export function providerReply(...args) { return globalThis.fixture.provider(...args) }`,
    "transaction.mjs": `export const proveTransaction = null, witnessInterrupted = null
      export function proveRetainedTransaction() { return globalThis.fixture.prove() }
      export function browserAttempt(options) { return globalThis.fixture.attempt(options) }`,
    "TypedWitness.ScalarWitness.claim.js": `import {entrypoint, integer, noResult, record} from ${JSON.stringify(sdk)}
      export const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}
      export const state = record({total: integer(256n)})
      export const client = entrypoint(binding, {state, result: noResult})`,
    "app.js": `export {protocolVersions} from ${JSON.stringify(sdk)}
      export const openTransactionHost = null, runFresh = null
      export function runContinuation(...args) { return globalThis.fixture.continue(...args) }`,
    "recover.js": `import {openRecoveryHost as open} from ${JSON.stringify(host)}
      import {binding, state} from "./TypedWitness.ScalarWitness.claim.js"
      export const recoverClaim = null
      export function openRecoveryHost(worker) { return open({binding, state}, worker) }`
  }
  await Promise.all(Object.entries(modules).map(([name, contents]) => writeFile(join(dir, name), contents)))
  return import(pathToFileURL(join(dir, "worker.mjs")))
}

function fixture(fault, pending = false) {
  const effects = []
  const identity = {attemptId: secondId, transactionId: secondTx, baseRevision: "r1"}
  const cas = {identity, committed: true, revision: "r2"}
  const accepted = {phase: "Accepted", identity, cas: null}
  const terminal = {phase: "Committed", identity, cas}
  const acceptedBytes = encode(accepted)
  const terminalBytes = encode(terminal)
  const row = (phase, revision, bytes) => ({phase, revision, body: digest("7"),
    digest: createHash("sha256").update(bytes).digest("hex"), bytes: bytes.slice()})
  const state = (revision, value) => ({revision, values: {"cache/last": {value}}})
  const entries = new Map([
    ["checkpoint", {attemptId: firstId, transactionId: firstTx, contractAddress, event: "Call", context: Uint8Array.of(1), deployment}],
    ["deployment", {attemptId: deployId, transactionId: deployTx, contractAddress, event: "Deploy", context: Uint8Array.of(2)}],
    ["followup", {attemptId: secondId, transactionId: secondTx, contractAddress, event: "Call", context: Uint8Array.of(3)}],
    ["state/noctium", pending ? state(1n, "14") : state(2n, "18")]
  ])
  for (const id of [deployId, firstId, secondId]) {
    entries.set("attempt/" + id, row("Committed", 6n, terminalBytes))
    entries.set("cas/" + id, {committed: true})
  }
  if (pending) {
    entries.set("attempt/" + secondId, row("Accepted", 3n, acceptedBytes))
    if (fault !== "early CAS") entries.delete("cas/" + secondId)
  }
  const journal = {
    async read(key) { return structuredClone(entries.get(key)) },
    async reply(request, bytes) {
      if (request.operation === "journal.load.v1") effects.push("load " + new TextDecoder().decode(bytes))
      else if (request.operation === "private_state.compare_exchange.v1") {
        effects.push("CAS")
        assert.ok(!entries.has("cas/" + secondId), "CAS repeated")
        entries.set("cas/" + secondId, cas)
        entries.set("state/noctium", state(2n, "18"))
        ++journal.casCounts.created
        return {kind: "cas", ...cas, revision: fault === "crossed CAS" ? "r3" : "r2"}
      } else {
        const record = decode(bytes)
        effects.push("persist " + record.phase)
        if (record.phase === "Committed" && entries.get("attempt/" + secondId).phase === "Accepted")
          entries.set("attempt/" + secondId, row("Committed", 4n, terminalBytes))
      }
      return {}
    },
    casCounts: {created: 0, cached: 0},
    close() { effects.push("journal closed") }
  }
  return {effects, journal, entries, open(id) {
    assert.equal(id, runId)
    effects.push("journal opened")
    return journal
  }, async restore(_descriptor, _manifest, _payloads, _initial, _client, checkpoint, load) {
    assert.equal(decode(checkpoint).attemptId, deployId)
    await load(deployId)
    return {
      contractAddress() { return contractAddress },
      startDeployment() { throw 3 },
      recoverClient(transactionId, _descriptor, context) {
        assert.equal(transactionId, secondTx)
        assert.deepEqual(context, Uint8Array.of(3))
        effects.push("second client opened")
        return {
          takeState() { throw 3 },
          status() { return encode({phase: "Committed", attemptId: secondId, transactionId: secondTx,
            privateRevision: "r2", privateCommitted: true, privateAcknowledged: true,
            durableAcknowledged: true, receipt: observed}) },
          receiptCell(bytes) {
            assert.equal(decode(bytes).stateSha256, receipt.contractStateSha256)
            effects.push("cell read")
            if (fault === "original record") entries.get("cas/" + firstId).revision = "r3"
            if (fault === "original bytes") entries.get("attempt/" + firstId).bytes[0] = 9
            if (fault === "original checkpoint") entries.get("checkpoint").context[0] = 9
            return encode({abiVersion: 1, kind: "cell", value: fault === "total" ? "14" : "18"})
          },
          free() { effects.push("second client closed") }
        }
      },
      free() { effects.push("target closed") }
    }
  }, attempt({journal, provider}) {
    return {async recover(id) {
      assert.equal(id, secondTx)
      const request = new TextEncoder().encode(fault === "load" ? firstId : secondId)
      await journal.reply({operation: "journal.load.v1"}, request)
      await provider(fault === "submit" ? "chain.submit.v1" : "chain.observe.v1")
      const stored = entries.get("attempt/" + secondId)
      const persist = {operation: "journal.persist.v1", expectedRevision: String(stored.revision), immutableDigest: digest("7")}
      const bytes = fault === "persist" ? encode({...terminal, identity: {...terminal.identity, transactionId: firstTx}}) : terminalBytes
      const compareExchange = {operation: "private_state.compare_exchange.v1"}
      if (stored.phase === "Accepted") {
        await journal.reply(persist, acceptedBytes)
        if (fault !== "early write") await journal.reply(persist, acceptedBytes)
        await journal.reply(compareExchange, acceptedBytes)
        const commit = fault === "crossed commit" ? encode({...terminal, cas: {...cas, revision: "r3"}}) : bytes
        await journal.reply(persist, commit)
      } else if (pending && fault === "repeated CAS") await journal.reply(compareExchange, acceptedBytes)
      else await journal.reply(persist, bytes)
      return receipt
    }}
  }, provider(operation) { effects.push(operation) }}
}

test("a fresh browser worker recovers the second checkpoint through generated read and preserves the journal", async t => {
  const {run} = await loadWorker(t)
  t.mock.method(globalThis, "fetch", async url => ({ok: true, json: async () => ({dropAck: false}),
    arrayBuffer: async () => encode(url === "./bundle/manifest.json" ? {entries: []} : {}).buffer}))
  globalThis.location = new URL(workerURL + "&recoverFollowup=1")
  t.after(() => { delete globalThis.location; delete globalThis.fixture })
  const expected = ["init", "journal opened", "load " + deployId, "second client opened", "load " + secondId,
    "chain.observe.v1", "persist Committed", "cell read", "second client closed", "target closed", "journal closed"]
  globalThis.fixture = fixture()
  assert.deepEqual(await run(), {passed: true, receipt, observed})
  assert.deepEqual(globalThis.fixture.effects, expected)
  for (const [fault, error, last] of [
    ["load", /provider_failed/, "second client opened"],
    ["submit", /provider_failed/, "load " + secondId],
    ["persist", /provider_failed/, "chain.observe.v1"],
    ["total", /wrong recovered follow-up total/, "cell read"],
    ["original record", /follow-up recovery changed an earlier commit/, "cell read"],
    ["original bytes", /changed committed journal bytes/, "cell read"],
    ["original checkpoint", /changed transaction checkpoint/, "cell read"]
  ]) await t.test(fault, async () => {
    globalThis.fixture = fixture(fault)
    await assert.rejects(run(), error)
    assert.deepEqual(globalThis.fixture.effects, [...expected.slice(0, expected.indexOf(last) + 1), ...expected.slice(-3)])
  })
})

test("the cold browser worker commits Accepted once and reloads the same committed inclusion", async t => {
  const {run} = await loadWorker(t)
  t.mock.method(globalThis, "fetch", async url => ({ok: true, json: async () => ({dropAck: true}),
    arrayBuffer: async () => encode(url === "./bundle/manifest.json" ? {entries: []} : {}).buffer}))
  globalThis.location = new URL(workerURL + "&recoverFollowup=1")
  t.after(() => { delete globalThis.location; delete globalThis.fixture })
  globalThis.fixture = fixture(undefined, true)
  assert.deepEqual(await run(), {passed: true, receipt, observed})
  const opened = ["second client opened", "load " + secondId, "chain.observe.v1"]
  const closed = ["persist Committed", "cell read", "second client closed"]
  assert.deepEqual(globalThis.fixture.effects, ["init", "journal opened", "load " + deployId, ...opened,
    "persist Accepted", "persist Accepted", "CAS", ...closed, ...opened, ...closed, "target closed", "journal closed"])
  assert.equal(globalThis.fixture.entries.get("attempt/" + secondId).revision, 4n)
  assert.equal(globalThis.fixture.entries.get("state/noctium").revision, 2n)
  for (const [fault, error, casCount] of [
    ["early CAS", /follow-up CAS preceded recovery/, 0],
    ["early write", /provider_failed/, 0],
    ["crossed CAS", /provider_failed/, 1],
    ["crossed commit", /provider_failed/, 1],
    ["repeated CAS", /provider_failed/, 1]
  ]) await t.test(fault, async () => {
    globalThis.fixture = fixture(fault, true)
    await assert.rejects(run(), error)
    assert.equal(globalThis.fixture.journal.casCounts.created, casCount)
    assert.equal(globalThis.fixture.effects.at(-1), "journal closed")
  })
})

test("only the dropped-first-ack writer interrupts its second Call at durable acceptance", async t => {
  const {runRecoveredFollowup, committedJournal} = await loadWorker(t)
  t.after(() => { delete globalThis.fixture })
  for (const [dropAck, fault] of [[false, undefined], [true, undefined], [true, "undurable"], [true, "early CAS"]]) {
    const {entries, journal} = fixture(undefined, true)
    entries.delete("followup")
    let activeId, status, broadcasts = 0, writes = 0, aborted = false
    const state = {free() {}}
    let retained = state
    const target = {
      contractAddress() { return contractAddress },
      beginWitness(_state, _descriptor, _srs, bytes) {
        const {hostContext} = decode(bytes)
        return {advance: () => encode({status: "need_host", request: {attemptId: hostContext.attemptId,
          operation: "private_state.read.v1", capability: "private", name: "cache"}}),
        cancelToState: () => state, free() {}}
      }
    }
    const client = {takeState() {
      if (!retained) throw 3
      retained = undefined
      return state
    }}
    const call = {
      status: () => encode(status),
      receiptCell: () => encode({abiVersion: 1, kind: "cell", value: "18"}),
      free() {}
    }
    journal.saveTransaction = async (key, value) => {
      assert.equal(key, "followup")
      entries.set(key, structuredClone(value))
    }
    journal.reply = async request => {
      assert.equal(request.operation, "private_state.compare_exchange.v1")
      ++writes
      ++journal.casCounts.created
      const identity = {attemptId: activeId, transactionId: secondTx, baseRevision: "r1"}
      entries.set("cas/" + activeId, {identity, committed: true, revision: "r2"})
      entries.set("state/noctium", {revision: 2n, values: {"cache/last": {value: "18"}}})
    }
    const save = (phase, cas) => {
      const bytes = encode({phase, cas, identity: {attemptId: activeId, transactionId: secondTx, baseRevision: "r1"}})
      entries.set("attempt/" + activeId, {phase, revision: 3n, body: digest("7"),
        digest: createHash("sha256").update(bytes).digest("hex"), bytes})
    }
    globalThis.fixture = {
      prove() { return {startCallClient: () => call, free() {}} },
      async continue(worker, attemptId, options) {
        assert.equal(options !== undefined, dropAck)
        activeId = attemptId
        const attempt = await worker.openCall({public: {expected: "18"}, private: {seed: "9"}}, options)
        try { return await attempt.transaction.submit(options) }
        finally { attempt.close(); worker.close() }
      },
      provider(operation) { assert.equal(operation, "chain.submit.v1"); ++broadcasts },
      attempt(options) { return {async submit(scope) {
        const emit = phase => scope?.onProgress({kind: "transaction", phase, attemptId: activeId})
        await emit("Prepared")
        await options.checkpoint({attemptId: activeId, transactionId: secondTx, contractAddress,
          event: "Call", context: Uint8Array.of(3)})
        await options.provider("chain.submit.v1")
        await emit("Submitted")
        save("Accepted", null)
        if (fault === "early CAS") await options.journal.reply({operation: "private_state.compare_exchange.v1"})
        status = {status: "step_done", phase: "AwaitingCas", attemptId: activeId, transactionId: secondTx,
          durableAcknowledged: fault !== "undurable", receipt: observed}
        if (scope) {
          const interrupted = new Promise(resolve => scope.signal.addEventListener("abort", resolve, {once: true}))
          await Promise.race([interrupted, emit("Accepted")])
          if (scope.signal.aborted) {
            aborted = true
            throw Object.assign(Error("uncertain"), {code: "uncertain", attemptId: activeId})
          }
        }
        await options.journal.reply({operation: "private_state.compare_exchange.v1"})
        save("Committed", entries.get("cas/" + activeId))
        status = {...status, phase: "Committed", privateRevision: "r2", privateCommitted: true, privateAcknowledged: true}
        await emit("Committed")
        return {...receipt, attemptId: activeId}
      }} }
    }
    const attemptIds = [deployId, firstId]
    const beforeContinuation = await committedJournal(journal, attemptIds, "noctium")
    const operation = runRecoveredFollowup({target, client, config: {binding: {entrypoint: "claim"},
      hostContext: {namespace: "noctium"}}, journal, deployment, call: {...observed, height: "3", transactionId: firstTx},
      attemptIds, beforeContinuation, dropAck})
    if (fault) await assert.rejects(operation, fault === "undurable" ? /follow-up did not stop at durable acceptance/ : /wrong progress cancellation/)
    else assert.deepEqual(await operation, {attemptId: activeId, receipt: observed})
    assert.equal(aborted, dropAck && fault !== "early CAS")
    assert.equal(broadcasts, 1)
    assert.equal(writes, dropAck ? 0 : 1)
    assert.equal(entries.get("attempt/" + activeId).phase, dropAck ? "Accepted" : "Committed")
    assert.equal(entries.get("state/noctium").revision, dropAck ? 1n : 2n)
  }
})

test("the preceding worker checks inclusion and terminates the independently launched recovery worker", async t => {
  const {run, checkFollowupWorker} = await loadWorker(t, true)
  const later = {...observed, finalizedHeight: "7", finalizedHash: digest("9")}
  let reply = {passed: true, receipt, observed: later}
  let dropAck = false
  let closed = 0
  const effects = []
  const followup = {attemptId: secondId, receipt: observed}
  const report = {passed: true, followupCommitted: true, followupPrivateCommitInterrupted: false, followupReceipt: observed}
  globalThis.fixture = {
    effects,
    open() { return {close() { effects.push("journal closed") }} },
    resume() { effects.push("original worker finalized"); return {followup, report} }
  }
  t.mock.method(globalThis, "fetch", async () => ({ok: true, json: async () => ({dropAck}),
    arrayBuffer: async () => new ArrayBuffer(0)}))
  globalThis.location = new URL(workerURL + "&resume=1")
  globalThis.Worker = class {
    constructor(url, options) {
      assert.equal(url.href, workerURL + "&recoverFollowup=1")
      assert.deepEqual(options, {type: "module"})
      effects.push("second worker opened")
      queueMicrotask(() => this.onmessage({data: reply}))
    }
    terminate() { ++closed }
  }
  t.after(() => { delete globalThis.location; delete globalThis.Worker; delete globalThis.fixture })
  assert.deepEqual(await run(), report)
  assert.deepEqual(effects, ["init", "original worker finalized", "journal closed", "second worker opened"])
  dropAck = true
  assert.deepEqual(await run(), {...report, followupPrivateCommitInterrupted: true, followupReceipt: later})
  reply = {...reply, observed: {...observed, extrinsicIndex: 3}}
  await assert.rejects(checkFollowupWorker(followup), /changed retry inclusion/)
  reply = {...reply, receipt: {...receipt, attemptId: firstId}, observed}
  await assert.rejects(checkFollowupWorker(followup), /crossed follow-up recovery/)
  assert.equal(closed, 4)
})
