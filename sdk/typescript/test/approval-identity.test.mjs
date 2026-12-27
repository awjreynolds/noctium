import assert from "node:assert/strict"
import {test} from "node:test"
import {isMainThread, parentPort, Worker} from "node:worker_threads"
import {nativeAttempt} from "../../node/transaction.mjs"
import {browserAttempt} from "../../web/transaction.mjs"
import {approvals} from "../dist/transaction.js"

// The request fields follow the runtime's metadata: a string or null entrypoint,
// a string network ID and a decimal string maxDust.
const subject = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", attemptId: "a".repeat(64),
  contractAddress: "b".repeat(64), event: "Call", entrypoint: "claim",
  intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "10000000000000000000000"}
const operations = ["funding.native.v1", "approval.sign.v1"]
const encode = value => Buffer.from(JSON.stringify(value))
const pendingRequest = (operation, change) => ({...subject, operation, abiVersion: 1, status: "need_host",
  requestId: "7", capability: "wallet", schema: "native.v1", hasPrivateArguments: true, ...change})
const crossings = [{entrypoint: "drain"}, {entrypoint: null}, {entrypoint: undefined}, {networkId: "preview"},
  {networkId: undefined}, {maxDust: "10000000000000000000001"}, {maxDust: 10}, {maxDust: undefined}]

/** Drive one attempt to a pending wallet request, then refuse. */
async function shown(adapter, request) {
  const seen = []
  let pending
  const wire = encode(request)
  const denied = encode({abiVersion: 1, status: "step_error"})
  const client = {
    command() { pending = wire; return wire },
    reportServiceFailure() { pending = undefined; return denied },
    poll: () => pending ?? denied,
    request: () => pending ? Buffer.from(pending) : Buffer.alloc(0),
    complete() { pending = undefined },
    privateRequest() { assert.fail("read private arguments of a refused request") }
  }
  const attempt = adapter({...subject, client, checkpoint: assert.fail, provider: assert.fail,
    async approve(value) { seen.push(value); return false }})
  let code
  await attempt.submit().catch(error => { code = error.code })
  return {seen, code}
}

async function checkAdapter(adapter) {
  for (const operation of operations) {
    const {seen, code} = await shown(adapter, pendingRequest(operation))
    assert.equal(code, "signing_refused")
    assert.deepEqual(seen, [{...subject, operation, requestId: "7", capability: "wallet"}])
    assert.ok(Object.isFrozen(seen[0]))
    for (const [intentSha256, code] of [[undefined, "missing_intent_sha256"], [null, "missing_intent_sha256"],
      ["8".repeat(64), "intent_sha256_mismatch"], ["", "intent_sha256_mismatch"]]) {
      assert.deepEqual(await shown(adapter, pendingRequest(operation, {intentSha256})), {seen: [], code})
      const decide = approvals({...subject, intentSha256}, assert.fail)
      await assert.rejects(decide(pendingRequest(operation)), {code})
    }
    await assert.rejects(approvals({...subject, intentSha256: "A".repeat(64)}, assert.fail)(
      pendingRequest(operation, {intentSha256: "A".repeat(64)})), {code: "intent_sha256_mismatch"})
    for (const change of crossings)
      assert.deepEqual(await shown(adapter, pendingRequest(operation, change)), {seen: [], code: "invalid_reply"})
  }
}

if (isMainThread) {
  test("the browser owner sees the contract, action, network and fee limit Rust will use", () =>
    checkAdapter(browserAttempt))

  test("the Node owner sees the contract, action, network and fee limit Rust will use", async () => {
    const worker = new Worker(new URL(import.meta.url))
    const failure = await new Promise((resolve, reject) => {
      worker.once("message", resolve)
      worker.once("error", reject)
    })
    assert.equal(failure, null)
  })

  test("deployment and maintenance name no entrypoint", async () => {
    for (const event of ["Deploy", "Maintain"]) {
      const expected = {...subject, event, entrypoint: null}
      const seen = []
      const decide = approvals(expected, async request => { seen.push(request); return true })
      const pending = {...pendingRequest(operations[0]), event}
      await assert.rejects(decide(pending), {code: "invalid_reply"})
      assert.equal(await decide({...pending, entrypoint: null}), true)
      assert.equal(seen[0].entrypoint, null)
      const named = approvals({...expected, entrypoint: "claim"}, assert.fail)
      await assert.rejects(named(pending), {code: "invalid_reply"})
    }
  })

  test("a driver without a complete expected action never reaches the owner", async () => {
    for (const change of [{entrypoint: undefined}, {entrypoint: ""}, {entrypoint: null}, {networkId: undefined},
      {networkId: ""}, {maxDust: undefined}, {maxDust: "01"}, {maxDust: "-1"}, {maxDust: 7},
      {maxDust: (1n << 128n).toString()}]) {
      const decide = approvals({...subject, ...change}, assert.fail)
      await assert.rejects(decide(pendingRequest(operations[0], change)), {code: "invalid_reply"})
    }
    const limit = {...subject, maxDust: ((1n << 128n) - 1n).toString()}
    assert.equal(await approvals(limit, async () => true)(pendingRequest(operations[0], limit)), true)
  })

  test("each request and driver field is read once, before the owner decides", async () => {
    const counted = (value, reads) => new Proxy(value, {
      get(target, key) {
        reads.set(key, (reads.get(key) ?? 0) + 1)
        // A second read would show another action.
        return reads.get(key) > 1 ? "f".repeat(64) : target[key]
      }
    })
    const driverReads = new Map(), requestReads = new Map()
    const seen = []
    const decide = approvals(counted(subject, driverReads), async request => { seen.push(request); return true })
    assert.equal(await decide(counted(pendingRequest(operations[1]), requestReads)), true)
    assert.deepEqual(seen, [{...subject, operation: operations[1], requestId: "7", capability: "wallet"}])
    for (const reads of [driverReads, requestReads])
      for (const [key, count] of reads) assert.equal(count, 1, String(key))
    assert.equal(driverReads.size, Object.keys(subject).length)
  })
} else {
  let failure = null
  try { await checkAdapter(nativeAttempt) } catch (error) { failure = String(error?.message ?? error) }
  parentPort.postMessage(failure)
}
