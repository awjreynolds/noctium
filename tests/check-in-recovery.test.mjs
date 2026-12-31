import assert from "node:assert/strict"
import test from "node:test"
import { createHash } from "node:crypto"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { run } from "../examples/CheckIn/run.mjs"
import { projectHost } from "../scripts/project-app.mjs"
import * as sdk from "../sdk/typescript/dist/index.js"

const project = new URL("../examples/CheckIn/", import.meta.url)
const original = readFileSync(new URL("Contract.lean", project), "utf8")
const digest = text => createHash("sha256").update(text).digest("hex")
const source = digest(original)
const address = "a".repeat(64)
const transaction = "b".repeat(64)
const view = (visitor, latestTransaction = transaction) => ({
  address, source, latestTransaction, managed: true, state: { visitor }
})
const arrive = (host, platform = "node") => run(platform, host, "arrive", address)
const quote = { address, transaction, source }

test("stale client refuses a changed write before approval", async () => {
  const changed = original.replace("visitor := number", "visitor := 43")
  assert.notEqual(changed, original)
  const folder = mkdtempSync(join(process.cwd(), "build/experiments/stale-"))
  let approvals = 0
  try {
    writeFileSync(join(folder, "Contract.lean"), changed)
    const host = projectHost(folder, () => { approvals++; return true }, {
      async deploy({ approve }) {
        await approve({ ...quote, source: digest(changed) })
        return view("0")
      }
    })
    await assert.rejects(run("node", host, "deploy"), /Restore Contract.lean/)
    assert.equal(approvals, 0)
  } finally { rmSync(folder, { recursive: true, force: true }) }
})

test("direct success with a different visitor requires a read", async () => {
  let calls = 0
  await assert.rejects(arrive(async request => {
    if (request.action === "read") return view("0")
    calls++
    return view("43")
  }), /read /i)
  assert.equal(calls, 1)
})

test("a public map is refused before contacting the host", () => {
  let requests = 0
  const op = sdk.entrypoint({ contract: "Desk", profile: "local", entrypoint: "enter" }, {
    public: sdk.record({}), private: sdk.record({}), witnesses: {}, constructor: sdk.record({}),
    state: sdk.record({ seen: sdk.nativeBoolMap }), result: sdk.noResult
  })
  assert.throws(() => op.project(() => { requests++ }, source), /map/i)
  assert.equal(requests, 0)
})

for (const platform of ["node", "chrome"]) {
  test(platform + " dropped B never reuses A approval", async () => {
    let reads = 0
    const host = projectHost("/", () => true, {
      async read() { return view(++reads < 3 ? "0" : "42") },
      async call(_, options) { await options.approve(quote); return view("42") }
    })
    await arrive(host, platform)
    await assert.rejects(arrive(request => {
      if (request.action === "call") throw Error("Dropped before delivery.")
      return host(request)
    }, platform), /No matching approval/)
    assert.equal((await host({ action: "read", address, source })).approvedTransaction, undefined)
  })

  test(platform + " interleaved caller without approval cannot recover", async () => {
    let reads = 0
    const host = projectHost("/", () => true, {
      async read() { return view(++reads < 3 ? "0" : "42") },
      async call(_, options) { await options.approve(quote); throw Error("Lost") }
    })
    let release
    const pending = new Promise(resolve => { release = resolve })
    let ready
    const started = new Promise(resolve => { ready = resolve })
    const b = arrive(async request => {
      if (request.action !== "call") return host(request)
      ready()
      await pending
      throw Error("Dropped before delivery.")
    }, platform)
    await started
    try { assert.equal((await arrive(host, platform)).visitor, "42") }
    finally { release() }
    await assert.rejects(b, /No matching approval/)
  })

  for (const matches of [false, true]) test(platform + " pending recovery matches " + matches, async () => {
    let reads = 0
    let calls = 0
    const ids = []
    const host = projectHost("/", () => true, {
      async read() {
        if (++reads === 1) return view("0")
        if (reads === 2) throw Error("Unsettled attempt. Run read to observe the original transaction.")
        return view("42", matches ? transaction : "d".repeat(64))
      },
      async call(_, options) { calls++; await options.approve(quote); throw Error("Lost") }
    })
    const result = arrive(request => {
      if (reads) ids.push(request.callId)
      return host(request)
    }, platform)
    if (matches) assert.equal((await result).visitor, "42")
    else await assert.rejects(result, new RegExp(transaction + ".*may have landed.*Do not repeat"))
    assert.equal(calls, 1)
    assert.equal(reads, 3)
    assert.ok(ids[0])
    assert.deepEqual(ids, Array(3).fill(ids[0]))
  })

  for (const reason of ["Locked deployment differs from source. Use deploy --new.", "Attempt cancelled or rejected."])
    test(platform + " actionable " + reason, async () => {
      await assert.rejects(arrive(async request => {
        if (request.action === "call") throw Error(reason)
        return view("0")
      }, platform), error => !error.message.includes("--new") && error.message.includes("read " + address) &&
        (!reason.includes("source") || error.message.includes("Restore Contract.lean")))
    })
}

test("a changed retained source blocks the quote before approval", async () => {
  let approvals = 0
  const host = projectHost("/", () => { approvals++; return true }, {
    async read() { return view("0") },
    async call(_, options) {
      await options.approve({ ...quote, source: "d".repeat(64) })
      return view("42")
    }
  })
  await assert.rejects(arrive(host), /Restore Contract.lean/)
  assert.equal(approvals, 0)
})

test("a plain read does not claim a successful call", async () => {
  const host = projectHost("/", () => true, {
    async read() { return view("0") },
    async call(_, options) { await options.approve(quote); return view("42") }
  })
  await arrive(host)
  assert.equal((await host({ action: "read", address, source })).approvedTransaction, undefined)
})

test("an old approval is evicted and a consumed one never reappears", async () => {
  const host = projectHost("/", () => true, {
    async read() { return view("42") },
    async call(_, options) { await options.approve(quote); return view("42") }
  })
  const binding = { profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "CheckIn", entrypoint: "arrive" }
  for (let i = 0; i <= 64; ++i)
    await host({ action: "call", source, binding, address, callId: String(i) })
  const recover = async callId => (await host({ action: "read", address, source, callId })).approvedTransaction
  assert.equal(await recover("0"), undefined)
  assert.equal(await recover("64"), transaction)
  assert.equal(await recover("64"), undefined)
})

function counter(host) {
  const amount = sdk.integer(65536n)
  return sdk.entrypoint({ contract: "Desk", profile: "midnight-ledger-10-zkir-4.0.0-rc.2", entrypoint: "add" }, {
    public: sdk.record({ amount }), private: sdk.record({}), witnesses: {}, constructor: sdk.record({}),
    state: sdk.record({ total: amount }), result: sdk.noResult
  }).project(host, source)
}

test("interleaved calls keep the original approved transaction in recovery advice", async () => {
  const later = "d".repeat(64)
  let total = 0
  const host = projectHost("/", () => true, {
    async read() { return { ...view("0", later), state: { total: String(total) } } },
    async call(_, { inputs, approve }) {
      const first = inputs.amount === "5"
      await approve({ ...quote, transaction: first ? transaction : later })
      total += Number(inputs.amount)
      if (!first) return this.read()
      await desk.call(address, { amount: 7n }, state => state.total === 12n)
      throw Error("Lost")
    }
  })
  const desk = counter(host)
  await assert.rejects(desk.call(address, { amount: 5n }, state => state.total === 5n), error =>
    error.message.includes(transaction) && !error.message.includes(later) &&
    error.message.includes("This call may have landed. Do not repeat it.") && error.message.includes("Run read " + address))
  assert.equal(total, 12)
})

test("a matching transaction with unexpected state reports inclusion", async () => {
  const desk = counter(async request => {
    if (request.action === "call") throw Error("Lost")
    return { ...view("0"), approvedTransaction: transaction, state: { total: "12" } }
  })
  await assert.rejects(desk.call(address, { amount: 5n }, state => state.total === 5n),
    new RegExp(transaction + " landed.*Do not repeat"))
})

test("unsettled recovery pauses between reads and stops after five minutes", async t => {
  t.mock.timers.enable({ apis: ["Date", "setTimeout"] })
  let reads = 0
  const desk = counter(async request => {
    if (request.action === "call") throw Error("Lost")
    if (++reads > 300) throw Error("Too many reads")
    throw Error("Unsettled attempt. Transaction " + transaction + ".")
  })
  const result = desk.call(address, { amount: 5n }, () => true)
  const outcome = result.catch(error => error)
  const flush = () => new Promise(resolve => setImmediate(resolve))
  await flush()
  assert.equal(reads, 1)
  t.mock.timers.tick(999)
  await flush()
  assert.equal(reads, 1)
  t.mock.timers.tick(1)
  await flush()
  assert.equal(reads, 2)
  t.mock.timers.tick(299000)
  await flush()
  assert.equal(reads, 2)
  assert.match((await outcome).message, new RegExp(transaction + ".*Do not repeat.*Run read " + address))
})

test("pending project reads identify the approved transaction", async () => {
  const host = projectHost("/", () => true, {
    async call(_, { approve }) { await approve(quote); throw Error("Lost") },
    async read() { throw Error("Unsettled attempt.") }
  })
  const request = { source, address, callId: "one", binding: { profile: "midnight-ledger-10-zkir-4.0.0-rc.2" } }
  await assert.rejects(host({ ...request, action: "call" }), /Lost/)
  await assert.rejects(host({ ...request, action: "read" }), new RegExp("Unsettled attempt.*" + transaction))
})

test("the first recovery read has a deadline and keeps the approved ID", async t => {
  t.mock.timers.enable({ apis: ["setTimeout"] })
  const host = projectHost("/", () => true, {
    async call(_, { approve }) { await approve(quote); throw Error("Lost") }
  })
  const desk = counter(request => request.action === "call" ? host(request) : new Promise(() => {}))
  const result = desk.call(address, { amount: 5n }, () => true)
  await new Promise(resolve => setImmediate(resolve))
  t.mock.timers.tick(300000)
  await assert.rejects(result, new RegExp("timed out.*" + transaction + ".*Do not repeat"))
})
