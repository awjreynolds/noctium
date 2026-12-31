import assert from "node:assert/strict"
import test from "node:test"
import { createHash } from "node:crypto"
import { readFileSync } from "node:fs"
import { run } from "../examples/CheckIn/run.mjs"
import { approveCall } from "../scripts/project-app.mjs"

const source = createHash("sha256").update(readFileSync(new URL("../examples/CheckIn/Contract.lean", import.meta.url))).digest("hex")
const address = "a".repeat(64)
const other = "b".repeat(64)
const view = (visitor, target = address) => ({ source, managed: true, address: target, state: { visitor },
  latestTransaction: "c".repeat(64), approvedTransaction: "c".repeat(64) })
const read = { action: "read", address }
const call = { action: "call", inputs: { number: "42" }, address }

async function trace(platform, action, exchanges, outcome) {
  const seen = []
  const host = async request => {
    const next = exchanges[seen.length]?.[1]
    const { binding, source: revision, callId, ...message } = request
    assert.equal(revision, source)
    assert.deepEqual(binding, { contract: "CheckIn", entrypoint: "arrive", profile: "midnight-ledger-10-zkir-4.0.0-rc.2" })
    seen.push(message)
    if (next instanceof Error) throw next
    return next
  }
  const result = run(platform, host, action, address)
  try {
    if (outcome instanceof RegExp) await assert.rejects(result, outcome)
    else assert.deepEqual(await result, { address, visitor: outcome })
  } finally {
    assert.deepEqual(seen, exchanges.map(([request]) => request))
  }
}

for (const platform of ["node", "chrome"]) {
  const check = (action, exchanges, outcome) => trace(platform, action, exchanges, outcome)
  const empty = [read, { ...view("0"), approvedTransaction: undefined }]
  const full = [read, view("42")]
  const lost = [call, Error("Reply lost. Read the original deployment.")]
  test(platform + " generated constructor, operation and read", async () => {
    await check("deploy", [[{ action: "deploy", inputs: {} }, view("0")]], "0")
    await check("arrive", [empty, [call, view("42")]], "42")
    await check("read", [empty], "0")
    await check("arrive", [full], "42")
  })
  test(platform + " before send reads empty and never retries", () =>
    check("arrive", [empty, lost, empty], /No matching approval.*read/))
  test(platform + " after send unresolved stops at read", () =>
    check("arrive", [empty, lost, [read, Error("Unsettled attempt. Run read to observe the original transaction.")],
      [read, Error("Run noctium node start.")]], /node start.*Run read/))
  test(platform + " after inclusion reads original deployment", () =>
    check("arrive", [empty, lost, full], "42"))
  test(platform + " same visitor from another transaction is insufficient", async () => {
    for (const target of ["d".repeat(64), undefined, "", null])
      await check("arrive", [empty, lost, [read, { ...view("42"), approvedTransaction: target }]],
        target ? /may have landed.*Do not repeat.*read/ : /No matching approval.*read/)
  })
  test(platform + " wrong address before send and on recovery", async () => {
    await check("arrive", [[read, view("0", other)]], /Wrong contract address.*Use/)
    await check("arrive", [empty, [call, view("42", other)]], /Wrong contract address.*Use/)
    await check("arrive", [empty, lost, [read, view("42", other)]], /Wrong contract address.*Use/)
  })
  test(platform + " changed source preserves refusal", () =>
    check("arrive", [empty, [call, Error("Locked deployment differs from source. Use deploy --new.")], empty], /Restore Contract.lean.*read /))
  test(platform + " stopped or unmanaged network blocks sending", async () => {
    await check("arrive", [[read, Error("Run noctium node start.")]], /node start/)
    await check("arrive", [[read, { ...view("0"), managed: false }]], /node start/)
  })
  test(platform + " generated visitor range", () => check("read", [[read, view("65536")]], /invalid_reply/))
}

test("replacement between read and approval blocks dispatch", () => {
  let approvals = 0
  const approve = () => { approvals++; return true }
  for (const changed of [other, undefined, null, ""]) {
    assert.throws(() => approveCall(address, { address: changed }, approve), /Wrong contract address.*Read/)
  }
  assert.equal(approvals, 0)
  assert.equal(approveCall(address, { address }, approve), true)
  assert.equal(approvals, 1)
})

test("project view requires managed status, original address and typed visitor", async () => {
  const original = view("42")
  for (const [key, replacement] of [["address", other], ["managed", "true"], ["state", {}]]) {
    for (const changed of [{ ...original, [key]: replacement }, { ...original }]) {
      if (changed[key] === original[key]) delete changed[key]
      await trace("node", "read", [[read, changed]], /Wrong contract address|node start|invalid_reply/)
    }
  }
  for (const state of [{}, { visitor: false }, { visitor: "042" }])
    await trace("node", "read", [[read, { ...original, state }]], /invalid_reply/)
  await trace("node", "read", [[read, { ...original, finalized: {}, state: { visitor: "42", extra: 1 } }]], "42")
})
