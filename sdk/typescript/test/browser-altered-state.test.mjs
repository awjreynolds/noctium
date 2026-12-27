import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import ts from "typescript"

const page = readFileSync(new URL("../../web/tests/browser-localnet.ts", import.meta.url), "utf8")
  .replace('"./noctium_witness.js"', '"data:text/javascript,export const BrowserClient = null"')
const {outputText} = ts.transpileModule(page, {
  compilerOptions: {target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ES2022}
})
const {refuseAlteredState} =
  await import("data:text/javascript;base64," + Buffer.from(outputText).toString("base64"))

const attemptId = "a".repeat(64)
const refused = {status: "step_error", error: "noctium_client_Receipt"}
const encode = value => new TextEncoder().encode(JSON.stringify(value))

async function observe(t, {last = refused, change = () => {}, statuses = ["pending", "finalized"]} = {}) {
  const rows = new Map([["attempt/" + attemptId, {revision: 3n, digest: "d"}]])
  const states = []
  const served = statuses.map(status => ({kind: "observed", status, receipt: {contractState: [1, 2, 3]}}))
  t.mock.method(globalThis, "fetch", async () => ({ok: true, json: async () => served.shift()}))
  let pending, status
  const client = {
    command(name) { assert.equal(name, "observe"); pending = true },
    poll: () => encode(pending ? {status: "pending", busy: true} : status),
    request: () => pending ? encode({operation: "chain.observe.v1", requestId: "1"}) : new Uint8Array(),
    transactionRequest: () => new Uint8Array(),
    complete(_id, bytes) {
      const reply = JSON.parse(new TextDecoder().decode(bytes))
      pending = false
      status = {busy: false, ...reply.status === "pending" ? {status: "step_done"} : last}
      if (reply.status === "finalized") {
        states.push(reply.receipt.contractState)
        change(rows)
      }
    }
  }
  assert.equal(await refuseAlteredState(
    client, {read: async key => rows.get(key)}, {approve: false}, attemptId), true)
  return states
}

test("the recovery page alters one finalized state and requires the refusal", async t => {
  assert.deepEqual(await observe(t), [[1, 2, 2]])
})

test("the recovery page fails when the client takes the altered state", async t => {
  for (const last of [{status: "step_done"}, {...refused, status: "step_done"},
    {status: "step_error", error: "noctium_client_Uncertain"}, {...refused, receipt: {}}])
    await assert.rejects(observe(t, {last}), /Altered finalized state was accepted/)
})

test("the recovery page fails when the refusal leaves a trace", async t => {
  const key = "attempt/" + attemptId
  for (const change of [rows => rows.set(key, {revision: 4n, digest: "d"}),
    rows => rows.set(key, {revision: 3n, digest: "e"}), rows => rows.delete(key),
    rows => rows.set("state/noctium", {}), rows => rows.set("cas/" + attemptId, {})])
    await assert.rejects(observe(t, {change}), /changed durable or private state/)
})
