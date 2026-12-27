import assert from "node:assert/strict"
import { createServer } from "node:net"
import { finalizedRows, receipts, summary, supported } from "../scripts/project-receipts.mjs"
import { availablePort, checkDisk, checkDocker } from "../scripts/project-node.mjs"

const deploy = { event: "Deploy", height: 4, transactionId: "a", contractAddress: "first", privateCommitted: true }
const call = { ...deploy, event: "Call", height: 6, transactionId: "b" }
assert.deepEqual(receipts([deploy, call]), [deploy, call])
for (const pair of [[deploy], [call, deploy], ...[{ event: "PartiallyAccepted" }, { height: 4 },
  { contractAddress: "other" }, { transactionId: "a" }, { privateCommitted: false }].map(diff => [deploy, { ...call, ...diff }])])
  assert.throws(() => receipts(pair), /finalized deployment and call/)
console.log("PASS receipt ordering, partial outcome, address, transaction and commit checks")

const text = ["a", "b", "c"].map((id, i) =>
  (i ? "Call" : "Deploy") + " finalized height=" + (i + 1) + " transactionId=" + id.repeat(64)).join("\n")
assert.equal(finalizedRows(text).additionalCalls[0].transactionId, "c".repeat(64))
assert.throws(() => finalizedRows(text.slice(0, -1)), /malformed row/)
assert.throws(() => finalizedRows(text.replace("height=3", "height=1")), /distinct ordered/)
assert.throws(() => finalizedRows(text.replace("c".repeat(64), "a".repeat(64))), /distinct ordered/)
console.log("PASS damaged, reordered and duplicate additional receipt rows")

const state = { ok: true, cash: "90", paid: [["2", "10"]] }
const calls = [{ before: {}, after: state }, { before: state, after: state, refused: true }, { before: state, after: {} }]
function transaction(receipt, attemptId, recover = false) {
  const { transactionId, contractAddress } = receipt
  return [{ phase: "Prepared", attemptId, transactionId, contractAddress }, { submitted: transactionId },
    ...recover ? [{ recovered: transactionId, attemptId }] : [], { ...receipt, attemptId }]
}
const rows = [...transaction(deploy, "D"), { step: 0, ledger: {} }, ...transaction(call, "C", true),
  { step: 1, ledger: state }, { refused: 2, ledger: state },
  ...transaction({ ...call, transactionId: "c", height: 9 }, "T"), { step: 3, ledger: {} }]
const render = values => summary(values, calls)
assert.match(render(rows), /call 2 refused locally/)
assert.equal(finalizedRows(render(rows).replace("contractAddress=first", "contractAddress=" + "f".repeat(64))
  .replace(/transactionId=(.)/g, (_, id) => "transactionId=" + id.repeat(64))).additionalCalls.length, 1)
assert.throws(() => render([...rows, { submitted: "b" }]), /trailing/)
const early = [...rows]
;[early[5], early[6]] = [early[6], early[5]]
assert.throws(() => render(early), /transcript/)
for (const [i, diff] of [[6, { recovered: "c" }], [6, { attemptId: "D" }], [4, { attemptId: "T" }],
  [7, { attemptId: "T" }], [9, { ledger: {} }], [9, { ledger: { ...state, ok: 1 } }],
  [12, { transactionId: "a" }], [12, { height: 5 }]])
  assert.throws(() => render(rows.map((row, j) => i === j ? { ...row, ...diff } : row)),
    new Map([[4, /transcript/], [6, /transcript/], [7, /distinct attempts/],
      [9, /conflicting finalized state/], [12, /finalized deployment and call/]]).get(i))
console.log("PASS ordered attempts, recovery, exact ledger types, unchanged refusals and submission count")

const entry = { name: "pay", nativePlanFile: "plan.json" }
const metadata = { contracts: [{ name: "Credit", entrypoints: [entry] }] }
const fields = [{ name: "cash", kind: { cell: "Native" } }, { name: "paid", kind: { map: ["Native", "Bool"] } }]
assert.equal(supported(metadata, () => ({ state: fields })).label, "Credit.pay")
for (const kind of [{ tree: { set: "Native" } }, { map: ["Native", "Native"] }])
  assert.throws(() => supported(metadata, () => ({ state: [...fields, { name: "extra", kind }] })), /Credit.pay: state extra/)
assert.throws(() => supported(metadata, () => ({ state: fields, constructor: { witness: {} } })), /constructor witness/)
console.log("PASS named refusal for a set, a second map and a constructor witness")

for (const port of [0, 65536, "39944"]) await assert.rejects(availablePort(port), /invalid local port/)
const listener = createServer()
await new Promise(resolve => listener.listen(0, "127.0.0.1", resolve))
try { await assert.rejects(availablePort(listener.address().port), /unavailable/) } finally { listener.close() }
assert.throws(() => checkDisk({ bavail: 1, bsize: 4096 }), /2 GiB/)
const pins = { node: "node@pin", relay: "relay@pin" }
for (const [code, message] of [["ENOENT", /Docker missing/], ["ECONNREFUSED", /start Docker Desktop/]])
  assert.throws(() => checkDocker(pins, () => { throw { code } }), message)
assert.throws(() => checkDocker(pins, () => '["node@pin"]'), /docker pull relay@pin/)
console.log("PASS missing and stopped Docker, wrong image, port collision and low disk")
