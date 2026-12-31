import http from "node:http"
import assert from "node:assert/strict"
import { createServer } from "node:net"
import { finalizedRows, parseReplay, receipts, sequenceConfig, summary, supported } from "../scripts/project-receipts.mjs"
import { availablePort, checkDisk, checkDocker, ready } from "../scripts/project-node.mjs"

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

const state = { ok: true, cash: "90", paid: [["2", "10"]], claims: [["2", null], ["1", null]], count: "2" }
const ledger = { ...state, claims: [["1", null], ["2", null]] }
const wallet = { "noctium/Wallet/previous": "998866" }
const calls = [
  { constructor: { reserve: "100" }, operation: "mint", inputs: {}, before: {}, after: state, refused: false, walletAfter: wallet },
  { operation: "send", before: state, after: state, refused: true, message: 'overdraft "limit"\n', wallet, walletAfter: wallet },
  { operation: "send", before: state, after: {}, refused: false, wallet, walletAfter: wallet }
]
const warnings = []
const warn = console.warn
console.warn = message => warnings.push(message)
try {
  sequenceConfig(calls, "Credit")
  assert.deepEqual(warnings, [])
  for (const second of ["9007199254740993", "18446744073709551615"]) {
    const json = '[{"blockTimeSeconds":' + second + '}]'
    const rows = parseReplay(json)
    assert.equal(JSON.stringify(rows), json)
    const timed = sequenceConfig([calls[0], { ...calls[1], ...rows[0] }], "Credit")
    assert.equal(Object.hasOwn(timed.calls[1], "blockTimeSeconds"), false)
    assert.equal(warnings.pop(), "localnet uses the node's block time and ignores warp")
  }
} finally {
  console.warn = warn
}
console.log("PASS exact replay seconds and localnet clock warning")
const config = sequenceConfig(calls, "Credit")
assert.deepEqual(config.state, { reserve: "100" })
const asked = { walletCalls: [{ name: "Wallet.read", ordinal: 0, arguments: {} }], walletRule: "overdraft" }
const { walletCalls, walletRule } = sequenceConfig([calls[0], { ...calls[1], ...asked, uncheckedWallet: true }, calls[2]], "Credit").calls[1]
assert.deepEqual({ walletCalls, walletRule }, asked)
assert.deepEqual(config.calls[0], { operation: "mint", inputs: {}, before: {}, after: state, refused: false, wallet: {}, walletAfter: wallet })
assert.deepEqual(config.calls[2].wallet, wallet)
assert.equal(Object.hasOwn(config.calls[1], "message"), false)
for (const diff of [{ constructor: {} }, { wallet: {} }, { before: {} }, { message: undefined }, { walletAfter: {} }, { after: {} }])
  assert.throws(() => sequenceConfig([calls[0], { ...calls[1], ...diff }], "Credit"), /one sequence|discontinuous state|invalid refusal/)
for (const diff of [{ wallet: {}, walletAfter: {} }, { before: {}, after: {} }])
  assert.throws(() => sequenceConfig([calls[0], { ...calls[1], ...diff }], "Credit"), /discontinuous state/)
assert.throws(() => sequenceConfig(calls.slice(1), "Credit"), /one sequence/)
assert.throws(() => sequenceConfig([{ ...calls[1], constructor: {} }], "Credit"), /accepted call/)
console.log("PASS constructor arguments, private and public state continuity, refused writes and missing messages")

function transaction(receipt, attemptId, recover = false) {
  const { transactionId, contractAddress } = receipt
  return [{ phase: "Prepared", attemptId, transactionId, contractAddress }, { submitted: transactionId },
    ...recover ? [{ recovered: transactionId, attemptId }] : [], { ...receipt, attemptId }]
}
const sizes = new Map([["mint", { rows: 123, k: 9 }], ["send", { rows: 789, k: 10 }]])
function limits(call, operation) {
  return { call, operation, ...sizes.get(operation), provingMs: 1234, memoryBytes: 456, fee: "100000000000000000001" }
}
const rows = [...transaction(deploy, "D"), { step: 0, ledger: {} }, limits(1, "mint"), ...transaction(call, "C", true),
  { step: 1, ledger }, { refused: 2, ledger }, limits(3, "send"),
  ...transaction({ ...call, transactionId: "c", height: 9 }, "T"), { step: 3, ledger: {} }]
const render = values => summary(values, calls, sizes)
const output = render(rows)
assert.ok(output.includes("call 2 refused locally before submission, expected refusal: " + JSON.stringify(calls[1].message)))
assert.ok(output.includes("call 1 mint provingMs=1234 rows=123 k=9 fee=100000000000000000001 peakRssBytes=456"))
assert.ok(output.includes("call 3 send provingMs=1234 rows=789 k=10 fee=100000000000000000001 peakRssBytes=456"))
assert.doesNotMatch(output, /998866|noctium\/Wallet/)
const saved = output.replace("contractAddress=first", "contractAddress=" + "f".repeat(64))
  .replace(/transactionId=(.)/g, (_, id) => "transactionId=" + id.repeat(64))
assert.equal(finalizedRows(saved).additionalCalls.length, 1)
for (const invalid of [saved.replace("provingMs=1234", "provingMs=-1"), saved.replace("overdraft", "bad\"quote")])
  assert.throws(() => finalizedRows(invalid), /malformed row/)
assert.throws(() => render([...rows, { submitted: "b" }]), /trailing/)
const early = [...rows]
;[early[6], early[7]] = [early[7], early[6]]
assert.throws(() => render(early), /transcript/)
for (const [i, diff] of [[7, { recovered: "c" }], [7, { attemptId: "D" }], [5, { attemptId: "T" }],
  [8, { attemptId: "T" }], [10, { ledger: {} }], [10, { ledger: { ...ledger, ok: 1 } }],
  [10, { ledger: { ...ledger, count: "3" } }], [10, { ledger: { ...ledger, claims: [["1", null]] } }],
  [14, { transactionId: "a" }], [14, { height: 5 }]])
  assert.throws(() => render(rows.map((row, j) => i === j ? { ...row, ...diff } : row)),
    new Map([[5, /transcript/], [7, /transcript/], [8, /distinct attempts/],
      [10, /conflicting finalized state/], [14, /finalized deployment and call/]]).get(i))
for (const diff of [{ call: 2 }, { operation: "mint" }, { k: 9 }, { rows: 123 }, { memoryBytes: 0 },
  { provingMs: -1 }, { fee: 100 }, { fee: "-1" }])
  assert.throws(() => render(rows.map((row, j) => j === 11 ? { ...row, ...diff } : row)), /transcript|limits/)
console.log("PASS ordered attempts, recovery, exact ledger types, unchanged refusals, call limits and submission count")

const entry = { name: "pay", nativePlanFile: "plan.json", nativeCircuitFile: "pay.zkir" }
const metadata = { contracts: [{ name: "Credit", entrypoints: [entry, { name: "mint", nativePlanFile: "mint.json", nativeCircuitFile: "mint.zkir" }] }],
  hostWitnessPlans: [{ target: "standalone", circuit: "mintInputs", controlFile: "standalone.json" },
    { target: "entrypoint", circuit: "mintInputs", contract: "Credit", entrypoint: "mint",
      controlFile: "wallet.json", bindingFile: "binding.json" }] }
const fields = [{ name: "cash", kind: { cell: "Native" } }, { name: "paid", kind: { map: ["Native", "Bool"] } },
  { name: "other", kind: { map: ["UIntRange<256>", "Bytes<32>"] } },
  { name: "count", kind: { tree: { counter: true } } }, { name: "keys", kind: { tree: { set: "Native" } } }]
const inspect = (plan, operation = "private_state.read.v1", resultType = "Bool") => supported(metadata, file =>
  file === "wallet.json" ? { witnesses: [{ operation, name: "source", resultType, privateKey: "wallet/last" }] } : file === "mint.json" ? plan : { state: fields })
const textFields = [{ name: "title", kind: { opaqueString: true } }, { name: "note", kind: { cell: "OpaqueString" } },
  { name: "notes", kind: { tree: { map: ["Bytes<32>", { scalar: "OpaqueString" }] } } },
  { name: "amounts", kind: { map: ["OpaqueString", "UIntRange<256>"] } }]
assert.equal(inspect({ state: textFields }).operations.length, 2)
console.log("PASS local deploy and call accept text fields and maps")
const { operations } = inspect({ state: fields })
assert.deepEqual(operations.map(op => op.label), ["Credit.pay", "Credit.mint"])
assert.deepEqual(operations[0].files, [["plan", "plan.json"], ["circuit", "pay.zkir"]])
assert.deepEqual(operations[1].files, [["plan", "mint.json"], ["circuit", "mint.zkir"],
  ["witnessBinding", "binding.json"], ["witnessControl", "wallet.json"]])
for (const kind of [{ tree: { list: "Native" } }, { tree: { set: { composite: {} } } }, { tree: { counter: false } },
  { map: ["Native", { map: ["Native", "Bool"] }] }, { cell: "OpaqueBytes" }, { opaqueString: false },
  { tree: { map: ["Native", { scalar: "OpaqueString" }] } }, { tree: { map: ["Bytes<32>", { scalar: "OpaqueBytes" }] } }])
  assert.throws(() => inspect({ state: [...fields, { name: "extra", kind }] }), /Credit.mint: state extra/)
assert.throws(() => inspect({ state: fields, constructor: { witness: {} } }), /constructor witness/)
assert.throws(() => inspect({ state: fields }, "external.v1"), /Credit.mint: host witness source/)
assert.throws(() => inspect({ state: fields }, undefined, "Payload"), /Credit.mint: private state wallet\/last/)
for (const extra of [{ target: "standalone", circuit: "other" }, { ...metadata.hostWitnessPlans[1] }])
  assert.throws(() => supported({ ...metadata, hostWitnessPlans: [...metadata.hostWitnessPlans, extra] },
    file => file === "wallet.json" ? { witnesses: [] } : { state: fields }), /unmatched host witness/)
console.log("PASS operations, maps, sets, counters, private reads and named refusal of unsupported state and providers")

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

for (const [answer, received] of [["0x" + "ab".repeat(32), "0x" + "ab".repeat(32)], ["private sentinel", "no block hash"]]) {
  const node = http.createServer((_, reply) => reply.end(JSON.stringify({ result: answer })))
  await new Promise(resolve => node.listen(0, "127.0.0.1", resolve))
  try {
    await assert.rejects(ready("http://127.0.0.1:" + node.address().port, "cd".repeat(32)),
      { message: "disposable node returned an unexpected genesis: received " + received + ", expected 0x" + "cd".repeat(32) })
  } finally { node.close() }
}
console.log("PASS a wrong genesis names both values, and no foreign text")
