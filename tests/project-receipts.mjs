import { spawnSync } from "node:child_process"
import { randomInt } from "node:crypto"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { resolve } from "node:path"
import { localnet } from "../scripts/project-localnet.ts"
import { answerWitnesses } from "../scripts/project-witnesses.mjs"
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
assert.deepEqual(config.calls[0], { operation: "mint", inputs: {}, before: {}, after: state, refused: false, walletId: 0, wallet: {}, walletAfter: wallet })
assert.deepEqual(config.calls[2].wallet, wallet)
assert.equal(Object.hasOwn(config.calls[1], "message"), false)
for (const diff of [{ constructor: {} }, { wallet: {} }, { before: {} }, { message: undefined }, { walletAfter: {} }, { after: {} }])
  assert.throws(() => sequenceConfig([calls[0], { ...calls[1], ...diff }], "Credit"), /one sequence|discontinuous state|invalid refusal/)
for (const diff of [{ wallet: {}, walletAfter: {} }, { before: {}, after: {} }])
  assert.throws(() => sequenceConfig([calls[0], { ...calls[1], ...diff }], "Credit"), /discontinuous state/)
assert.throws(() => sequenceConfig(calls.slice(1), "Credit"), /one sequence/)
assert.throws(() => sequenceConfig([{ ...calls[1], constructor: {} }], "Credit"), /accepted call/)
console.log("PASS constructor arguments, private and public state continuity, refused writes and missing messages")

const other = { "noctium/Wallet/previous": "664422" }
const owners = [
  { ...calls[0], walletId: 0, wallet: other },
  { ...calls[1], walletId: 1, wallet: other, walletAfter: other },
  { ...calls[2], walletId: 0, walletAfter: other },
  { ...calls[2], walletId: 1, before: {}, wallet: other }
]
const switched = sequenceConfig(owners, "Credit")
assert.deepEqual(switched.calls.map(c => c.walletId), [0, 1, 0, 1])
for (const [index, diff, reason] of [
  [1, { walletAfter: wallet }, /invalid refusal/],
  [1, { before: {} }, /discontinuous state/],
  [2, { wallet: other }, /discontinuous state/],
  [3, { wallet: wallet }, /discontinuous state/],
  [3, { walletId: -1 }, /wallet/]
]) assert.throws(() => sequenceConfig(owners.map((c, i) => i === index ? { ...c, ...diff } : c), "Credit"), reason)
console.log("PASS interleaved wallets, stale reuse and refused writes")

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

async function checkWalletCallbacks() {
  for (const args of [["--witnesses"], ["--witnesses", "--save-evidence"], ["--witnesses", "a", "--witnesses", "b"],
                      ["--test", "test", "--save-evidence"], ["--save-evidence", "--test", "test"]])
    await assert.rejects(localnet(".", args), /Usage: noctium localnet/)

  const name = "findSecret"
  const entry = { name: "claim", nativePlanFile: "plan", nativeCircuitFile: "circuit" }
  const metadata = { contracts: [{ name: "Gate", entrypoints: [entry] }], hostWitnessPlans: [
    { contract: "Gate", entrypoint: "claim", target: "entrypoint", bindingFile: "binding", controlFile: "control" }
  ] }
  const provider = { name, operation: "secret.v1", capability: "wallet",
    parameters: [{ name: "minimum", type: "UIntRange<256>" }], resultType: "UIntRange<4294967296>" }
  const binding = { calls: [{ name, ordinal: "0", inputs: ["privateSlot"], resultType: provider.resultType }] }
  const artifacts = { plan: { state: [] }, control: { witnesses: [provider] }, binding }
  const inspect = enabled => supported(metadata, file => artifacts[file], enabled).operations
  assert.throws(() => inspect(false), /host witness findSecret/)
  const operations = inspect(true)
  const row = { operation: "claim", inputs: { privateSlot: "43" },
    walletCalls: [{ name, ordinal: 0, arguments: { minimum: "42" } }] }
  mkdirSync("build/experiments", { recursive: true })
  const dir = mkdtempSync(resolve("build/experiments/witness-"))
  try {
    const file = resolve(dir, "answers.mjs")
    function invoke(body, timeout = 5000) {
      writeFileSync(file, "export async function findSecret({minimum}, request) { " + body + " }")
      const call = structuredClone(row)
      answerWitnesses([call], operations, file, timeout)
      return call.inputs.privateSlot
    }
    assert.equal(invoke('if (minimum !== 42n || request.operation !== "secret.v1" || request.capability !== "wallet") throw Error(); return 4294967295n'), "4294967295")
    assert.equal(invoke("return 0n"), "0")
    assert.throws(() => invoke("return 3456789123"), /findSecret.*type/)
    assert.throws(() => invoke("return 4294967296n"), /findSecret.*range/)
    assert.throws(() => invoke("return -1n"), /findSecret.*range/)
    assert.throws(() => invoke('throw Error("3456789123")'), { message: "Wallet callback findSecret failed." })
    assert.throws(() => invoke("return new Promise(() => {})", 800), /findSecret.*timed out/)
    assert.throws(() => invoke("for (;;) {}", 800), /findSecret.*timed out/)
    writeFileSync(file, "export const other = () => 1n")
    assert.throws(() => answerWitnesses([row], operations, file), /findSecret.*missing/)
    assert.throws(() => answerWitnesses([row], operations, file + ".missing"), /findSecret.*failed/)
    assert.throws(() => answerWitnesses([{ ...row, walletCalls: [{ name, ordinal: 1 }] }], operations, file), /findSecret.*binding/)
    assert.equal(row.inputs.privateSlot, "43")
    const secret = String(randomInt(1000000000, 4294967296))
    writeFileSync(file, `export function findSecret() {
      console.log(process.env.TEST_WALLET_VALUE)
      console.error(process.env.TEST_WALLET_VALUE)
      throw Error(process.env.TEST_WALLET_VALUE)
    }`)
    const script = `import { answerWitnesses } from "./scripts/project-witnesses.mjs"
      answerWitnesses([${JSON.stringify(row)}], ${JSON.stringify(operations)}, ${JSON.stringify(file)})`
    const result = spawnSync(process.execPath, ["--input-type=module", "-e", script],
      { encoding: "utf8", env: { ...process.env, TEST_WALLET_VALUE: secret } })
    assert.equal(result.status, 1)
    assert.ok(!(result.stdout + result.stderr).includes(secret), "private reply in callback failure output")
    assert.match(result.stderr, /Wallet callback findSecret failed/)
    function scalar(type, body) {
      provider.resultType = type
      binding.calls[0].resultType = type
      return invoke(body)
    }
    assert.equal(scalar("Bool", "return true"), true)
    assert.throws(() => scalar("Bool", "return 1n"), /findSecret.*type/)
    assert.deepEqual(scalar("Bytes<2>", "return Uint8Array.of(3, 7)"), { kind: "bytes", values: [3, 7] })
    assert.throws(() => scalar("Bytes<2>", "return Uint8Array.of(3)"), /findSecret.*length/)
    assert.equal(scalar("Native", "return 9007199254740993n"), "9007199254740993")
    assert.throws(() => scalar("Native", "return 1n << 255n"), /findSecret.*range/)
    console.log("PASS typed wallet reply, request, private slot, range, timeout, throw and missing callback")
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

await checkWalletCallbacks()
