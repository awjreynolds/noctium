import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {createInterface} from "node:readline"
import {protocolVersions} from "@noctium/sdk"
import * as runtime from "@midnightntwrk/compact-runtime-v2"

const sha = bytes => createHash("sha256").update(bytes).digest("hex")
const lines = createInterface({input: process.stdin})[Symbol.asyncIterator]()
const receive = async () => JSON.parse((await lines.next()).value)
const {contract, entry, operation, inputs, address, live} = await receive()
const source = new URL(`./${contract}/bindings/typescript/${contract}.${operation}.ts`, import.meta.url)
const clientSha256 = sha(readFileSync(source))
const {client, binding, schema} = await import(source)
assert.equal(binding.contract, contract)
assert.equal(binding.entrypoint, operation)
assert.equal(entry || operation, operation)

const owner = contract === "Mine" && entry === "mint" ? await import("./Mine/bindings/typescript/owner.mts") : undefined
let state
async function send(action, encoded) {
  console.log(JSON.stringify({action, address, binding, inputs: encoded}))
  const reply = await receive()
  if (reply.code === "contract_refused") {
    assert.equal(typeof reply.message, "string")
    throw new owner.ContractRefusal(reply.message)
  }
  if (!live) {
    state = reply
    return
  }
  assert.ok(reply.finalizedHeight >= reply.height && reply.height > 0)
  assert.match(reply.finalizedHash, /^[0-9a-f]{64}$/)
  state = reply
  return {attemptId: reply.transactionId, transactionId: reply.transactionId,
    contractAddress: reply.contractAddress, finalizedHeight: BigInt(reply.finalizedHeight),
    finalizedHash: reply.finalizedHash, contractStateSha256: sha(Uint8Array.from(reply.contractState))}
}

const capabilities = ["transact"]
const host = {...protocolVersions, binding, capabilities}
const transport = {
  deploy: encoded => send("deploy", encoded),
  async submit(call) {
    return {receipt: await send("submit", {...call.public, ...call.private}), result: null}
  }
}
let receipt, example
if (owner) {
  const snapshot = receipt => {
    assert.equal(state.contractAddress, address)
    const bytes = Uint8Array.from(state.contractState)
    if (live) assert.equal(sha(bytes), receipt.contractStateSha256)
    return bytes
  }
  const result = await owner.runOwner(host, transport, runtime, snapshot,
    schema.public.decode(inputs), schema.private.decode(inputs).secret)
  assert.equal(result.code, "minted")
  assert.equal(typeof result.balance, "bigint")
  assert.ok(Object.hasOwn(result, "missing"))
  assert.equal(result.second.code, "contract_refused")
  receipt = result.receipt
  example = {balance: String(result.balance), missing: result.missing === undefined,
    invalid: result.invalid, refusal: result.second}
} else {
  const connected = client(host, capabilities, transport)
  receipt = entry ? (await connected.submit({
    public: schema.public.decode(inputs), private: schema.private.decode(inputs), witnesses: {}
  })).receipt : await connected.deploy(schema.constructor.decode(inputs))
}
if (entry) assert.equal(state.contractAddress, address)
const bytes = Uint8Array.from(state.contractState)
const ledger = client.ledger(runtime, bytes)
const encode = value => typeof value === "bigint" ? String(value) : {kind: "bytes", values: Array.from(value)}
const maps = {}
for (const [name, field] of Object.entries(ledger)) {
  if (typeof field.lookup !== "function") continue
  maps[name] = Array.from(field, ([key]) => [encode(key), encode(field.lookup(key))])
  maps[name].sort(([a], [b]) => JSON.stringify(a) < JSON.stringify(b) ? -1 : 1)
  assert.equal(BigInt(maps[name].length), field.size())
}
assert.equal(sha(readFileSync(source)), clientSha256)
console.log(JSON.stringify({contract, entry, address: state.contractAddress, clientSha256, maps, owner: example,
  stateSha256: sha(bytes), finalizedHash: receipt?.finalizedHash}))
