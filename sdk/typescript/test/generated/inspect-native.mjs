// Run beside the generated module. Only receipt metadata is synthetic.
import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {protocolVersions, recoveryTransport} from "@noctium/sdk"
import {binding, client, schema} from "./ConstructorPreflight.inspect.js"

const plan = readFileSync("ctor/ConstructorPreflight.inspect.impact.json")
const planSha256 = createHash("sha256").update(plan).digest("hex")
const capabilities = ["recover", "read"]
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "f".repeat(64)

async function read(snapshot) {
  const transport = recoveryTransport(schema.state, {
    attemptId, transactionId, contractAddress, planSha256,
    async recover(id) {
      assert.equal(id, transactionId)
      return {attemptId, transactionId, contractAddress, contractStateSha256: snapshot.digest,
        finalizedHeight: 8n, finalizedHash: "e".repeat(64)}
    },
    readCell(request) {
      assert.equal(request.planSha256, planSha256)
      assert.equal(request.stateSha256, snapshot.digest)
      return snapshot[request.name]
    }
  })
  const restored = client({...protocolVersions, binding, capabilities}, capabilities, transport)
  await restored.recover(attemptId)
  return restored.read()
}

const rows = JSON.parse(readFileSync("inspection.json", "utf8"))
assert.deepEqual(rows.map(row => row.seed), [0, 19, 65535])
for (const {seed, before, after, result} of rows) {
  const initialAmount = BigInt(seed)
  assert.notEqual(before.digest, after.digest)
  assert.deepEqual(await read(before), {initialAmount, spent: false})
  assert.deepEqual(await read(after), {initialAmount, spent: true})
  assert.deepEqual(schema.result.decode(result), {amountResult: initialAmount})
  await assert.rejects(read({...after, spent: after.initialAmount}), {code: "invalid_reply"})
  assert.throws(() => schema.result.decode({amountResult: String(seed).padStart(6, "0")}),
    {code: "invalid_value"})
}
console.log("Generated inspection decoded three Rust results and six native snapshots")
