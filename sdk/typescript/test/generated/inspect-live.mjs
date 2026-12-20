// Run beside the generated module. Rust owns execution and finality.
import assert from "node:assert/strict"
import {createHash, randomBytes} from "node:crypto"
import {createInterface} from "node:readline"
import {SdkError, protocolVersions} from "@noctium/sdk"
import {binding, client} from "./ConstructorPreflight.inspect.js"

const digest = /^[0-9a-f]{64}$/
const capabilities = ["transact", "read"]
const input = createInterface({input: process.stdin, crlfDelay: Infinity})
const frames = input[Symbol.asyncIterator]()

function exactKeys(value, keys, message) {
  assert(value !== null && typeof value === "object" && !Array.isArray(value) &&
    Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key)), message)
}

async function receive() {
  const frame = await frames.next()
  assert(!frame.done, "Rust closed the inspection channel before replying")
  try {
    return JSON.parse(frame.value)
  } catch {
    throw new Error("Rust sent malformed inspection JSON")
  }
}

function send(frame) {
  console.log(JSON.stringify(frame))
}

async function checkInspection() {
  const start = await receive()
  exactKeys(start, ["seedValue", "contractAddress"], "Invalid inspection setup")
  const {seedValue, contractAddress} = start
  assert(typeof seedValue === "string" && /^(0|[1-9][0-9]{0,4})$/.test(seedValue) &&
    BigInt(seedValue) < 65536n, "Invalid inspection seed")
  assert(typeof contractAddress === "string" && digest.test(contractAddress), "Invalid contract address")

  function decodeReceipt(receipt, attemptId) {
    exactKeys(receipt, ["attemptId", "transactionId", "contractAddress", "finalizedHeight", "finalizedHash",
      "contractStateSha256"], "Invalid inspection receipt")
    assert(receipt.attemptId === attemptId, "Receipt belongs to a different attempt")
    assert(receipt.contractAddress === contractAddress, "Receipt belongs to a different contract")
    for (const key of ["transactionId", "finalizedHash", "contractStateSha256"]) {
      assert(typeof receipt[key] === "string" && digest.test(receipt[key]), "Invalid receipt " + key)
    }
    assert(typeof receipt.finalizedHeight === "string" && /^[1-9][0-9]{0,19}$/.test(receipt.finalizedHeight),
      "Invalid receipt block height")
    const finalizedHeight = BigInt(receipt.finalizedHeight)
    assert(finalizedHeight < 1n << 64n, "Invalid receipt block height")
    return {...receipt, finalizedHeight}
  }

  async function request(operation) {
    const attemptId = randomBytes(32).toString("hex")
    send({...operation, attemptId})
    return {reply: await receive(), attemptId}
  }

  let state
  const transport = {
    async deploy(deploy) {
      const {reply, attemptId} = await request({deploy})
      exactKeys(reply, ["receipt", "state"], "Invalid deployment reply")
      const receipt = decodeReceipt(reply.receipt, attemptId)
      exactKeys(reply.state, ["initialAmount", "spent"], "Invalid deployment state")
      state = reply.state
      return receipt
    },
    async submit({public: publicInput, private: privateInput}) {
      const {reply, attemptId} = await request({call: {public: publicInput, private: privateInput}})
      if (reply && Object.hasOwn(reply, "refused")) {
        exactKeys(reply, ["refused", "attemptId"], "Invalid refusal reply")
        assert(reply.attemptId === attemptId, "Refusal belongs to a different attempt")
        assert(reply.refused === "permission" || reply.refused === "spent", "Invalid refusal reason")
        throw Object.assign(new SdkError("rejected", attemptId), {reason: reply.refused})
      }
      exactKeys(reply, ["receipt", "state", "result"], "Invalid submission reply")
      const receipt = decodeReceipt(reply.receipt, attemptId)
      exactKeys(reply.state, ["initialAmount", "spent"], "Invalid submitted state")
      exactKeys(reply.result, ["amountResult"], "Invalid submitted result")
      state = reply.state
      return {receipt, result: reply.result}
    },
    async read() {
      assert(state, "No finalized inspection state to read")
      return state
    }
  }

  const app = client({...protocolVersions, binding, capabilities}, capabilities, transport)
  const initialAmount = BigInt(seedValue)
  const before = {initialAmount, spent: false}
  const after = {initialAmount, spent: true}
  const call = allowCall => ({public: {allowCall}, private: {}, witnesses: {}})

  const deployed = await app.deploy({seedValue: initialAmount})
  assert.deepEqual(await app.read(), before)
  await assert.rejects(app.submit(call(false)), {code: "rejected", reason: "permission"})
  assert.deepEqual(await app.read(), before)

  const {receipt: submitted, result} = await app.submit(call(true))
  assert.deepEqual(result, {amountResult: initialAmount})
  assert(submitted.attemptId !== deployed.attemptId, "Deployment and call share an attempt")
  assert(submitted.transactionId !== deployed.transactionId, "Deployment and call share a transaction")
  assert(submitted.finalizedHeight > deployed.finalizedHeight, "Call did not finalize after deployment")
  assert(submitted.finalizedHash !== deployed.finalizedHash, "Deployment and call share an inclusion block")
  assert(submitted.contractStateSha256 !== deployed.contractStateSha256, "Call did not change finalized state")
  assert.deepEqual(await app.read(), after)
  await assert.rejects(app.submit(call(true)), {code: "rejected", reason: "spent"})
  assert.deepEqual(await app.read(), after)

  const inclusion = r => [r.transactionId, String(r.finalizedHeight), r.finalizedHash, r.contractStateSha256]
  const transcript = ["inspect-v1", contractAddress, seedValue, inclusion(deployed), "permission",
    inclusion(submitted), String(result.amountResult), "spent"]
  return createHash("sha256").update(JSON.stringify(transcript)).digest("hex")
}

try {
  send({checked: true, transcriptSha256: await checkInspection()})
} finally {
  input.close()
}
