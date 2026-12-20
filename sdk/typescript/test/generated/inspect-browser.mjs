// Bundle beside the generated module. The host owns execution and finality.
import {SdkError, protocolVersions} from "@noctium/sdk"
import {binding, client} from "./ConstructorPreflight.inspect.js"

const digest = /^[0-9a-f]{64}$/
const capabilities = ["transact", "read"]

function assert(condition, message) {
  if (!condition) throw new Error(message)
}

function exactKeys(value, keys, message) {
  assert(value !== null && typeof value === "object" && !Array.isArray(value) &&
    Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key)), message)
}

function equal(actual, expected, message) {
  assert(actual !== null && expected !== null && typeof actual === "object" &&
    typeof expected === "object" && !Array.isArray(actual) && !Array.isArray(expected), message)
  const keys = Object.keys(expected)
  exactKeys(actual, keys, message)
  for (const key of keys) assert(actual[key] === expected[key], message)
}

async function rejects(promise, reason) {
  try {
    await promise
  } catch (error) {
    assert(error?.code === "rejected" && error?.reason === reason, "Unexpected rejection")
    return
  }
  throw new Error("Expected rejected call")
}

function randomAttemptId() {
  const bytes = crypto.getRandomValues(new Uint8Array(32))
  return Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("")
}

async function sha256(value) {
  const bytes = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(value))
  return Array.from(new Uint8Array(bytes), byte => byte.toString(16).padStart(2, "0")).join("")
}

export async function checkInspection({receive, send}) {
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
    const attemptId = randomAttemptId()
    await send({...operation, attemptId})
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
  equal(await app.read(), before, "Unexpected deployed state")
  await rejects(app.submit(call(false)), "permission")
  equal(await app.read(), before, "State changed after permission refusal")

  const {receipt: submitted, result} = await app.submit(call(true))
  equal(result, {amountResult: initialAmount}, "Unexpected call result")
  assert(submitted.attemptId !== deployed.attemptId, "Deployment and call share an attempt")
  assert(submitted.transactionId !== deployed.transactionId, "Deployment and call share a transaction")
  assert(submitted.finalizedHeight > deployed.finalizedHeight, "Call did not finalize after deployment")
  assert(submitted.finalizedHash !== deployed.finalizedHash, "Deployment and call share an inclusion block")
  assert(submitted.contractStateSha256 !== deployed.contractStateSha256, "Call did not change finalized state")
  equal(await app.read(), after, "Unexpected called state")
  await rejects(app.submit(call(true)), "spent")
  equal(await app.read(), after, "State changed after spent refusal")

  const inclusion = r => [r.transactionId, String(r.finalizedHeight), r.finalizedHash, r.contractStateSha256]
  const transcript = ["inspect-v1", contractAddress, seedValue, inclusion(deployed), "permission",
    inclusion(submitted), String(result.amountResult), "spent"]
  const transcriptSha256 = await sha256(JSON.stringify(transcript))
  await send({checked: true, transcriptSha256})
  return transcriptSha256
}
