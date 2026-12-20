import assert from "node:assert/strict"
import {spawn} from "node:child_process"
import {resolve} from "node:path"
import {createInterface} from "node:readline"
import {test} from "node:test"

if (process.argv.length !== 3) throw Error("expected staged inspect-live.mjs")
const driver = resolve(process.argv[2])
const contractAddress = "a".repeat(64)
const wrongId = "0".repeat(64)
const seedValue = "19"
const intent = {seedValue, contractAddress}

function settled(attemptId, spent) {
  return {
    receipt: {
      attemptId,
      transactionId: (spent ? "b" : "c").repeat(64),
      contractAddress,
      finalizedHeight: spent ? "9" : "8",
      finalizedHash: (spent ? "d" : "e").repeat(64),
      contractStateSha256: (spent ? "1" : "2").repeat(64)
    },
    state: {initialAmount: seedValue, spent},
    ...(spent ? {result: {amountResult: seedValue}} : {})
  }
}

const call = allowCall => ({call: {public: {allowCall}, private: {}}})
const steps = [
  {request: {deploy: {seedValue}}, reply: id => settled(id, false)},
  {request: call(false), reply: attemptId => ({refused: "permission", attemptId})},
  {request: call(true), reply: id => settled(id, true)},
  {request: call(true), reply: attemptId => ({refused: "spent", attemptId})}
]

async function exchange(badStep, alter) {
  const child = spawn(process.execPath, [driver], {stdio: ["pipe", "pipe", "pipe"]})
  const exit = new Promise((resolve, reject) => {
    child.once("error", reject)
    child.once("close", (code, signal) => resolve({code, signal}))
  })
  const output = createInterface({input: child.stdout})[Symbol.asyncIterator]()
  let stderr = ""
  child.stderr.setEncoding("utf8").on("data", chunk => { stderr += chunk })
  child.stdin.on("error", error => {
    if (error.code !== "EPIPE") child.kill()
  })
  const timeout = setTimeout(() => child.kill("SIGKILL"), 5000)
  const send = frame => child.stdin.write(JSON.stringify(frame) + "\n")
  const seen = new Set()
  try {
    send(intent)
    for (const [index, step] of steps.entries()) {
      const response = await output.next()
      assert.equal(response.done, false, stderr)
      const {attemptId, ...request} = JSON.parse(response.value)
      assert.equal(typeof attemptId, "string")
      assert.match(attemptId, /^[a-f0-9]{64}$/)
      assert.ok(!seen.has(attemptId), "reused attempt ID")
      seen.add(attemptId)
      assert.deepEqual(request, step.request)
      const reply = step.reply(attemptId)
      if (index === badStep) {
        send(alter(reply))
        child.stdin.end()
        const next = await output.next()
        assert.equal(next.done, true, "accepted changed reply and emitted another frame")
        const {code, signal} = await exit
        assert.equal(signal, null)
        assert.equal(code, 1, stderr)
        return
      }
      send(reply)
    }
    child.stdin.end()
    const checked = await output.next()
    assert.equal(checked.done, false, stderr)
    assert.deepEqual(JSON.parse(checked.value), {checked: true, transcriptSha256: "c1c53b6abc76cf8183f8cee434928c4b1b0003d0c580256a299322ebf957c3f3"})
    assert.equal((await output.next()).done, true)
    assert.deepEqual(await exit, {code: 0, signal: null}, stderr)
    assert.equal(stderr, "")
  } finally {
    clearTimeout(timeout)
    child.kill()
    await exit
  }
}

test("accepts deployment, permission refusal, final call and spent refusal", () => exchange())

const replace = (key, field, value) => reply => ({
  ...reply, [key]: {...reply[key], [field]: value}
})

for (const [name, index, alter] of [
  ["a deployment from another attempt", 0, replace("receipt", "attemptId", wrongId)],
  ["a deployment from another contract", 0, replace("receipt", "contractAddress", wrongId)],
  ["a malformed deployment height", 0, replace("receipt", "finalizedHeight", "08")],
  ["a deployment with an already spent cell", 0, replace("state", "spent", true)],
  ["a permission refusal from another attempt", 1, reply => ({...reply, attemptId: wrongId})],
  ["a spent refusal on the permission check", 1, reply => ({...reply, refused: "spent"})],
  ["a permission refusal carrying a receipt", 1, reply => ({...reply, receipt: settled(wrongId, false).receipt})],
  ["a call receipt from the deployment height", 2, replace("receipt", "finalizedHeight", "8")],
  ["a call receipt with the deployment state digest", 2, replace("receipt", "contractStateSha256", "2".repeat(64))],
  ["a second call to the deployment transaction", 2, replace("receipt", "transactionId", "c".repeat(64))],
  ["a finalized call at the deployment block", 2, replace("receipt", "finalizedHash", "e".repeat(64))],
  ["an unspent call state", 2, replace("state", "spent", false)],
  ["a call state with a different initial amount", 2, replace("state", "initialAmount", "20")],
  ["a malformed call boolean", 2, replace("state", "spent", "true")],
  ["a malformed call result", 2, replace("result", "amountResult", "019")],
  ["a wrong call result", 2, replace("result", "amountResult", "20")],
  ["a permission refusal on the spent check", 3, reply => ({...reply, refused: "permission"})],
  ["a spent refusal from another attempt", 3, reply => ({...reply, attemptId: wrongId})]
]) {
  test("rejects " + name, () => exchange(index, alter))
}
