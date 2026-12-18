import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {integer, protocolVersions, record, recoveryTransport} from "../dist/index.js"

const state = record({first: integer(256n), second: integer(256n)})
const attemptId = "e".repeat(64)
const transactionId = "f".repeat(64)
const contractAddress = "1".repeat(64)
const planSha256 = "5".repeat(64)
const receipt = {attemptId, transactionId, contractAddress, finalizedHeight: 7n,
  finalizedHash: "a".repeat(64), contractStateSha256: "b".repeat(64)}

async function exercise(stage) {
  const events = [stage]
  let pending
  const revoke = () => {
    assert.equal(pending, undefined)
    pending = transport.recover(attemptId)
  }
  const transport = recoveryTransport(state, {
    attemptId, transactionId, contractAddress, planSha256,
    async recover(id) {
      assert.equal(id, transactionId)
      return receipt
    },
    readCell({name, stateSha256}) {
      events.push(`dispatch:${name}:${stateSha256}`)
      if (stage === "provider" && name === "first") revoke()
      return {abiVersion: protocolVersions.abiVersion, kind: "cell", get value() {
        events.push(`decode:${name}`)
        if (stage === "decode" && name === "first" ||
            stage === "final-decode" && name === "second") revoke()
        return name === "first" ? "14" : "15"
      }}
    }
  })
  await transport.recover(attemptId)
  const options = stage === "before" ? {signal: {get aborted() {
    if (!pending) revoke()
    return false
  }}} : undefined
  try {
    assert.deepEqual(await transport.read(options), {first: "14", second: "15"})
    events.push("release")
  } catch (error) {
    assert.equal(error.code, "unavailable_capability")
    events.push(error.code)
  }
  await pending
  return events.join("\t")
}

const expected = readFileSync(process.argv[2], "utf8")
const stages = ["stable", "before", "provider", "decode", "final-decode"]
const actual = await Promise.all(stages.map(exercise))
assert.equal(actual.join("\n") + "\n", expected)
console.log(`Matched ${actual.length} recovery read traces`)
