// Compare the emitted scalar client ABI with the offline Rust execution replay.
import assert from "node:assert/strict"
import {once} from "node:events"
import {createReadStream} from "node:fs"
import {createRequire} from "node:module"
import {createInterface} from "node:readline"
import {resolve} from "node:path"
import {pathToFileURL} from "node:url"

const [mode, bindingPath, resultsPath] = process.argv.slice(2)
if (!bindingPath || (mode === "frames" ? process.argv.length !== 4 :
    mode !== "readback" || process.argv.length !== 5)) {
  throw Error("usage: sdk-scalar-readback.mjs frames BINDING.js | readback BINDING.js RUST.jsonl")
}
const bindingUrl = pathToFileURL(resolve(bindingPath))
const {binding, client} = await import(bindingUrl)
const require = createRequire(bindingUrl)
const {protocolVersions} = await import(pathToFileURL(require.resolve("@noctium/sdk")))
assert.deepEqual(binding, {
  contract: "TypedWitness.ScalarWitness",
  entrypoint: "claim",
  profile: "midnight-ledger-10-zkir-4.0.0-rc.2"
})

const side = 256
const schedule = ["cache", "cache", "lookup", "cache", "lookup"]
const providers = {
  cache: {operation: "private_state.read.v1", capability: "private"},
  lookup: {operation: "noctium.lookup.v1", capability: "lookup"}
}
const reply = (value) => ({result: value, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()})
const invalidValue = {code: "invalid_value"}
const invalidReply = {code: "invalid_reply"}

function input(expected, seed, values = [expected, expected]) {
  let lookup = 0
  return {
    public: {expected},
    private: {seed},
    witnesses: {
      async cache(args) {
        assert.deepEqual(args, {})
        return 1n
      },
      async lookup(args) {
        assert.deepEqual(args, {seed})
        assert.ok(lookup < values.length)
        return values[lookup++]
      }
    }
  }
}

async function dispatch(call, index, args, metadata = providers[schedule[index]]) {
  return call.respond(schedule[index], args, {
    attemptId: "1".repeat(64),
    requestId: String(index + 1).padStart(64, "0"),
    ...metadata
  })
}

function connect(capabilities, transport) {
  return client({...protocolVersions, binding, capabilities}, capabilities, transport)
}

async function frames() {
  let frame
  const app = connect(["prove"], {
    async prove(call) {
      const replies = []
      for (const [index, name] of schedule.entries())
        replies.push(await dispatch(call, index, name === "lookup" ? call.private : {}))
      frame = {public: call.public, private: call.private, replies}
      return reply(null)
    }
  })
  for (let expected = 0n; expected < side; expected++) {
    for (let seed = 0n; seed < side; seed++) {
      await app.prove(input(expected, seed))
      if (!process.stdout.write(JSON.stringify(frame) + "\n")) await once(process.stdout, "drain")
    }
  }
}

async function checkControls(app, setRow) {
  const valid = {result: null, state: {total: "255"}}
  const invocation = input(255n, 0n)
  for (const result of [{}, {result: "255"}, "255"]) {
    setRow({...valid, result})
    await assert.rejects(app.prove(invocation), invalidReply)
  }
  for (const state of [{}, {total: 255}, {total: "0255"}, {total: "256"}]) {
    setRow({...valid, state})
    await assert.rejects(app.read(), invalidReply)
  }

  const check = connect(["prove"], {
    async prove(call) {
      // A malformed reply in either lookup must fail at that callback.
      await assert.rejects(dispatch(call, 2, {seed: "00"}), invalidValue)
      await assert.rejects(dispatch(call, 2, call.private, providers.cache), invalidReply)
      assert.equal(await dispatch(call, 2, call.private), "255")
      await assert.rejects(dispatch(call, 4, call.private), invalidValue)
      return reply(null)
    }
  })
  await check.prove(input(255n, 0n, [255n, 256n]))
  const first = connect(["prove"], {
    async prove(call) {
      await assert.rejects(dispatch(call, 2, call.private), invalidValue)
      assert.equal(await dispatch(call, 4, call.private), "255")
      return reply(null)
    }
  })
  await first.prove(input(255n, 0n, [256n, 255n]))
}

async function readback() {
  let row
  const app = connect(["prove", "read"], {
    async prove() { return reply(row.result) },
    async read() { return row.state }
  })
  let count = 0
  const rows = createInterface({input: createReadStream(resultsPath), crlfDelay: Infinity})
  for await (const line of rows) {
    assert.ok(count < side * side, "extra Rust readback row")
    row = JSON.parse(line)
    const expected = Math.floor(count / side)
    const seed = count % side
    assert.deepEqual(row, {expected, seed, result: null, state: {total: String(expected)}},
      "Rust readback row " + (count + 1))
    const verified = await app.prove(input(BigInt(expected), BigInt(seed)))
    assert.equal(verified.result, undefined)
    assert.deepEqual(await app.read(), {total: BigInt(expected)})
    count++
  }
  assert.equal(count, side * side, "incomplete Rust readback")
  await checkControls(app, value => { row = value })
  console.log(JSON.stringify({scalarClientPairs: count, malformedResultAndStateRepliesRejected: 7,
    independentMalformedLookupRepliesRejected: 2, malformedLookupRequestFieldsRejected: 2}))
}

if (mode === "frames") await frames()
else await readback()
