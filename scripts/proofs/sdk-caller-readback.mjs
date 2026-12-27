// Exercise the generated caller client against the offline native replay.
import assert from "node:assert/strict"
import {once} from "node:events"
import {createReadStream} from "node:fs"
import {createRequire} from "node:module"
import {resolve} from "node:path"
import {createInterface} from "node:readline"
import {pathToFileURL} from "node:url"

const [mode, bindingPath, resultsPath] = process.argv.slice(2)
if (!bindingPath || (mode === "frames" ? process.argv.length !== 4 :
    mode !== "readback" || process.argv.length !== 5)) {
  throw Error("usage: sdk-caller-readback.mjs frames BINDING.js | readback BINDING.js RUST.jsonl")
}
const bindingUrl = pathToFileURL(resolve(bindingPath))
const {binding, client, schema} = await import(bindingUrl)
const require = createRequire(bindingUrl)
const {protocolVersions} = await import(pathToFileURL(require.resolve("@noctium/sdk")))
assert.deepEqual(binding, {
  contract: "TypedWitness.PairCaller",
  entrypoint: "forward",
  profile: "midnight-ledger-10-zkir-4.0.0-rc.2"
})
assert.deepEqual(Reflect.ownKeys(schema.witnesses), [])

const side = 256
const count = side * 2 * side
const opening = 101n
const route = Uint8Array.from({length: 32}, (_, index) => index)
const routeWire = {kind: "bytes", values: Array.from(route)}
const validState = {route: routeWire}
const invalidValue = {code: "invalid_value"}
const invalidReply = {code: "invalid_reply"}
const reply = result => ({result, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()})

function connect(capabilities, transport) {
  return client({...protocolVersions, binding, capabilities}, capabilities, transport)
}

function requestAt(index) {
  return {
    amount: Math.floor(index / (2 * side)),
    okay: Math.floor(index / side) % 2 === 1,
    expected: index % side
  }
}

function input({amount, okay, expected}) {
  return {
    public: {},
    private: {opening, requestAmount: BigInt(amount), requestOkay: okay, expected: BigInt(expected)},
    witnesses: {}
  }
}

function sortObjectKeys(_key, value) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return value
  return Object.fromEntries(Object.keys(value).sort().map(key => [key, value[key]]))
}

async function frames() {
  const state = schema.state.encode({route})
  assert.deepEqual(state, validState)
  let frame
  const app = connect(["prove"], {
    async prove(call) {
      frame = {public: call.public, private: call.private, state}
      return reply(null)
    }
  })
  for (let index = 0; index < count; index++) {
    frame = undefined
    await app.prove(input(requestAt(index)))
    assert.ok(frame, "caller input never reached the adapter")
    if (!process.stdout.write(JSON.stringify(frame, sortObjectKeys) + "\n"))
      await once(process.stdout, "drain")
  }
}

async function checkControls(app, setRow) {
  const invocation = input({amount: 7, okay: true, expected: 14})
  const fieldBound = 52435875175126190479447740508185965837690552500527637822603658699938581184513n
  const privateMutations = [
    ["missing opening", {opening: undefined}],
    ["noncanonical opening", {opening: "0101"}],
    ["negative opening", {opening: -1n}],
    ["out-of-range opening", {opening: fieldBound}],
    ["non-boolean flag", {requestOkay: 1}],
    ["string request amount", {requestAmount: "7"}],
    ["negative request amount", {requestAmount: -1n}],
    ["out-of-range request amount", {requestAmount: 256n}],
    ["string expected amount", {expected: "014"}],
    ["negative expected amount", {expected: -1n}],
    ["out-of-range expected amount", {expected: 256n}]
  ]
  let calls = 0
  const inputControls = connect(["prove"], {
    async prove() {
      calls++
      return reply(null)
    }
  })
  for (const [label, edit] of privateMutations) {
    await assert.rejects(inputControls.prove({
      ...invocation, private: {...invocation.private, ...edit}
    }), invalidValue, label)
  }
  assert.equal(calls, 0, "malformed caller input reached the adapter")
  await inputControls.prove(invocation)
  assert.equal(calls, 1)

  const malformedResults = [{}, {amount: "14"}, "14"]
  for (const result of malformedResults) {
    setRow({result, state: validState})
    await assert.rejects(app.prove(invocation), invalidReply)
  }
  const malformedStates = [
    {}, {route: routeWire.values},
    {route: {...routeWire, kind: "struct"}},
    {route: {...routeWire, values: routeWire.values.slice(1)}},
    {route: {...routeWire, values: [...routeWire.values, 32]}},
    ...[-1, 256, 0.5, "0"].map(value => ({
      route: {...routeWire, values: [value, ...routeWire.values.slice(1)]}
    }))
  ]
  for (const state of malformedStates) {
    setRow({result: null, state})
    await assert.rejects(app.read(), invalidReply)
  }

  const noCallback = connect(["prove"], {
    async prove(call) {
      assert.throws(() => call.respond("pair", {}, {
        attemptId: "1".repeat(64), requestId: "2".repeat(64),
        operation: "noctium.pair.v1", capability: "pair"
      }), invalidReply, "caller has no pair callback")
      return reply(null)
    }
  })
  await noCallback.prove({...invocation, witnesses: {pair() { assert.fail("unexpected callback") }}})
  return {
    malformedPrivateInputsRejected: privateMutations.length,
    malformedStateRepliesRejected: malformedStates.length,
    malformedUnitRepliesRejected: malformedResults.length,
    undeclaredCallbacksRejected: 1
  }
}

async function readback() {
  let row
  const app = connect(["prove", "read"], {
    async prove() { return reply(row.result) },
    async read() { return row.state }
  })
  let index = 0
  const rows = createInterface({input: createReadStream(resultsPath), crlfDelay: Infinity})
  for await (const line of rows) {
    assert.ok(index < count, "extra native caller readback row")
    row = JSON.parse(line)
    const request = requestAt(index)
    assert.deepEqual(row, {...request, result: null, state: validState}, "native caller readback row " + (index + 1))
    const verified = await app.prove(input(request))
    assert.equal(verified.result, undefined)
    assert.deepEqual(await app.read(), {route})
    index++
  }
  assert.equal(index, count, "incomplete native caller readback")
  const controls = await checkControls(app, value => { row = value })
  console.log(JSON.stringify({callerClientInputs: index, ...controls}))
}

if (mode === "frames") await frames()
else await readback()
