// Exercise the generated pair clients and validate the offline native readback.
import assert from "node:assert/strict"
import {once} from "node:events"
import {createReadStream} from "node:fs"
import {createRequire} from "node:module"
import {resolve} from "node:path"
import {createInterface} from "node:readline"
import {pathToFileURL} from "node:url"

const [mode, witnessPath, argumentsPath, witnessResults, argumentsResults] = process.argv.slice(2)
if ((mode !== "frames" || process.argv.length !== 5) &&
    (mode !== "readback" || process.argv.length !== 7)) {
  throw Error("usage: sdk-pair-readback.mjs frames WITNESS.js ARGUMENTS.js | readback WITNESS.js ARGUMENTS.js WITNESS.jsonl ARGUMENTS.jsonl")
}
const side = 256
const count = side * side * 2
const route = {name: "pair", operation: "noctium.pair.v1", capability: "pair"}
const metadata = {
  attemptId: "1".repeat(64),
  requestId: "2".repeat(64),
  operation: route.operation,
  capability: route.capability
}
const invalidValue = {code: "invalid_value"}
const invalidReply = {code: "invalid_reply"}
const reply = result => ({result, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()})

async function load(path, contract) {
  const url = pathToFileURL(resolve(path))
  const {binding, client} = await import(url)
  const require = createRequire(url)
  const {protocolVersions} = await import(pathToFileURL(require.resolve("@noctium/sdk")))
  assert.deepEqual(binding, {contract, entrypoint: "claim", profile: "midnight-ledger-10-zkir-4.0.0-rc.2"})
  return (capabilities, transport) =>
    client({...protocolVersions, binding, capabilities}, capabilities, transport)
}

const witness = await load(witnessPath, "TypedWitness.PairWitness")
const argumentsClient = await load(argumentsPath, "TypedWitness.PairCallArguments")

function requestAt(index) {
  return {
    expected: Math.floor(index / (side * 2)),
    amount: Math.floor(index / 2) % side,
    okay: index % 2 === 1
  }
}

function input({expected, amount, okay}, callbackReply = {amount: BigInt(expected), okay: true}) {
  const request = {amount: BigInt(amount), okay}
  return {
    public: {expected: BigInt(expected)},
    private: {request},
    witnesses: {
      async pair(args, requestMetadata) {
        assert.deepEqual(args, {request})
        assert.deepEqual(requestMetadata, metadata)
        return callbackReply
      }
    }
  }
}

function capture(connect, namedResult) {
  let frame
  const app = connect(["prove"], {
    async prove(call) {
      const args = call.private
      const providerReply = await call.respond(route.name, args, metadata)
      frame = {public: call.public, private: call.private,
        provider: {...route, args, reply: providerReply}}
      return reply(namedResult ? {amount: call.public.expected} : null)
    }
  })
  return async request => {
    frame = undefined
    await app.prove(input(request))
    assert.ok(frame, "SDK client did not dispatch the pair callback")
    return frame
  }
}

function sortObjectKeys(_key, value) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return value
  return Object.fromEntries(Object.keys(value).sort().map(key => [key, value[key]]))
}

async function frames() {
  const witnessFrame = capture(witness, false)
  const argumentsFrame = capture(argumentsClient, true)
  for (let index = 0; index < count; index++) {
    const request = requestAt(index)
    const frame = await witnessFrame(request)
    assert.deepEqual(await argumentsFrame(request), frame, "SDK pair frame " + (index + 1))
    if (!process.stdout.write(JSON.stringify(frame, sortObjectKeys) + "\n")) await once(process.stdout, "drain")
  }
}

async function checkControls(connect, app, setRow, namedResult) {
  const sample = {expected: 255, amount: 7, okay: false}
  const result = namedResult ? {amount: "255"} : null
  const state = {total: "255"}
  const malformedResults = namedResult
    ? [null, {}, {amount: 255}, {amount: "0255"}, {amount: "256"}]
    : [{}, {amount: "255"}, "255"]
  const malformedStates = [{}, {total: 255}, {total: "0255"}, {total: "256"}]
  for (const badResult of malformedResults) {
    setRow({result: badResult, state})
    await assert.rejects(app.prove(input(sample)), invalidReply)
  }
  for (const badState of malformedStates) {
    setRow({result, state: badState})
    await assert.rejects(app.read(), invalidReply)
  }

  const malformedRequests = [
    ["structure kind", pair => { pair.kind = "tuple" }],
    ["nominal identity", pair => { pair.id = "TypedWitness.OtherPair" }],
    ["field order", pair => { pair.fields.reverse() }],
    ["field count", pair => { pair.fields.pop() }],
    ["field name", pair => { pair.fields[0].name = "total" }],
    ["amount kind", pair => { pair.fields[0].value.kind = "native" }],
    ["maximum", pair => { pair.fields[0].value.maximum = "256" }],
    ["noncanonical amount", pair => { pair.fields[0].value.value = "07" }],
    ["out-of-range amount", pair => { pair.fields[0].value.value = "256" }],
    ["flag kind", pair => { pair.fields[1].value.kind = "uint" }],
    ["flag value", pair => { pair.fields[1].value.value = "false" }]
  ]
  const requestControls = connect(["prove"], {
    async prove(call) {
      for (const [label, change] of malformedRequests) {
        const args = structuredClone(call.private)
        change(args.request)
        await assert.rejects(call.respond(route.name, args, metadata), invalidValue, label)
      }
      assert.throws(() => call.respond("other", call.private, metadata), invalidReply)
      await assert.rejects(call.respond(route.name, call.private, {...metadata, operation: "other"}), invalidReply)
      await assert.rejects(call.respond(route.name, call.private, {...metadata, capability: "other"}), invalidReply)
      await call.respond(route.name, call.private, metadata)
      return reply(result)
    }
  })
  await requestControls.prove(input(sample))

  const malformedReplies = [
    {}, {amount: "255", okay: true}, {amount: 256n, okay: true}, {amount: 255n, okay: 1}
  ]
  const replyControls = connect(["prove"], {
    async prove(call) {
      await assert.rejects(call.respond(route.name, call.private, metadata), invalidValue)
      return reply(result)
    }
  })
  for (const badReply of malformedReplies) await replyControls.prove(input(sample, badReply))
  return {
    malformedResultAndStateRepliesRejected: malformedResults.length + malformedStates.length,
    malformedCallbackRequestsRejected: malformedRequests.length + 3,
    malformedCallbackRepliesRejected: malformedReplies.length
  }
}

async function readback(connect, path, namedResult) {
  let row
  const app = connect(["prove", "read"], {
    async prove() { return reply(row.result) },
    async read() { return row.state }
  })
  let index = 0
  const rows = createInterface({input: createReadStream(path), crlfDelay: Infinity})
  for await (const line of rows) {
    assert.ok(index < count, "extra native readback row")
    row = JSON.parse(line)
    const request = requestAt(index)
    const {expected, amount, okay} = request
    const result = namedResult ? {amount: String(expected)} : null
    const callArguments = namedResult ? [String(amount), okay ? "1" : "0"] : []
    assert.deepEqual(row, {...request, result, state: {total: String(expected)}, callArguments},
      "native readback row " + (index + 1))
    const verified = await app.prove(input(request))
    assert.deepEqual(verified.result, namedResult ? {amount: BigInt(expected)} : undefined)
    assert.deepEqual(await app.read(), {total: BigInt(expected)})
    index++
  }
  assert.equal(index, count, "incomplete native readback")
  const controls = await checkControls(connect, app, value => { row = value }, namedResult)
  return {pairClientInputs: index, ...controls}
}

if (mode === "frames") await frames()
else console.log(JSON.stringify({
  pairWitness: await readback(witness, witnessResults, false),
  pairCallArguments: await readback(argumentsClient, argumentsResults, true)
}))
