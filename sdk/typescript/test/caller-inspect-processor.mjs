import assert from "node:assert/strict"
import { readFile } from "node:fs/promises"
import { join, resolve } from "node:path"
import { loadPairBinding } from "./load-pair-binding.mjs"

assert.equal(process.argv.length, 3, "pass the prepared SDK directory")
const fixture = resolve(process.argv[2])
const caller = await loadPairBinding(fixture,
  join(fixture, "compiled/bindings/typescript/TypedWitness.PairCaller.forward.ts"),
  "7a5f34df25e4295ff4b7b19fe53a2dca071a68c217ed4ffd250ee87c7781e82a")
const inspect = await loadPairBinding(fixture,
  join(fixture, "ctor/bindings/typescript/ConstructorPreflight.inspect.ts"),
  "197878e858d6de48e02fe6ad27c16e64da52047b69f96548caee45e93a01634a")
const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
assert.deepEqual(caller.binding, { contract: "TypedWitness.PairCaller", entrypoint: "forward", profile })
assert.deepEqual(inspect.binding, { contract: "ConstructorPreflight", entrypoint: "inspect", profile })

async function matrix(variable, size) {
  const path = process.env[variable]
  assert.ok(path, `set ${variable} to the corresponding Lean TSV`)
  const rows = (await readFile(path, "utf8")).trimEnd().split("\n").map(line => line.split("\t"))
  assert.equal(rows.length, size, variable)
  return rows
}

const capabilities = ["prove", "read"]
const invalidValue = { code: "invalid_value" }
const invalidReply = { code: "invalid_reply" }
const publicIntent = new Uint8Array()
const connect = ({ client, binding }, transport) =>
  client({ binding, sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, capabilities }, capabilities, transport)
const invoke = (publicInputs, privateInputs) =>
  ({ public: publicInputs, private: privateInputs, witnesses: {} })
const callerInput = (opening, requestAmount, requestOkay, expected) =>
  invoke({}, { opening, requestAmount, requestOkay, expected })
const inspectInput = allowCall => invoke({ allowCall }, {})

async function checkCaller(rows) {
  const routes = [
    Uint8Array.from({ length: 32 }, (_, i) => i),
    Uint8Array.from({ length: 32 }, (_, i) => 255 - i)
  ]
  let index = 0
  let inputFrames = 0
  for (const [routeIndex, route] of routes.entries()) {
    const state = { route: { kind: "bytes", values: Array.from(route) } }
    assert.deepEqual(caller.schema.state.encode({ route }), state)
    for (const opening of [0, 101, 65535]) {
      for (const amount of [0, 255]) {
        for (const flag of [false, true]) {
          for (const expected of [0, 14, 255]) {
            const label = `caller row ${index + 1}`
            assert.deepEqual(rows[index++], [routeIndex, opening, amount, Number(flag), expected].map(String), label)
            const calls = { read: 0, prove: 0 }
            const app = connect(caller, {
              async read() {
                calls.read++
                return state
              },
              async prove(call) {
                calls.prove++
                assert.deepEqual(call.public, {}, label)
                assert.deepEqual(call.private, { opening: String(opening), requestAmount: String(amount),
                  requestOkay: flag, expected: String(expected) }, label)
                return { result: null, intentSha256: "9".repeat(64), publicIntent }
              }
            })
            assert.deepEqual(await app.read(), { route }, label)
            assert.deepEqual(calls, { read: 1, prove: 0 }, `${label} read dispatch`)
            const result = await app.prove(callerInput(BigInt(opening), BigInt(amount), flag, BigInt(expected)))
            assert.deepEqual(result, { result: undefined, intentSha256: "9".repeat(64), publicIntent }, label)
            assert.deepEqual(calls, { read: 1, prove: 1 }, `${label} prove dispatch`)
            inputFrames += calls.prove
          }
        }
      }
    }
  }
  return inputFrames
}

async function checkInspect(rows) {
  const inputCaptured = new Error("inspect frame captured")
  let index = 0
  let inputFrames = 0
  let decodedResults = 0
  for (const seed of [0, 1, 255, 256, 32768, 65535]) {
    const seedValue = BigInt(seed)
    const constructor = { seedValue: String(seed) }
    assert.deepEqual(inspect.schema.constructor.encode({ seedValue }), constructor)
    assert.deepEqual(inspect.schema.constructor.decode(constructor), { seedValue })
    for (const spent of [false, true]) {
      for (const allow of [false, true]) {
        const label = `inspect row ${index + 1}`
        const status = !allow ? "constraint" : spent ? "guard" : "completed"
        assert.deepEqual(rows[index++], [String(seed), String(Number(spent)), String(Number(allow)), status], label)
        const calls = { read: 0, prove: 0 }
        const app = connect(inspect, {
          async read() {
            calls.read++
            return { initialAmount: String(seed), spent }
          },
          async prove(call) {
            calls.prove++
            assert.deepEqual(call.public, { allowCall: allow }, label)
            assert.deepEqual(call.private, {}, label)
            if (status !== "completed") throw inputCaptured
            return { result: { amountResult: String(seed) }, intentSha256: "9".repeat(64), publicIntent }
          }
        })
        assert.deepEqual(await app.read(), { initialAmount: seedValue, spent }, label)
        assert.deepEqual(calls, { read: 1, prove: 0 }, `${label} read dispatch`)
        if (status === "completed") {
          assert.deepEqual(await app.prove(inspectInput(allow)), { result: { amountResult: seedValue }, intentSha256: "9".repeat(64), publicIntent }, label)
          decodedResults++
        } else {
          await assert.rejects(app.prove(inspectInput(allow)), error => error === inputCaptured, label)
        }
        assert.deepEqual(calls, { read: 1, prove: 1 }, `${label} prove dispatch`)
        inputFrames += calls.prove
      }
    }
  }
  return { inputFrames, decodedResultFixtures: decodedResults }
}

async function negativeControls() {
  const neverCalled = async () => assert.fail("invalid input reached the ABI fixture")
  let invalidDispatches = 0
  const invalidTransport = async () => {
    invalidDispatches++
    await neverCalled()
  }
  async function checkInvalidInput(app, input) {
    await assert.rejects(app.prove(input), invalidValue)
    assert.equal(invalidDispatches, 0, "invalid input dispatch")
  }
  const checkedCaller = connect(caller, { prove: invalidTransport, read: invalidTransport })
  const badCallerInputs = [
    callerInput(-1n, 0n, false, 0n), callerInput("101", 0n, false, 0n),
    callerInput(0n, 256n, false, 0n), callerInput(0n, 0n, 1, 0n), callerInput(0n, 0n, false, 256n)
  ]
  for (const input of badCallerInputs) await checkInvalidInput(checkedCaller, input)
  const checkedInspect = connect(inspect, { prove: invalidTransport, read: invalidTransport })
  await checkInvalidInput(checkedInspect, inspectInput(1))
  const badSeeds = [-1n, 65536n, "1"]
  for (const seedValue of badSeeds) assert.throws(() => inspect.schema.constructor.encode({ seedValue }), invalidValue)

  const badCaller = connect(caller, {
    async read() { return { route: { kind: "bytes", values: Array(31).fill(255) } } },
    async prove() { return { result: { amount: "0" }, intentSha256: "9".repeat(64), publicIntent } }
  })
  await assert.rejects(badCaller.read(), invalidReply)
  await assert.rejects(badCaller.prove(callerInput(0n, 0n, false, 0n)), invalidReply)

  const badInspectResults = [null, {}, { amountResult: "01" }, { amountResult: "65536" }, { amountResult: 0 }]
  const badState = connect(inspect, {
    prove: neverCalled,
    async read() { return { initialAmount: "0", spent: 1 } }
  })
  await assert.rejects(badState.read(), invalidReply)
  for (const result of badInspectResults) {
    const app = connect(inspect, {
      read: neverCalled,
      async prove() { return { result, intentSha256: "9".repeat(64), publicIntent } }
    })
    await assert.rejects(app.prove(inspectInput(true)), invalidReply)
  }
}

// The transports capture encoded calls and supply ABI fixtures for decoding.
// The Lean status selects which rows have a result fixture.
const callerRows = await matrix("NOCTIUM_CALLER_MATRIX", 72)
const inspectRows = await matrix("NOCTIUM_INSPECT_MATRIX", 24)
const typeScriptAbi = {
  PairCaller: { inputFrames: await checkCaller(callerRows) },
  ConstructorPreflight: await checkInspect(inspectRows)
}
await negativeControls()
console.log(JSON.stringify({ typeScriptAbi }))
