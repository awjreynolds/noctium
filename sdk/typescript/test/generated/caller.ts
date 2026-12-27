import * as scalar from "./TypedWitness.ScalarWitness.claim.js"
import * as callee from "./TypedWitness.PairCallArguments.claim.js"
import * as pair from "./TypedWitness.PairWitness.claim.js"
import * as inspect from "./ConstructorPreflight.inspect.js"
import { recoveryTransport, SdkError, type HostInfo } from "@noctium/sdk"

function check(ok: boolean): asserts ok { if (!ok) throw Error("binding check failed") }
async function invalid(action: () => unknown) {
  try { await action() }
  catch (e) { if (e instanceof SdkError && e.code === "invalid_value") return }
  throw Error("expected invalid_value")
}

const input: scalar.Input = {
  public: {expected: 14n}, private: {seed: 7n},
  witnesses: {lookup: async ({seed}) => seed * 2n, cache: async () => 1n}
}
const host: HostInfo = {
  sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2,
  binding: scalar.binding, capabilities: ["prove", "read"]
}
let calls = 0
const client = scalar.client(host, ["prove", "read"], {
  async read() { return {total: "14"} },
  async prove(call) {
    calls++
    check(JSON.stringify(call.public) === '{"expected":"14"}')
    check(JSON.stringify(call.private) === '{"seed":"7"}')
    const request = {operation: "noctium.lookup.v1", capability: "lookup", attemptId: "a", requestId: "b"}
    check(await call.respond("lookup", {seed: "7"}, request) === "14")
    return {result: null, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()}
  }
})
const extra = {expected: 14n, seed: 7n}
const result: void = (await client.prove({...input, public: extra})).result
check(result === undefined && (await client.read()).total === 14n)
await invalid(() => client.prove({...input, private: {seed: 256n}}))
check(calls === 1)
await invalid(() => client.prove({...input, witnesses: {...input.witnesses, lookup: async () => 256n}}))

const structured: pair.Input = {
  public: {expected: 9n}, private: {request: {amount: 9n, okay: true}},
  witnesses: {pair: async ({request}) => request}
}
function pairWire(amount: string, okay: boolean) {
  return {kind: "struct", id: "TypedWitness.Pair", fields: [
    {name: "amount", value: {kind: "uint", maximum: "255", value: amount}},
    {name: "okay", value: {kind: "bool", value: okay}}
  ]}
}
const wire = pairWire("9", true)
await pair.client({...host, binding: pair.binding}, ["prove"], {
  async prove(call) {
    check(JSON.stringify(call.private) === JSON.stringify({request: wire}))
    const reply = await call.respond("pair", call.private, {
      operation: "noctium.pair.v1", capability: "pair", requestId: "p", attemptId: "a"
    })
    check(JSON.stringify(reply) === JSON.stringify(wire))
    return {result: null, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()}
  }
}).prove(structured)
await invalid(() => pair.schema.private.decode({request: {...wire, id: "Other"}}))

// Keep the reply fixed across the same 512 headers as SDKPairLinkedFrameControls.
const response = pairWire("7", true)
for (let amount = 0n; amount < 256n; amount++) {
  for (const okay of [false, true]) {
    const args = {request: pairWire(String(amount), okay)}
    let callbacks = 0
    const generated = callee.client({...host, binding: callee.binding}, ["prove"], {
      async prove(call) {
        check(JSON.stringify(call.public) === '{"expected":"7"}')
        check(JSON.stringify(call.private) === JSON.stringify(args))
        const reply = await call.respond("pair", args, {
          operation: "noctium.pair.v1", capability: "pair", requestId: "p", attemptId: "a"
        })
        check(JSON.stringify(reply) === JSON.stringify(response))
        return {result: {amount: "7"}, intentSha256: "9".repeat(64), publicIntent: new Uint8Array()}
      }
    })
    const proved = await generated.prove({
      public: {expected: 7n}, private: {request: {amount, okay}},
      witnesses: {pair: async ({request}) => {
        callbacks++
        check(request.amount === amount && request.okay === okay)
        return {amount: 7n, okay: true}
      }}
    })
    check(callbacks === 1 && proved.result.amount === 7n)
  }
}

const [amountField, flagField] = response.fields
check(!!amountField && !!flagField)
for (const malformed of [
  {...response, id: "Other"}, {...response, fields: [flagField, amountField]},
  {...response, fields: [amountField]}, {...response, fields: [...response.fields, flagField]},
  {...response, fields: [amountField, {...flagField, value: {kind: "bool", value: 1}}]},
  {...response, fields: [{...amountField, value: {kind: "uint", maximum: "256", value: "7"}}, flagField]},
  pairWire("07", true), pairWire("256", true)
]) {
  await invalid(() => callee.schema.private.decode({request: malformed}))
  await invalid(() => callee.schema.witnesses.pair.args.decode({request: malformed}))
  await invalid(() => callee.schema.witnesses.pair.reply.decode(malformed))
}
await invalid(() => callee.schema.result.decode({amount: "256"}))

const codec = inspect.schema.constructor
for (let seedValue = 0n; seedValue <= 65535n; seedValue++) {
  const ctor: inspect.Constructor = {seedValue}
  const encoded = codec.encode(ctor)
  check(JSON.stringify(encoded) === JSON.stringify({seedValue: String(seedValue)}))
  check(codec.decode(encoded).seedValue === seedValue)
}
// The SDK projects declared fields before Rust sees a frame. The Rust suite
// feeds the same extra field directly to the private config and rejects it.
const inputWithExtra = {seedValue: 19n, spent: false}
const frameWithExtra = {seedValue: "19", spent: false}
check(JSON.stringify(codec.encode(inputWithExtra)) === '{"seedValue":"19"}')
const decodedWithExtra = codec.decode(frameWithExtra)
check(decodedWithExtra.seedValue === 19n && !Object.hasOwn(decodedWithExtra, "spent"))

for (const malformed of [
  null, [], {}, {initialAmount: 19n}, Object.create({seedValue: 19n}),
  {seedValue: 19}, {seedValue: "19"}, {seedValue: -1n}, {seedValue: 65536n}
]) {
  await invalid(() => codec.encode(malformed as inspect.Constructor))
}
for (const malformed of [null, [], {}, {initialAmount: "19"}, Object.create({seedValue: "19"})]) {
  await invalid(() => codec.decode(malformed))
}
for (const seedValue of [
  null, true, 19, [], {}, "", "-1", "+1", "01", " 19", "19 ", "19.0", "1e1", "0xff",
  "65536", "9".repeat(78)
]) {
  await invalid(() => codec.decode({seedValue}))
}
const read: inspect.Input = {public: {allowCall: true}, private: {}, witnesses: {}}
const amount: inspect.Result = inspect.schema.result.decode({amountResult: "11"})
check(read.public.allowCall && amount.amountResult === 11n)

if (false) {
  // @ts-expect-error an integer argument requires bigint
  await client.prove({...input, private: {seed: 7}})
  // @ts-expect-error a lookup callback returns bigint
  await client.prove({...input, witnesses: {...input.witnesses, lookup: async () => "14"}})
  // @ts-expect-error the pair reply requires both fields
  const badPair: pair.Input["witnesses"]["pair"] = async () => ({amount: 1n})
  // @ts-expect-error a proof-only client has no deployment method
  await client.deploy({})
  // @ts-expect-error private arguments stay out of the public projection
  input.public.seed
}

const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const planSha256 = "c".repeat(64)
const contractStateSha256 = "d".repeat(64)
const reads: string[] = []
const restored = inspect.client({...host, binding: inspect.binding, capabilities: ["recover", "read"]},
  ["recover", "read"], recoveryTransport(inspect.schema.state, {
    attemptId, transactionId, contractAddress: "f".repeat(64), planSha256,
    async recover(id) {
      check(id === transactionId)
      return {attemptId, transactionId, contractStateSha256, finalizedHeight: 8n,
        finalizedHash: "e".repeat(64), contractAddress: "f".repeat(64)}
    },
    readCell(request) {
      check(request.stateSha256 === contractStateSha256 && request.planSha256 === planSha256)
      reads.push(request.name)
      return {abiVersion: 1, kind: "cell", value: request.name === "initialAmount" ? "23" : true}
    }
  }))
await restored.recover(attemptId)
const view = await restored.read()
check(view.initialAmount === 23n && view.spent && reads.sort().join() === "initialAmount,spent")
