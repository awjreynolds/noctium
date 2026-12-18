import * as scalar from "./TypedWitness.ScalarWitness.claim.js"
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
    return {result: null, publicIntent: new Uint8Array()}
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
const wire = {kind: "struct", id: "TypedWitness.Pair", fields: [
  {name: "amount", value: {kind: "uint", maximum: "255", value: "9"}},
  {name: "okay", value: {kind: "bool", value: true}}
]}
await pair.client({...host, binding: pair.binding}, ["prove"], {
  async prove(call) {
    check(JSON.stringify(call.private) === JSON.stringify({request: wire}))
    const reply = await call.respond("pair", call.private, {
      operation: "noctium.pair.v1", capability: "pair", requestId: "p", attemptId: "a"
    })
    check(JSON.stringify(reply) === JSON.stringify(wire))
    return {result: null, publicIntent: new Uint8Array()}
  }
}).prove(structured)
await invalid(() => pair.schema.private.decode({request: {...wire, id: "Other"}}))

const codec = inspect.schema.constructor
for (let seedValue = 0n; seedValue <= 65535n; seedValue++) {
  const ctor: inspect.Constructor = {seedValue}
  const encoded = codec.encode(ctor)
  check(JSON.stringify(encoded) === JSON.stringify({seedValue: String(seedValue)}))
  check(codec.decode(encoded).seedValue === seedValue)
}
for (const seedValue of [-1n, 65536n]) await invalid(() => codec.encode({seedValue}))
for (const seedValue of ["-1", "65536", "01", "1.0", 1, null]) {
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
