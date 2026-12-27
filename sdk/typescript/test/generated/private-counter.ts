import { SdkError, protocolVersions, type HostInfo, type Request } from "@noctium/sdk"
import * as counter from "./NoctiumExamples.PrivateStateCounter.advance.js"

function check(condition: boolean, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

async function refused(code: SdkError["code"], action: () => unknown, message: string) {
  try { await action() }
  catch (error) {
    if (error instanceof SdkError && error.code === code) return
    throw new Error(message, {cause: error})
  }
  throw new Error(message)
}

const read = "private_state.read.NoctiumExamples.Wallet.saved.v1"
const next = "NoctiumExamples.nextValue"
const readRequest: Request = {
  operation: "private_state.read.v1", capability: "private_state:NoctiumExamples.Wallet",
  attemptId: "counter-attempt", requestId: "read-saved"
}
const nextRequest: Request = {
  operation: "noctium.witness.NoctiumExamples.nextValue.v1", capability: "NoctiumExamples.nextValue",
  attemptId: "counter-attempt", requestId: "next-value"
}
const host: HostInfo = {...protocolVersions, binding: counter.binding, capabilities: ["prove"]}

function checkRequest(request: Request, expected: Request) {
  check(request.operation === expected.operation && request.capability === expected.capability &&
    request.attemptId === expected.attemptId && request.requestId === expected.requestId,
    `expected metadata for ${expected.requestId}`)
}

// This transport drives the generated callback interface in memory.
check(Object.keys(counter.schema.witnesses).sort().join(",") === [next, read].join(","),
  "generated witness keys must match the full control names")
let readCalls = 0
let nextCalls = 0
const input: counter.Input = {
  public: {expected: 255n}, private: {},
  witnesses: {
    [read]: async (args, request) => {
      readCalls++
      check(Object.keys(args).length === 0, "private read arguments must be empty")
      checkRequest(request, readRequest)
      return 254n
    },
    [next]: async ({previous}, request) => {
      nextCalls++
      check(previous === 254n, "next callback must receive a decoded UInt8")
      checkRequest(request, nextRequest)
      return previous + 1n
    }
  }
}
const publicIntent = new Uint8Array()
const client = counter.client(host, ["prove"], {
  async prove(call) {
    check(JSON.stringify(call.public) === '{"expected":"255"}', "expected must encode as a UInt8")
    check(JSON.stringify(call.private) === "{}", "the example has no explicit private inputs")
    const previous = await call.respond(read, {}, readRequest)
    check(previous === "254", "the private read reply must encode as a UInt8")
    const value = await call.respond(next, {previous}, nextRequest)
    check(value === "255", "the next value reply must encode the upper UInt8 endpoint")
    return {result: null, intentSha256: "9".repeat(64), publicIntent}
  }
})
const result = await client.prove(input)
check(result.result === undefined && result.publicIntent === publicIntent, "expected a unit result")

const rejectClient = counter.client(host, ["prove"], {
  async prove(call) {
    for (const [name, args, request] of [[read, {}, readRequest], [next, {previous: "254"}, nextRequest]] as const) {
      await refused("invalid_reply", () => call.respond(name, args, {...request, operation: "other"}),
        `accepted an incorrect operation for ${name}`)
      await refused("invalid_reply", () => call.respond(name, args, {...request, capability: "other"}),
        `accepted an incorrect capability for ${name}`)
    }
    await refused("invalid_reply", () => call.respond("saved", {}, readRequest), "accepted the private read alias")
    await refused("invalid_reply", () => call.respond("nextValue", {previous: "254"}, nextRequest),
      "accepted the next value alias")
    await refused("invalid_value", () => call.respond(next, {previous: "256"}, nextRequest),
      "accepted an out-of-range next value argument")
    return {result: null, intentSha256: "9".repeat(64), publicIntent}
  }
})
await rejectClient.prove(input)
check(readCalls === 1 && nextCalls === 1, "refused requests must never call a witness")

await refused("invalid_value", () => client.prove({
  ...input, witnesses: {...input.witnesses, [read]: async () => 256n}
}), "accepted an out-of-range private read reply")
await refused("invalid_value", () => client.prove({
  ...input, witnesses: {...input.witnesses, [next]: async () => 256n}
}), "accepted an out-of-range next value reply")

if (false) {
  // @ts-expect-error the unqualified name is absent from the generated callback contract
  input.witnesses.nextValue
  // @ts-expect-error nextValue requires a bigint argument
  await input.witnesses[next]({previous: 254}, nextRequest)
  // @ts-expect-error the private read callback must return bigint
  const wrongRead: counter.Input["witnesses"][typeof read] = async () => "254"
}
