// Type-only stand-in for the compiler output until #2670. Both projects compile this exact file.
import { connect, uint } from "../src/index.js"
import type { ApprovalRequest, Capability, Client, HostInfo, Invocation, Witness } from "../src/index.js"

type Inputs = Invocation<{expected: bigint}, {seed: bigint}, {
  lookup: Witness<{seed: bigint}, bigint>
  cache: Witness<Record<string, never>, bigint>
}>
type Scalar<C extends "read" | "prove"> = Client<Inputs, void, {total: bigint}, void, C>
declare const host: HostInfo
declare const ops: Scalar<"prove" | "read">
const binding = {contract: "TypedWitness.ScalarWitness", entrypoint: "claim", profile: "midnight-ledger-10-zkir-4.0.0-rc.2"}
const client = connect(host, binding, ["prove", "read"], ops)
const input: Inputs = {
  public: { expected: uint(7n, 256n) },
  private: { seed: 7n },
  witnesses: { lookup: async ({seed}) => seed, cache: async () => 1n }
}
const controller = new AbortController()
const verified = await client.prove(input, {signal: controller.signal})
const intent: Uint8Array = verified.publicIntent
const total: bigint = (await client.read()).total
// @ts-expect-error UInt replies are bigint, never strings
const wrong: Inputs["witnesses"]["lookup"] = async () => "7"
// @ts-expect-error the proof client cannot submit
await client.submit(input)
// @ts-expect-error private inputs must not appear in the public input type
input.public.seed
// @ts-expect-error ordinary JS numbers are not typed scalar arguments
await client.prove({...input, public: {expected: 7}})

declare const allOps: Client<Inputs, void, {total: bigint}, void, Capability>
const enabled: Capability[] = ["read"]
const dynamic = connect(host, binding, enabled, allOps)
// @ts-expect-error an array of possible capabilities does not guarantee submission
await dynamic.submit(input)
if (dynamic.read) await dynamic.read()
declare const mode: "read" | "prove"
const conditional = connect(host, binding, [mode], ops)
// @ts-expect-error one of two capabilities is insufficient to guarantee proving
await conditional.prove(input)

// Funding and signing approvals precede the final transaction hash.
const approval: ApprovalRequest = {
  attemptId: "a".repeat(64), requestId: "1", operation: "approval.sign.v1",
  capability: "wallet", profile: binding.profile, contractAddress: "b".repeat(64), event: "Call",
  entrypoint: "claim", intentSha256: verified.intentSha256, networkId: "undeployed", maxDust: "1000000"
}
// @ts-expect-error only a sealed transaction has a transaction ID
approval.transactionId

import { integer, record, valueWire } from "../src/index.js"
declare const runtime: {contractValueWire(request: string): string}
const amount = valueWire(runtime, record({amount: integer(65536n)}).field("amount"), 4)
const decoded: bigint = amount.deserialize(amount.serialize(300n))
// @ts-expect-error a generated integer requires bigint
amount.serialize(300)
// @ts-expect-error raw bytes have no schema
amount.deserialize(new Uint8Array(4))
