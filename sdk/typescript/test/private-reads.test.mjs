import assert from "node:assert/strict"
import {test} from "node:test"
import {protocolVersions} from "../dist/index.js"
import {driveNativeWitness} from "../../node/transaction.mjs"
import {proveTransaction} from "../../web/transaction.mjs"
import {binding, client} from "./generated/PrivateReads.WalletReads.advance.ts"
import {privateReads} from "./private-reads.mjs"

function invocation(fault, browser = false) {
  const {calls, replies, witness, context, providers, wire, ready, input, close} =
    privateReads("a".repeat(64), {fault, browser})
  const host = {...protocolVersions, binding, capabilities: ["prove"]}
  const app = client(host, host.capabilities, {async prove(input) {
    if (browser) {
      const signatures = providers.map(({input, operation, capability, arguments: args}, index) => ({
        name: input, operation, capability, privateKey: args.key, parameters: [],
        resultType: index === 2 ? "Bytes<32>" : "UIntRange<256>"
      }))
      const config = {binding, hostContext: context,
        manifest: wire({entries: [{role: "plan"}, {role: "witnessControl"}]}),
        payloads: [wire({contractName: binding.contract, entrypoint: binding.entrypoint}), wire({witnesses: signatures})]}
      await assert.rejects(proveTransaction(witness, config, input), error => error === ready)
    } else await driveNativeWitness(witness, context, input)
    return {intentSha256: "b".repeat(64), result: null}
  }})
  return {calls, replies, async run() {
    try { await app.prove(input) }
    finally { close() }
  }}
}

for (const adapter of ["Node", "browser"]) test(`${adapter} routes generated reads with their own values, types and IDs`, async () => {
  const call = invocation(undefined, adapter === "browser")
  await call.run()
  assert.deepEqual(call.calls, [0, 1, 2])
  assert.deepEqual(call.replies, ["5", "9", "10"])
})

for (const [fault, code, calls, replies] of [
  ["crossed", "invalid_reply", 1, 1],
  ["repeated", "invalid_reply", 1, 1],
  ["reordered", "invalid_reply", 1, 1],
  ["missing", "invalid_value", 2, 1],
  ["mistyped", "invalid_value", 3, 2]
]) {
  test(`generated client stops at a ${fault} private read`, async () => {
    const call = invocation(fault)
    await assert.rejects(call.run(), {code, message: code})
    assert.equal(call.calls.length, calls)
    assert.equal(call.replies.length, replies)
  })
}
