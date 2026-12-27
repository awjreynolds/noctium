import assert from "node:assert/strict"
import { test } from "node:test"
import { boolean, entrypoint, fixedBytes, integer, noResult, protocolVersions, provider, record, SdkError } from "../dist/index.js"

const binding = {
  profile: "midnight-ledger-10-zkir-4.0.0-rc.2",
  contract: "OpenZeppelinPort.ConfidentialToken",
  entrypoint: "mint"
}
const host = {...protocolVersions, binding, capabilities: ["prove", "transact"]}
const mintArguments = record({recipient: fixedBytes(32), value: integer(1n << 128n)})
const witness = provider("checkMint", "mintPolicy", mintArguments, boolean)
const connectMint = entrypoint(binding, {
  public: record({epoch: integer(1n << 64n)}),
  private: mintArguments,
  witnesses: {checkMint: witness},
  constructor: record({}), result: noResult, state: record({})
})
const request = {
  attemptId: "a".repeat(64), requestId: "1", operation: witness.operation, capability: witness.capability
}

// Replay the three source diagnostics from ConfidentialTokenMintRefusalObserver
// with a synthetic witness. The SDK fixture uses the same public epoch each time.
const refusals = [
  [0, "circuit constraint failed"],
  [1, "state transition guard failed"],
  [9, "scalar conversion exceeds unsigned bound"]
]

for (const method of ["prove", "submit"]) {
  test(`mint ${method} exposes the same public refusal for distinct private witness diagnostics`, async () => {
    const publicInputs = []
    const witnessCalls = []
    async function run(call) {
      publicInputs.push(call.public)
      await call.respond("checkMint", call.private, request)
      assert.fail("mint advanced after a refused witness")
    }
    const mint = connectMint(host, host.capabilities, {prove: run, submit: run, deploy: assert.fail})
    const publicError = new SdkError("provider_failed")

    for (const [prefix, diagnostic] of refusals) {
      const recipient = new Uint8Array(32)
      recipient[0] = prefix
      const providerError = new Error(diagnostic, {cause: {recipient}})
      await assert.rejects(mint[method]({
        public: {epoch: 6n},
        private: {recipient, value: 1n},
        witnesses: {async checkMint(args, pending) {
          witnessCalls.push({args, pending})
          throw providerError
        }}
      }), error => {
        assert.notStrictEqual(error, providerError)
        assert.deepEqual(error, publicError)
        assert.deepEqual(Reflect.ownKeys(error), Reflect.ownKeys(publicError))
        assert.ok(!error.stack.includes(diagnostic))
        return true
      })
      assert.deepEqual(witnessCalls.at(-1), {args: {recipient, value: 1n}, pending: request})
    }
    assert.equal(witnessCalls.length, refusals.length)
    assert.deepEqual(publicInputs, [{epoch: "6"}, {epoch: "6"}, {epoch: "6"}])
  })
}
