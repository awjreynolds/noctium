import { test } from "node:test"
import assert from "node:assert/strict"
import { bytes, connect, protocolVersions, SdkError, uint } from "../dist/index.js"

const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "TypedWitness.ScalarWitness", entrypoint: "claim"}
const host = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, binding, capabilities: ["read", "prove"]}
const fails = (code, run) => assert.throws(run, e => e instanceof SdkError && e.code === code)

test("requested methods retain their receiver without exposing other operations", async () => {
  const adapter = { total: 7n, async read() { return {total: this.total} }, async prove() {} }
  const client = connect(host, binding, ["read"], adapter)
  assert.deepEqual(Object.keys(client), ["read"])
  assert.ok(Object.isFrozen(client))
  assert.deepEqual(await client.read(), {total: 7n})
  fails("unavailable_capability", () => connect(host, binding, ["recover"], adapter))
  fails("unavailable_capability", () => connect(host, binding, ["prove"], {}))
  fails("unavailable_capability", () => connect({...host, capabilities: ["transact"]}, binding, ["transact"], {submit() {}}))
})

test("reject unsupported protocol versions and crossed targets before using providers", () => {
  const adapter = {get read() { assert.fail("touched adapter before admission") }}
  for (const key of ["sdkVersion", "abiVersion", "witnessProtocolVersion"]) {
    fails("unsupported_version", () => connect({...host, [key]: 99}, binding, ["read"], adapter))
  }
  for (const key of ["profile", "contract", "entrypoint"]) {
    fails("artifact_mismatch", () => connect(host, {...binding, [key]: "other"}, ["read"], adapter))
  }
})

test("UInt validation preserves exact integers and rejects overflow", () => {
  assert.equal(uint(0n, 256n), 0n)
  assert.equal(uint(255n, 256n), 255n)
  assert.equal(uint(2n ** 64n - 1n, 2n ** 64n), 18446744073709551615n)
  for (const value of [-1n, 256n, 1, "1", true, null]) fails("invalid_value", () => uint(value, 256n))
})

test("byte validation returns a private copy, including for Node Buffers", () => {
  const input = Buffer.from([1, 2])
  const copy = bytes(input, 2)
  input.fill(0)
  assert.deepEqual(copy, Uint8Array.of(1, 2))
  fails("invalid_value", () => bytes(copy, 3))
  fails("invalid_value", () => bytes(new Uint8Array(new SharedArrayBuffer(2)), 2))
})

test("both adapters share immutable negotiated versions", () => {
  assert.deepEqual(protocolVersions, {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2})
  assert.throws(() => { protocolVersions.abiVersion = 99 },
    {name: "TypeError", message: "Cannot assign to read only property 'abiVersion' of object '#<Object>'"})
})
