import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import {negotiate, protocolVersions} from "../dist/index.js"
import {transact} from "../dist/transaction.js"

test("pinned profile and SDK negotiation", async () => {
  const read = path => JSON.parse(readFileSync(new URL("../../../" + path, import.meta.url)))
  const pin = read("tests/boundaries/identity.json")
  assert.deepEqual(read(`profiles/${pin.profile.name}-target.json`), pin.profile)
  assert.deepEqual(protocolVersions, pin.protocolVersions)
  const binding = {profile: pin.profile.name, contract: "Identity", entrypoint: "check"}
  const host = {...pin.protocolVersions, binding, capabilities: []}
  negotiate(host, binding, [])
  assert.throws(() => negotiate(host, {...binding, profile: "other"}, []), {code: "artifact_mismatch"})
  const driver = {profile: binding.profile, attemptId: "a".repeat(64), contractAddress: "b".repeat(64),
    event: "Call", checkpoint: assert.fail}
  const prepare = profile => transact({...driver, step: async () => ({
    abiVersion: pin.protocolVersions.abiVersion, profile, status: "step_error",
    busy: false, error: "noctium_client_StaleState"
  })})
  await assert.rejects(prepare(binding.profile), {code: "stale_state"})
  await assert.rejects(prepare("other"), {code: "invalid_reply"})
  for (const key of Object.keys(pin.protocolVersions)) {
    assert.throws(() => negotiate({...host, [key]: host[key] + 1}, binding, []), {code: "unsupported_version"})
  }
})
