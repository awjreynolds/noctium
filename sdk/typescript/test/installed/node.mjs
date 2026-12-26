import assert from "node:assert/strict"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import { check } from "./consumer.js"
import { checkCallHost } from "./call-host.js"
import { scalarFixture } from "./scalar-fixture.mjs"

await checkCallHost()

const root = process.env.NOCTIUM_REPLAY_FIXTURE
const parameters = new Uint8Array(await readFile(join(import.meta.dirname, "chain.params")))
const config = {
  chainParameters: async () => parameters,
  ...scalarFixture, runtimePath: process.env.NOCTIUM_RUNTIME,
  bundleDirectory: join(root, "bundle"), srsPath: join(root, "web/srs")
}
console.log(await check({...config, addonPath: join(root, "missing.node")}, true))
console.log(await check({...config, runtimePath: join(root, "missing.dylib")}, true))
const result = await check(config)
assert.deepEqual(result.refusedCallbacks, ["cache-1", "cache-2", "cache-3", "lookup-1", "lookup-2", "lookup-both"])
console.log(result)
