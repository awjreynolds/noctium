import { check } from "./consumer.js"
import { checkCallHost } from "./call-host.js"
import { scalarFixture } from "./scalar-fixture.mjs"

async function asset(url) {
  const response = await fetch(url)
  if (!response.ok) throw Error("missing fixture")
  return new Uint8Array(await response.arrayBuffer())
}
async function run() {
  if (typeof process !== "undefined" || typeof Buffer !== "undefined") throw Error("Node globals")
  await checkCallHost()
  const manifest = await asset("./bundle/manifest.json")
  const {entries} = JSON.parse(new TextDecoder().decode(manifest))
  const payloads = await Promise.all(entries.map(entry => asset("./bundle/" + entry.path)))
  const broken = document.documentElement.dataset.mode === "broken"
  const parameters = await asset("./chain.params")
  return check({...scalarFixture, manifest, payloads, srs: await asset("./srs"),
    chainParameters: async () => parameters}, broken)
}
const result = await run().catch(error => ({passed: false, error: error.code ?? error.message}))
await fetch("./result", {method: "POST", body: JSON.stringify(result)})
