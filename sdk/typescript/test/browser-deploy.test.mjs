/**
 * Run the browser workers of the pair and counter replays in Node, with stub modules in place of
 * the WASM client, the journal and the contract client. This shows that a worker reaches
 * startDeployment with the parameters of its configuration. It is no Chrome, proof or ledger run.
 */
import assert from "node:assert/strict"
import {spawnSync} from "node:child_process"
import {createHash} from "node:crypto"
import {copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"

const workers = {
  "pair-witness-replay.mjs": "pair",
  "pair-result-replay.mjs": "pair",
  "pair-result-recovery.mjs": "pair",
  "private-counter-replay.mjs": "counter",
}
const plan = "plan"
const planSha256 = createHash("sha256").update(plan).digest("hex")
const parameters = "public parameters"
const manifestSha256 = "d".repeat(64)

const target = `
  export default async function init() {}
  export class BrowserContractTarget {
    contractAddress() { return "c".repeat(64) }
    checkKeys(srs, k, sha256) {
      globalThis.calls.push(["checkKeys", new TextDecoder().decode(srs), k, sha256])
    }
    startDeployment(entrypoint, descriptor) {
      globalThis.calls.push(["startDeployment", entrypoint, new TextDecoder().decode(descriptor)])
      throw Error("the stub ends here")
    }
    free() {}
  }`
const journal = `
  export const chainParameters = null, providerReply = null
  export const Journal = {async open() { return {close() {}} }}`
const start = `
  globalThis.calls = []
  globalThis.location = {search: "?runId=fresh"}
  const assets = JSON.parse(process.env.ASSETS)
  globalThis.fetch = async name => ({ok: name in assets,
    arrayBuffer: async () => new TextEncoder().encode(assets[name]).buffer})
  globalThis.postMessage = post => console.log(JSON.stringify({post, calls: globalThis.calls}))
  await import("./worker.mjs")`

function client(kind) {
  const deploy = kind === "pair" ? "deployPair" : "deployCounter"
  const unused = kind === "pair" ? "submitPair = null, recoverPair = null" :
    "submitCounter = null, recoverCounter = null, counterReadName = null"
  return `export const ${kind}Binding = {profile: "test", entrypoint: "claim"}, ${unused}
    export const ${deploy} = worker => worker.openDeployment({})`
}

for (const [worker, kind] of Object.entries(workers)) {
  test(`${worker} checks its keys and starts the deployment`, async t => {
    const root = fileURLToPath(new URL("../../../build/experiments/", import.meta.url))
    mkdirSync(root, {recursive: true})
    const work = mkdtempSync(join(root, "browser-deploy."))
    t.after(() => rmSync(work, {recursive: true}))
    const settings = new URL(`./proof/${kind}-config.mjs`, import.meta.url)
    const pinned = readFileSync(settings, "utf8")
      .replace(/PlanSha256 = "[0-9a-f]{64}"/, `PlanSha256 = "${planSha256}"`)
    copyFileSync(new URL(`../../web/tests/${worker}`, import.meta.url), join(work, "worker.mjs"))
    for (const [name, text] of Object.entries({
      "package.json": '{"type":"module"}',
      [`${kind}-config.mjs`]: pinned, [`${kind}.js`]: client(kind),
      "noctium_witness.js": target, "browser-localnet.js": journal,
      "transaction.mjs": "export const browserAttempt = null, proveTransaction = null",
    })) writeFileSync(join(work, name), text)
    const descriptor = JSON.stringify({policy: {networkId: "undeployed", maxDust: "1"}})
    const assets = {
      [`./${kind}-manifest.json`]: JSON.stringify({trustedManifestSha256: manifestSha256}),
      "./bundle/manifest.json": JSON.stringify(
        {entries: [{role: "plan", path: "plan", sha256: planSha256}]}),
      "./bundle/plan": plan, "./client.json": descriptor, "./srs": parameters,
    }
    const run = spawnSync(process.execPath, ["--input-type=module", "--eval", start], {cwd: work,
      encoding: "utf8", timeout: 15000, env: {...process.env, ASSETS: JSON.stringify(assets)}})
    assert.equal(run.stderr, "")
    const config = (await import(settings))[`${kind}Config`](manifestSha256)
    assert.deepEqual(JSON.parse(run.stdout), {
      post: {passed: false, error: `${kind}_deployment_failed`},
      calls: [["checkKeys", parameters, config.k, config.proofParametersSha256],
        ["startDeployment", "claim", descriptor]],
    })
  })
}
