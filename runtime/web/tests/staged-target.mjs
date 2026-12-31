import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {join, resolve} from "node:path"
import {test} from "node:test"
import {pathToFileURL} from "node:url"

// Run with Node 24, the web SDK's WASM and scripts/proofs/build-verifier-maintenance-bundles.sh output:
// node runtime/web/tests/staged-target.mjs WASM_DIRECTORY BUNDLE_PARENT
const [wasmDirectory, bundles] = process.argv.slice(2)
assert.ok(wasmDirectory && bundles, "expected the WASM and K6 bundle directories")
const {initSync, BrowserContractTarget} = await import(pathToFileURL(resolve(wasmDirectory, "noctium_witness.js")))
initSync({module: readFileSync(join(wasmDirectory, "noctium_witness_bg.wasm"))})

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const files = Object.fromEntries(["replacement", "sibling", "prior"].map(name => {
  const manifest = readFileSync(join(bundles, name, "manifest.json"))
  return [name, {manifest, payloads: JSON.parse(manifest).entries.map(({path}) => readFileSync(join(bundles, name, path)))}]
}))
const pin = name => ({trustedManifestSha256: createHash("sha256").update(files[name].manifest).digest("hex")})
// The public x coordinate of the secp256k1 generator, in the ledger's tagged encoding.
const bootstrapKeyHex = Buffer.from("midnight:signature-verifying-key[v1]:").toString("hex") +
  "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
const stagedVerifier = {prior: pin("prior"), bootstrapKeyHex}
const plain = {abiVersion: 1, profile, ttl: 2000000000, operations: [pin("replacement"), pin("sibling")]}
const staged = {...plain, stagedVerifier}
const all = ["replacement", "sibling", "prior"]
const state = encode({state: {}})
const client = encode({
  abiVersion: 1,
  policy: {networkId: "undeployed", genesis: "1".repeat(64), specVersion: 3000000, transactionVersion: 4,
    profile, maxDust: "1"},
  capabilities: {chain: "chain", funding: "wallet", signing: "signer", journal: "store"}
})
const checkpoint = encode({attemptId: "a".repeat(64), transactionId: "b".repeat(64), contractAddress: "c".repeat(64)})
const inputs = names => [names.map(name => files[name].manifest), names.map(name => files[name].payloads)]

// Return the refusal and how often the journal was read before it.
async function restore(descriptor, names) {
  let loads = 0
  const code = await BrowserContractTarget.restoreDeployment(encode(descriptor), ...inputs(names), state, client,
    checkpoint, () => { ++loads; return encode({kind: "failure"}) }).then(() => 0, error => error)
  return {code, loads}
}
const refused = {code: 1, loads: 0}

test("a valid staged descriptor reaches the journal", async () => {
  assert.deepEqual(await restore(staged, all), {code: 4, loads: 1})
})

test("a staged restore needs the prior bundle, last and authenticated", async () => {
  assert.deepEqual(await restore(staged, ["replacement", "sibling"]), refused)
  assert.deepEqual(await restore(staged, ["prior", "replacement", "sibling"]), refused)
  assert.deepEqual(await restore(plain, all), refused)
  const replaced = {...stagedVerifier, prior: pin("replacement")}
  assert.deepEqual(await restore({...staged, stagedVerifier: replaced}, all), refused)
})

test("a staged restore refuses a manifest with one byte changed after its pin was taken", async () => {
  for (const name of all) {
    const original = files[name].manifest
    const changed = Buffer.from(original)
    const digit = changed.indexOf('"sourceDigest":"') + '"sourceDigest":"'.length
    changed[digit] = changed[digit] === 0x30 ? 0x31 : 0x30
    files[name].manifest = changed
    try {
      assert.deepEqual(await restore(staged, all), refused, name)
    } finally {
      files[name].manifest = original
    }
  }
})

test("a staged restore needs the exact public bootstrap key and no other field", async () => {
  for (const key of ["", bootstrapKeyHex.toUpperCase(), bootstrapKeyHex + "00", bootstrapKeyHex.slice(0, -2),
    bootstrapKeyHex.slice(-64), "zz"]) {
    const descriptor = {...staged, stagedVerifier: {...stagedVerifier, bootstrapKeyHex: key}}
    assert.deepEqual(await restore(descriptor, all), refused, key)
  }
  const extra = {...staged, stagedVerifier: {...stagedVerifier, ownerKeyHex: "00"}}
  assert.deepEqual(await restore(extra, all), refused)
})

test("a new contract cannot be opened as staged", () => {
  const open = (descriptor, names) => new BrowserContractTarget(encode(descriptor), ...inputs(names), state)
  open(plain, ["replacement", "sibling"]).free()
  assert.throws(() => open(staged, all), error => error === 1)
})
