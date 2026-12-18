import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { createRequire } from "node:module"
import { build } from "esbuild"

const [scratch, tarball, fixture] = process.argv.slice(2)
const files = execFileSync("tar", ["-tzf", tarball], {encoding: "utf8"}).trim().split("\n")
const expected = [
  "package.json", "README.md", "LICENSE", "web/LICENSE",
  "typescript/dist/index.js", "typescript/dist/binding.js",
  "typescript/dist/index.d.ts", "typescript/dist/binding.d.ts",
  "typescript/dist/transaction.js", "typescript/dist/transaction.d.ts", "node/index.mjs",
  "node/noctium_node.node", "web/noctium_witness.js", "web/noctium_witness.d.ts",
  "web/noctium_witness_bg.wasm", "web/noctium_witness_bg.wasm.d.ts",
  ...["node", "web"].flatMap(dir => ["proof.mjs", "proof.d.mts", "proof-worker.mjs", "transaction.mjs"].map(f => dir + "/" + f))
]
assert.deepEqual(files.sort(), expected.map(f => "package/" + f).sort())
for (const name of expected) {
  const native = readFileSync(join(scratch, "node/node_modules/@noctium/sdk", name))
  const browser = readFileSync(join(scratch, "browser/node_modules/@noctium/sdk", name))
  assert.ok(native.equals(browser), "installed SDK file mismatch: " + name)
  for (const root of [process.cwd(), process.env.HOME, process.env.CARGO_HOME]) {
    if (root && root.length > 1) assert.ok(!native.includes(join(root, "/")), "build path in " + name)
  }
}
for (const name of ["app.ts", "consumer.ts", "TypedWitness.ScalarWitness.claim.ts"]) {
  const data = readFileSync(join(scratch, "node", name))
  assert.deepEqual(data, readFileSync(join(scratch, "browser", name)))
  console.log(name, createHash("sha256").update(data).digest("hex"))
}
const browser = join(scratch, "browser")
const web = join(scratch, "public")
const require = createRequire(join(browser, "package.json"))
const {metafile} = await build({
  absWorkingDir: browser, entryPoints: ["browser.mjs"], outfile: join(web, "main.js"),
  bundle: true, platform: "browser", format: "esm", target: "es2022", metafile: true
})
assert.ok(Object.keys(metafile.inputs).includes("node_modules/@noctium/sdk/web/proof.mjs"))
for (const file of Object.keys(metafile.inputs)) {
  assert.doesNotMatch(file, /\/node\/|\.node$|node:|\.dylib$|\.so$/)
}
assert.deepEqual(Object.values(metafile.outputs)[0].imports, [])
for (const name of ["proof-worker.mjs", "noctium_witness.js", "noctium_witness_bg.wasm"])
  copyFileSync(require.resolve("@noctium/sdk/" + name), join(web, name))
for (const name of ["main.js", "proof-worker.mjs", "noctium_witness.js"])
  assert.doesNotMatch(readFileSync(join(web, name), "utf8"), /node:worker_threads|node:module|\.node["']|NOCTIUM_RUNTIME/)
const manifest = readFileSync(join(fixture, "bundle/manifest.json"))
const {k7} = await import("../proof/k7.mjs")
assert.equal(createHash("sha256").update(manifest).digest("hex"), k7.trustedManifestSha256)
for (const {path} of JSON.parse(manifest).entries) {
  const target = join(web, "bundle", path)
  mkdirSync(join(target, ".."), {recursive: true})
  copyFileSync(join(fixture, "bundle", path), target)
}
writeFileSync(join(web, "bundle/manifest.json"), manifest)
copyFileSync(join(fixture, "web/srs"), join(web, "srs"))
