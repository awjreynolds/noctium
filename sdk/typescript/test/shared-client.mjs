// One reviewed application graph for both workers. The host drivers stay outside.
import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFileSync, writeFileSync} from "node:fs"
import {createRequire} from "node:module"
import {dirname, join, relative, resolve} from "node:path"
import {build} from "esbuild"

const work = resolve(process.argv[2])
const binding = "TypedWitness.ScalarWitness.claim.ts"
const digest = bytes => createHash("sha256").update(bytes).digest("hex")
const pins = new Map([
  ["app.ts", "942347e8a564d36ab0962c32e80abc84692b59ba44f66e6b8384c3f64a8e85a2"],
  ["recover.ts", "302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd"],
  [binding, "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d"]
])

function verified(name, bytes) {
  if (digest(bytes) !== pins.get(name)) throw Error("unreviewed shared client input: " + name)
  return bytes
}

// Reject changes even when a bundler would erase the alternate path or type.
for (const [name, extra] of [
  ["app.ts", "if (typeof process !== 'undefined') throw Error()"],
  ["recover.ts", "type DuplicateABI = {abiVersion: 1}"],
  [binding, "export const client = () => ({})"]
]) {
  const changed = Buffer.concat([readFileSync(join(work, name)), Buffer.from("\n" + extra)])
  assert.throws(() => verified(name, changed), /unreviewed shared client input/)
}

const {metafile, outputFiles} = await build({
  absWorkingDir: work, entryPoints: [...pins.keys()], bundle: true, splitting: true,
  platform: "neutral", format: "esm", target: "es2022", outdir: "web", write: false,
  metafile: true, plugins: [{name: "reviewed-client", setup(api) {
    api.onLoad({filter: /\.ts$/}, ({path}) => ({
      contents: verified(relative(work, path), readFileSync(path)), loader: "ts"
    }))
  }}]
})
// The source test links the SDK checkout. Qualification resolves the installed archive.
const sdk = dirname(createRequire(join(work, "package.json")).resolve("@noctium/sdk"))
const inputs = [...pins.keys(), relative(work, join(sdk, "index.js")), relative(work, join(sdk, "binding.js"))]
assert.deepEqual(Object.keys(metafile.inputs).sort(), inputs.sort())
for (const output of Object.values(metafile.outputs)) {
  for (const dep of output.imports) assert.ok(!dep.external && Object.hasOwn(metafile.outputs, dep.path))
}
const outputs = {}
for (const file of outputFiles) {
  writeFileSync(file.path, file.contents)
  const name = relative(work, file.path)
  outputs[name] = digest(file.contents)
  console.log("shared-client", name, outputs[name])
}
writeFileSync(join(work, "shared-outputs.json"), JSON.stringify(outputs), {flag: "wx"})
