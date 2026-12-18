import {createHash} from "node:crypto"
import assert from "node:assert/strict"
import {appendFileSync, cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {reviewOperation} from "./operation-profile.mjs"

const [work, bundle] = process.argv.slice(2)
const compiled = join(work, "compiled")
const inventory = join(work, "sdk-registry.json")
const record = reviewOperation(compiled, bundle, inventory)
const scratch = mkdtempSync(join(work, "negative-"))
try {
  cpSync(compiled, scratch, {recursive: true})
  const crossed = join(scratch, "crossed.json")
  const data = JSON.parse(readFileSync(inventory))
  const source = data.sources.find(row => row.source === "WitnessSource")
  source.operations.find(row => row.operation === record.operation).declaration = "TypedWitness.PairWitness"
  writeFileSync(crossed, JSON.stringify(data) + "\n")
  assert.throws(() => reviewOperation(compiled, bundle, crossed), /wrong Lean operation inventory/)
  const registry = join(scratch, "noctium.json")
  const original = readFileSync(registry)
  for (const edit of [
    data => data.contracts.shift(),
    data => data.contracts.push(data.contracts[0]),
    data => { data.contracts[0].entrypoints[0].name = "alias" },
    data => { data.contracts[0].constructor = {} },
    data => data.artifacts.pop()
  ]) {
    const data = JSON.parse(original)
    edit(data)
    writeFileSync(registry, JSON.stringify(data))
    assert.throws(() => reviewOperation(scratch, bundle, inventory), /wrong compiler registry/)
  }
  writeFileSync(registry, original)
  for (const [file, message] of [
    ["bindings/typescript/" + record.operation + ".ts", /wrong .* binding/],
    [record.operation + ".impact.json", /wrong plan/],
    [record.operation + ".zkir", /wrong circuit/],
    ["TypedWitness.PairWitness.claim.zkir", /wrong inventory file/],
    [record.operation + ".witness.json", /wrong witnessBinding/],
    [record.operation + ".witness.control.json", /wrong witnessControl/]
  ]) {
    appendFileSync(join(scratch, file), " ")
    assert.throws(() => reviewOperation(scratch, bundle, inventory), message)
    cpSync(join(compiled, file), join(scratch, file))
  }
  const altered = join(scratch, "altered-bundle")
  const manifest = readFileSync(join(bundle, "manifest.json"))
  assert.equal(createHash("sha256").update(manifest).digest("hex"), record.manifestSha256)
  for (const {path} of JSON.parse(manifest).entries) {
    cpSync(join(bundle, path), join(altered, path))
  }
  writeFileSync(join(altered, "manifest.json"), manifest)
  appendFileSync(join(altered, "keys/entrypoint.verifier"), " ")
  assert.throws(() => reviewOperation(compiled, altered, inventory), /wrong bundle verifierKey/)
} finally {
  rmSync(scratch, {recursive: true, force: true})
}
writeFileSync(join(work, "operation.json"), JSON.stringify(record))
