// Development fixture identity only. This check grants no release assurance.
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {join} from "node:path"
import {isDeepStrictEqual} from "node:util"
import {scalarFixture, planSha256} from "./proof/scalar-fixture.mjs"

const operation = "TypedWitness.ScalarWitness.claim"
const registrySha256 = "be9a2ffdb8ce5c55ea22cc0a69bfccf1aed90e418c28c642a54e33475964afb0"
const metadataSha256 = "81a9c494744aee3f3d6d6f5626f1f70223d00a6a6d227ec9e5203827df82ffe2"
const sha = bytes => createHash("sha256").update(bytes).digest("hex")
function checked(path, digest, role) {
  const bytes = readFileSync(path)
  if (sha(bytes) !== digest) throw Error(operation + ": wrong " + role)
  return bytes
}

export function reviewOperation(compiled, bundle, registryPath) {
  const registry = JSON.parse(checked(registryPath, registrySha256, "Lean operation inventory"))
  const source = registry.sources.find(row => row.source === "WitnessSource")
  const claim = source.operations.find(row => row.operation === operation)
  const manifest = JSON.parse(checked(join(bundle, "manifest.json"), scalarFixture.trustedManifestSha256, "manifest"))
  const entries = new Map(manifest.entries.map(row => [row.role, row]))
  if (entries.size !== manifest.entries.length) throw Error("duplicate bundle role")
  let pinned
  for (const row of manifest.entries) {
    const bytes = checked(join(bundle, row.path), row.sha256, "bundle " + row.role)
    if (row.role === "metadata") pinned = JSON.parse(bytes)
  }
  const fresh = JSON.parse(checked(join(compiled, "noctium.json"), metadataSha256, "compiler registry"))
  const bindings = fresh.artifacts.filter(row => row.role === "typescriptBinding")
  fresh.artifacts = fresh.artifacts.filter(row => row.role !== "typescriptBinding")
  fresh.roles = fresh.roles.filter(role => role !== "typescriptBinding")
  if (!isDeepStrictEqual(fresh, pinned)) throw Error("ScalarWitness operation inventory mismatch")
  const operations = pinned.contracts.flatMap(contract =>
    contract.entrypoints.map(entry => contract.name + "." + entry.name))
  if (new Set(operations).size !== operations.length || !operations.includes(operation)
      || bindings.length !== operations.length) throw Error("incomplete ScalarWitness operation inventory")
  const hashes = new Map()
  for (const name of operations) {
    const row = bindings.find(item => item.file === "bindings/typescript/" + name + ".ts")
    if (row?.abiVersion !== 1) throw Error(name + ": missing ABI 1 binding")
    checked(join(compiled, row.file), row.sha256, name + " binding")
    hashes.set(name, row.sha256)
  }
  for (const role of ["circuit", "plan", "witnessBinding", "witnessControl"]) {
    const row = entries.get(role)
    if (!row.name.startsWith(operation + ".")) throw Error("wrong operation for " + role)
    checked(join(compiled, row.name), row.sha256, role)
  }
  if (entries.get("plan").sha256 !== planSha256) throw Error("unexpected claim plan")
  checked("contracts/WitnessSource.lean", entries.get("source").sha256, "Lean source")
  checked("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", entries.get("profile").sha256, "target")
  const inventory = pinned.contracts.flatMap(contract => [
    ...(Object.hasOwn(contract, "constructor") ? [["constructor", contract.name + ".constructor"]] : []),
    ...contract.entrypoints.map(entry => ["entrypoint", contract.name + "." + entry.name])
  ])
  if (source.manifestSha256 !== metadataSha256 || source.sourceSha256 !== entries.get("source").sha256
      || registry.targetSha256 !== entries.get("profile").sha256
      || !isDeepStrictEqual(source.operations.map(row => [row.kind, row.operation]), inventory)
      || claim.kind !== "entrypoint" || source.files[claim.binding] !== hashes.get(operation)
      || claim.plan !== entries.get("plan").name || claim.zkir !== entries.get("circuit").name)
    throw Error("Lean inventory disagrees with ScalarWitness operation")
  for (const [file, digest] of Object.entries(source.files))
    checked(join(compiled, file), digest, "inventory file " + file)
  return {schemaVersion: 2, scope: "development-replay", operation, metadataSha256,
    registrySha256, declaration: claim.declaration, entrypointIndex: claim.index,
    sourceSha256: source.sourceSha256, targetSha256: registry.targetSha256,
    bindingSha256: hashes.get(operation), manifestSha256: scalarFixture.trustedManifestSha256,
    planSha256, excludedOperations: operations.filter(name => name !== operation)}
}
