// Development fixture identity only. This check grants no release assurance.
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {join} from "node:path"
import {isDeepStrictEqual} from "node:util"
import {k7, planSha256} from "./proof/k7.mjs"

const operation = "TypedWitness.ScalarWitness.claim"
const metadataSha256 = "5ac0c9d2b5f3fde4214d8daad0b080b98637f634151f8fd0271e5628711c79c3"
const sha = bytes => createHash("sha256").update(bytes).digest("hex")
function checked(path, digest, role) {
  const bytes = readFileSync(path)
  if (sha(bytes) !== digest) throw Error(operation + ": wrong " + role)
  return bytes
}

export function reviewOperation(compiled, bundle) {
  const manifest = JSON.parse(checked(join(bundle, "manifest.json"), k7.trustedManifestSha256, "manifest"))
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
  if (!isDeepStrictEqual(fresh, pinned)) throw Error("K7 operation inventory mismatch")
  const operations = pinned.contracts.flatMap(contract =>
    contract.entrypoints.map(entry => contract.name + "." + entry.name))
  if (new Set(operations).size !== operations.length || !operations.includes(operation)
      || bindings.length !== operations.length) throw Error("incomplete K7 operation inventory")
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
  checked("tests/WitnessSource.lean", entries.get("source").sha256, "Lean source")
  checked("profiles/midnight-ledger-9-zkir-3.2.1-target.json", entries.get("profile").sha256, "target")
  return {schemaVersion: 1, scope: "development-replay", operation, metadataSha256,
    bindingSha256: hashes.get(operation), manifestSha256: k7.trustedManifestSha256,
    planSha256, excludedOperations: operations.filter(name => name !== operation)}
}
