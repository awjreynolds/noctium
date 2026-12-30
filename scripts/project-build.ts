import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { basename, dirname, join } from "node:path"
import { bin, cli, library, release, releaseDigest, root, runnerPath } from "./project-host.ts"
import { supported } from "./project-receipts.mjs"
import { cache as installedCache, prepare } from "./project-parameters.ts"

export const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const target = "profiles/" + profile + "-target.json"
export const cache = release ? installedCache : join(process.env.NOCTIUM_CHECKOUT ?? root, "build/verified-params")
export const client = join(bin, release ? "native_client" : "examples/native_client")
export const read = (path: string) => JSON.parse(readFileSync(path, "utf8"))
const hash = (bytes: Buffer) => createHash("sha256").update(bytes).digest("hex")

export function write(file: string, data: unknown) {
  writeFileSync(file, JSON.stringify(data), { flag: "wx" })
  return file
}

export async function networkPins() {
  return release ? read(join(root, "profiles/pins.json")) : (await import("./project-checkout.ts")).checkoutPins()
}

async function compilerIdentity() {
  return release ? releaseDigest : (await import("./project-checkout.ts")).checkoutCompiler(target)
}

export async function installedParameters() {
  if (release) await prepare((await networkPins()).parameters, cache, process.env.NOCTIUM_OFFLINE !== undefined)
  return cache
}

export function parameters(pins, degrees: number[], directory: string, source: string) {
  const required = new Set([...degrees, 12].map(k => "bls_midnight_2p" + k))
  for (const [name, pin] of Object.entries(pins.parameters)) {
    if (!name.startsWith("dust/") && !required.has(name)) continue
    const file = join(source, name)
    if (!existsSync(file)) throw Error("missing " + name + " (" + pin.size + " bytes), run curl -fL --create-dirs -o '" +
      file.replaceAll("'", "'\\''") + "' '" + pin.url + "'")
    const bytes = readFileSync(file)
    if (bytes.length !== pin.size || hash(bytes) !== pin.sha256) throw Error("parameter digest mismatch for " + name)
    const copy = join(directory, name)
    mkdirSync(dirname(copy), { recursive: true })
    writeFileSync(copy, bytes, { flag: "wx" })
  }
}

export function operationSizes(operations, costs, pins) {
  const sizes = new Map<string, { rows: number, k: number }>()
  for (const { operation, rows, k } of costs) {
    const op = operations.find(op => op.label === operation)
    if (!op || sizes.has(op.entry.name) || !pins.parameters["bls_midnight_2p" + k])
      throw Error("localnet unsupported " + operation + ": unknown operation or proving parameters")
    sizes.set(op.entry.name, { rows, k })
  }
  if (sizes.size !== operations.length) throw Error("missing localnet operation cost")
  return sizes
}

export function snapshotContract(project: string, work: string) {
  const snapshot = join(work, "source")
  const source = join(snapshot, "Contract.lean")
  mkdirSync(snapshot)
  copyFileSync(join(project, "Contract.lean"), source)
  return source
}

export async function compile(project: string, work: string, source = snapshotContract(project, work)) {
  const artifacts = join(work, "compiled")
  execFileSync(cli, ["compile", "Contract.lean", ...(release ? [] : ["--target", join(root, target)]), "--output", artifacts],
    { cwd: dirname(source), stdio: "inherit", env: release ? process.env : { ...process.env, NOCTIUM_USE_LEAN_PATH: "1", LEAN_PATH: library() } })
  return prepareArtifacts(work, source, artifacts)
}

export async function prepareArtifacts(work: string, source: string, artifacts: string) {
  const [pins, compilerDigest] = [await networkPins(), await compilerIdentity()]
  const metadata = join(artifacts, "noctium.json")
  function artifact(file: string) {
    if (basename(file) !== file) throw Error("invalid localnet artifact name")
    return join(artifacts, file)
  }
  const { name, operations } = supported(read(metadata), file => read(artifact(file)))
  const costs = join(work, "cost.json")
  execFileSync(runnerPath, ["cost", artifacts, "--save", costs], { stdio: "inherit" })
  const sizes = operationSizes(operations, read(costs), pins)
  const params = join(work, "params")
  parameters(pins, Array.from(sizes.values(), size => size.k), params, await installedParameters())
  return { pins, compilerDigest, source, artifacts, metadata, artifact, name, operations, sizes, params }
}

export function assemble(work: string, compiled: Awaited<ReturnType<typeof compile>>) {
  const { compilerDigest, source, metadata, artifact, operations, params } = compiled
  const header = "noctium_native.h"
  return operations.map(({ files: selected }, index) => {
    const files = [
      ["source", "Contract.lean", source], ["metadata", "noctium.json", metadata],
      ["abi", header, join(root, release ? "profiles" : "runtime/include", header)],
      ["profile", "target.json", join(root, target)],
      ["toolchain", "native-zkir.json", release ? join(root, "profiles/native-zkir.json") : join(cache, "../zkir/build-manifest.json")],
      ...selected.map(([role, file]) => [role, file, artifact(file)])
    ]
    const recipe = write(join(work, "recipe-" + index + ".json"), { schemaVersion: 2, compilerDigest,
      files: files.map(([role, name, input]) => ({ role, name, input })) })
    const bundle = join(work, "bundle-" + index)
    const { manifestSha256 } = JSON.parse(execFileSync(join(bin, "noctium-bundle"), ["assemble", recipe, bundle],
      { encoding: "utf8", env: { ...process.env, MIDNIGHT_PP: params, MIDNIGHT_PARAM_SOURCE: "file:///unavailable/" } }))
    return { bundle, manifestSha256 }
  })
}
