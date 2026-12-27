import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { constants, copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { delimiter, dirname, join, resolve } from "node:path"
import { authority, bin, cli, lean, library, release, root, runnerPath, scratch, releaseDigest } from "./project-host.ts"
import { disposable, preflight } from "./project-node.mjs"
import { summary, supported } from "./project-receipts.mjs"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const target = "profiles/" + profile + "-target.json"
const cache = release ? join(root, "params") : join(process.env.NOCTIUM_CHECKOUT ?? root, "build/verified-params")
const read = (path: string) => JSON.parse(readFileSync(path, "utf8"))
const hash = (bytes: Buffer) => createHash("sha256").update(bytes).digest("hex")
function write(file: string, data: unknown) {
  writeFileSync(file, JSON.stringify(data), { flag: "wx" })
  return file
}

function sequence(project: string, work: string, artifacts: string, label: string) {
  const path = join(work, "calls.json")
  const env = { ...process.env, LEAN_PATH: work + delimiter + library() }
  execFileSync(lean, ["--root=" + project, "-o", join(work, "Contract.olean"), join(project, "Contract.lean")],
    { env, stdio: "inherit" })
  const tests = join(project, "Tests.lean")
  const input = readFileSync(tests, "utf8") + `
#eval do
  let some test := tests.getLast? | throw (IO.userError "expected a localnet test")
  let (_, rows) ← IO.ofExcept (test.check.run #[])
  IO.println ("Localnet test " ++ test.name)
  IO.FS.writeFile ${JSON.stringify(path)} (Lean.Json.arr (rows.map Noctium.Testing.Record.json)).compress
`
  execFileSync(lean, ["-D", "Elab.async=false", "--stdin", tests], { input, env, stdio: ["pipe", "inherit", "inherit"] })
  const calls = read(path)
  if (!calls.length || !Object.hasOwn(calls[0], "constructor") || calls.slice(1).some(c => Object.hasOwn(c, "constructor")))
    throw Error("localnet " + label + ": end Tests.lean with one sequence starting from deploy")
  if (calls.some(c => "wallet" in c || "walletAfter" in c)) throw Error("localnet unsupported " + label + ": private wallet state")
  if (!calls.some(c => !c.refused)) throw Error("localnet " + label + ": expected at least one accepted call")
  execFileSync(runnerPath, ["replay", artifacts], { input: readFileSync(path), stdio: ["pipe", "inherit", "inherit"] })
  return calls
}

export function parameters(pins, k: number, directory: string, source = cache) {
  for (const [name, pin] of Object.entries(pins.parameters)) {
    if (!name.startsWith("dust/") && !["bls_midnight_2p12", "bls_midnight_2p" + k].includes(name)) continue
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

async function deploy(project: string, work: string, save: boolean) {
  const { pins, compilerDigest } = release ?
    { pins: read(join(root, "profiles/pins.json")), compilerDigest: releaseDigest } :
    (await import("./project-checkout.ts")).checkout(target)
  const source = join(project, "Contract.lean")
  const artifacts = join(work, "compiled")
  execFileSync(cli, ["compile", source, "--output", artifacts], { stdio: "inherit" })
  const metadata = join(artifacts, "noctium.json")
  const { name, entry, label } = supported(read(metadata), file => read(join(artifacts, file)))
  const costs = join(work, "cost.json")
  execFileSync(runnerPath, ["cost", artifacts, "--save", costs], { stdio: "inherit" })
  const [cost, ...extra] = read(costs)
  if (extra.length || cost?.operation !== label || !pins.parameters["bls_midnight_2p" + cost.k])
    throw Error("localnet unsupported " + label + ": unknown proving parameters")
  const params = join(work, "params")
  parameters(pins, cost.k, params)
  const port = await preflight(work, pins)
  execFileSync(runnerPath, ["check-replay", artifacts], { stdio: "inherit" })
  const calls = sequence(project, work, artifacts, label)
  const header = "noctium_native.h"
  const files = [
    ["source", "Contract.lean", source], ["metadata", "noctium.json", metadata],
    ["abi", header, join(root, release ? "profiles" : "runtime/include", header)],
    ["profile", "target.json", join(root, target)],
    ["toolchain", "native-zkir.json", release ? join(root, "profiles/native-zkir.json") : join(cache, "../zkir/build-manifest.json")],
    ["plan", entry.nativePlanFile, join(artifacts, entry.nativePlanFile)],
    ["circuit", entry.nativeCircuitFile, join(artifacts, entry.nativeCircuitFile)]
  ].map(([role, name, input]) => ({ role, name, input }))
  const recipe = write(join(work, "recipe.json"), { schemaVersion: 2, compilerDigest, files })
  const bundle = join(work, "bundle")
  const assembled = JSON.parse(execFileSync(join(bin, "noctium-bundle"), ["assemble", recipe, bundle],
    { encoding: "utf8", env: { ...process.env, MIDNIGHT_PP: params, MIDNIGHT_PARAM_SOURCE: "file:///unavailable/" } }))
  const privateConfig = write(join(work, "call.json"), { state: calls[0].constructor,
    calls: calls.map(({ inputs, before, after, refused }) => ({ inputs, before, after, refused })) })
  const text = await disposable(pins, port, endpoint => {
    const config = write(join(work, "host.json"), { endpoint,
      policy: { networkId: "undeployed", ...pins.policy, profile, maxDust: JSON.rawJSON("10000000000000000000000") },
      bundle, manifestSha256: assembled.manifestSha256, sequence: true, privateConfig, parameterCache: params,
      parameterSource: "http://127.0.0.1:1/", journalDirectory: join(work, "journal"),
      seed: { kind: "publicDevelopmentGenesis" }, approve: true, waitSeconds: 120 })
    const lines = execFileSync(join(bin, release ? "native_client" : "examples/native_client"), [config],
      { encoding: "utf8", timeout: 600000 }).trim()
    return summary(lines.split("\n").map(line => JSON.parse(line)), calls)
  })
  process.stdout.write(text)
  if (save) {
    if (![name, entry.name].every(part => /^[A-Za-z_][A-Za-z0-9_]*$/.test(part))) throw Error("expected a simple project contract name")
    const keys = join(project, "keys")
    mkdirSync(keys)
    copyFileSync(join(bundle, "keys/entrypoint.verifier"), join(keys, label + ".verifier"), constants.COPYFILE_EXCL)
    writeFileSync(join(project, "localnet.txt"), text, { flag: "wx" })
  }
}

export async function localnet(path: string, args: string[]) {
  const usage = "Usage: noctium localnet <project> [--save-evidence]\nDeploy the last typed test on a disposable Docker node. Requires locked authority."
  if (["--help", "-h"].includes(path)) return console.log(usage)
  if (!path || args.length > 1 || (args.length && args[0] !== "--save-evidence")) throw Error(usage)
  const project = resolve(path)
  authority(project, [], true)
  if (args.length && ["keys", "localnet.txt"].some(name => existsSync(join(project, name))))
    throw Error("saving evidence requires a fresh keys directory and localnet.txt")
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "localnet-"))
  try { await deploy(project, work, !!args.length) }
  finally { rmSync(work, { recursive: true, force: true }) }
}
