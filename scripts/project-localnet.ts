import { execFileSync, spawnSync } from "node:child_process"
import { constants, copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { delimiter, dirname, join, resolve } from "node:path"
import { lean, library, runnerPath, scratch } from "./project-host.ts"
import { assemble, client, compile, profile, write } from "./project-build.ts"
import { disposable, preflight } from "./project-node.mjs"
import { answerWitnesses } from "./project-witnesses.mjs"
import { parseReplay, sequenceConfig, summary } from "./project-receipts.mjs"

export function recordSequence(project: string, snapshot: string, work: string, testName?: string) {
  const path = join(work, "calls.json")
  const env = { ...process.env, LEAN_PATH: work + delimiter + library(), NOCTIUM_LOCALNET_TEST: testName }
  execFileSync(lean, ["--root=" + snapshot, "-o", join(work, "Contract.olean"), join(snapshot, "Contract.lean")],
    { env, stdio: "inherit" })
  const tests = join(project, "Tests.lean")
  const input = readFileSync(tests, "utf8") + `
#eval show IO Unit from do
  let requested ← IO.getEnv "NOCTIUM_LOCALNET_TEST"
  let test ← IO.ofExcept (Noctium.Testing.localnetTest tests requested)
  let (_, rows) ← IO.ofExcept (test.check.run #[])
  let choice := if requested.isSome then "selected by name" else "last of " ++ toString tests.length
  IO.println ("Localnet test " ++ test.authorName ++ " (" ++ choice ++ ")")
  IO.FS.writeFile ${JSON.stringify(path)} (Lean.Json.arr (rows.map Noctium.Testing.Record.localnetJson)).compress
`
  execFileSync(lean, ["-D", "Elab.async=false", "--stdin", tests], { input, env, stdio: ["pipe", "inherit", "inherit"] })
  return parseReplay(readFileSync(path, "utf8"))
}

export function replayRows(rows: ReturnType<typeof recordSequence>) {
  return rows.map(({ message, walletId, ...row }) => row)
}

async function deploy(project: string, work: string, save: boolean, testName?: string, witnesses?: string) {
  let selected: ReturnType<typeof recordSequence> | undefined
  const compiled = await compile(project, work, source => {
    if (testName !== undefined) selected = recordSequence(project, dirname(source), work, testName)
  }, witnesses !== undefined)
  const { pins, artifacts, name, operations, sizes, params } = compiled
  if (save && ![name, ...operations.map(op => op.entry.name)].every(part => /^[A-Za-z_][A-Za-z0-9_]*$/.test(part)))
    throw Error("expected a simple project contract name")
  const checkedPort = witnesses ? undefined : await preflight(work, pins)
  execFileSync(runnerPath, ["check-replay", artifacts], { stdio: "inherit" })
  const rows = selected ?? recordSequence(project, dirname(compiled.source), work)
  const calls = rows.filter(row => !("deployed" in row))
  const names = witnesses ? answerWitnesses(calls, operations, witnesses) : []
  const sequence = sequenceConfig(calls, name)
  const inputRows = JSON.stringify(replayRows(rows))
  if (names.length) {
    const replay = spawnSync(runnerPath, ["replay", artifacts], { input: inputRows, stdio: ["pipe", "ignore", "ignore"] })
    if (replay.status !== 0)
      throw Error("Wallet answers for " + names.join(", ") + " do not match the compiled test sequence.")
  } else execFileSync(runnerPath, ["replay", artifacts], { input: inputRows, stdio: ["pipe", "inherit", "inherit"] })
  const port = checkedPort ?? await preflight(work, pins)
  const privateConfig = names.length ? "-" : write(join(work, "call.json"), sequence)
  const bundles = assemble(work, compiled)
  const [first, ...additionalBundles] = bundles
  const text = await disposable(pins, port, endpoint => {
    const config = write(join(work, "host.json"), { endpoint,
      policy: { networkId: "undeployed", ...pins.policy, profile, maxDust: JSON.rawJSON("10000000000000000000000") },
      ...first, additionalBundles, sequence: true, privateConfig, parameterCache: params,
      parameterSource: "http://127.0.0.1:1/", journalDirectory: join(work, "journal"),
      seed: { kind: "publicDevelopmentGenesis" }, approve: true, waitSeconds: 120 })
    const options = { encoding: "utf8" as const, timeout: 600000 }
    let lines: string
    if (names.length) {
      const result = spawnSync(client, [config], { ...options, input: JSON.stringify(sequence), stdio: ["pipe", "pipe", "ignore"] })
      if (result.status !== 0) throw Error("Localnet failed during the wallet sequence.")
      lines = result.stdout
    } else lines = execFileSync(client, [config], options)
    return summary(lines.trim().split("\n").map(line => JSON.parse(line)), calls, sizes)
  })
  process.stdout.write(text)
  if (save) {
    const keys = join(project, "keys")
    mkdirSync(keys)
    for (const [i, { label }] of operations.entries())
      copyFileSync(join(bundles[i].bundle, "keys/entrypoint.verifier"), join(keys, label + ".verifier"), constants.COPYFILE_EXCL)
    writeFileSync(join(project, "localnet.txt"), text, { flag: "wx" })
  }
}

export async function localnet(path: string, args: string[]) {
  const usage = "Usage: noctium localnet <project> [--witnesses FILE] [--test NAME | --save-evidence]\nDeploy a named typed test or the last test by default on a disposable Docker node. Use a trusted JavaScript module with named wallet callbacks. Disposable deployments always use locked authority."
  if (["--help", "-h"].includes(path)) return console.log(usage)
  let witnesses: string | undefined
  let testName: string | undefined
  let save = false
  if (!path) throw Error(usage)
  for (let i = 0; i < args.length; i++) {
    const option = args[i]
    if (option === "--save-evidence" && !save && testName === undefined) save = true
    else if (option === "--test" && !save && testName === undefined && i + 1 < args.length) testName = args[++i]
    else if (option === "--witnesses" && !witnesses && args[i + 1] && !args[i + 1].startsWith("--"))
      witnesses = resolve(args[++i])
    else throw Error(usage)
  }
  const project = resolve(path)
  if (save && ["keys", "localnet.txt"].some(name => existsSync(join(project, name))))
    throw Error("saving evidence requires a fresh keys directory and localnet.txt")
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "localnet-"))
  try { await deploy(project, work, save, testName, witnesses) }
  finally { rmSync(work, { recursive: true, force: true }) }
}
