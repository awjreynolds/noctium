import { execFileSync } from "node:child_process"
import { constants, copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { delimiter, dirname, join, resolve } from "node:path"
import { lean, library, runnerPath, scratch } from "./project-host.ts"
import { assemble, client, compile, profile, write } from "./project-build.ts"
import { disposable, preflight } from "./project-node.mjs"
import { parseReplay, sequenceConfig, summary } from "./project-receipts.mjs"

function sequence(project: string, snapshot: string, work: string, artifacts: string, label: string) {
  const path = join(work, "calls.json")
  const env = { ...process.env, LEAN_PATH: work + delimiter + library() }
  execFileSync(lean, ["--root=" + snapshot, "-o", join(work, "Contract.olean"), join(snapshot, "Contract.lean")],
    { env, stdio: "inherit" })
  const tests = join(project, "Tests.lean")
  const input = readFileSync(tests, "utf8") + `
#eval do
  let some test := tests.getLast? | throw (IO.userError "expected a localnet test")
  let (_, rows) ← IO.ofExcept (test.check.run #[])
  IO.println ("Localnet test " ++ test.name)
  IO.FS.writeFile ${JSON.stringify(path)} (Lean.Json.arr (rows.map Noctium.Testing.Record.localnetJson)).compress
`
  execFileSync(lean, ["-D", "Elab.async=false", "--stdin", tests], { input, env, stdio: ["pipe", "inherit", "inherit"] })
  const rows = parseReplay(readFileSync(path, "utf8"))
  const calls = rows.filter(row => !("deployed" in row))
  const config = sequenceConfig(calls, label)
  const inputRows = JSON.stringify(rows.map(({ message, ...row }) => row))
  execFileSync(runnerPath, ["replay", artifacts], { input: inputRows, stdio: ["pipe", "inherit", "inherit"] })
  return { calls, config }
}

async function deploy(project: string, work: string, save: boolean) {
  const compiled = await compile(project, work)
  const { pins, artifacts, name, operations, sizes, params } = compiled
  if (save && ![name, ...operations.map(op => op.entry.name)].every(part => /^[A-Za-z_][A-Za-z0-9_]*$/.test(part)))
    throw Error("expected a simple project contract name")
  const port = await preflight(work, pins)
  execFileSync(runnerPath, ["check-replay", artifacts], { stdio: "inherit" })
  const { calls, config } = sequence(project, dirname(compiled.source), work, artifacts, name)
  const privateConfig = write(join(work, "call.json"), config)
  const bundles = assemble(work, compiled)
  const [first, ...additionalBundles] = bundles
  const text = await disposable(pins, port, endpoint => {
    const config = write(join(work, "host.json"), { endpoint,
      policy: { networkId: "undeployed", ...pins.policy, profile, maxDust: JSON.rawJSON("10000000000000000000000") },
      ...first, additionalBundles, sequence: true, privateConfig, parameterCache: params,
      parameterSource: "http://127.0.0.1:1/", journalDirectory: join(work, "journal"),
      seed: { kind: "publicDevelopmentGenesis" }, approve: true, waitSeconds: 120 })
    const lines = execFileSync(client, [config],
      { encoding: "utf8", timeout: 600000 }).trim()
    return summary(lines.split("\n").map(line => JSON.parse(line)), calls, sizes)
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
  const usage = "Usage: noctium localnet <project> [--save-evidence]\nDeploy the last typed test on a disposable Docker node. Disposable deployments always use locked authority."
  if (["--help", "-h"].includes(path)) return console.log(usage)
  if (!path || args.length > 1 || (args.length && args[0] !== "--save-evidence")) throw Error(usage)
  const project = resolve(path)
  if (args.length && ["keys", "localnet.txt"].some(name => existsSync(join(project, name))))
    throw Error("saving evidence requires a fresh keys directory and localnet.txt")
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "localnet-"))
  try { await deploy(project, work, !!args.length) }
  finally { rmSync(work, { recursive: true, force: true }) }
}
