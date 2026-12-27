import { createHash } from "node:crypto"
import { execFileSync } from "node:child_process"
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { basename, delimiter, dirname, join, relative, resolve, sep } from "node:path"

import { finalizedRows } from "./project-receipts.mjs"
import { authority, cli, declaration, lean as leanCmd, library, release, releaseDigest, root, runnerPath, scratch, scripts } from "./project-host.ts"
const missing = "missing"
const summary = "Verification report. Recomputed local source, front executable and artifact hashes, theorem dependencies and available tests. This is not an audit or approval. Source proofs cover neither emitted circuits nor ledger execution."
const warning = "Imported Lean packages run during compilation and can change the contract or tests."
const digest = (file: string) => createHash("sha256").update(readFileSync(file)).digest("hex")
function fail(message: string): never { throw new Error(message) }

function read(file: string) {
  const text = readFileSync(file, "utf8")
  const data = JSON.parse(text, (_: string, value: unknown, context?: { source: string }) => {
    if (typeof value === "number" && (!Number.isSafeInteger(value) || !/^-?\d+$/.test(context?.source ?? "")))
      fail("expected an exact integer in " + file)
    return value
  })
  const objects: Set<string>[] = []
  for (const [token] of text.matchAll(/"(?:[^"\\]|\\.)*"\s*:?|[{}]/g)) {
    if (token === "{") objects.push(new Set())
    else if (token === "}") objects.pop()
    else if (token.endsWith(":")) {
      const key = JSON.parse(token.slice(0, -1))
      const keys = objects.at(-1)!
      if (keys.has(key)) fail("duplicate field " + key)
      keys.add(key)
    }
  }
  return data
}

function brief(project: string) {
  const data = read(join(project, "Brief.json"))
  for (const key of Object.keys(read(join(root, release ? "template/Brief.json" : "scripts/Brief.json")))) {
    if (typeof data?.[key] !== "string" || !data[key].trim()) fail("unfilled Brief.json field " + key)
  }
  return data
}

function receipt(file: string) {
  if (!existsSync(file)) return missing
  return { sha256: digest(file), ...finalizedRows(readFileSync(file, "utf8")) }
}

const run = (cmd: string, args: string[], env = process.env, input?: string) =>
  execFileSync(cmd, args, { env, input, encoding: "utf8", stdio: "pipe", maxBuffer: 64 << 20 }).trim()

function checkCompiler(imports: Set<string>) {
  if (release) return
  const targets = [...imports].filter(name => name.startsWith("Noctium."))
  try {
    run("lake", ["build", "--no-build", "--rehash", "Noctium", "noctium", ...targets])
  } catch {
    fail("missing or stale compiler modules, rebuild Noctium, noctium and imported Lean modules")
  }
}

function inspect(project: string, work: string) {
  const artifacts = join(work, "compiled")
  const results = join(work, "results.json")
  const deps = JSON.parse(run(leanCmd, ["--run", join(scripts, "ProjectImports.lean"), project]))
  if (!Object.hasOwn(deps, "Contract")) fail("missing source Contract.lean")
  if (Object.keys(deps).some(name => name === "Noctium" || name.startsWith("Noctium.")))
    fail("project shadows a Noctium module")
  const runner = join(work, "noctium-replay")
  if (Object.hasOwn(deps, "Tests")) copyFileSync(runnerPath, runner)
  const replayRunnerSha256 = existsSync(runner) ? digest(runner) : missing
  const search = library()
  const env = { ...process.env, LEAN_PATH: work + delimiter + search, NOCTIUM_USE_LEAN_PATH: "1" }
  run(leanCmd, ["--root=" + scripts, "-o", join(work, "ProjectAxioms.olean"), join(scripts, "ProjectAxioms.lean")], env)
  const source: Record<string, string> = Object.create(null)
  const axioms: Record<string, string[]> = Object.create(null)
  const entries = new Map()
  const registered = new Map<string, Set<string>>()
  const imports = new Set<string>()
  const visiting = new Set<string>()
  function build(name: string) {
    const local = name.replaceAll(".", sep)
    const file = local + ".lean"
    if (!Object.hasOwn(deps, name) || Object.hasOwn(source, file)) return
    if (visiting.has(name)) fail("import cycle at " + name)
    visiting.add(name)
    for (const dep of deps[name]) build(dep)
    const path = join(project, file)
    source[file] = digest(path)
    const output = join(work, local + ".json")
    mkdirSync(dirname(output), { recursive: true })
    if (name === "Contract") run(cli, ["compile", path, "--output", artifacts], env)
    const quote = JSON.stringify
    let code = "import Noctium.Compiler import ProjectAxioms " + readFileSync(path, "utf8") +
      "\nrun_cmd Noctium.writeProjectAxioms " + quote(output) + "\n"
    if (name === "Tests") code += `
#eval do
  try
    Noctium.Testing.run tests ${quote(artifacts)} ${quote(runner)} (some ${quote(results)})
  catch e =>
    unless ← System.FilePath.pathExists ${quote(results)} do throw e
`
    const args = ["--root=" + project, "-D", "Elab.async=false", "--stdin", path]
    if (name !== "Tests") args.push("-o", join(work, local + ".olean"))
    run(leanCmd, args, env, code)
    const data = read(output)
    for (const row of data.axioms) axioms[name + "." + row.theorem] = row.axioms.sort()
    for (const mod of data.imports) imports.add(mod)
    for (const { operation, functional, proof, policy } of data.registered) {
      if (!registered.has(operation)) registered.set(operation, new Set())
      if (functional) registered.get(operation)!.add(proof + " for " + policy)
    }
    if (name === "Contract") for (const { name, ...row } of data.operations) {
      if (entries.has(name)) fail("duplicate operation " + name)
      entries.set(name, row)
    }
  }
  build("Contract")
  for (const name of Object.keys(deps).sort()) if (name !== "Tests") build(name)
  build("Tests")
  checkCompiler(imports)
  const result = Object.hasOwn(deps, "Tests") ? read(results) : undefined
  const { compiled, changedValues: checked = {}, ...tests } = result ?? {}
  const suite = result ? tests : missing
  const metadata = read(join(artifacts, "noctium.json"))
  const operations: Record<string, { sourceRules: string[], verifierKeySha256: string, compiled: { accepted: number, refused: number } }> = Object.create(null)
  for (const contract of metadata.contracts) for (const entry of contract.entrypoints) {
    const name = contract.name + "." + entry.name
    if (!entries.has(name)) fail("unknown or repeated operation " + name)
    const key = join(project, "keys", name + ".verifier")
    const counts = result ? compiled[name] : { accepted: 0, refused: 0 }
    if (!counts) fail("missing replay counts for " + name)
    const row = { ...entries.get(name), compiled: counts, theoremRegistered: registered.has(name),
      sourceRules: [...(registered.get(name) ?? [])].sort(),
      verifierKeySha256: existsSync(key) ? digest(key) : missing }
    for (const kind of ["Plan", "Circuit"]) {
      const file = entry["native" + kind + "File"]
      if (basename(file) !== file) fail(name + " invalid filename")
      const actual = digest(join(artifacts, file))
      if (actual !== entry["native" + kind + "Sha256"]) fail(name + " " + kind + " digest")
      row[kind.toLowerCase() + "Sha256"] = actual
    }
    operations[name] = row
    entries.delete(name)
  }
  if (entries.size) fail("unlisted operation " + entries.keys().next().value)
  if (replayRunnerSha256 !== missing && digest(runner) !== replayRunnerSha256) fail("replay runner changed")
  const notChecked = Object.keys(operations).filter(name => !Object.hasOwn(checked, name))
  for (const name of Object.keys(checked)) {
    const sample = checked[name]
    const accepted = operations[name]?.compiled.accepted
    if (suite.replay !== "pass" || !accepted || !Number.isSafeInteger(sample.calls) ||
      sample.calls < 1 || sample.calls > Math.min(4, accepted) || !Number.isSafeInteger(sample.tried) ||
      !Number.isSafeInteger(sample.refused) || sample.tried < 1 || sample.refused < 0 || sample.refused > sample.tried)
      fail("invalid changed-value counts for " + name)
  }
  if (suite.replay === "pass" && notChecked.some(name => operations[name].compiled.accepted))
    fail("missing changed-value checks for accepted operation")
  const changedValues = { checked, notChecked }
  return { source, replayRunnerSha256, packages: packages(imports, deps, search), frontExecutableSha256: digest(cli),
    target: metadata.targetProfile, operations: Object.keys(operations).length ? operations : missing,
    suite, changedValues, theoremAxioms: Object.keys(axioms).length ? axioms : missing }
}

type Dependency = { name: string, type: string, rev?: string, dir: string, subDir?: string }

function packages(imports: Set<string>, local: object, search: string) {
  if (release) {
    const files: Record<string, string> = Object.create(null)
    for (const mod of [...imports].sort()) {
      if (mod === "ProjectAxioms" || Object.hasOwn(local, mod)) continue
      const path = mod.replaceAll(".", sep) + ".olean"
      const file = [search, join(root, "toolchain/lib/lean")].map(dir => join(dir, path)).find(existsSync)
      if (!file) fail("unlisted package for " + mod)
      files[relative(root, file)] = digest(file)
    }
    return { noctium: { releaseSha256: releaseDigest, files } }
  }
  const manifest = read("lake-manifest.json")
  const lean = run(leanCmd, ["--print-prefix"])
  const roots = [
    { name: manifest.name, dir: resolve("."), revision: run("git", ["rev-parse", "HEAD"]) },
    ...manifest.packages.map((p: Dependency) => ({ name: p.name, revision: p.rev,
      dir: resolve(p.type === "path" ? p.dir : join(manifest.packagesDir, p.name, p.subDir ?? "")) })),
    { name: "lean", dir: lean, revision: run(leanCmd, ["--githash"]) }
  ]
  const paths = [...search.split(delimiter), join(lean, "lib/lean")].map(p => resolve(p))
  const sources = run("lake", ["env", "printenv", "LEAN_SRC_PATH"]).split(delimiter)
  const groups = new Map<string, { revision: string, files: Record<string, string> }>()
  for (const mod of [...imports].sort()) {
    if (mod === "ProjectAxioms" || Object.hasOwn(local, mod)) continue
    const stem = mod.replaceAll(".", sep)
    const lib = paths.find(p => existsSync(join(p, stem + ".olean")))
    const pkg = roots.find(p => lib === join(p.dir, p.dir === lean ? "lib/lean" : ".lake/build/lib/lean"))
    if (!pkg) fail("unlisted package for " + mod)
    if (!groups.has(pkg.name)) {
      const revision = pkg.dir === lean ? pkg.revision : run("git", ["-C", pkg.dir, "rev-parse", "HEAD"])
      if (!/^[a-f0-9]{40}$/.test(revision) || (pkg.revision && pkg.revision !== revision))
        fail("unresolved revision for " + pkg.name)
      groups.set(pkg.name, { revision, files: Object.create(null) })
    }
    const file = [pkg.dir, ...sources, join(lean, "src/lean")].map(dir => resolve(dir, stem + ".lean"))
      .find(path => path.startsWith(pkg.dir + sep) && existsSync(path))
    if (!file) fail("missing imported source " + mod)
    groups.get(pkg.name)!.files[relative(pkg.dir, file)] = digest(file)
  }
  const workspace = groups.get(manifest.name)
  if (!workspace) fail("missing compiler package")
  for (const file of ["scripts/ProjectAxioms.lean", "scripts/ProjectImports.lean", "scripts/project-report.ts", "scripts/project-host.ts", "scripts/project-receipts.mjs"])
    workspace.files[file] = digest(file)
  return Object.fromEntries([...groups].map(([name, { revision, files }]) => [name, {
    revision, sourcesSha256: createHash("sha256").update(JSON.stringify(files)).digest("hex"),
    ...(name === manifest.name ? { files } : {})
  }]))
}

function difference(a: unknown, b: unknown, path = "report"): string | undefined {
  if (Object.is(a, b)) return
  if (!a || !b || typeof a !== "object" || typeof b !== "object" ||
      Array.isArray(a) !== Array.isArray(b) || (Array.isArray(a) && Array.isArray(b) && a.length !== b.length)) return path
  for (const key of new Set([...Object.keys(a), ...Object.keys(b)])) {
    const child = path + (Array.isArray(a) ? "[" + key + "]" : "." + key)
    if (!Object.hasOwn(a, key) || !Object.hasOwn(b, key)) return child
    const mismatch = difference(Reflect.get(a, key), Reflect.get(b, key), child)
    if (mismatch) return mismatch
  }
}

function main([project, action, file, ...rest]: string[]) {
  const usage = "Usage: noctium report <project> (--output <new-file> | --check <file>)"
  if (project === "--help" || project === "-h") return console.log(usage)
  if (!project || !file || !["--output", "--check"].includes(action) || rest.length) fail(usage)
  project = resolve(project)
  const contractBrief = brief(project)
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "report-"))
  try {
    const evidence = inspect(project, work)
    const maintenanceAuthority = declaration(project)
    const report = { summary, warning, schema: 2, maintenanceAuthority, contractBrief, ...evidence,
      localnetReceipt: receipt(join(project, "localnet.txt")) }
    console.log(summary)
    console.log(warning)
    console.log(maintenanceAuthority.choice, maintenanceAuthority.cost, maintenanceAuthority.status)
    for (const field of ["suite", "theoremAxioms", "localnetReceipt", "operations"] as const)
      if (report[field] === missing) console.log(field + ": missing")
    if (report.operations !== missing) for (const [name, row] of Object.entries(report.operations)) {
      console.log(name + " source rule proved: " + (row.sourceRules.join(", ") || "none registered"))
      console.log(name + " verifierKey: " + (row.verifierKeySha256 === missing ? missing : "derivation unchecked"))
      console.log(name + " compiled replay: " + row.compiled.accepted + " accepted, " + row.compiled.refused + " refused")
    }
    for (const name of report.changedValues.notChecked) console.log(name + " changed values: NOT CHECKED")
    for (const name of Object.keys(report.changedValues.checked)) {
      const sample = report.changedValues.checked[name]
      console.log(name + " changed values: " + sample.tried + " changes to " + sample.calls +
        " accepted calls, " + sample.refused + " refused by the circuit (sample only)")
    }
    console.log("frontExecutableSha256: executable bytes only, build provenance unchecked")
    let incomplete = false
    if (report.theoremAxioms !== missing) {
      console.log("theoremAxioms: imported metadata trusted, theorem scope unchecked")
      for (const [name, axioms] of Object.entries(report.theoremAxioms)) {
        if (axioms.length) console.log(name + " depends on " + axioms.join(", "))
        if (axioms.includes("sorryAx")) incomplete = true
      }
    }
    if (report.localnetReceipt !== missing)
      console.log("localnetReceipt: saved deployment and " + (1 + report.localnetReceipt.additionalCalls.length) +
        " call(s), finality and deployment identity unchecked")
    if (action === "--output") {
      const text = JSON.stringify(report, null, 2).replace(/^\{\n  /, "{ ")
      writeFileSync(file, text + "\n", { flag: "wx" })
    } else {
      const changed = difference(report, read(file))
      if (changed) fail("mismatch: " + changed)
      console.log("Verification report matches local evidence.")
    }
    if (incomplete) fail("incomplete theorem depends on sorryAx")
    if (report.suite !== missing && report.suite.replay !== "pass") fail("suite did not pass, replay: " + report.suite.replay)
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
}

try {
  const [command, project, ...args] = process.argv.slice(2)
  if (command === "authority") authority(project, args)
  else if (command === "localnet") {
    const { localnet } = await import("./project-localnet.ts")
    await localnet(project, args)
  } else if (command === "report") main([project, ...args])
  else fail("expected authority, localnet or report")
} catch (error) {
  console.error(error instanceof Error ? error.message : "report failed")
  process.exitCode = 1
}
