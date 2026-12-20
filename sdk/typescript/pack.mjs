// Stage an explicit public file list. Never recurse into a checkout or fixture.
import { execFileSync } from "node:child_process"
import { chmodSync, copyFileSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import pkg from "./package.json" with {type: "json"}

const repo = fileURLToPath(new URL("../../", import.meta.url))
const destination = resolve(process.argv[2] ?? join(repo, "build/packages"))
mkdirSync(destination, {recursive: true})
const scratch = join(repo, "build/experiments")
mkdirSync(scratch, {recursive: true})
const work = mkdtempSync(join(scratch, "sdk-pack."))
const stage = join(work, "package")
const run = (command, ...args) => execFileSync(command, args, {cwd: repo, stdio: "inherit"})
function copy(source, target) {
  const out = join(stage, target)
  mkdirSync(dirname(out), {recursive: true})
  copyFileSync(join(repo, source), out)
}

try {
  run("npm", "test", "--prefix", "sdk/typescript")
  run("bash", "sdk/node/build.sh", join(stage, "node/noctium_node.node"))
  run("bash", "sdk/web/package.sh", join(stage, "web"))
  copy("LICENSE", "LICENSE")
  copy("sdk/typescript/README.md", "README.md")
  for (const module of ["index", "binding", "transaction", "transaction-host"])
    for (const extension of [".js", ".d.ts"])
      copy("sdk/typescript/dist/" + module + extension, "typescript/dist/" + module + extension)
  copy("sdk/node/index.mjs", "node/index.mjs")
  for (const host of ["node", "web"])
    for (const file of ["proof.mjs", "proof.d.mts", "proof-worker.mjs", "transaction.mjs"])
      copy("sdk/" + host + "/" + file, host + "/" + file)
  const adapter = host => ({types: "./" + host + "/proof.d.mts", default: "./" + host + "/proof.mjs"})
  const manifest = {
    name: pkg.name, version: pkg.version, private: true, type: "module", license: "MIT",
    os: [process.platform], cpu: [process.arch], engines: {node: ">=24"},
    exports: {
      ".": {types: "./typescript/dist/index.d.ts", default: "./typescript/dist/index.js"},
      "./transaction-host": {types: "./typescript/dist/transaction-host.d.ts", default: "./typescript/dist/transaction-host.js"},
      "./host": {browser: adapter("web"), node: adapter("node"), default: adapter("web")},
      "./proof-worker.mjs": "./web/proof-worker.mjs",
      "./noctium_witness.js": "./web/noctium_witness.js",
      "./noctium_witness_bg.wasm": "./web/noctium_witness_bg.wasm"
    }
  }
  writeFileSync(join(stage, "package.json"), JSON.stringify(manifest, null, 2) + "\n")
  // Inspect the explicit staging tree only. Never put a local path in an error.
  const roots = [repo, process.env.HOME, process.env.CARGO_HOME, process.env.NOCTIUM_CHECKOUT]
    .filter(path => path && path.length > 1).map(path => join(path, "/"))
  for (const entry of readdirSync(stage, {recursive: true, withFileTypes: true})) {
    if (entry.isDirectory()) continue
    if (!entry.isFile()) throw Error("unexpected SDK package entry")
    // npm includes permissions in tar headers. Normalize only the private staging
    // copies, including compiler outputs reused from a differently masked build.
    const file = join(entry.parentPath, entry.name)
    chmodSync(file, file === join(stage, "node/noctium_node.node") ? 0o755 : 0o644)
    const bytes = readFileSync(file)
    if (roots.some(path => bytes.includes(path))) throw Error("local path in SDK file " + entry.name)
  }
  run("npm", "pack", stage, "--ignore-scripts", "--cache", join(work, "cache"), "--pack-destination", destination)
} finally {
  rmSync(work, {recursive: true, force: true})
}
