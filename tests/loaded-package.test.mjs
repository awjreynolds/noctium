import assert from "node:assert/strict"
import {execFileSync} from "node:child_process"
import {createHash} from "node:crypto"
import {copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs"
import {tmpdir} from "node:os"
import {join} from "node:path"
import {test} from "node:test"

test("the Node trace includes successful addon loads and only imported SDK modules", t => {
  const work = mkdtempSync(join(tmpdir(), "package-loads-"))
  t.after(() => rmSync(work, {recursive: true}))
  const sdk = join(work, "node_modules/@noctium/sdk")
  mkdirSync(sdk, {recursive: true})
  copyFileSync(new URL("../scripts/localnet/loaded-package.mjs", import.meta.url), join(work, "trace.mjs"))
  writeFileSync(join(sdk, "used.mjs"), "export const n = 1")
  writeFileSync(join(sdk, "unused.mjs"), "export const n = 2")
  writeFileSync(join(sdk, "test.node"), "addon")
  const log = join(work, "loads.jsonl")
  execFileSync(process.execPath, ["--input-type=module", "--eval", `
    import assert from "node:assert/strict"
    import {resolve} from "node:path"
    process.dlopen = (_, path) => { if (path.endsWith("failed.node")) throw Error("failed") }
    await import("./trace.mjs")
    await import("./node_modules/@noctium/sdk/used.mjs")
    assert.throws(() => process.dlopen({}, resolve("node_modules/@noctium/sdk/failed.node")), /^Error: failed$/)
    process.dlopen({}, resolve("node_modules/@noctium/sdk/test.node"))
  `], {cwd: work, env: {...process.env, NOCTIUM_LOAD_LOG: log}})
  const sha = text => createHash("sha256").update(text).digest("hex")
  assert.deepEqual(readFileSync(log, "utf8").trim().split("\n").map(line => JSON.parse(line)),
    [["used.mjs", sha("export const n = 1")], ["test.node", sha("addon")]])
})
