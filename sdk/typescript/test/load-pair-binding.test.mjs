import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { mkdir, mkdtemp, readdir, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test from "node:test"
import { loadPairBinding } from "./load-pair-binding.mjs"

test("generated pair clients use the reviewed install and refuse changed bytes", async t => {
  const fixture = await mkdtemp(join(tmpdir(), "pair-resolution-"))
  t.after(() => rm(fixture, { recursive: true, force: true }))
  await writeFile(join(fixture, "package.json"), '{"type":"module"}')
  const compiled = join(fixture, "compiled")
  for (const [root, value] of [[fixture, "reviewed"], [compiled, "nested"]]) {
    const dir = join(root, "node_modules/@noctium/sdk")
    await mkdir(dir, { recursive: true })
    await writeFile(join(dir, "package.json"), '{"type":"module","exports":"./index.js"}')
    await writeFile(join(dir, "index.js"), `export const name = "${value}"`)
  }
  const source = join(compiled, "claim.ts")
  const code = 'export { name } from "@noctium/sdk"'
  const digest = createHash("sha256").update(code).digest("hex")
  await writeFile(source, code)
  assert.equal((await loadPairBinding(fixture, source, digest)).name, "reviewed")
  await writeFile(source, code + "\n")
  await assert.rejects(loadPairBinding(fixture, source, digest), /unexpected generated pair client/)
  assert.deepEqual((await readdir(fixture)).filter(name => name.startsWith(".pair-bindings-")), [])
})
