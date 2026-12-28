import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { prepare } from "../scripts/project-parameters.ts"

mkdirSync("build/experiments", { recursive: true })
const work = mkdtempSync("build/experiments/installed-")
const destination = join(work, "cache")
const name = "dust/11/spend.verifier"
const file = join(destination, name)
const url = "https://srs.midnight.network/" + name
const pins = { [name]: { size: 4, sha256: createHash("sha256").update("good").digest("hex"), url } }
const original = globalThis.fetch
let requests = 0
let response = new Response(null, { status: 302, headers: { location: url } })
globalThis.fetch = async (input, init) => {
  assert.equal(input, url)
  assert.equal(init.redirect, "manual")
  requests++
  return response
}
try {
  const run = (offline = false, source?: string) => prepare(pins, destination, offline, source)
  await assert.rejects(run(true), /offline, missing dust\/11\/spend.verifier/)
  await assert.rejects(run(true, work), /missing regular parameter file/)
  assert.equal(requests, 0)
  await assert.rejects(run(), /received 302/)
  for (const [body, error] of [["", /wrong length, expected/], ["bad", /wrong length/], ["wrong", /exceeds/], ["evil", /digest mismatch/]] as const) {
    response = new Response(body)
    await assert.rejects(run(), error)
    assert.deepEqual(readdirSync(join(destination, "dust/11")), [])
  }
  response = new Response("good")
  await run()
  assert.equal(readFileSync(file, "utf8"), "good")
  await run()
  await run(true)
  assert.equal(requests, 6)
  writeFileSync(file, "evil")
  await assert.rejects(run(), /digest mismatch/)
  mkdirSync(join(work, "dust/11"), { recursive: true })
  for (const [body, error] of [["bad", /wrong length/], ["evil", /digest mismatch/]] as const) {
    writeFileSync(join(work, name), body)
    await assert.rejects(run(true, work), error)
    assert.equal(readFileSync(file, "utf8"), "evil")
  }
  writeFileSync(join(work, name), "good")
  await run(true, work)
  await run(true)
  assert.equal(requests, 6)
  assert.equal(existsSync(file), true)
  console.log("PASS redirects, length, hash, temporary cleanup, offline import and cache recheck")
} finally {
  globalThis.fetch = original
  rmSync(work, { recursive: true, force: true })
}
