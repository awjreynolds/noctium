import assert from "node:assert/strict"
import test from "node:test"
import { createHash } from "node:crypto"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import { projectHost } from "../scripts/project-app.mjs"

const original = readFileSync(new URL("../examples/CheckIn/Contract.lean", import.meta.url), "utf8")
const generated = readFileSync(new URL("../build/experiments/check-in/app.mjs", import.meta.url), "utf8")
const digest = text => createHash("sha256").update(text).digest("hex")
const documented = "-- One visitor for each desk.\n" + original
const address = "a".repeat(64)
const transaction = "b".repeat(64)
const LOCKED = "Locked deployment differs from source. Use deploy --new to archive and redeploy."

async function desk(equal, use) {
  const folder = mkdtempSync(join(process.cwd(), "build/experiments/documented-"))
  const deployed = { source: digest(original), equalSource: null, visitor: "0" }
  const seen = { builds: 0, approvals: 0 }
  const edit = text => writeFileSync(join(folder, "Contract.lean"), text)
  const compare = async build => {
    const present = digest(readFileSync(join(folder, "Contract.lean")))
    if ([deployed.source, deployed.equalSource].includes(present)) return true
    if (!(await build()).includes(present) || !equal.map(digest).includes(present)) return false
    deployed.equalSource = present
    return true
  }
  const view = () => ({ address, source: deployed.source, equalSource: deployed.equalSource,
    otherCompiler: deployed.otherCompiler ?? null, managed: true,
    latestTransaction: transaction, state: { visitor: deployed.visitor } })
  const session = {
    async read({ build }) { await compare(build); return view() },
    async call(_, { build, approve }) {
      if (deployed.otherCompiler) throw Error(deployed.otherCompiler)
      if (!await compare(build)) throw Error(LOCKED)
      if (await approve({ address, transaction, source: deployed.source, equalSource: deployed.equalSource }) !== true)
        throw Error("Dispatch refused.")
      deployed.visitor = "42"
      return view()
    }
  }
  const bundles = async project => {
    seen.builds++
    return [digest(readFileSync(join(project, "Contract.lean")))]
  }
  const host = projectHost(folder, () => { seen.approvals++; return true }, session, bundles)
  const app = async text => {
    const file = join(folder, digest(text) + ".mjs")
    assert.equal(generated.split(digest(original)).length, 2)
    writeFileSync(file, generated.replace(digest(original), digest(text)))
    const { checkIn } = await import(pathToFileURL(file).href)
    return action => checkIn(host, action, address)
  }
  try { edit(original); await use({ app, edit, seen, deployed }) }
  finally { rmSync(folder, { recursive: true, force: true }) }
}

test("an app from before a comment reads without a build and calls after one", () =>
  desk([documented], async ({ app, edit, seen }) => {
    const before = await app(original)
    edit(documented)
    assert.equal((await before("read")).state.visitor, 0n)
    assert.equal(seen.builds, 0)
    assert.equal((await before("arrive")).state.visitor, 42n)
    assert.deepEqual(seen, { builds: 1, approvals: 1 })
  }))

test("an app from after a comment reads and calls the old deployment with one build", () =>
  desk([documented], async ({ app, edit, seen }) => {
    edit(documented)
    const after = await app(documented)
    assert.equal((await after("read")).state.visitor, 0n)
    assert.equal((await after("arrive")).state.visitor, 42n)
    assert.equal((await after("read")).state.visitor, 42n)
    assert.deepEqual(seen, { builds: 1, approvals: 1 })
    const other = await app("another text")
    for (const action of ["read", "arrive"]) await assert.rejects(other(action), /Restore Contract.lean/)
    assert.equal(seen.approvals, 1)
  }))

for (const [name, from, to] of [["message", '"', '"Another: '], ["condition", "visitor := number", "visitor := 43"]])
  test("a changed " + name + " refuses both apps before approval", () =>
    desk([documented], async ({ app, edit, seen }) => {
      const changed = original.replace(from, to)
      assert.notEqual(changed, original)
      edit(changed)
      const after = await app(changed)
      for (const action of ["read", "arrive"]) await assert.rejects(after(action), /Restore Contract.lean/)
      await assert.rejects((await app(original))("arrive"), /Restore Contract.lean/)
      assert.equal(seen.approvals, 0)
    }))

test("an upgrade in between refuses both apps of the earlier contract", () =>
  desk([documented], async ({ app, edit, seen, deployed }) => {
    const apps = [await app(original), await app(documented)]
    edit(documented)
    await apps[1]("read")
    Object.assign(deployed, { source: digest("upgraded"), equalSource: null })
    for (const text of ["upgraded", original]) {
      edit(text)
      for (const run of apps)
        for (const action of ["read", "arrive"]) await assert.rejects(run(action), /Restore Contract.lean/)
    }
    assert.equal(seen.approvals, 0)
  }))

test("an app from after a comment names another compiler before approval", () =>
  desk([documented], async ({ app, edit, seen, deployed }) => {
    deployed.otherCompiler = "The deployed contract comes from another compiler. Use the recorded compiler."
    edit(documented)
    const after = await app(documented)
    for (const action of ["read", "arrive"]) await assert.rejects(after(action), /comes from another compiler.*Run read/)
    assert.equal(seen.approvals, 0)
  }))

test("a quote for another text is refused before approval", () =>
  desk([documented, documented + "-- More.\n"], async ({ app, edit, seen }) => {
    edit(documented)
    const after = await app(documented)
    assert.equal((await after("read")).state.visitor, 0n)
    edit(documented + "-- More.\n")
    await assert.rejects(after("arrive"), /Restore Contract.lean/)
    assert.equal(seen.approvals, 0)
  }))
