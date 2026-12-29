import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { copyFileSync, appendFileSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { setTimeout as delay } from "node:timers/promises"
import { run } from "../examples/CheckIn/run.mjs"
import { projectHost } from "../scripts/project-app.mjs"
import { scratch } from "../scripts/project-host.ts"
import { docker } from "../scripts/project-node.mjs"

function forwarded() {
  return docker("logs", "noctium-local-relay").split("\n").filter(Boolean)
    .map(row => JSON.parse(row).forwarded).filter(Boolean)
}

function nativeChildren() {
  return execFileSync("ps", ["-Ao", "pid=,ppid=,comm="], { encoding: "utf8" }).split("\n")
    .map(row => row.trim().split(/\s+/)).filter(([, parent, name]) =>
      Number(parent) === process.pid && name?.endsWith("/native_client")).map(([pid]) => Number(pid))
}

async function interrupt(count, pid) {
  for (let i = 0; i < 600; ++i) {
    if (forwarded().length > count) {
      assert.deepEqual(nativeChildren(), [pid])
      process.kill(pid, "SIGKILL")
      return
    }
    await delay(100)
  }
  throw Error("No forwarded call within one minute.")
}

async function exercise(platform, fault) {
  const project = mkdtempSync(join(scratch, "visitor-"))
  const source = join(project, "Contract.lean")
  copyFileSync(new URL("../examples/CheckIn/Contract.lean", import.meta.url), source)
  let phase = "deploy"
  let watcher
  const start = forwarded().length
  const host = projectHost(project, quote => {
    assert.equal(quote.account, "dev-genesis")
    assert.equal(quote.authority.committee.length, 0)
    assert.ok(BigInt(quote.dust) <= BigInt(quote.cap))
    if (phase === "before") return false
    if (phase === "sent") {
      const children = nativeChildren()
      assert.equal(children.length, 1)
      watcher = interrupt(start + 1, children[0])
      watcher.catch(() => {})
    }
    return true
  })
  const { address, visitor } = await run(platform, host, "deploy")
  assert.equal(visitor, "0")
  assert.equal(forwarded().length, start + 1)
  const arrive = transport => run(platform, transport, "arrive", address)
  await assert.rejects(run(platform, host, "arrive", "0".repeat(64)), /Wrong contract address/)
  const original = readFileSync(source)
  appendFileSync(source, "\n")
  try { await assert.rejects(arrive(host), /differs from source/) }
  finally { writeFileSync(source, original) }
  phase = "before"
  await assert.rejects(arrive(host), /Dispatch refused.*No matching change/)
  assert.equal(forwarded().length, start + 1)
  console.log(platform, "wrong address, changed source, declined before send: zero calls")
  phase = fault
  let calls = 0
  const transport = async request => {
    if (request.action === "call") assert.equal(++calls, 1)
    const view = await host(request)
    if (request.action === "call" && fault === "included") {
      assert.equal(view.state.visitor, "42")
      throw Error("Reply lost after inclusion.")
    }
    return view
  }
  let result
  try { result = await arrive(transport) }
  catch (error) {
    if (!/Unsettled attempt/.test(error.message)) throw error
    for (let i = 0; i < 12 && !result; ++i) {
      await delay(5000)
      try { result = await run(platform, host, "read", address) }
      catch (next) { if (!/Unsettled attempt/.test(next.message)) throw next }
    }
  }
  if (fault === "sent") {
    assert.ok(watcher)
    await watcher
  }
  assert.deepEqual(result, { address, visitor: "42" })
  assert.deepEqual(await arrive(transport), result)
  assert.deepEqual(await run(platform === "node" ? "chrome" : "node", host, "read", address), result)
  assert.equal(calls, 1)
  const trace = forwarded().slice(start)
  assert.equal(trace.length, 2)
  assert.equal(new Set(trace).size, 2)
  console.log(platform, fault, "visitor 42, one deployment and one forwarded call", project, address)
}

await exercise("node", "sent")
await exercise("chrome", "included")
