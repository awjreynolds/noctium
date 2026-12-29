import { spawn } from "node:child_process"
import { once } from "node:events"
import { mkdtempSync, rmSync } from "node:fs"
import { join } from "node:path"
import { tmpdir } from "node:os"

export async function inChrome(source, host, action, address) {
  const profile = mkdtempSync(join(tmpdir(), "check-in-"))
  const child = spawn(process.env.CHROME ?? "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome", [
    "--headless", "--use-mock-keychain", "--password-store=basic", "--no-first-run",
    "--disable-extensions", "--disable-background-networking", "--disable-component-update",
    "--disable-sync", "--no-default-browser-check", "--remote-debugging-pipe",
    "--user-data-dir=" + profile, "about:blank"
  ], { stdio: ["ignore", "ignore", "ignore", "pipe", "pipe"] })
  let id = 0
  let sessionId
  let buffer = ""
  const waiting = new Map()
  const exit = once(child, "close")
  function send(method, params = {}) {
    return new Promise((resolve, reject) => {
      waiting.set(++id, { resolve, reject })
      child.stdio[3].write(JSON.stringify({ id, sessionId, method, params }) + "\0")
    })
  }
  function stop(error) {
    for (const pending of waiting.values()) pending.reject(error)
    waiting.clear()
  }
  child.on("close", () => stop(Error("Chrome closed. Read the original deployment.")))
  child.stdio[3].on("error", stop)
  async function reply(payload) {
    let result
    try { result = { view: await host(JSON.parse(payload)) } }
    catch (error) { result = { error: error.message } }
    await send("Runtime.evaluate", { expression: "finish(" + JSON.stringify(result) + ")" })
  }
  child.stdio[4].setEncoding("utf8").on("data", chunk => {
    const rows = (buffer + chunk).split("\0")
    buffer = rows.pop()
    for (const row of rows) {
      const message = JSON.parse(row)
      if (message.sessionId === sessionId && message.method === "Runtime.bindingCalled" && message.params.name === "project")
        reply(message.params.payload).catch(stop)
      const pending = waiting.get(message.id)
      if (message.error) pending?.reject(Error(message.error.message))
      else pending?.resolve(message.result)
      waiting.delete(message.id)
    }
  })
  try {
    await once(child, "spawn")
    const { targetId } = await send("Target.createTarget", { url: "about:blank" })
    sessionId = (await send("Target.attachToTarget", { targetId, flatten: true })).sessionId
    await send("Runtime.enable")
    await send("Runtime.addBinding", { name: "project" })
    const module = "data:text/javascript;base64," + Buffer.from(source).toString("base64")
    const expression = `(async () => {
      const { checkIn } = await import(${JSON.stringify(module)})
      const host = request => new Promise((resolve, reject) => {
        globalThis.finish = result => result.error ? reject(Error(result.error)) : resolve(result.view)
        project(JSON.stringify(request))
      })
      const view = await checkIn(host, ${JSON.stringify(action)}, ${JSON.stringify(address)})
      return { address: view.address, visitor: String(view.state.visitor) }
    })()`
    const { result, exceptionDetails } = await send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true })
    if (exceptionDetails) throw Error(exceptionDetails.exception?.description?.split("\n")[0] ?? "Read the original deployment.")
    return result.value
  } finally {
    if (child.pid && child.exitCode === null && !child.signalCode) child.stdio[3].end()
    await Promise.allSettled([exit])
    rmSync(profile, { force: true, recursive: true })
  }
}
