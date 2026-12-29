import { readFileSync } from "node:fs"
import { createInterface } from "node:readline/promises"
import { projectHost } from "../../scripts/project-app.mjs"
import { inChrome } from "./chrome.mjs"

const bundle = new URL("../../build/experiments/check-in/app.mjs", import.meta.url)

export async function run(platform, host, action, address) {
  if (platform === "chrome") return inChrome(readFileSync(bundle), host, action, address)
  if (platform !== "node") throw Error("Choose node or chrome.")
  const { checkIn } = await import(bundle)
  const view = await checkIn(host, action, address)
  return { address: view.address, visitor: String(view.state.visitor) }
}

async function approve(quote) {
  const terminal = createInterface({ input: process.stdin, output: process.stderr })
  try {
    console.error("LOCAL DEVELOPMENT ONLY", quote.account, quote.authority, quote.address, quote.transaction,
      "DUST cost", quote.dust, "cap", quote.cap)
    return process.stdin.isTTY && await terminal.question("Type yes to send this transaction: ") === "yes"
  } finally { terminal.close() }
}

if (import.meta.main) {
  const [platform, action, address, extra] = process.argv.slice(2)
  try {
    if (extra || !(action === "deploy" ? address === undefined : ["arrive", "read"].includes(action) && address))
      throw Error("Choose deploy, arrive ADDRESS or read ADDRESS.")
    console.log(await run(platform, projectHost(import.meta.dirname, approve), action, address))
  } catch (error) {
    console.error(error.message)
    process.exitCode = 1
  }
}
