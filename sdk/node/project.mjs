import { spawn } from "node:child_process"
import { createHash } from "node:crypto"
import { realpathSync } from "node:fs"
import { homedir } from "node:os"
import { isAbsolute, join } from "node:path"
import { createInterface } from "node:readline"

export function sessionDirectory(project) {
  const id = createHash("sha256").update(realpathSync(project)).update("\0local").digest("hex")
  return join(homedir(), ".noctium", "projects", id)
}

function inputText(inputs) {
  if (inputs === undefined) return ""
  if (typeof inputs === "string") return inputs
  if (inputs instanceof Uint8Array) return new TextDecoder("utf-8", { fatal: true }).decode(inputs)
  return JSON.stringify(inputs)
}

function message(line) {
  const row = JSON.parse(line)
  const [kind, ...others] = Object.keys(row)
  if (others.length || !["quote", "view", "refusal"].includes(kind)) throw Error("Unknown message from the project client.")
  return [kind, row[kind]]
}

async function talk(child, request, approve) {
  let outcome
  child.stdin.write(JSON.stringify(request) + "\n")
  try {
    for await (const line of createInterface({ input: child.stdout })) {
      const [kind, value] = message(line)
      if (kind !== "quote") outcome = { kind, value }
      else child.stdin.write(await approve(Object.freeze(value)) === true ? "approve\n" : "refuse\n")
    }
  } finally { child.stdin.end() }
  return outcome
}

async function exchange(client, request, approve) {
  const child = spawn(client, ["--project"], { stdio: ["pipe", "pipe", "inherit"] })
  const ended = new Promise((resolve, reject) => child.once("error", reject).once("exit", resolve))
  let unsent
  child.stdin.on("error", error => { unsent = error })
  const [conversation, end] = await Promise.allSettled([talk(child, request, approve), ended])
  if (end.status === "rejected") throw end.reason
  if (conversation.status === "rejected") throw conversation.reason
  const outcome = conversation.value
  if (outcome?.kind === "view") return outcome.value
  throw Error(outcome?.value ?? "The project client stopped without a result. Run read to settle the original transaction.",
    { cause: unsent })
}

export function openProject({ project, client, parameters }) {
  for (const path of [project, client, parameters])
    if (typeof path !== "string" || !isAbsolute(path)) throw TypeError("openProject needs absolute paths")
  const root = realpathSync(project)
  const session = sessionDirectory(root)
  function run(args, { bundles = [], inputs, approve } = {}) {
    if (args[0] !== "read" && typeof approve !== "function") throw TypeError("approve must be a function")
    const request = { project: root, session, arguments: args, bundles, inputs: inputText(inputs), parameters }
    return exchange(client, request, approve)
  }
  return Object.freeze({
    deploy: async ({ authority, archive = false, ...options }) =>
      run(["deploy", ...(archive ? ["--new"] : []), "--authority", ...String(authority).split(" ")], options),
    call: async (operation, options) => run(["call", operation], options),
    read: async () => run(["read"]),
  })
}
