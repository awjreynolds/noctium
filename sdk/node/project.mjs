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
  if (others.length || !["quote", "identify", "view", "refusal"].includes(kind)) throw Error("Unknown message from the project client.")
  return [kind, row[kind]]
}

const authorityWords = /^(locked|[1-9][0-9]*( (dev-owner|schnorr:[0-9a-f]{64}|ecdsa:0[23][0-9a-f]{64}))+)$/

async function managedNode() {
  const [{ networkPins }, { nodeIdentity }] = await Promise.all(
    [import("../../scripts/project-build.ts"), import("../../scripts/project-local-node.mjs")])
  return nodeIdentity(await networkPins())
}

async function identified(identify) {
  try { return { identity: await identify() } } catch (error) { return { unmanaged: error.message } }
}

async function talk(child, request, approve, identify) {
  let outcome
  const answer = value => child.stdin.write(JSON.stringify(value) + "\n")
  answer(request)
  try {
    for await (const line of createInterface({ input: child.stdout })) {
      const [kind, value] = message(line)
      if (kind === "quote") answer({ approved: await approve(Object.freeze(value)) === true })
      else if (kind === "identify") answer(await identified(identify))
      else outcome = { kind, value }
    }
  } finally { child.stdin.end() }
  return outcome
}

async function exchange(client, request, approve, identify) {
  const child = spawn(client, ["--project"], { stdio: ["pipe", "pipe", "inherit"] })
  const ended = new Promise((resolve, reject) => child.once("error", reject).once("exit", resolve))
  let unsent
  child.stdin.on("error", error => { unsent = error })
  const [conversation, end] = await Promise.allSettled([talk(child, request, approve, identify), ended])
  if (end.status === "rejected") throw end.reason
  if (conversation.status === "rejected") throw conversation.reason
  const outcome = conversation.value
  if (outcome?.kind === "view") return outcome.value
  throw Error(outcome?.value ?? "The project client stopped without a result. Run read to settle the original transaction.",
    { cause: unsent })
}

export function openProject({ project, client, parameters }, identify = managedNode) {
  for (const path of [project, client, parameters])
    if (typeof path !== "string" || !isAbsolute(path)) throw TypeError("openProject needs absolute paths")
  const root = realpathSync(project)
  const session = sessionDirectory(root)
  function run(args, { bundles = [], inputs, approve } = {}) {
    if (args[0] !== "read" && typeof approve !== "function") throw TypeError("approve must be a function")
    const request = { project: root, session, arguments: args, bundles, inputs: inputText(inputs), parameters }
    return exchange(client, request, approve, identify)
  }
  return Object.freeze({
    deploy: async ({ authority, archive = false, ...options }) => {
      if (typeof authority !== "string" || !authorityWords.test(authority))
        throw TypeError("Choose authority locked or a positive threshold and public keys. Ask for a new session with archive.")
      return run(["deploy", ...(archive === true ? ["--new"] : []), "--authority", ...authority.split(" ")], options)
    },
    upgrade: async ({ authority, bundles, approve }) => {
      if (authority !== "1 dev-owner") throw TypeError("Use upgrade --authority 1 dev-owner.")
      return run(["upgrade", "--authority", "1", "dev-owner"], { bundles, approve })
    },
    verifyReport: async (address, authority, bundles) =>
      run(["verify-report", address, JSON.stringify(authority)], { bundles, approve: () => false }),
    call: async (operation, options) => run(["call", operation], options),
    read: async () => run(["read"]),
  })
}
