import { spawn } from "node:child_process"
import { createHash } from "node:crypto"
import { readFileSync, realpathSync } from "node:fs"
import { homedir } from "node:os"
import { isAbsolute, join } from "node:path"
import { pathToFileURL } from "node:url"

export const previewLimits = "Not checked: proof, fee, transaction limits and acceptance by the node."

export function sessionDirectory(project) {
  const id = createHash("sha256").update(realpathSync(project)).update("\0local").digest("hex")
  return join(homedir(), ".noctium", "projects", id)
}

function inputText(inputs) {
  if (inputs === undefined) return ""
  const text = inputs instanceof Uint8Array ? new TextDecoder("utf-8", { fatal: true }).decode(inputs) :
    typeof inputs === "string" ? inputs : JSON.stringify(inputs)
  function check(value) {
    if (typeof value === "string" && !value.isWellFormed())
      throw Error("Input contains a lone surrogate. Supply a complete character.")
  }
  check(text)
  if (/\\u[dD][89a-fA-F]/.test(text)) {
    try {
      JSON.parse(text, (key, value) => {
        check(key)
        check(value)
        return value
      })
    } catch (error) {
      if (!(error instanceof SyntaxError)) throw error
    }
  }
  return text
}

function message(line) {
  const row = JSON.parse(line)
  const [kind, ...others] = Object.keys(row)
  if (others.length || !["quote", "identify", "build", "view", "refusal"].includes(kind)) throw Error("Unknown message from the project client.")
  return [kind, row[kind]]
}

const authorityWords = /^(locked|[1-9][0-9]*( (dev-owner|schnorr:[0-9a-f]{64}|ecdsa:0[23][0-9a-f]{64}))+)$/

async function managedNode(installation) {
  if (installation !== undefined) {
    const supervisor = pathToFileURL(join(installation, "scripts/project-local-node.mjs"))
    const { nodeIdentity } = await import(supervisor.href)
    return nodeIdentity(JSON.parse(readFileSync(join(installation, "profiles/pins.json"), "utf8")))
  }
  if (!import.meta.url.endsWith("/sdk/node/project.mjs")) throw Error("Specify the Noctium installation path.")
  const [{ networkPins }, { nodeIdentity }] = await Promise.all(
    [import("../../scripts/project-build.ts"), import("../../scripts/project-local-node.mjs")])
  return nodeIdentity(await networkPins())
}

async function identified(identify) {
  try { return { identity: await identify() } } catch (error) { return { unmanaged: error.message } }
}

async function built(build) {
  if (build === undefined) return { bundles: [] }
  try { return { bundles: await build() } } catch (failure) { return { bundles: [], failed: true, failure } }
}

async function* messages(stdout) {
  let pending = ""
  for await (const chunk of stdout.setEncoding("utf8")) {
    const lines = (pending + chunk).split("\n")
    pending = lines.pop()
    yield* lines
  }
  if (pending) throw Error("Incomplete message from the project client. Run read to settle the original transaction.")
}

const stopped = "The project client stopped without a result. Run read to settle the original transaction."

async function talk(child, request, { approve, identify, build }, ended, finish) {
  const pending = reply => Promise.race([reply, ended.then(() => { throw Error(stopped) })])
  let outcome, failure
  const answer = value => child.stdin.write(JSON.stringify(value) + "\n")
  answer(request)
  try {
    for await (const line of messages(child.stdout)) {
      if (outcome) throw Error("Unexpected message after a terminal reply.")
      const [kind, value] = message(line)
      if (kind === "quote") answer({ approved: await pending(approve(Object.freeze(value))) === true })
      else if (kind === "identify") answer(await pending(identified(identify)))
      else if (kind === "build") {
        const { failure: reason, ...answered } = await pending(built(build))
        failure = reason
        answer(answered)
      } else {
        outcome = { kind, value }
        finish()
      }
    }
  } finally { finish() }
  return outcome && { ...outcome, failure }
}

async function exchange(client, request, answers) {
  const child = spawn(client, ["--project"], { stdio: ["pipe", "pipe", "inherit"] })
  const ended = new Promise((resolve, reject) => child.once("error", reject).once("exit", resolve))
  let unsent
  child.stdin.on("error", error => { unsent = error })
  let deadline
  function finish() {
    if (deadline) return
    child.stdin.end()
    deadline = setTimeout(() => child.kill("SIGKILL"), 10_000)
  }
  const [conversation, end] = await Promise.allSettled([talk(child, request, answers, ended, finish), ended])
  clearTimeout(deadline)
  if (end.status === "rejected") throw end.reason
  if (conversation.status === "rejected") throw conversation.reason
  const outcome = conversation.value
  if (outcome?.kind === "view" && end.value === 0) return outcome.value
  if (outcome?.kind === "refusal") throw Error(outcome.value, { cause: unsent ?? outcome.failure })
  throw Error(stopped, { cause: unsent })
}

export function openProject({ project, client, parameters, installation }, identify = () => managedNode(installation)) {
  for (const path of [project, client, parameters])
    if (typeof path !== "string" || !isAbsolute(path)) throw TypeError("openProject needs absolute paths")
  if (installation !== undefined && !isAbsolute(installation)) throw TypeError("Expected an absolute installation path")
  const root = realpathSync(project)
  const session = sessionDirectory(root)
  function run(args, { bundles = [], inputs, approve, build } = {}) {
    if (!["read", "preview"].includes(args[0]) && typeof approve !== "function") throw TypeError("approve must be a function")
    if (build !== undefined && typeof build !== "function") throw TypeError("build must be a function")
    const request = { project: root, session, arguments: args, bundles, inputs: inputText(inputs), parameters }
    return exchange(client, request, { approve, identify, build })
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
    preview: async (operation, { inputs, build } = {}) => run(["preview", operation], { inputs, build }),
    read: async ({ build } = {}) => run(["read"], { build }),
  })
}
