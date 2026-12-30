import { execFileSync } from "node:child_process"
import { randomUUID } from "node:crypto"
import { statfsSync } from "node:fs"
import { createServer } from "node:net"
import { setTimeout as delay } from "node:timers/promises"

export function docker(...args) {
  return execFileSync("docker", args, { encoding: "utf8", timeout: 40000, stdio: "pipe" }).trim()
}

const restrict = ["--cap-drop", "ALL", "--security-opt", "no-new-privileges"]

export function nodeArguments(image, network, name, basePath, limits, ...extra) {
  return ["create", "--pull", "never", "--network", network, "--name", name, ...extra,
    ...restrict, ...limits, "--pids-limit=512", "--env", "CFG_PRESET=dev", image,
    "--dev", "--force-authoring", "--base-path", basePath, "--no-telemetry", "--reserved-only",
    "--state-pruning", "archive", "--blocks-pruning", "archive", "--rpc-external", "--rpc-cors", "all"]
}

function relayServer(target, targetPort, port) {
  const { createHash } = require("node:crypto")
  const http = require("node:http")
  const tag = Buffer.from("midnight:transaction[")
  function submissions(body) {
    let calls
    try { calls = [JSON.parse(body)].flat() } catch { return [] }
    return calls.filter(call => String(call?.method).startsWith("author_submit")).map(call => {
      const bytes = Buffer.from(String(call.params?.[0]).replace(/^0x/, ""), "hex")
      const start = bytes.indexOf(tag)
      return createHash("sha256").update(start < 0 ? bytes : bytes.subarray(start)).digest("hex")
    })
  }
  const server = http.createServer((request, reply) => {
    const parts = []
    request.on("data", part => parts.push(part)).on("end", () => {
      const body = Buffer.concat(parts)
      const headers = { ...request.headers, "content-length": body.length }
      delete headers["transfer-encoding"]
      const onward = http.request({ host: target, port: targetPort, method: request.method, path: request.url, headers }, answer => {
        reply.writeHead(answer.statusCode, answer.headers)
        answer.pipe(reply)
      })
      onward.on("error", () => reply.destroy())
      onward.end(body, () => { for (const forwarded of submissions(body)) console.log(JSON.stringify({ forwarded })) })
    })
  })
  server.listen(port, "0.0.0.0", () => console.log(JSON.stringify({ listening: server.address().port })))
}

export const relayProgram = (target, targetPort, port) =>
  "(" + relayServer + ")(" + [target, targetPort, port].map(value => JSON.stringify(value)).join() + ")"

export function relayArguments(image, network, name, target, port, ...extra) {
  return ["create", "--pull", "never", "--network", network, "--read-only", "--name", name, ...extra,
    ...restrict, "-p", "127.0.0.1:" + port + ":9944", "--entrypoint", "node", image, "-e", relayProgram(target, 9944, 9944)]
}

export function checkDisk({ bavail, bsize }) {
  if (bavail * bsize < 2 * 1024 ** 3) throw Error("localnet needs 2 GiB free on the temporary volume")
}

export async function availablePort(port) {
  if (port !== undefined && (!Number.isInteger(port) || port < 1024 || port > 65535))
    throw Error("invalid local port")
  return new Promise((resolve, reject) => {
    const server = createServer()
    server.once("error", () => reject(Error("localnet port " + port + " unavailable, unset LEDGER_PORT or choose a free port")))
    server.listen(port ?? 0, "127.0.0.1", () => {
      const selected = server.address().port
      server.close(() => resolve(selected))
    })
  })
}

export function checkDocker({ node, relay }, run = docker) {
  try { run("info", "--format", "{{.ServerVersion}}") }
  catch (error) {
    throw Error(error.code === "ENOENT" ? "Docker missing, install Docker Desktop and add docker to PATH" :
      "Docker unavailable, start Docker Desktop and check docker info")
  }
  for (const image of [node, relay]) {
    try {
      const digests = JSON.parse(run("image", "inspect", image, "--format", "{{json .RepoDigests}}"))
      if (!digests.includes(image)) throw Error()
    } catch { throw Error("missing or wrong Docker image, run docker pull " + image) }
  }
}

export async function preflight(work, pins) {
  checkDisk(statfsSync(work))
  checkDocker(pins)
  return availablePort(process.env.LEDGER_PORT === undefined ? undefined : Number(process.env.LEDGER_PORT))
}

export async function rpc(endpoint, method, params) {
  const response = await fetch(endpoint, { method: "POST", redirect: "error", signal: AbortSignal.timeout(3000),
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })
  return (await response.json()).result
}

export async function ready(endpoint, genesis) {
  for (let i = 0; i < 60; i++) {
    let block
    try {
      block = await rpc(endpoint, "chain_getBlockHash", [0])
    } catch (error) {
      if (i === 59) throw Error("disposable node unavailable after 60 attempts", { cause: error })
    }
    if (block === "0x" + genesis) return delay(20000)
    if (block != null) {
      const found = /^0x[0-9a-f]{64}$/.test(block) ? block : "no block hash"
      throw Error("disposable node returned an unexpected genesis: received " + found + ", expected 0x" + genesis)
    }
    await delay(1000)
  }
  throw Error("disposable node unavailable: no genesis after 60 attempts")
}

export async function disposable(pins, port, run, { volume = false } = {}) {
  const name = "noctium-project-" + randomUUID()
  const cleanup = []
  const create = (remove, ...args) => {
    const id = docker(...args)
    cleanup.unshift([...remove, id])
    return id
  }
  try {
    create(["network", "rm"], "network", "create", "--internal", name)
    const bridge = create(["network", "rm"], "network", "create", "--driver", "bridge", name + "-bridge")
    const node = create(["rm", "-f", "-v"], ...nodeArguments(pins.node, name, name, "/tmp/noctium-dev", ["--cpus=2", "--memory=3g"],
      ...(volume ? ["--volume", "/tmp/noctium-dev"] : [])))
    docker("start", node)
    cleanup.unshift(["stop", "--time", "10", node])
    const relay = create(["rm", "-f", "-v"], ...relayArguments(pins.relay, bridge, name + "-relay", name, port))
    docker("start", relay)
    docker("network", "connect", name, relay)
    const endpoint = "http://127.0.0.1:" + port
    await ready(endpoint, pins.policy.genesis)
    return run(endpoint)
  } finally {
    const failed = cleanup.filter(args => {
      try { docker(...args); return false } catch { return true }
    })
    if (failed.length) throw Error("owned Docker cleanup failed: " + JSON.stringify(failed))
  }
}
