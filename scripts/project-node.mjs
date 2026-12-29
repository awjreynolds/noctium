import { execFileSync } from "node:child_process"
import { randomUUID } from "node:crypto"
import { statfsSync } from "node:fs"
import { createServer } from "node:net"
import { setTimeout as delay } from "node:timers/promises"

function docker(...args) {
  return execFileSync("docker", args, { encoding: "utf8", timeout: 40000, stdio: "pipe" }).trim()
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

async function ready(endpoint, genesis) {
  for (let i = 0; i < 60; i++) {
    let block
    try {
      const response = await fetch(endpoint, { method: "POST", signal: AbortSignal.timeout(3000),
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "chain_getBlockHash", params: [0] }) })
      block = (await response.json()).result
    } catch (error) {
      if (i === 59) throw Error("disposable node unavailable after 60 attempts", { cause: error })
    }
    if (block === "0x" + genesis) return delay(20000)
    if (block != null) throw Error("disposable node returned an unexpected genesis")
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
  const restrict = ["--cap-drop", "ALL", "--security-opt", "no-new-privileges"]
  try {
    create(["network", "rm"], "network", "create", "--internal", name)
    const bridge = create(["network", "rm"], "network", "create", "--driver", "bridge", name + "-bridge")
    const node = create(["rm", "-f", "-v"], "create", "--pull", "never", "--network", name, "--name", name,
      ...(volume ? ["--volume", "/tmp/noctium-dev"] : []),
      ...restrict, "--cpus=2", "--memory=3g", "--pids-limit=512", "--env", "CFG_PRESET=dev", pins.node,
      "--dev", "--force-authoring", "--base-path", "/tmp/noctium-dev", "--no-telemetry", "--reserved-only",
      "--state-pruning", "archive", "--blocks-pruning", "archive", "--rpc-external", "--rpc-cors", "all")
    docker("start", node)
    cleanup.unshift(["stop", "--time", "10", node])
    const forward = "const net=require('net');net.createServer(s=>{const t=net.connect(9944,'" + name +
      "');s.pipe(t);t.pipe(s);s.on('error',()=>t.destroy());t.on('error',()=>s.destroy());}).listen(9944,'0.0.0.0');"
    const relay = create(["rm", "-f", "-v"], "create", "--pull", "never", "--network", bridge, "--read-only",
      "--name", name + "-relay", ...restrict, "-p", "127.0.0.1:" + port + ":9944", "--entrypoint", "node", pins.relay, "-e", forward)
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
