import { createHash } from "node:crypto"
import { createServer } from "node:net"
import { setTimeout as delay } from "node:timers/promises"
import { availablePort, checkDocker, docker, nodeArguments, relayArguments, rpc } from "./project-node.mjs"

const name = "noctium-local"
const names = { node: name + "-node", relay: name + "-relay", chain: name + "-chain", bridge: name + "-bridge" }
const owner = "org.noctium.local"
const chainPath = "/node/chain"
const port = 9944
const turnPort = 29946
export const endpoint = "http://127.0.0.1:" + port

function plan(pins) {
  const node = extra => nodeArguments(pins.node, name, names.node, chainPath, ["--cpus=1.75", "--memory=1280m"],
    "--mount", "type=volume,source=" + names.chain + ",target=" + chainPath, ...extra)
  const relay = extra => relayArguments(pins.relay, names.bridge, names.relay, names.node, port,
    "--cpus=0.25", "--memory=128m", "--pids-limit=64", ...extra)
  const digest = createHash("sha256").update(JSON.stringify([node([]), relay([])])).digest("hex")
  const label = ["--label", owner + "=" + digest]
  return { digest, node: node(label), relay: relay(label) }
}

function inspect(kind, target, run) {
  let text
  try { text = run(kind, "inspect", target) }
  catch (error) {
    if (/no such/i.test(String(error.stderr)) || /not found/i.test(String(error.stderr))) return undefined
    throw Error("Docker does not answer. Start Docker Desktop and check docker info.", { cause: error })
  }
  const [found] = JSON.parse(text)
  const label = (found.Labels ?? found.Config?.Labels ?? {})[owner]
  if (label === undefined)
    throw Error("Docker " + kind + " " + target + " exists and does not belong to Noctium. Rename or remove it.")
  return { label, running: found.State?.Running === true }
}

export const nodeDigest = pins => plan(pins).digest

export async function nodeStatus(pins, run = docker, call = rpc) {
  const parts = [names.node, names.relay].map(target => inspect("container", target, run))
  if (!parts.every(part => part?.running)) return { state: "stopped" }
  if (parts.some(part => part.label !== nodeDigest(pins))) return { state: "incompatible" }
  try {
    const genesis = await call(endpoint, "chain_getBlockHash", [0])
    if (genesis == null) return { state: "starting" }
    const version = await call(endpoint, "state_getRuntimeVersion", [])
    if (genesis !== "0x" + pins.policy.genesis || version.specVersion !== pins.policy.specVersion ||
        version.transactionVersion !== pins.policy.transactionVersion) return { state: "incompatible" }
    const head = await call(endpoint, "chain_getFinalizedHead", [])
    const height = Number.parseInt((await call(endpoint, "chain_getHeader", [head])).number, 16)
    return height > 0 ? { state: "ready", height } : { state: "starting" }
  } catch (error) {
    return { state: "starting", reason: error.message }
  }
}

async function alone(action) {
  const listen = () => new Promise((resolve, reject) => {
    const server = createServer()
    server.once("error", error => error.code === "EADDRINUSE" ? resolve(undefined) : reject(error))
    server.listen(turnPort, "127.0.0.1", () => resolve(server))
  })
  let turn = await listen()
  for (let i = 0; !turn; i++) {
    if (i === 180) throw Error("Another node command holds 127.0.0.1:" + turnPort + " for three minutes.")
    await delay(1000)
    turn = await listen()
  }
  try { return await action() } finally { turn.close() }
}

function clear(run) {
  for (const target of [names.relay, names.node]) {
    const part = inspect("container", target, run)
    if (!part) continue
    if (part.running) run("stop", "--time", "30", target)
    run("rm", target)
  }
  for (const target of [name, names.bridge]) if (inspect("network", target, run)) run("network", "rm", target)
}

function create(pins, run) {
  const { digest, node, relay } = plan(pins)
  const label = ["--label", owner + "=" + digest]
  if (!inspect("volume", names.chain, run)) run("volume", "create", ...label, names.chain)
  run("network", "create", "--internal", ...label, name)
  run("network", "create", "--driver", "bridge", ...label, names.bridge)
  run(...node)
  run("start", names.node)
  run(...relay)
  run("start", names.relay)
  run("network", "connect", name, names.relay)
}

async function settled(pins) {
  let status
  for (let i = 0; i < 120; i++) {
    status = await nodeStatus(pins)
    if (status.state !== "starting") return status
    await delay(1000)
  }
  throw Error("The local node has no finalized block after two minutes. Read docker logs " + names.node + ".")
}

export function startNode(pins) {
  return alone(async () => {
    const found = await nodeStatus(pins)
    if (found.state === "incompatible")
      throw Error("The running local node has other pins. Run noctium node stop, then start again.")
    if (found.state === "ready") return found
    if (found.state === "stopped") {
      checkDocker(pins)
      clear(docker)
      await availablePort(port)
      create(pins, docker)
    }
    const status = await settled(pins)
    if (status.state !== "ready") throw Error("The local node is " + status.state + " after start.")
    return status
  })
}

export function stopNode() {
  return alone(async () => {
    clear(docker)
    return { state: "stopped" }
  })
}
