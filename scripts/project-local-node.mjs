import { createHash, randomBytes } from "node:crypto"
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { createServer } from "node:net"
import { homedir } from "node:os"
import { dirname, join } from "node:path"
import { setTimeout as delay } from "node:timers/promises"
import { isDeepStrictEqual } from "node:util"
import { availablePort, checkDocker, docker, nodeArguments, relayArguments, rpc } from "./project-node.mjs"

const name = "noctium-local"
const names = { node: name + "-node", relay: name + "-relay", chain: name + "-chain", bridge: name + "-bridge" }
const owner = "org.noctium.local"
const planLabel = owner + ".plan"
const chainPath = "/node/chain"
const port = 9944
const turnPort = 29946
export const endpoint = "http://127.0.0.1:" + port

function plan(pins) {
  const node = extra => nodeArguments(pins.node, name, names.node, chainPath, ["--cpus=1.75", "--memory=1280m"],
    "--mount", "type=volume,source=" + names.chain + ",target=" + chainPath, ...extra)
  const relay = extra => relayArguments(pins.relay, names.bridge, names.relay, names.node, port,
    "--cpus=0.25", "--memory=128m", "--pids-limit=64", ...extra)
  return { digest: createHash("sha256").update(JSON.stringify([node([]), relay([])])).digest("hex"), node, relay }
}

export const nodeDigest = pins => plan(pins).digest
export const chainDigest = pins => createHash("sha256").update(pins.node).digest("hex")

function inspect(kind, target, run) {
  let text
  try { text = run(kind, "inspect", target) }
  catch (error) {
    if (/no such|not found/i.test(String(error.stderr))) return undefined
    throw Error("Docker does not answer. Start Docker Desktop and check docker info.", { cause: error })
  }
  const [found] = JSON.parse(text)
  const labels = found.Labels ?? found.Config?.Labels ?? {}
  return { found, kind, target, stack: labels[owner], plan: labels[planLabel], running: found.State?.Running === true }
}

function stackRecord() {
  const file = join(homedir(), ".noctium", "local-node.json")
  let text
  try { text = readFileSync(file, "utf8") }
  catch (error) {
    if (error.code === "ENOENT") return { file }
    throw error
  }
  const { stack } = JSON.parse(text)
  if (typeof stack !== "string" || !/^[0-9a-f]{32}$/.test(stack)) throw Error("Invalid local node record " + file + ".")
  return { file, stack }
}

function resources(run) {
  const { stack } = stackRecord()
  const found = Object.fromEntries(Object.entries({
    node: ["container", names.node], relay: ["container", names.relay], network: ["network", name],
    bridge: ["network", names.bridge], chain: ["volume", names.chain],
  }).map(([part, [kind, target]]) => [part, inspect(kind, target, run)]))
  for (const part of Object.values(found)) if (part && (stack === undefined || part.stack !== stack))
    throw Error("Docker " + part.kind + " " + part.target + " does not belong to this Noctium stack. Nothing changed. Rename or remove it.")
  return found
}

function newStack() {
  const { file, stack } = stackRecord()
  if (stack) return stack
  const created = randomBytes(16).toString("hex")
  mkdirSync(dirname(file), { recursive: true, mode: 0o700 })
  writeFileSync(file, JSON.stringify({ stack: created }), { flag: "wx", mode: 0o600 })
  return created
}

export function nodeIdentity(pins, run = docker) {
  const { node, relay, network, bridge, chain } = resources(run)
  const need = (part, met) => { if (!met) throw Error("The managed local node is not complete: " + part + ". Run noctium node start.") }
  const { digest } = plan(pins)
  for (const [part, found] of Object.entries({ node, relay, network, bridge })) need(part, found?.plan === digest)
  need("volume", chain?.plan === chainDigest(pins))
  need("running containers", node.running && relay.running)
  need("node image", node.found.Config.Image === pins.node)
  need("relay image", relay.found.Config.Image === pins.relay)
  const [mount, ...others] = node.found.Mounts
  need("chain volume", !others.length && mount?.Type === "volume" && mount.Name === names.chain && mount.Destination === chainPath && mount.RW)
  need("node ports", !Object.keys(node.found.HostConfig.PortBindings ?? {}).length)
  need("loopback binding", isDeepStrictEqual(relay.found.HostConfig.PortBindings,
    { [port + "/tcp"]: [{ HostIp: "127.0.0.1", HostPort: String(port) }] }))
  const attached = part => Object.keys(part.found.NetworkSettings.Networks).sort()
  need("node network", isDeepStrictEqual(attached(node), [name]))
  need("relay networks", isDeepStrictEqual(attached(relay), [name, names.bridge]))
  return { endpoint, node: node.found.Id, nodeImage: pins.node, relay: relay.found.Id, relayImage: pins.relay, volume: names.chain }
}

export async function nodeStatus(pins, run = docker, call = rpc) {
  const { node, relay } = resources(run)
  if (!node?.running || !relay?.running) return { state: "stopped" }
  try { nodeIdentity(pins, run) } catch (error) { return { state: "incompatible", reason: error.message } }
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
  const { node, relay, network, bridge } = resources(run)
  for (const part of [relay, node]) {
    if (!part) continue
    if (part.running) run("stop", "--time", "30", part.found.Id)
    run("rm", part.found.Id)
  }
  for (const part of [network, bridge]) if (part) run("network", "rm", part.found.Id)
}

function create(pins, run) {
  const { digest, node, relay } = plan(pins)
  const { chain } = resources(run)
  if (chain && chain.plan !== chainDigest(pins))
    throw Error("The chain volume " + names.chain + " was made by another node image. Remove it to start a new chain.")
  const stack = newStack()
  const labels = made => ["--label", owner + "=" + stack, "--label", planLabel + "=" + made]
  const label = labels(digest)
  if (!chain) run("volume", "create", ...labels(chainDigest(pins)), names.chain)
  run("network", "create", "--internal", ...label, name)
  run("network", "create", "--driver", "bridge", ...label, names.bridge)
  run(...node(label))
  run("start", names.node)
  run(...relay(label))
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
