import assert from "node:assert/strict"
import { spawn, spawnSync } from "node:child_process"
import { chmodSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs"
import { createServer } from "node:http"
import { join } from "node:path"
import { after, test } from "node:test"
import { openProject } from "../sdk/node/project.mjs"

mkdirSync("build/experiments", { recursive: true })
const work = realpathSync(mkdtempSync("build/experiments/hosts-"))
after(() => rmSync(work, { recursive: true, force: true }))
const save = (file, text, mode = 0o644) => { mkdirSync(join(file, ".."), { recursive: true }); writeFileSync(file, text, { mode }) }
const log = join(work, "docker.log")
const state = join(work, "docker")
save(join(work, "bin/docker"), `#!/bin/sh
if [ "$2" != inspect ]; then echo "$*" >> "${log}"; exit 0; fi
cat "${state}/$1 $3" 2>/dev/null || { echo "Error: No such $1: $3" >&2; exit 1; }
`, 0o755)
const { networkPins } = await import("../scripts/project-build.ts")
const pins = await networkPins()
const stack = "a".repeat(32)
const names = { node: "noctium-local-node", relay: "noctium-local-relay", chain: "noctium-local-chain" }

async function supervisor(action, resources, ...args) {
  rmSync(state, { recursive: true, force: true })
  mkdirSync(state)
  for (const [key, found] of Object.entries(resources)) writeFileSync(join(state, key), JSON.stringify([found]))
  writeFileSync(log, "")
  const program = `const s = await import(${JSON.stringify(join(process.cwd(), "scripts/project-local-node.mjs"))});
    const pins = ${JSON.stringify(pins)}; console.log(JSON.stringify(await s.${action}(pins${args.map(a => "," + a).join("")})))`
  const done = spawnSync(process.execPath, ["--input-type=module", "-e", program], { encoding: "utf8", timeout: 20000,
    env: { ...process.env, HOME: join(work, "home"), PATH: join(work, "bin") + ":" + process.env.PATH } })
  return { ...done, changes: readFileSync(log, "utf8") }
}

const { chainDigest, nodeDigest, nodeStatus } = await import("../scripts/project-local-node.mjs")
const digest = nodeDigest(pins)
function resources() {
  save(join(work, "home/.noctium/local-node.json"), JSON.stringify({ stack }), 0o600)
  const labels = { "org.noctium.local": stack, "org.noctium.local.plan": digest }
  const container = (id, image, more) => ({ Id: id.repeat(64), Image: "sha256:" + id.repeat(64), State: { Running: true },
    Config: { Labels: labels, Image: image }, Mounts: [], ...more })
  return {
    ["container " + names.node]: container("1", pins.node, { NetworkSettings: { Networks: { "noctium-local": {} } },
      Mounts: [{ Type: "volume", Name: names.chain, Destination: "/node/chain", RW: true }], HostConfig: { PortBindings: {} } }),
    ["container " + names.relay]: container("2", pins.relay, {
      NetworkSettings: { Networks: { "noctium-local": {}, "noctium-local-bridge": {} } },
      HostConfig: { PortBindings: { "9944/tcp": [{ HostIp: "127.0.0.1", HostPort: "9944" }] } } }),
    "network noctium-local": { Id: "3".repeat(64), Labels: labels },
    "network noctium-local-bridge": { Id: "4".repeat(64), Labels: labels },
    ["volume " + names.chain]: { Name: names.chain, Labels: { ...labels, "org.noctium.local.plan": chainDigest(pins) } },
  }
}

test("a wrong label on any resource stops every change to the stack", async () => {
  const wrong = [{ "org.noctium.local": "" }, { "org.noctium.local": "b".repeat(32) }, { "org.noctium.local": digest }, {}]
  for (const key of Object.keys(resources())) for (const labels of wrong) for (const partial of [false, true])
    for (const action of ["stopNode", "startNode"]) {
      const all = resources()
      if (all[key].Config) all[key].Config = { ...all[key].Config, Labels: labels }
      else all[key].Labels = labels
      if (partial) for (const other of Object.keys(all)) if (other !== key && other !== "volume " + names.chain) delete all[other]
      const { status, stderr, changes } = await supervisor(action, all)
      const name = [action, key, JSON.stringify(labels), partial].join(" ")
      assert.equal(changes, "", name)
      assert.notEqual(status, 0, name)
      assert.match(stderr, /does not belong to this Noctium stack/, name)
    }
})

test("stop removes the inspected container and network identities and keeps the volume", async () => {
  const { status, stderr, changes } = await supervisor("stopNode", resources())
  assert.equal(status, 0, stderr)
  const id = digit => digit.repeat(64)
  assert.deepEqual(changes.trim().split("\n"), ["stop --time 30 " + id("2"), "rm " + id("2"), "stop --time 30 " + id("1"), "rm " + id("1"),
    "network rm " + id("3"), "network rm " + id("4")])
})

test("the node identity needs every managed part exactly", async () => {
  const good = await supervisor("nodeIdentity", resources())
  assert.equal(good.status, 0, good.stderr)
  assert.deepEqual(JSON.parse(good.stdout), { endpoint: "http://127.0.0.1:9944", node: "1".repeat(64), nodeImage: pins.node,
    relay: "2".repeat(64), relayImage: pins.relay, volume: names.chain })
  const change = (key, edit) => { const all = resources(); edit(all[key], all, key); return all }
  const node = "container " + names.node
  const relay = "container " + names.relay
  const faults = [{}, ...Object.keys(resources()).map(key => change(key, (_, all) => delete all[key])),
    change(node, part => { part.State.Running = false }), change(relay, part => { part.State.Running = false }),
    change(node, part => { part.Config.Image = "other" }), change(relay, part => { part.Config.Image = "other" }),
    change(node, part => { part.Mounts = [] }), change(node, part => { part.Mounts[0].Name = "other" }),
    change(node, part => { part.Mounts[0].Destination = "/other" }), change(node, part => { part.Mounts.push({}) }),
    change(node, part => { part.HostConfig.PortBindings = { "9944/tcp": [] } }),
    change(node, part => { part.NetworkSettings.Networks.other = {} }), change(relay, part => { part.NetworkSettings.Networks = {} }),
    change(relay, part => { part.HostConfig.PortBindings["9944/tcp"][0].HostIp = "0.0.0.0" }),
    change(relay, part => { part.HostConfig.PortBindings["9944/tcp"][0].HostPort = "9945" }),
    change(relay, part => { part.HostConfig.PortBindings["9944/tcp"].push({}) }),
    change(node, part => { part.Config.Labels = { ...part.Config.Labels, "org.noctium.local.plan": "c".repeat(64) } })]
  faults.push(change("volume " + names.chain, part => { part.Labels = { ...part.Labels, "org.noctium.local.plan": digest } }))
  for (const [index, fault] of faults.entries()) {
    const { status, stderr } = await supervisor("nodeIdentity", fault)
    assert.notEqual(status, 0, "fault " + index)
    assert.match(stderr, /managed local node|does not belong to this Noctium stack/, "fault " + index)
  }
})

test("an authority that holds a flag never reaches the client", async () => {
  const project = openProject({ project: work, client: "/absent/client", parameters: work })
  for (const authority of ["locked --new", "--new locked", "locked --authority", "1 dev-owner --new", "", "locked ", ["locked"], undefined])
    await assert.rejects(project.deploy({ authority, bundles: [], approve: () => true }), /^TypeError: Choose authority/)
})

test("a node request never follows a redirect", async () => {
  const { rpc } = await import("../scripts/project-node.mjs")
  let received = 0
  const target = createServer((_, reply) => { received++; reply.end('{"result":"redirected"}') })
  const source = createServer((_, reply) => reply.writeHead(307, { Location: "http://127.0.0.1:" + target.address().port }).end())
  const listen = server => new Promise(resolve => server.listen(0, "127.0.0.1", resolve))
  await Promise.all([listen(target), listen(source)])
  try {
    await assert.rejects(rpc("http://127.0.0.1:" + source.address().port, "chain_getBlockHash", [0]), /^TypeError: fetch failed$/)
    assert.equal(received, 0)
  } finally { target.close(); source.close() }
})

function installed() {
  const kit = join(work, "kit")
  if (!existsSync(kit)) {
    mkdirSync(join(kit, "libexec"), { recursive: true })
    cpSync(process.execPath, join(kit, "libexec/node"))
    for (const name of ["project-report.ts", "project-theorems.ts", "project-deployment.ts", "project-host.ts", "project-build.ts", "project-session.ts", "project-parameters.ts",
      "project-receipts.mjs", "project-node.mjs", "project-local-node.mjs"]) cpSync(join("scripts", name), join(kit, "scripts", name))
    cpSync("sdk/node/project.mjs", join(kit, "sdk/node/project.mjs"))
    save(join(kit, "SHA256SUMS"), "test manifest")
    save(join(kit, "profiles/pins.json"), JSON.stringify(pins))
    save(join(kit, "libexec/native_client"), `#!${process.execPath}
const { appendFileSync, readFileSync, existsSync } = require("node:fs")
const [mode, project] = process.argv.slice(2)
const calls = ${JSON.stringify(join(work, "client.log"))}
appendFileSync(calls, mode + "\\n")
const refused = path => existsSync(path + "/noctium.networks.json")
if (mode === "--project-network") { if (refused(project)) { console.log(JSON.stringify({ refusal: "Only local is enabled." })); process.exit(1) } process.exit(0) }
const { readSync } = require("node:fs")
let line = ""
for (const byte = Buffer.alloc(1); readSync(0, byte) && byte[0] !== 10;) line += byte
const request = JSON.parse(line)
appendFileSync(calls, request.arguments[0] + "\\n")
console.log(JSON.stringify({ refusal: refused(request.project) ? "Only local is enabled." : "native " + request.arguments[0] }))
process.exit(1)
`, 0o755)
    save(join(kit, "fetches.mjs"), `import { appendFileSync } from "node:fs"
globalThis.fetch = async url => { appendFileSync(${JSON.stringify(join(work, "fetch.log"))}, url + "\\n"); throw Error("no network in a test") }`)
    chmodSync(join(kit, "libexec/node"), 0o755)
  }
  return kit
}

function installedCommand(args, project, offline) {
  const kit = installed()
  mkdirSync(project, { recursive: true })
  for (const name of ["client.log", "fetch.log"]) writeFileSync(join(work, name), "")
  const done = spawnSync("/bin/sh", ["-c", 'exec "$0" "$@" 3</dev/null', join(kit, "libexec/node"), "--import", join(kit, "fetches.mjs"),
    join(kit, "scripts/project-report.ts"), ...args], { cwd: project, encoding: "utf8", timeout: 20000,
    env: { PATH: join(work, "bin") + ":" + process.env.PATH, HOME: join(work, "home"), ...(offline ? { NOCTIUM_OFFLINE: "1" } : {}) } })
  return { ...done, client: readFileSync(join(work, "client.log"), "utf8"), fetches: readFileSync(join(work, "fetch.log"), "utf8") }
}

test("an installed read needs no proving file and no download", () => {
  for (const offline of [true, false]) {
    const { stderr, client, fetches } = installedCommand(["read"], join(work, "fresh"), offline)
    assert.match(client, /read/)
    assert.match(stderr, /native read/)
    assert.equal(fetches, "")
  }
})

test("a refused network file stops a write before any download", () => {
  const project = join(work, "public")
  save(join(project, "noctium.networks.json"), '{"networks":{"public":{}}}')
  for (const args of [["call", "mint"], ["deploy", "--authority", "locked"]]) {
    const { status, stderr, fetches } = installedCommand(args, project, false)
    assert.equal(status, 1)
    assert.match(stderr, /Only local is enabled/)
    assert.equal(fetches, "", args.join(" "))
  }
})

test("the relay logs each forwarded submission once by its transaction digest", async () => {
  const { relayProgram } = await import("../scripts/project-node.mjs")
  assert.equal(typeof relayProgram, "function")
  const { createHash } = await import("node:crypto")
  const received = []
  const node = createServer((request, reply) => {
    let body = ""
    request.on("data", part => { body += part }).on("end", () => { received.push(body); reply.end('{"jsonrpc":"2.0","id":1,"result":"0x"}') })
  })
  await new Promise(resolve => node.listen(0, "127.0.0.1", resolve))
  const relay = spawn(process.execPath, ["-e", relayProgram("127.0.0.1", node.address().port, 0)], { stdio: ["ignore", "pipe", "inherit"] })
  const lines = []
  let buffered = ""
  relay.stdout.on("data", part => { buffered += part; while (buffered.includes("\n")) { const cut = buffered.indexOf("\n"); lines.push(JSON.parse(buffered.slice(0, cut))); buffered = buffered.slice(cut + 1) } })
  const until = async check => { for (let i = 0; !check(); i++) { assert.ok(i < 400); await new Promise(r => setTimeout(r, 10)) } }
  try {
    await until(() => lines.length)
    const url = "http://127.0.0.1:" + lines[0].listening
    const native = Buffer.from("midnight:transaction[v1]:payload")
    const extrinsic = "0x" + Buffer.concat([Buffer.from([4, 5, 9]), native]).toString("hex")
    const call = (method, params, id = 1) => ({ jsonrpc: "2.0", id, method, params })
    const post = body => fetch(url, { method: "POST", body: JSON.stringify(body) }).then(reply => reply.text())
    await post(call("chain_getBlockHash", [0]))
    await post(call("author_submitExtrinsic", [extrinsic]))
    await post([call("chain_getBlockHash", [0]), call("author_submitExtrinsic", [extrinsic], 2)])
    await post(call("author_submitAndWatchExtrinsic", ["0x0102"]))
    const digest = bytes => createHash("sha256").update(bytes).digest("hex")
    await until(() => lines.length === 4)
    assert.deepEqual(lines.slice(1).map(line => line.forwarded), [digest(native), digest(native), digest(Buffer.from([1, 2]))])
    assert.equal(received.length, 4)
  } finally { relay.kill(); node.close() }
})

test("node status names each state from its own stack, pins and chain", async () => {
  process.env.HOME = join(work, "home")
  const status = (all, chain = {}) => {
    const answers = { genesis: "0x" + pins.policy.genesis, specVersion: pins.policy.specVersion,
      transactionVersion: pins.policy.transactionVersion, number: "0x7", ...chain }
    const docker = (kind, _, target) => {
      if (chain.down) throw Object.assign(Error(), { stderr: "Cannot connect to the Docker daemon" })
      if (!all[kind + " " + target]) throw Object.assign(Error(), { stderr: "Error: No such object" })
      return JSON.stringify([all[kind + " " + target]])
    }
    return nodeStatus(pins, docker, async (_, method) => {
      if (chain.silent) throw Error("refused")
      return { chain_getBlockHash: answers.genesis, chain_getFinalizedHead: "0x1" }[method] ??
        (method === "chain_getBlockHash" ? null : answers)
    })
  }
  assert.deepEqual(await status(resources()), { state: "ready", height: 7 })
  for (const [chain, state] of [[{ silent: true }, "starting"], [{ genesis: null }, "starting"], [{ number: "0x0" }, "starting"],
    [{ genesis: "0xother" }, "incompatible"], [{ specVersion: 9 }, "incompatible"], [{ transactionVersion: 9 }, "incompatible"]])
    assert.equal((await status(resources(), chain)).state, state, JSON.stringify(chain))
  assert.equal((await status({})).state, "stopped")
  const stopped = resources()
  stopped["container " + names.node].State.Running = false
  assert.equal((await status(stopped)).state, "stopped")
  const old = resources()
  old["container " + names.node].Config.Labels = { "org.noctium.local": stack, "org.noctium.local.plan": "c".repeat(64) }
  assert.equal((await status(old)).state, "incompatible")
  await assert.rejects(status(resources(), { down: true }), /Docker does not answer/)
})

test("a packed project import identifies the installed managed node", async t => {
  const { tmpdir } = await import("node:os")
  const app = realpathSync(mkdtempSync(join(tmpdir(), "noctium-host-")))
  t.after(() => rmSync(app, { recursive: true, force: true }))
  const kit = installed()
  const expected = await supervisor("nodeIdentity", resources())
  assert.equal(expected.status, 0, expected.stderr)
  const run = (command, args) => {
    const result = spawnSync(command, args, { cwd: app, encoding: "utf8", timeout: 30000,
      env: { ...process.env, HOME: join(work, "home"), PATH: join(work, "bin") + ":" + process.env.PATH } })
    assert.equal(result.status, 0, result.stderr)
    return result.stdout.trim()
  }
  const archive = run("npm", ["pack", "--offline", "--ignore-scripts", "--silent", join(process.cwd(), "sdk/node")])
  run("npm", ["install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund", "./" + archive])
  save(join(app, "client"), `#!${process.execPath}
const lines = require("node:readline").createInterface({ input: process.stdin })
let asked = false
lines.on("line", line => {
  if (asked) { console.log(JSON.stringify({ view: JSON.parse(line) })); lines.close(); process.stdin.destroy() }
  else { asked = true; console.log('{"identify":true}') }
})
`, 0o755)
  const answer = run(process.execPath, ["--input-type=module", "-e", `
    import { openProject } from "@noctium/node/project"
    const project = openProject({ project: process.cwd(), parameters: process.cwd(),
      client: process.cwd() + "/client", installation: ${JSON.stringify(kit)} })
    console.log(JSON.stringify(await project.read()))
  `])
  assert.deepEqual(JSON.parse(answer), { identity: JSON.parse(expected.stdout) })
})

test("the installed supervisor needs an absolute installation root", () => {
  assert.throws(() => openProject({ project: work, parameters: work, client: work, installation: "relative" }), /absolute/)
})
