import assert from "node:assert/strict"
import { spawn } from "node:child_process"
import { once } from "node:events"
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { sessionDirectory } from "../sdk/node/project.mjs"
import { docker } from "./project-node.mjs"

const experiments = resolve(import.meta.dirname, "../build/experiments")
mkdirSync(experiments, { recursive: true })
const parent = mkdtempSync(join(experiments, "preview-"))
const project = join(parent, "Preview")
const saved = "8716201"
const sequence = "8716202"
const wrong = "8716203"

async function command(cwd, words, inputs, interactive = false) {
  const child = spawn("/bin/sh", ["-c", 'cat | noctium "$@" 3<&0 ' + (interactive ? "</dev/tty" : "</dev/null"), "preview", ...words], { cwd })
  const closed = once(child, "close")
  let stdout = "", stderr = ""
  child.stdout.setEncoding("utf8").on("data", chunk => { stdout += chunk })
  child.stderr.setEncoding("utf8").on("data", chunk => {
    stderr += chunk
    if (interactive) process.stderr.write(chunk)
  })
  child.stdin.end(JSON.stringify(inputs))
  const [status] = await closed
  const output = stdout + stderr
  for (const marker of [saved, sequence, wrong]) assert.ok(!output.includes(marker), "private value in command output")
  if (interactive) {
    assert.match(stderr, /DUST cost/)
    assert.match(stderr, /Type yes to send this transaction/)
  }
  return { status, output, stdout }
}

function submissions() {
  return docker("logs", "noctium-local-relay").split("\n").filter(line => line.includes('"forwarded"'))
}

async function read() {
  const result = await command(project, ["read"])
  assert.equal(result.status, 0, result.output)
  const fields = result.stdout.trim().split("\n").slice(3)
  return Object.fromEntries(fields.map(line => {
    const split = line.indexOf(" ")
    return [line.slice(0, split), JSON.parse(line.slice(split + 1))]
  }))
}

assert.equal((await command(parent, ["new", "Preview"])).status, 0)
const token = readFileSync(new URL("../tests/LocalnetToken/Contract.lean", import.meta.url), "utf8")
  .replace("cell nonce : UInt 8", "cell nonce : UInt 32")
  .replaceAll("public sequence : UInt 8", "private sequence : UInt 32")
  .replaceAll("cast(UInt 8, add(previous", "cast(UInt 32, add(previous")
  .replace("noctium_contract Token where", "noctium_circuit selfInputs where\n  public quantity : UInt 64\nend\n\nnoctium_contract Token where")
  .replace("  entry mint uses", '  entry credit uses selfInputs where\n    readSelf as own\n    mintUnshieldedTo(bytes32("self"), quantity, true, own) as mintedColor\n  end\n  entry mint uses')
writeFileSync(join(project, "Contract.lean"), token)
console.log("Local preview project " + project)
console.log("Retained session " + sessionDirectory(project))
const start = submissions().length
const deploy = await command(project, ["deploy", "--authority", "locked"], { cap_: "100", Wallet_nonce: saved }, true)
assert.equal(deploy.status, 0, deploy.output)
const expectedState = await read()
assert.deepEqual(Object.keys(expectedState).sort(), ["balances", "cap", "supply"])
const forwarded = submissions()
assert.equal(forwarded.length, start + 1)
const journal = join(sessionDirectory(project), "state.json")
const before = readFileSync(journal)
const mint = { recipient: "7", amount: "100", sequence }
for (const [name, inputs, status, expected] of [
  ["credit", { quantity: "17" }, 0, /Contract balance for unshielded token [0-9a-f]+: 0 -> 17/],
  ["mint", { ...mint, sequence: wrong }, 1, /token sequence must advance/],
  ["mint", { ...mint, amount: "101" }, 1, /mint exceeds cap/],
  ["missing", mint, 1, /Unknown operation/],
  ["mint", { sequence }, 1, /Missing input/],
  ["mint", mint, 0, /supply "0" -> "100"/],
]) {
  const result = await command(project, ["preview", name], inputs)
  assert.equal(result.status, status, result.output)
  assert.match(result.output, expected)
  if (name === "credit") {
    assert.match(result.output, /mint: 17/)
    assert.match(result.output, /spend claim: 17/)
    assert.doesNotMatch(result.output, /No public changes/)
  }
  if (name === "mint" && inputs.amount) assert.match(result.output, /finalized height [0-9]+/)
  assert.match(result.output, /State can change/)
  assert.match(result.output, /Not checked: proof, fee, transaction limits and acceptance by the node\./)
  assert.doesNotMatch(result.output, /Type yes|DUST cost/)
  assert.ok(before.equals(readFileSync(journal)), "preview changed the private journal")
  assert.deepEqual(submissions(), forwarded)
  if (inputs === mint) {
    for (const [, field, previous, after] of result.stdout.matchAll(/^(\w+) (.+) -> (.+)$/gm)) {
      assert.deepEqual(expectedState[field], JSON.parse(previous))
      expectedState[field] = JSON.parse(after)
    }
  }
}
const call = await command(project, ["call", "mint"], mint, true)
assert.equal(call.status, 0, call.output)
assert.deepEqual(await read(), expectedState)
assert.equal(submissions().length, forwarded.length + 1)
console.log("Preview matched every finalized field. Only deployment and call reached the relay.")
