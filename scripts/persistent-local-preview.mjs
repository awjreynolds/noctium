import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { sessionDirectory } from "../sdk/node/project.mjs"

const experiments = resolve(import.meta.dirname, "../build/experiments")
mkdirSync(experiments, { recursive: true })
const parent = mkdtempSync(join(experiments, "preview-"))
const project = join(parent, "Preview")
const saved = "8716201"
const sequence = "8716202"
const wrong = "8716203"

function command(cwd, words, inputs, interactive = false) {
  const result = spawnSync("/bin/sh", ["-c", 'cat | noctium "$@" 3<&0 ' + (interactive ? "</dev/tty" : "</dev/null"), "preview", ...words], {
    cwd, input: JSON.stringify(inputs), encoding: "utf8",
    stdio: ["pipe", interactive ? "inherit" : "pipe", interactive ? "inherit" : "pipe"],
  })
  assert.ifError(result.error)
  const output = (result.stdout ?? "") + (result.stderr ?? "")
  for (const marker of [saved, sequence, wrong]) assert.ok(!output.includes(marker), "private value in preview output")
  return { status: result.status, output }
}

assert.equal(command(parent, ["new", "Preview"]).status, 0)
const token = readFileSync(new URL("../tests/LocalnetToken/Contract.lean", import.meta.url), "utf8")
  .replace("cell nonce : UInt 8", "cell nonce : UInt 32")
  .replaceAll("public sequence : UInt 8", "private sequence : UInt 32")
  .replaceAll("cast(UInt 8, add(previous", "cast(UInt 32, add(previous")
writeFileSync(join(project, "Contract.lean"), token)
console.log("Local preview project " + project)
assert.equal(command(project, ["deploy", "--authority", "locked"], { cap_: "100", Wallet_nonce: saved }, true).status, 0)
const journal = join(sessionDirectory(project), "state.json")
const before = readFileSync(journal)
const mint = { recipient: "7", amount: "100", sequence }
for (const [name, inputs, status, expected] of [
  ["mint", mint, 0, /supply "0" -> "100"/],
  ["mint", { ...mint, sequence: wrong }, 1, /token sequence must advance/],
  ["mint", { ...mint, amount: "101" }, 1, /mint exceeds cap/],
  ["missing", mint, 1, /Unknown operation/],
  ["mint", { sequence }, 1, /Missing input/],
]) {
  const result = command(project, ["preview", name], inputs)
  assert.equal(result.status, status, result.output)
  assert.match(result.output, expected)
  if (name === "mint" && inputs.amount) assert.match(result.output, /finalized height [0-9]+/)
  assert.match(result.output, /State can change/)
  assert.doesNotMatch(result.output, /Type yes|DUST cost/)
  assert.ok(before.equals(readFileSync(journal)), "preview changed the private journal")
}
console.log("Preview changed no journal bytes and printed no private markers.")
