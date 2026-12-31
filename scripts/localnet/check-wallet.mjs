import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { randomInt } from "node:crypto"
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { cli, scratch } from "../project-host.ts"
import { finalizedRows } from "../project-receipts.mjs"

const secret = String(randomInt(1000000000, 4294967296))
mkdirSync(scratch, { recursive: true })
const project = mkdtempSync(join(scratch, "wallet-test-"))
const module = join(project, "wallet.mjs")
const record = join(project, "localnet.txt")

function checkPrivate(output) {
  assert.ok(!output.includes(secret), "private reply in localnet output")
  for (const item of readdirSync(project, { recursive: true, withFileTypes: true })) {
    if (item.isFile()) assert.ok(!readFileSync(join(item.parentPath, item.name)).includes(secret),
      "private reply in a project file")
  }
}

function run() {
  const result = spawnSync(cli, ["localnet", project, "--witnesses", module, "--save-evidence"], {
    env: { ...process.env, TEST_WALLET_VALUE: secret }, encoding: "utf8"
  })
  checkPrivate(result.stdout + result.stderr)
  return result
}

try {
  cpSync("tests/LocalnetWitness", project, { recursive: true })
  for (const [body, reason] of [
    ["return Number(process.env.TEST_WALLET_VALUE)", "wrong type"],
    ["return 4294967296n", "outside the range"],
    ["console.error(process.env.TEST_WALLET_VALUE); throw Error(process.env.TEST_WALLET_VALUE)", "failed"],
    ["return new Promise(() => {})", "timed out"],
    [null, "missing"],
    ["return 1n", "compiled test sequence"]
  ]) {
    writeFileSync(module, body ? "export function findSecret() { " + body + " }" : "export {}")
    const result = run()
    assert.equal(result.status, 1, result.stderr)
    assert.match(result.stderr, new RegExp("findSecret.*" + reason))
    assert.doesNotMatch(result.stdout, /finalized|provingMs=/)
    assert.ok(!existsSync(record) && !existsSync(join(project, "keys")))
    console.log("PASS refused before deployment", reason)
  }
  if (!process.argv.includes("--refusals")) {
    const wallet = readFileSync("tests/LocalnetWitness/wallet.mjs", "utf8")
    writeFileSync(module, wallet + "\nconsole.log(process.env.TEST_WALLET_VALUE)\nconsole.error(process.env.TEST_WALLET_VALUE)\n")
    const result = run()
    assert.equal(result.status, 0, result.stderr)
    const text = readFileSync(record, "utf8")
    assert.ok(result.stdout.includes(text))
    assert.deepEqual(finalizedRows(text).additionalCalls, [])
    assert.match(text, /^call 1 claim provingMs=\d+ rows=[1-9]\d* k=\d+ fee=\d+ peakRssBytes=[1-9]\d*$/m)
    assert.match(text, /^ledger step 0 {"last":"0"}$/m)
    assert.match(text, /^ledger step 1 {"last":"42"}$/m)
    assert.ok(readFileSync(join(project, "keys/Gate.claim.verifier")).length)
    process.stdout.write(text)
  }
} finally {
  rmSync(project, { recursive: true, force: true })
}
