import { spawnSync } from "node:child_process"
import { randomInt } from "node:crypto"
import assert from "node:assert/strict"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { resolve } from "node:path"
import { supported } from "../scripts/project-receipts.mjs"
import { localnet } from "../scripts/project-localnet.ts"
import { answerWitnesses } from "../scripts/project-witnesses.mjs"

for (const args of [["--witnesses"], ["--witnesses", "--save-evidence"], ["--witnesses", "a", "--witnesses", "b"],
                    ["--test", "test", "--save-evidence"], ["--save-evidence", "--test", "test"]])
  await assert.rejects(localnet(".", args), /Usage: noctium localnet/)

const name = "findSecret"
const entry = { name: "claim", nativePlanFile: "plan", nativeCircuitFile: "circuit" }
const metadata = { contracts: [{ name: "Gate", entrypoints: [entry] }], hostWitnessPlans: [
  { contract: "Gate", entrypoint: "claim", target: "entrypoint", bindingFile: "binding", controlFile: "control" }
] }
const provider = { name, operation: "secret.v1", capability: "wallet",
  parameters: [{ name: "minimum", type: "UIntRange<256>" }], resultType: "UIntRange<4294967296>" }
const binding = { calls: [{ name, ordinal: "0", inputs: ["privateSlot"], resultType: provider.resultType }] }
const artifacts = { plan: { state: [] }, control: { witnesses: [provider] }, binding }
const inspect = enabled => supported(metadata, file => artifacts[file], enabled).operations
assert.throws(() => inspect(false), /host witness findSecret/)
const operations = inspect(true)
const row = { operation: "claim", inputs: { privateSlot: "43" },
  walletCalls: [{ name, ordinal: 0, arguments: { minimum: "42" } }] }
mkdirSync("build/experiments", { recursive: true })
const dir = mkdtempSync(resolve("build/experiments/witness-"))
try {
  const file = resolve(dir, "wallet.mjs")
  function invoke(body, timeout = 5000) {
    writeFileSync(file, "export async function findSecret({minimum}, request) { " + body + " }")
    const call = structuredClone(row)
    answerWitnesses([call], operations, file, timeout)
    return call.inputs.privateSlot
  }
  assert.equal(invoke('if (minimum !== 42n || request.operation !== "secret.v1" || request.capability !== "wallet") throw Error(); return 4294967295n'), "4294967295")
  assert.equal(invoke("return 0n"), "0")
  assert.throws(() => invoke("return 3456789123"), /findSecret.*type/)
  assert.throws(() => invoke("return 4294967296n"), /findSecret.*range/)
  assert.throws(() => invoke("return -1n"), /findSecret.*range/)
  assert.throws(() => invoke('throw Error("3456789123")'), { message: "Wallet callback findSecret failed." })
  assert.throws(() => invoke("return new Promise(() => {})", 800), /findSecret.*timed out/)
  assert.throws(() => invoke("for (;;) {}", 800), /findSecret.*timed out/)
  writeFileSync(file, "export const other = () => 1n")
  assert.throws(() => answerWitnesses([row], operations, file), /findSecret.*missing/)
  assert.throws(() => answerWitnesses([row], operations, file + ".missing"), /findSecret.*failed/)
  assert.throws(() => answerWitnesses([{ ...row, walletCalls: [{ name, ordinal: 1 }] }], operations, file), /findSecret.*binding/)
  assert.equal(row.inputs.privateSlot, "43")
  const secret = String(randomInt(1000000000, 4294967296))
  writeFileSync(file, `export function findSecret() {
    console.log(process.env.TEST_WALLET_VALUE)
    console.error(process.env.TEST_WALLET_VALUE)
    throw Error(process.env.TEST_WALLET_VALUE)
  }`)
  const script = `import { answerWitnesses } from "./scripts/project-witnesses.mjs"
    answerWitnesses([${JSON.stringify(row)}], ${JSON.stringify(operations)}, ${JSON.stringify(file)})`
  const result = spawnSync(process.execPath, ["--input-type=module", "-e", script],
    { encoding: "utf8", env: { ...process.env, TEST_WALLET_VALUE: secret } })
  assert.equal(result.status, 1)
  assert.ok(!(result.stdout + result.stderr).includes(secret), "private reply in callback failure output")
  assert.match(result.stderr, /Wallet callback findSecret failed/)
  function scalar(type, body) {
    provider.resultType = type
    binding.calls[0].resultType = type
    return invoke(body)
  }
  assert.equal(scalar("Bool", "return true"), true)
  assert.throws(() => scalar("Bool", "return 1n"), /findSecret.*type/)
  assert.deepEqual(scalar("Bytes<2>", "return Uint8Array.of(3, 7)"), { kind: "bytes", values: [3, 7] })
  assert.throws(() => scalar("Bytes<2>", "return Uint8Array.of(3)"), /findSecret.*length/)
  assert.equal(scalar("Native", "return 9007199254740993n"), "9007199254740993")
  assert.throws(() => scalar("Native", "return 1n << 255n"), /findSecret.*range/)
  console.log("PASS typed wallet reply, request, private slot, range, timeout, throw and missing callback")
} finally {
  rmSync(dir, { recursive: true, force: true })
}
