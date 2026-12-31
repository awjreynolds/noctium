import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { randomInt } from "node:crypto"
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { compile } from "../project-build.ts"
import { recordSequence, replayRows } from "../project-localnet.ts"
import { cli, runnerPath, scratch } from "../project-host.ts"
import { finalizedRows, sequenceConfig } from "../project-receipts.mjs"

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

function ownerProject(dir) {
  const authorize = `  public signer : Bytes32
  private sequence : UInt 8
  read private Wallet.secret as secret
  read private Wallet.count as previous
  assert sequence == cast(UInt 8, add(previous, uint(1))), "counter must advance"
  stage Wallet.count := sequence
  assert signer == persistentHash32(secret), "wrong signer"
end`
  const contract = readFileSync("examples/Owned/Contract.lean", "utf8")
    .replace("sealed cell owner", "cell owner")
    .replace("initialize supply := 0", "initialize supply := 0\n    insert balances[ownerHash] := 0")
    .replace("noctium_circuit mintInputs where\n  private secret : Bytes32", `noctium_private_state Wallet where
  cell secret : Bytes32
  cell count : UInt 8
end

noctium_witness_circuit mintInputs where`)
    .replace("end\n\nnoctium_circuit transferInputs", `${authorize}

noctium_witness_circuit changeOwner where
  public next : Bytes32
${authorize}

noctium_circuit transferInputs`)
    .replace("persistentHash32(secret) == expected", "signer == expected")
    .replace("  entry transfer uses", `  entry transferOwner uses changeOwner where
    read owner as expected
    assert signer == expected, "not the owner"
    write owner := next
  end
  entry transfer uses`)
  const helpers = readFileSync("examples/Owned/Tests.lean", "utf8").split("private def start")[0]
  mkdirSync(dir)
  writeFileSync(join(dir, "Contract.lean"), contract)
  writeFileSync(join(dir, "Tests.lean"), helpers + `def tests : List Test := [
  unit "two owners" do
    let alice ← Mine.deploy (account 11) (Wallet_secret := key 11) (Wallet_count := 51)
    let bob ← Mine.deploy (account 11) (Wallet_secret := key 22) (Wallet_count := 71)
    let a ← call alice (Mine.mint (account 11) 4 (account 11) 52)
    let b ← refuse { a with wallet := bob.wallet } "not the owner" (Mine.mint (account 11) 9 (account 22) 72)
    unless Mine.supply b == some 4 && Mine.Wallet_count b == some 71 do throw "refusal changed state"
    let c ← call { b with wallet := a.wallet } (Mine.transferOwner (account 22) (account 11) 53)
    unless Mine.Wallet_count c == some 53 do throw "wrong first wallet"
    let d ← call { c with wallet := b.wallet } (Mine.mint (account 11) 6 (account 22) 72)
    unless Mine.supply d == some 10 && Mine.Wallet_count d == some 72 do throw "wrong second wallet"
]
`)
}

function ownerRun(command, args, options = {}) {
  const result = spawnSync(command, args, { encoding: "utf8", ...options })
  const output = result.stdout + result.stderr
  for (const byte of [11, 22]) {
    for (const sentinel of [byte.toString(16).padStart(2, "0").repeat(32), Array(32).fill(byte).join(",")])
      assert.ok(!output.replaceAll(" ", "").includes(sentinel), "private owner key in output")
  }
  assert.equal(result.status, 0, output)
  process.stdout.write(result.stdout)
  return result.stdout
}

async function owners(offline) {
  const dir = join(project, "owners")
  ownerProject(dir)
  ownerRun(cli, ["test", dir, "--match", "two owners"])
  if (offline) {
    const work = join(project, "proofs")
    mkdirSync(work)
    const { artifacts, params, name } = await compile(dir, work)
    const rows = recordSequence(dir, dir, work, "two owners")
    const calls = rows.filter(row => !("deployed" in row))
    const sequence = sequenceConfig(calls, name)
    assert.deepEqual(sequence.calls.map(c => c.walletId), [0, 1, 0, 1])
    assert.deepEqual(calls.map(c => c.refused), [false, true, false, false])
    const replay = replayRows(rows)
    ownerRun(runnerPath, ["replay", artifacts], { input: JSON.stringify(replay) })
    for (const call of replay.filter(row => row.operation && !row.refused)) {
      ownerRun(runnerPath, ["prove-one", artifacts], { input: JSON.stringify([call]),
        env: { ...process.env, MIDNIGHT_PP: params, MIDNIGHT_PARAM_SOURCE: "file:///unavailable/" } })
    }
    return
  }
  const text = ownerRun(cli, ["localnet", dir, "--test", "two owners"])
  const receipt = text.slice(text.indexOf("contractAddress="))
  assert.equal(finalizedRows(receipt).additionalCalls.length, 2)
  assert.match(receipt, /^call 2 refused locally before submission, expected refusal: "not the owner"$/m)
  for (const [index, operation] of [[1, "mint"], [3, "transferOwner"], [4, "mint"]])
    assert.match(receipt, new RegExp("^call " + index + " " + operation + " provingMs=", "m"))
  const ledger = [...receipt.matchAll(/^ledger step \d+ (.+)$/gm)].map(match => JSON.parse(match[1]))
  assert.deepEqual(ledger.map(row => row.supply), ["0", "4", "4", "4", "10"])
  assert.deepEqual(ledger[1], ledger[2])
  assert.notDeepEqual(ledger[2].owner, ledger[3].owner)
}

try {
  if (!process.argv.includes("--refusals")) await owners(process.argv.includes("--offline"))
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
  if (!process.argv.includes("--refusals") && !process.argv.includes("--offline")) {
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
