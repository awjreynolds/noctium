import test from "node:test"
import {throws} from "node:assert/strict"
import {checkFreshReply} from "./fresh-reply.mjs"

const localnet = {exactState: true, broadcasts: 1, privateCommits: 1, recoveredWithoutReproof: true, alteredStateRefused: true}
const report = {passed: true, localnet}

test("only a broadcast starts recovery", () => {
  checkFreshReply({cut: "broadcast"}, false)
  throws(() => checkFreshReply({cut: "persisted"}, false), /missing broadcast/)
})

test("fresh recovery requires exact state and a single broadcast and commit", () => {
  checkFreshReply(report, true)
  for (const key of Object.keys(localnet)) {
    const changed = {...localnet, [key]: localnet[key] === true ? false : 2}
    throws(() => checkFreshReply({...report, localnet: changed}, true), /invalid recovery/)
  }
})

test("private outputs fail before the worker posts a reply", () => {
  for (const extra of [{result: 14}, {privateCallResult: "14"}, {error: "237"}, {journal: []}])
    throws(() => checkFreshReply({...report, localnet: {...localnet, ...extra}}, true), /private worker reply/)
})

test("the Chrome run recovered one lost answer on the deployed contract", async () => {
  const {readFile} = await import("node:fs/promises")
  const {strictEqual, notStrictEqual, match} = await import("node:assert/strict")
  const record = JSON.parse(await readFile(new URL("./fresh-localnet.json", import.meta.url), "utf8"))
  checkFreshReply(record, true)
  strictEqual(record.workerRestarted, true)
  strictEqual(record.lostBroadcastReply, true)
  strictEqual(record.deploymentAndCallSubmissions, 2)
  const {deployment, receipt} = record.localnet
  strictEqual(deployment.event, "Deploy")
  strictEqual(receipt.event, "Call")
  strictEqual(deployment.contractAddress, receipt.contractAddress)
  notStrictEqual(deployment.transactionId, receipt.transactionId)
  notStrictEqual(deployment.contractStateSha256, receipt.contractStateSha256)
  strictEqual(BigInt(receipt.height) > BigInt(deployment.height), true)
  for (const row of [deployment, receipt]) {
    strictEqual(row.finalizedHash, row.blockHash)
    strictEqual(row.finalizedHeight, row.height)
    for (const field of [row.transactionId, row.contractAddress, row.blockHash, row.contractStateSha256])
      match(field, /^[a-f0-9]{64}$/)
  }
})
