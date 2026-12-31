import assert from "node:assert/strict"
import {appendFileSync, existsSync, readFileSync, renameSync, writeFileSync} from "node:fs"
import {join} from "node:path"
import {isMainThread, Worker, workerData} from "node:worker_threads"
import {protocolVersions} from "../dist/index.js"
import {openTransactionHost, openRecoveryHost} from "../dist/transaction-host.js"
import {driveNativeWitness, nativeAttempt} from "../../node/transaction.mjs"
import {binding, client, schema} from "./generated/PrivateReads.WalletReads.advance.ts"
import {privateReads} from "./private-reads.mjs"
import {stepReply} from "./transaction-reply.mjs"

const contractAddress = "a".repeat(64)
const planSha256 = "e".repeat(64)
const stateSha256 = "f".repeat(64)
const metadata = {...protocolVersions, binding, contractAddress}
const generated = {binding, result: schema.result, state: schema.state}
const options = {signal: new AbortController().signal, async onProgress() {}}
const encode = value => Buffer.from(JSON.stringify(value))

async function run({directory, stop, fault}) {
  let index = 0
  const file = key => join(directory, key)
  const log = line => appendFileSync(file("events"), line + "\n")
  const load = key => existsSync(file(key)) ? JSON.parse(readFileSync(file(key))) : undefined
  function save(key, value) {
    const temp = file(key + "." + process.pid)
    writeFileSync(temp, encode(value))
    renameSync(temp, file(key))
  }
  globalThis.stopAfter = (label, result) => {
    if (stop === "list") appendFileSync(file("steps"), label + "\n")
    if (++index === stop) {
      log("stopped " + label)
      process.exit(0)
    }
    return result
  }
  for (const event of ["Deploy", "Call"]) {
    const call = event === "Call"
    const attemptId = (call ? "c" : "b").repeat(64)
    const transactionId = (call ? "d" : "9").repeat(64)
    const identity = {profile: binding.profile, attemptId, contractAddress, event}
    const action = {...identity, entrypoint: call ? binding.entrypoint : null,
      intentSha256: "8".repeat(64), networkId: "undeployed", maxDust: "100000"}
    const checkpoint = event + ".checkpoint"
    const record = event + ".journal"
    const submitted = event + ".submitted"
    const privateValues = []
    const reads = privateReads(attemptId, {count: 2, onRead(index) { log("read " + index) }})
    const context = () => ({...identity, transactionId, privateValues})
    const wallet = (operation, requestId) => encode({...action, abiVersion: 1, status: "need_host",
      capability: "wallet", operation, requestId})
    function open(saved) {
      let pending = true
      const reply = phase => stepReply(identity, transactionId, stateSha256, phase)
      function persist(phase) {
        save(record, {...(saved ?? context()), phase})
        globalThis.stopAfter(event + " persist " + phase)
        return reply(phase)
      }
      const native = {
        recoveryContext: () => encode(context()),
        advance() {
          log(event + " restore")
          const {phase, ...body} = load(record)
          assert.deepEqual(body, saved)
          return reply(phase)
        },
        command(command) {
          log(event + " " + command)
          if (command === "prepare") return wallet("funding.native.v1", "1")
          if (command === "submit") {
            assert.deepEqual(load(checkpoint), context())
            persist("Submitted")
            return encode({abiVersion: 1, profile: binding.profile, status: "need_host", operation: "chain.submit.v1"})
          }
          if (command === "observe") {
            if (!load(submitted)) throw Error("no acknowledgement")
            if (pending) {
              pending = false
              return reply("Submitted")
            }
            if (load(record).phase === "Committed") return reply("Committed")
            return persist("AwaitingCas")
          }
          assert.equal(command, "commit")
          const row = load(record)
          if (row.phase === "Committed") return reply("Committed")
          assert.equal(row.phase, "AwaitingCas")
          return persist("Committed")
        },
        resolve(bytes) {
          const {operation} = JSON.parse(bytes)
          if (operation === "funding.native.v1") return wallet("approval.sign.v1", "2")
          if (operation === "approval.sign.v1") return reply("Prepared")
          assert.equal(operation, "chain.submit.v1")
          log(event + " broadcast")
          writeFileSync(file(submitted), encode(transactionId), {flag: "wx"})
          globalThis.stopAfter(event + " broadcast")
          if (call && fault === "lost") return persist("Uncertain")
          return reply("Submitted")
        }
      }
      const transaction = nativeAttempt({...action, client: native,
        async approve(request) { log(event + " " + request.operation); return true },
        async checkpoint({context, ...fields}) {
          const body = JSON.parse(context)
          assert.deepEqual({...fields, profile: binding.profile, privateValues}, body)
          save(checkpoint, body)
          save(record, {...body, phase: "Prepared"})
          globalThis.stopAfter(event + " checkpoint")
        }})
      return {attemptId, result: null, transaction, close() {},
        identity: {attemptId, transactionId, contractAddress, planSha256},
        readCell(request) {
          assert.deepEqual(request, {abiVersion: 1, name: "count", keys: [], planSha256, stateSha256})
          assert.equal(load(record).phase, "Committed")
          return {abiVersion: 1, kind: "cell", value: "1"}
        }}
    }
    function check(receipt) {
      assert.deepEqual(receipt, {attemptId, transactionId, contractAddress, finalizedHeight: 7n,
        finalizedHash: "1".repeat(64), contractStateSha256: stateSha256})
      assert.equal(load(submitted), transactionId)
      assert.equal(load(record).phase, "Committed")
      log(event + " receipt")
    }
    if (!load(checkpoint)) {
      const fresh = openTransactionHost(generated, {metadata, close() {},
        async openDeployment() { return open() },
        async openCall(input) {
          await driveNativeWitness(reads.witness, reads.context, input, options.signal)
          assert.deepEqual(reads.replies, ["5", "9"])
          privateValues.push(...reads.values)
          return open()
        }})
      const app = client(fresh.host, ["transact"], fresh.transport)
      try {
        if (call && fault === "lost") {
          await assert.rejects(app.submit(reads.input, options), {code: "uncertain", attemptId})
          log("Call uncertain")
          await assert.rejects(app.submit(reads.input), {code: "unavailable_capability"})
          return
        }
        check(call ? (await app.submit(reads.input, options)).receipt : await app.deploy({}, options))
      } finally {
        reads.close()
        await fresh.close()
      }
      if (!call) continue
    }
    const saved = load(checkpoint)
    const recovery = openRecoveryHost(generated, {metadata, attemptId: saved.attemptId,
      async openRecovery() { return open(saved) }, close() {}})
    const reader = client(recovery.host, ["recover", "read"], recovery.transport)
    try {
      if (!load(submitted)) {
        await assert.rejects(reader.recover(saved.attemptId, options), {code: "uncertain", attemptId})
        await assert.rejects(reader.read(), {code: "unavailable_capability"})
        log(event + " uncertain")
        return
      }
      check(await reader.recover(saved.attemptId, options))
      if (call) {
        assert.deepEqual(await reader.read(), {count: 1n})
        log("read back")
      }
    } finally { await recovery.close() }
  }
}

if (isMainThread) new Worker(new URL(import.meta.url), {workerData: JSON.parse(process.argv[2])})
else await run(workerData)
