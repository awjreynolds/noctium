import assert from "node:assert/strict"
import { test } from "node:test"
import { entrypoint, fixedBytes, integer, noResult, protocolVersions, record, recoveryTransport } from "@noctium/sdk"

const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "Test.Read", entrypoint: "read"}
const capabilities = ["recover", "read"]
const host = {...protocolVersions, binding, capabilities}
const state = record({first: integer(256n), second: integer(256n)})
const client = entrypoint(binding, {
  public: record({}), private: record({}), witnesses: {}, constructor: record({}), result: noResult, state
})
const attemptId = "e".repeat(64)
const transactionId = "f".repeat(64)
const contractAddress = "1".repeat(64)
const planSha256 = "5".repeat(64)
const receipt = {attemptId, transactionId, contractAddress, finalizedHeight: 7n,
  finalizedHash: "a".repeat(64), contractStateSha256: "b".repeat(64)}

for (const stage of ["method", "provider", "value"]) {
  test(`a recovery started by the first cell ${stage} revokes the ongoing read`, async () => {
    const requests = []
    let latest
    let supersede = false
    let resolveReceipt
    const startRecovery = () => {
      supersede = false
      latest = app.recover(attemptId)
    }
    const source = {
      attemptId, transactionId, contractAddress, planSha256,
      recover(id) {
        assert.equal(id, transactionId)
        return new Promise(resolve => { resolveReceipt = resolve })
      },
      get readCell() {
        if (supersede && stage === "method") startRecovery()
        return function ({name, stateSha256}) {
          assert.equal(this, source)
          requests.push(name)
          assert.equal(stateSha256, receipt.contractStateSha256)
          if (supersede && stage === "provider") startRecovery()
          return {abiVersion: protocolVersions.abiVersion, kind: "cell", get value() {
            if (supersede && stage === "value") startRecovery()
            return name === "first" ? "14" : "15"
          }}
        }
      }
    }
    const app = client(host, capabilities, recoveryTransport(state, source))
    const first = app.recover(attemptId)
    resolveReceipt(receipt)
    await first

    supersede = true
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    const beforeRecovery = stage === "method" ? [] : ["first"]
    assert.deepEqual(requests, beforeRecovery)
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    assert.deepEqual(requests, beforeRecovery)

    resolveReceipt(receipt)
    await latest
    assert.deepEqual(await app.read(), {first: 14n, second: 15n})
    assert.deepEqual(requests, [...beforeRecovery, "first", "second"])
  })
}

for (const replacement of [false, true]) {
  test(`aborting the original signal during a read stops dispatch (replacement: ${replacement})`, async () => {
    const controller = new AbortController()
    const options = {signal: controller.signal}
    const requests = []
    let abort = true
    const app = client(host, capabilities, recoveryTransport(state, {
      attemptId, transactionId, contractAddress, planSha256,
      async recover() { return receipt },
      readCell({name}) {
        requests.push(name)
        if (abort) {
          if (replacement) options.signal = new AbortController().signal
          controller.abort()
        }
        return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: "14"}
      }
    }))
    await app.recover(attemptId)
    await assert.rejects(app.read(options), {code: "cancelled"})
    assert.deepEqual(requests, ["first"])

    abort = false
    assert.deepEqual(await app.read(), {first: 14n, second: 14n})
    assert.deepEqual(requests, ["first", "first", "second"])
  })
}

test("a superseded read stops before the next reply getter", async () => {
  let latest
  const accessed = []
  const app = client(host, capabilities, recoveryTransport(state, {
    attemptId, transactionId, contractAddress, planSha256,
    async recover() { return receipt },
    readCell() {
      return {
        get kind() {
          accessed.push("kind")
          latest = app.recover(attemptId)
          return "cell"
        },
        get abiVersion() { accessed.push("abiVersion"); return protocolVersions.abiVersion },
        value: "14"
      }
    }
  }))
  await app.recover(attemptId)
  await assert.rejects(app.read(), {code: "unavailable_capability"})
  assert.deepEqual(accessed, ["kind"])
  await latest
})

for (const missing of ["kind", "abiVersion", "value"]) {
  test(`a missing ${missing} is a malformed cell reply`, async () => {
    const app = client(host, capabilities, recoveryTransport(state, {
      attemptId, transactionId, contractAddress, planSha256,
      async recover() { return receipt },
      readCell() {
        const cell = {kind: "cell", abiVersion: protocolVersions.abiVersion, value: "14"}
        delete cell[missing]
        return cell
      }
    }))
    await app.recover(attemptId)
    await assert.rejects(app.read(), {code: "invalid_reply"})
  })
}

for (const stage of ["method", "provider", "has", "kind", "abiVersion", "value"]) {
  for (const interruption of ["recovery", "abort", "none"]) {
    test(`a throwing ${stage} respects ${interruption} before mapping the error`, async () => {
      const controller = new AbortController()
      const requests = []
      let interrupt = false
      let latest
      const stopAndThrow = () => {
        if (interruption === "recovery") latest = app.recover(attemptId)
        else if (interruption === "abort") controller.abort()
        throw new Error("cell provider failed")
      }
      const app = client(host, capabilities, recoveryTransport(state, {
        attemptId, transactionId, contractAddress, planSha256,
        async recover() { return receipt },
        get readCell() {
          if (interrupt && stage === "method") stopAndThrow()
          return ({name}) => {
            requests.push(name)
            if (interrupt && stage === "provider") stopAndThrow()
            const cell = {abiVersion: protocolVersions.abiVersion, kind: "cell", value: "14"}
            if (!interrupt) return cell
            return new Proxy(cell, {
              has(target, key) {
                if (stage === "has") stopAndThrow()
                return Reflect.has(target, key)
              },
              get(target, key) {
                if (stage === key) stopAndThrow()
                return Reflect.get(target, key)
              }
            })
          }
        }
      }))
      await app.recover(attemptId)

      interrupt = true
      const code = {recovery: "unavailable_capability", abort: "cancelled", none: "provider_failed"}[interruption]
      await assert.rejects(app.read({signal: controller.signal}), error =>
        error.code === code && !error.message.includes("cell provider failed"))
      assert.deepEqual(requests, stage === "method" ? [] : ["first"])
      if (latest) await latest
      interrupt = false
      assert.deepEqual(await app.read(), {first: 14n, second: 14n})
    })
  }
}

for (const stage of ["queued", "decode"]) {
  test(`a ${stage} recovery revokes the generated binding before releasing decoded state`, async () => {
    const state = record({data: fixedBytes(1)})
    const connect = entrypoint(binding, {
      public: record({}), private: record({}), witnesses: {}, constructor: record({}), result: noResult, state
    })
    let latest
    let interrupt = true
    let decodes = 0
    const app = connect(host, capabilities, recoveryTransport(state, {
      attemptId, transactionId, contractAddress, planSha256,
      async recover() { return receipt },
      readCell() {
        if (interrupt && stage === "queued") queueMicrotask(() => { latest = app.recover(attemptId) })
        return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: {
          kind: "bytes",
          get values() {
            decodes++
            if (interrupt && stage === "decode") latest = app.recover(attemptId)
            return [14]
          }
        }}
      }
    }))
    await app.recover(attemptId)

    await assert.rejects(app.read(), {code: "unavailable_capability"})
    assert.equal(decodes, stage === "queued" ? 0 : 1)
    assert.ok(latest)
    await latest

    interrupt = false
    assert.deepEqual(await app.read(), {data: new Uint8Array([14])})
  })
}

for (const abortOriginal of [true, false]) {
  test(`recovery follows the original signal after replacement (original aborted: ${abortOriginal})`, async () => {
    const original = new AbortController()
    const replacement = new AbortController()
    const options = {signal: original.signal}
    let resolveReceipt
    let requests = 0
    const app = client(host, capabilities, recoveryTransport(state, {
      attemptId, transactionId, contractAddress, planSha256,
      recover(id, {signal}) {
        assert.equal(id, transactionId)
        assert.equal(signal, original.signal)
        return new Promise(resolve => { resolveReceipt = resolve })
      },
      readCell() {
        requests++
        return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: "14"}
      }
    }))
    const recovery = app.recover(attemptId, options)
    options.signal = replacement.signal
    const aborted = abortOriginal ? original : replacement
    aborted.abort()
    resolveReceipt(receipt)
    if (abortOriginal) {
      await assert.rejects(recovery, {code: "uncertain", attemptId})
      await assert.rejects(app.read(), {code: "unavailable_capability"})
      assert.equal(requests, 0)
    } else {
      assert.deepEqual(await recovery, receipt)
      assert.deepEqual(await app.read(), {first: 14n, second: 14n})
      assert.equal(requests, 2)
    }
  })
}
