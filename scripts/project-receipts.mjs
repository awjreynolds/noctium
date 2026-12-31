import { isDeepStrictEqual } from "node:util"

const scalar = type => typeof type === "string" && /^(Native|Bool|(UIntRange|Bytes)<[0-9]+>)$/.test(type)

function textStorage(kind) {
  if (kind.opaqueString === true || kind.cell === "OpaqueString") return true
  if (isDeepStrictEqual(kind.tree, { map: ["Bytes<32>", { scalar: "OpaqueString" }] })) return true
  return Array.isArray(kind.map) && kind.map.length === 2 && kind.map[0] === "OpaqueString" && scalar(kind.map[1])
}

export function supported(metadata, readArtifact, callbacks = false) {
  const { contracts, hostWitnessPlans = [] } = metadata
  if (contracts.length !== 1) throw Error("localnet expects one contract, found " + contracts.map(c => c.name).join(", "))
  const [{ name, entrypoints }] = contracts
  if (!entrypoints.length) throw Error("localnet " + name + ": expected at least one operation")
  const matched = new Set()
  const operations = entrypoints.map(entry => {
    const label = name + "." + entry.name
    const unsupported = reason => { throw Error("localnet unsupported " + label + ": " + reason) }
    const plan = readArtifact(entry.nativePlanFile)
    for (const { name, kind } of plan.state) {
      if (textStorage(kind) || scalar(kind.cell) || scalar(kind.tree?.set) || kind.tree?.counter === true) continue
      if (Array.isArray(kind.map) && kind.map.length === 2 && kind.map.every(scalar)) continue
      unsupported("state " + name + " " + JSON.stringify(kind))
    }
    if (plan.priorState || plan.continuations?.length || plan.constructor?.witness)
      unsupported("migration, continuation or constructor witness")
    const witness = hostWitnessPlans.find(w => w.target === "entrypoint" && w.contract === name && w.entrypoint === entry.name)
    const files = [["plan", entry.nativePlanFile], ["circuit", entry.nativeCircuitFile]]
    const providers = []
    if (witness) {
      matched.add(witness)
      for (const provider of readArtifact(witness.controlFile).witnesses) {
        if (provider.operation !== "private_state.read.v1") {
          if (!callbacks) unsupported("host witness " + provider.name + " needs localnet --witnesses FILE")
          if (!scalar(provider.resultType) || !provider.parameters.every(p => scalar(p.type)))
            unsupported("host witness " + provider.name + " needs scalar arguments and result")
          providers.push(provider)
          continue
        }
        if (!scalar(provider.resultType)) unsupported("private state " + provider.privateKey)
      }
      files.push(["witnessBinding", witness.bindingFile], ["witnessControl", witness.controlFile])
    }
    if (providers.length) return { entry, label, files, providers, bindings: readArtifact(witness.bindingFile).calls }
    return { entry, label, files }
  })
  const circuits = new Set([...matched].map(w => w.circuit))
  if (hostWitnessPlans.some(w => !matched.has(w) &&
      !(w.target === "standalone" && typeof w.circuit === "string" && circuits.has(w.circuit))))
    throw Error("localnet unsupported " + name + ": unmatched host witness")
  return { name, operations }
}

export function parseReplay(text) {
  return JSON.parse(text, (key, value, context) =>
    (key === "blockTimeSeconds" || key === "seconds") && typeof value === "number" ? JSON.rawJSON(context.source) : value)
}

export function sequenceConfig(calls, name) {
  if (calls.some(row => Object.hasOwn(row, "blockTimeSeconds")))
    console.warn("localnet uses the node's block time and ignores warp")
  if (!calls.length || !Object.hasOwn(calls[0], "constructor") || calls.slice(1).some(c => Object.hasOwn(c, "constructor")))
    throw Error("localnet " + name + ": end Tests.lean with one sequence starting from deploy")
  if (!calls.some(c => !c.refused)) throw Error("localnet " + name + ": expected at least one accepted call")
  const wallets = new Map()
  const steps = calls.map(({ operation, inputs, before, after, refused, message, walletId = 0,
    wallet = {}, walletAfter = {}, walletCalls, walletRule }, i) => {
    if (!Number.isSafeInteger(walletId) || walletId < 0) throw Error("invalid localnet wallet")
    if ((i && !isDeepStrictEqual(calls[i - 1].after, before)) ||
        (wallets.has(walletId) && !isDeepStrictEqual(wallets.get(walletId), wallet)))
      throw Error("localnet " + name + ": discontinuous state before call " + (i + 1))
    if (refused && (typeof message !== "string" || !isDeepStrictEqual(before, after) || !isDeepStrictEqual(wallet, walletAfter)))
      throw Error("localnet " + name + ": invalid refusal at call " + (i + 1))
    wallets.set(walletId, walletAfter)
    return { operation, inputs, before, after, refused, walletId, wallet, walletAfter,
      ...(walletCalls && { walletCalls }), ...(walletRule !== undefined && { walletRule }) }
  })
  return { state: calls[0].constructor, calls: steps }
}

export function finalizedRows(text) {
  const rows = []
  for (const line of text.split(/\r?\n/)) {
    if (!line || /^contractAddress=[0-9a-f]{64}$/.test(line) || /^ledger step \d+ \{.*\}$/.test(line) ||
        /^call \d+ refused locally before submission(?:, expected refusal: "(?:[^"\\]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*")?$/.test(line) ||
        /^call \d+ \S+ provingMs=\d+ rows=\d+ k=\d+ fee=\d+ peakRssBytes=\d+$/.test(line) ||
        line === "Recovered lost reply by observation without resubmission") continue
    const row = /^(Deploy|Call) finalized height=(\d+) transactionId=([0-9a-f]{64})$/.exec(line)
    if (!row) throw Error("localnetReceipt malformed row")
    rows.push(row)
  }
  if (rows.length < 2 || rows[0][1] !== "Deploy" ||
      rows.some((row, i) => !Number.isSafeInteger(+row[2]) ||
        (i > 0 && (row[1] !== "Call" || +rows[i - 1][2] >= +row[2]))) ||
      new Set(rows.map(row => row[3])).size !== rows.length)
    throw Error("localnetReceipt expected distinct ordered Deploy and Call")
  const [Deploy, Call, ...additionalCalls] = rows.map(([, , height, transactionId]) =>
    ({ height: Number(height), transactionId }))
  return { Deploy, Call, additionalCalls }
}

export function receipts(rows, count = 1) {
  const final = rows.filter(row => "height" in row)
  if (final.length !== count + 1 || final.some((row, i) =>
    row.event !== (i ? "Call" : "Deploy") || row.privateCommitted !== true ||
    !row.contractAddress || row.contractAddress !== final[0].contractAddress ||
    !Number.isSafeInteger(row.height) || (i && row.height <= final[i - 1].height) || !row.transactionId) ||
    new Set(final.map(row => row.transactionId)).size !== final.length)
    throw Error("expected a finalized deployment and call sequence")
  return final
}

function ordered(ledger) {
  return Object.fromEntries(Object.entries(ledger).map(([key, value]) => [key,
    Array.isArray(value) ? [...value].sort(([a], [b]) => JSON.stringify(a) < JSON.stringify(b) ? -1 : 1) : value]))
}

export function summary(rows, calls, sizes) {
  const final = receipts(rows, calls.filter(c => !c.refused).length)
  if (new Set(final.map(row => row.attemptId)).size !== final.length)
    throw Error("expected distinct attempts")
  const states = rows.filter(row => "ledger" in row)
  const expected = [{ step: 0, ledger: ordered(calls[0].before) }, ...calls.map((call, i) =>
    ({ [call.refused ? "refused" : "step"]: i + 1, ledger: ordered(call.after) }))]
  if (!isDeepStrictEqual(states, expected)) throw Error("missing or conflicting finalized state")
  const lines = ["contractAddress=" + final[0].contractAddress]
  let cursor = 0
  function consume(expected) {
    if (!isDeepStrictEqual(rows[cursor++], expected)) throw Error("unexpected localnet transcript row " + cursor)
  }
  let index = 0
  for (const [i, row] of states.entries()) {
    if ("refused" in row) lines.push("call " + i + " refused locally before submission, expected refusal: " + JSON.stringify(calls[i - 1].message))
    else {
      const receipt = final[index++]
      const { event, height, transactionId, attemptId, contractAddress } = receipt
      if (typeof attemptId !== "string" || !attemptId || ["submitted", "recovered", "phase", "ledger"].some(key => key in receipt))
        throw Error("invalid final attempt")
      if (i) {
        const { operation } = calls[i - 1]
        const size = sizes.get(operation)
        const { provingMs, memoryBytes, fee } = rows[cursor] ?? {}
        if (!size || !Number.isSafeInteger(provingMs) || provingMs < 0 || !Number.isSafeInteger(memoryBytes) ||
            memoryBytes <= 0 || typeof fee !== "string" || !/^(0|[1-9][0-9]*)$/.test(fee))
          throw Error("invalid localnet limits at call " + i)
        consume({ call: i, operation, provingMs, rows: size.rows, k: size.k, fee, memoryBytes })
        lines.push("call " + i + " " + operation + " provingMs=" + provingMs + " rows=" + size.rows +
          " k=" + size.k + " fee=" + fee + " peakRssBytes=" + memoryBytes)
      }
      consume({ phase: "Prepared", attemptId, transactionId, contractAddress })
      consume({ submitted: transactionId })
      if (index === 2) consume({ recovered: transactionId, attemptId })
      consume(receipt)
      lines.push(event + " finalized height=" + height + " transactionId=" + transactionId)
      if (index === 2) lines.push("Recovered lost reply by observation without resubmission")
    }
    consume(row)
    lines.push("ledger step " + i + " " + JSON.stringify(row.ledger))
  }
  if (cursor !== rows.length) throw Error("unexpected trailing localnet rows")
  return lines.join("\n") + "\n"
}
