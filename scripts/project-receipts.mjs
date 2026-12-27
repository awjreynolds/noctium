import { isDeepStrictEqual } from "node:util"

export function supported(metadata, readPlan) {
  const { contracts } = metadata
  if (contracts.length !== 1) throw Error("localnet expects one contract, found " + contracts.map(c => c.name).join(", "))
  const [{ name, entrypoints }] = contracts
  if (entrypoints.length !== 1) throw Error("localnet unsupported " + name + ": expected one entrypoint")
  const [entry] = entrypoints
  const label = name + "." + entry.name
  const unsupported = reason => { throw Error("localnet unsupported " + label + ": " + reason) }
  if (metadata.hostWitnessPlans?.length) unsupported("host witness")
  const plan = readPlan(entry.nativePlanFile)
  let maps = 0
  for (const { name, kind } of plan.state) {
    if (typeof kind.cell === "string") continue
    if (Array.isArray(kind.map) && kind.map.length === 2 && kind.map.every(t => typeof t === "string") && ++maps === 1) continue
    unsupported("state " + name + " " + JSON.stringify(kind))
  }
  if (plan.priorState || plan.continuations?.length || plan.constructor?.witness)
    unsupported("migration, continuation or constructor witness")
  return { name, entry, label }
}

export function finalizedRows(text) {
  const rows = []
  for (const line of text.split(/\r?\n/)) {
    if (!line || /^contractAddress=[0-9a-f]{64}$/.test(line) || /^ledger step \d+ \{.*\}$/.test(line) ||
        /^call \d+ refused locally before submission$/.test(line) ||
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

export function summary(rows, calls) {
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
    if ("refused" in row) lines.push("call " + i + " refused locally before submission")
    else {
      const receipt = final[index++]
      const { event, height, transactionId, attemptId, contractAddress } = receipt
      if (typeof attemptId !== "string" || !attemptId || ["submitted", "recovered", "phase", "ledger"].some(key => key in receipt))
        throw Error("invalid final attempt")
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
