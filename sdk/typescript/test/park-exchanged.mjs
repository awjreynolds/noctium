// The attempt is still Accepted. The private journal has already committed r2.
async function checkExchanged(journal, attemptId, transactionId, identity) {
  const cas = await journal.read("cas/" + attemptId)
  const state = await journal.read("state/" + scalarFixture.hostContext.namespace)
  check(cas?.committed === true && cas.revision === "r2" && cas.identity.baseRevision === "r1" &&
    cas.identity.attemptId === attemptId && cas.identity.transactionId === transactionId &&
    JSON.stringify(cas.identity) === JSON.stringify(identity) &&
    state?.revision === 2n && Object.keys(state.values).length === 1 &&
    state.values["cache/last"]?.value === "18", "wrong durable follow-up exchange")
  return JSON.stringify({cas, values: state.values})
}

async function parkExchanged(runId, first, second, attemptId, accepted) {
  const store = await Journal.open(runId)
  const reply = store.reply.bind(store)
  store.reply = async (request, bytes) => {
    const result = await reply(request, bytes)
    if (request.operation !== casOperation) return result
    const row = await followupRecord(store, attemptId, second.transactionId, "Accepted")
    try {
      check(row.revision === accepted.revision && row.digest === accepted.digest &&
        store.casCounts.created === 1 && store.casCounts.cached === 0 &&
        result.kind === "cas" && result.committed === true && result.revision === "r2" &&
        JSON.stringify(result.identity) === JSON.stringify(decode(row.bytes).identity),
        "wrong unacknowledged exchange")
      await checkExchanged(store, attemptId, second.transactionId, decode(row.bytes).identity)
    } finally { row.bytes.fill(0) }
    // Never return the CAS reply to the transaction adapter.
    const name = "noctium-accepted-" + runId
    return navigator.locks.request(name, {mode: "exclusive"}, lock => {
      check(lock?.name === name && lock.mode === "exclusive", "missing exchange lock")
      postMessage({stage: "durableExchanged", first, second})
      return new Promise(() => {})
    })
  }
  try {
    await recoverFollowup(await asset("./client.json"), store, true)
    throw Error("unexpected exchange acknowledgement")
  } finally { store.close() }
}
