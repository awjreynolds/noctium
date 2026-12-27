// Appended to the reviewed browser replay driver for the process interruption test.
function acceptedKeys(value, keys) {
  check(value && Reflect.ownKeys(value).length === keys.length &&
    keys.every(key => Object.hasOwn(value, key)), "unexpected acceptance fields")
}

function acceptedReceipt(raw, event) {
  const receipt = finalityReceipt(raw, event)
  acceptedKeys(raw, Object.keys(receipt))
  check(BigInt(receipt.height) <= BigInt(receipt.finalizedHeight) &&
    (receipt.height === receipt.finalizedHeight) === (receipt.blockHash === receipt.finalizedHash),
    "invalid acceptance finality")
  return receipt
}

function acceptedEvidence({ report, followup }) {
  acceptedKeys(report.finality, ["deployment", "call"])
  const deployment = acceptedReceipt(report.finality.deployment, "Deploy")
  const call = acceptedReceipt(report.finality.call, "Call")
  const second = acceptedReceipt(followup.receipt, "Call")
  const flags = [
    "passed", "committedProgressInterrupted", "stagedWitnessCancelled", "stagedWitnessRefused",
    "signingRefused", "recovered", "recoveredTargetReused", "staleRejected", "stalePrivateRevisionRejected",
    "staleJournalRevisionRejected", "lostInitialPersistAcknowledgementRecovered",
    "lostPrivateCommitAcknowledgementRecovered", "dropAck",
  ]
  const first = {
    ...Object.fromEntries(flags.map(key => [key, true])),
    manifestSha256: scalarFixture.trustedManifestSha256, planSha256, acknowledgedHead: null,
    observedHead: call.finalizedHeight, finalizedHeight: call.height, digest: call.contractStateSha256,
    finality: { deployment, call }, privateCommits: 1,
  }
  acceptedKeys(report, Object.keys(first))
  check(Object.entries(first).every(([key, value]) => key === "finality" || report[key] === value) &&
    deployment.contractAddress === call.contractAddress && call.contractAddress === second.contractAddress &&
    new Set([deployment.transactionId, call.transactionId, second.transactionId]).size === 3 &&
    BigInt(deployment.finalizedHeight) < BigInt(call.height) && BigInt(call.height) < BigInt(second.height),
    "crossed acceptance evidence")
  return { first, second }
}

async function parkAccepted(resumed, runId) {
  check(typeof runId === "string" && /^[0-9a-f]{32}$/.test(runId) &&
    typeof navigator.locks?.request === "function", "invalid acceptance run")
  const { first, second } = acceptedEvidence(resumed)
  const attemptId = resumed.followup.attemptId
  const { deployment, call } = first.finality
  const journal = await Journal.open(runId)
  let previous, checkpoint, accepted
  try {
    previous = await journal.read("checkpoint")
    checkpoint = await journal.read("followup")
    for (const [saved, receipt] of [[previous, call], [checkpoint, second]]) {
      check(saved?.event === "Call" && saved.transactionId === receipt.transactionId &&
        saved.contractAddress === receipt.contractAddress && saved.context instanceof Uint8Array &&
        saved.context.length > 0, "crossed acceptance checkpoint")
    }
    const { deployment: savedDeployment, deploymentAttemptId } = await loadDeployment(journal, previous)
    const originals = [deploymentAttemptId, previous.attemptId]
    check(JSON.stringify(savedDeployment) === JSON.stringify(deployment) && checkpoint.attemptId === attemptId &&
      new Set([...originals, attemptId]).size === 3 &&
      [...originals, attemptId].every(value => typeof value === "string" && /^[0-9a-f]{64}$/.test(value)),
      "crossed acceptance attempts")
    await checkTransactionCheckpoint(journal, "checkpoint", previous)
    await checkTransactionCheckpoint(journal, "followup", checkpoint)
    accepted = await followupRecord(journal, attemptId, second.transactionId, "Accepted")
    check(typeof accepted.revision === "bigint" && accepted.revision > 0n, "invalid acceptance revision")
    const committed = await committedAttempts(journal, originals)
    const originalReceipts = [deployment, call]
    check(committed.length === originals.length && committed.every(({ cas }, i) =>
      cas.identity.attemptId === originals[i] && cas.identity.transactionId === originalReceipts[i].transactionId),
      "changed earlier acceptance commit")
    const state = await journal.read("state/" + scalarFixture.hostContext.namespace)
    check(state?.revision === 1n && Object.keys(state.values).length === 1 &&
      state.values["cache/last"]?.value === "14" && await journal.read("cas/" + attemptId) === undefined,
      "follow-up committed before interruption")
  } finally {
    for (const bytes of [previous?.context, checkpoint?.context, accepted?.bytes])
      if (bytes instanceof Uint8Array) bytes.fill(0)
    journal.close()
  }

  const lockName = "noctium-accepted-" + runId
  await navigator.locks.request(lockName, { mode: "exclusive" }, lock => {
    check(lock?.name === lockName && lock.mode === "exclusive", "missing acceptance lock")
    postMessage({ stage: "durableAccepted", first, second })
    return new Promise(() => {})
  })
}
