export function stepReply(identity, transactionId, stateSha256, phase) {
  const {contractAddress, event} = identity
  const hash = "1".repeat(64)
  const receipt = {transactionId, contractAddress, event, height: "7", blockHash: hash,
    finalizedHeight: "7", finalizedHash: hash, contractStateSha256: stateSha256}
  return Buffer.from(JSON.stringify({abiVersion: 1, status: "step_done", phase, ...identity, transactionId,
    durableAcknowledged: true, ...(["AwaitingCas", "Committed"].includes(phase) ? {receipt} : {}),
    ...(phase === "Committed" ? {privateAcknowledged: true, privateCommitted: true} : {})}))
}
