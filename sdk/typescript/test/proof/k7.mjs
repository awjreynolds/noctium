export const planSha256 = "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2"
const namespace = "noctium"
const read = "private_state.read.v1"
const lookup = "noctium.lookup.v1"
export const k7 = {
  trustedManifestSha256: "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc",
  proofParametersSha256: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
  k: 7, ttl: 2000000000, state: {total: "0"},
  hostContext: {
    protocolVersion: 1, namespace, baseRevision: "r0",
    capabilities: [
      {id: "private", namespace, keyPrefix: "cache/",
        operations: [read, "private_state.stage.v1", "private_state.compare_exchange.v1"]},
      {id: "lookup", namespace, keyPrefix: "lookup/", operations: [lookup]}
    ],
    operations: [
      {operation: read, argumentSchema: {key: "Key"}, resultSchema: "UIntRange<256>"},
      {operation: lookup, argumentSchema: {seed: "UIntRange<256>"}, resultSchema: "UIntRange<256>"}
    ],
    providers: [
      {input: "cache", operation: read, capability: "private", arguments: {key: "cache/last"}},
      {input: "lookup", operation: lookup, capability: "lookup", arguments: {}}
    ],
    commitCapability: "private"
  }
}

// Keep this comparison inside each private test run. Different chains have
// different transaction and block identities, even for the same public state.
export function receiptIdentity(receipt) {
  const {attemptId, transactionId, contractAddress, finalizedHeight, finalizedHash, contractStateSha256} = receipt
  if (typeof finalizedHeight !== "bigint" || finalizedHeight <= 0n || finalizedHeight >= 1n << 64n ||
      typeof contractAddress !== "string" || !contractAddress ||
      ![attemptId, transactionId, finalizedHash, contractStateSha256].every(
        field => typeof field === "string" && /^[0-9a-f]{64}$/.test(field)))
    throw Error("invalid receipt identity")
  return JSON.stringify([attemptId, transactionId, contractAddress, String(finalizedHeight),
    finalizedHash, contractStateSha256])
}
