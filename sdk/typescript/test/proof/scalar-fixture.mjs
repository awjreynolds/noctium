export const planSha256 = "71555d5f8955939166106d0dd37d5d0488ae458c3bbdf38fc6ee305ecb06adf9"
const namespace = "noctium"
const read = "private_state.read.v1"
const lookup = "noctium.lookup.v1"
export const scalarFixture = {
  trustedManifestSha256: "89e323bb4a50e859a961f05921d929d89202608ec849e520a0b833b014106e32",
  proofParametersSha256: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
  k: 9, ttl: 2000000000, state: {total: "0"},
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

const parameterBytes = {length: 791, feePrice: 651, bridgeMinimum: 774}

export function changedParameters(bytes, field) {
  if (bytes.length !== parameterBytes.length) throw Error("the chain parameters have another layout")
  const changed = new Uint8Array(bytes)
  ++changed[parameterBytes[field]]
  return changed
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
