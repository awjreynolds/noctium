export const planSha256 = "247fe813de9a998bc3b9c7e0344d8aee68c4a2f911dcd5a4fd4ca2dcc6fb15a4"
const namespace = "noctium"
const read = "private_state.read.v1"
const lookup = "noctium.lookup.v1"
export const scalarFixture = {
  trustedManifestSha256: "3dcb0b502bd0508dd002aa7917321acaf49c1ecb237967a6320f482669e57739",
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
