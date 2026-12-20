const stageOperation = "private_state.stage.v1"
const compareExchangeOperation = "private_state.compare_exchange.v1"
const pairOperation = "noctium.pair.v1"
const privateCapability = "private"
const commitCapability = "commit"
const pairCapability = "pair"

export const pairKey = "cache/last"
export const pairSchema = "Aggregate:t0"
export const pairNamespace = "noctium"
export const pairPlanSha256 = "4a8ed37f277a5acd1192f2ac85b0fee6fb343f62a1f3e2af9a97971135800048"

export function pairHostContext({baseRevision = "r0", namespace = pairNamespace, attemptId} = {}) {
  return {
    protocolVersion: 1,
    namespace,
    baseRevision,
    ...(attemptId === undefined ? {} : {attemptId}),
    capabilities: [
      {id: privateCapability, namespace, keyPrefix: "cache/", operations: [stageOperation]},
      {id: commitCapability, namespace, keyPrefix: "cache/", operations: [compareExchangeOperation]},
      {id: pairCapability, namespace, keyPrefix: "lookup/", operations: [pairOperation]}
    ],
    operations: [
      {operation: pairOperation, argumentSchema: {request: pairSchema}, resultSchema: pairSchema}
    ],
    providers: [
      {input: pairCapability, operation: pairOperation, capability: pairCapability, arguments: {}}
    ],
    commitCapability
  }
}

// Use the digest returned by the verified bundle builder as the manifest pin.
export function pairConfig(pin) {
  if (typeof pin !== "string" || !/^[0-9a-f]{64}$/.test(pin))
    throw Error("missing verified pair manifest digest")
  return {
    trustedManifestSha256: pin,
    proofParametersSha256: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    k: 7,
    ttl: Math.floor(Date.now() / 1000) + 1800,
    state: {total: "0"},
    hostContext: pairHostContext()
  }
}
