const keyPrefix = "noctium/NoctiumExamples.Wallet/"
const walletCapability = "private_state:NoctiumExamples.Wallet"
const readOperation = "private_state.read.v1"
const nextOperation = "noctium.witness.NoctiumExamples.nextValue.v1"
const commitCapability = "commit"

export const counterKey = `${keyPrefix}saved`
export const counterSchema = "UIntRange<256>"
export const counterRead = "private_state.read.NoctiumExamples.Wallet.saved.v1"
export const counterNext = "NoctiumExamples.nextValue"
export const counterNamespace = "noctium-counter"
export const counterPlanSha256 = "2e5eccb42ad704bcc835fe945f50175c2abd699b1f6ecaa9525107f6cbb4d3b7"

export function counterHostContext({baseRevision = "r0", namespace = counterNamespace, attemptId} = {}) {
  return {
    protocolVersion: 1,
    namespace,
    baseRevision,
    ...(attemptId === undefined ? {} : {attemptId}),
    capabilities: [
      {id: walletCapability, namespace, keyPrefix,
        operations: [readOperation, "private_state.stage.v1"]},
      {id: commitCapability, namespace, keyPrefix, operations: ["private_state.compare_exchange.v1"]},
      {id: counterNext, namespace, keyPrefix: "callbacks/", operations: [nextOperation]}
    ],
    operations: [
      {operation: readOperation, argumentSchema: {key: "Key"}, resultSchema: counterSchema},
      {operation: nextOperation, argumentSchema: {previous: counterSchema}, resultSchema: counterSchema}
    ],
    providers: [
      {input: counterRead, operation: readOperation, capability: walletCapability, arguments: {key: counterKey}},
      {input: counterNext, operation: nextOperation, capability: counterNext, arguments: {}}
    ],
    commitCapability
  }
}

// Use the digest returned by the verified bundle builder as the manifest pin.
export function counterConfig(trustedManifestSha256, contextOptions) {
  if (typeof trustedManifestSha256 !== "string" || !/^[0-9a-f]{64}$/.test(trustedManifestSha256))
    throw Error("missing verified counter manifest digest")
  return {
    trustedManifestSha256,
    proofParametersSha256: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    k: 7,
    ttl: Math.floor(Date.now() / 1000) + 1800,
    state: {count: "0"},
    hostContext: counterHostContext(contextOptions)
  }
}
