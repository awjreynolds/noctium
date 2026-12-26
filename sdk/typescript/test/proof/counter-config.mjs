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
export const counterPlanSha256 = "06d8b001bafef94bfd515cb4087a214f76e0e60cf88272aa661527dafa52cc7b"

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
    proofParametersSha256: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    k: 9,
    ttl: Math.floor(Date.now() / 1000) + 1800,
    state: {count: "0"},
    hostContext: counterHostContext(contextOptions)
  }
}
