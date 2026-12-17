import type { Binding, HostInfo, Transport } from "@noctium/sdk"

export interface ProofOptions {
  readonly binding: Binding
  readonly manifest: Uint8Array
  readonly payloads: readonly Uint8Array[]
  readonly srs: Uint8Array
  readonly trustedManifestSha256: string
  readonly proofParametersSha256: string
  readonly k: number
  readonly ttl: number
  readonly state: Readonly<Record<string, unknown>>
  readonly hostContext: Readonly<Record<string, unknown>>
}

export function openProofHost(options: ProofOptions): {
  readonly host: HostInfo
  readonly transport: Transport<"prove">
  close(): Promise<void>
}
