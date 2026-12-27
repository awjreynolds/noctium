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
  /** Read the chain's current LedgerParameters, in tagged Ledger 10 encoding, from the node that will run the
   * call. The host asks once for every proof, because the proof fixes the gas of the call. */
  readonly chainParameters: () => Promise<Uint8Array>
  readonly hostContext: Readonly<Record<string, unknown>>
}

export function openProofHost(options: ProofOptions): {
  readonly host: HostInfo
  readonly transport: Transport<"prove">
  close(): Promise<void>
}
