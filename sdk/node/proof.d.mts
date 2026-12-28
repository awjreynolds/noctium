import type { Binding, HostInfo, Transport } from "../typescript/dist/index.js"

export function openValueRuntime(): Promise<{contractValueWire(request: string): string}>

export interface ProofOptions {
  readonly binding: Binding
  readonly addonPath?: string
  readonly runtimePath: string
  readonly bundleDirectory: string
  readonly srsPath: string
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
