import type { Binding, HostInfo, Transport } from "../typescript/dist/index.js"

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
  readonly hostContext: Readonly<Record<string, unknown>>
}

export function openProofHost(options: ProofOptions): {
  readonly host: HostInfo
  readonly transport: Transport<"prove">
  close(): Promise<void>
}
