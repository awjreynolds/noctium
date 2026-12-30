export interface Anchor {
  readonly height: string
  readonly hash: string
}

export interface Authority {
  readonly threshold: number
  readonly committee: readonly string[]
  readonly counter: number
}

export interface Quote {
  readonly address: string
  readonly source: string
  readonly equalSource: string | null
  readonly changes: readonly { operation: string, priorVerifierSha256: string, nextVerifierSha256: string }[] | null
  readonly callers: readonly string[] | null
  readonly account: "dev-genesis"
  readonly authority: Authority
  readonly transaction: string
  readonly dust: string
  readonly cap: string
}

export type Scalar = string | boolean | { readonly kind: string, readonly values: readonly number[] }

export interface ProjectView<State = Readonly<Record<string, Scalar | readonly (readonly [Scalar, Scalar | null])[]>>> {
  readonly address: string
  readonly source: string
  readonly equalSource: string | null
  readonly otherCompiler: string | null
  readonly authority: Authority
  readonly transaction: string
  readonly latestTransaction: string
  readonly deployed: Anchor
  readonly latest: Anchor
  readonly finalized: Anchor
  readonly managed: boolean
  readonly state: State
}

export interface CallOptions {
  readonly inputs?: string | Uint8Array | Readonly<Record<string, unknown>>
  readonly approve: (quote: Quote) => boolean | Promise<boolean>
}

export type Bundles = readonly { readonly bundle: string, readonly manifestSha256: string }[]

/** `build` compiles the present Contract.lean. The client asks for it only when the source text changed. */
export interface BuildOptions {
  readonly build?: () => Promise<Bundles>
}

export interface DeployOptions extends CallOptions {
  readonly authority: string
  readonly bundles: Bundles
  readonly archive?: boolean
}

export interface Project<State> {
  deploy(options: DeployOptions): Promise<ProjectView<State>>
  upgrade(options: Pick<DeployOptions, "authority" | "bundles" | "approve">): Promise<ProjectView<State>>
  verifyReport(address: string, authority: Authority, bundles: DeployOptions["bundles"]): Promise<Anchor>
  call(operation: string, options: CallOptions & BuildOptions): Promise<ProjectView<State>>
  preview(operation: string, options?: Pick<CallOptions, "inputs"> & BuildOptions): Promise<{
    readonly height: string
    readonly tokens: readonly string[]
    readonly changes: Readonly<Record<string, { readonly before: unknown, readonly after: unknown }>>
  }>
  read(options?: BuildOptions): Promise<ProjectView<State>>
}

export const previewLimits: "Not checked: proof, fee, transaction limits and acceptance by the node."

export function sessionDirectory(project: string): string

export function openProject<State = ProjectView["state"]>(options: {
  readonly project: string
  readonly client: string
  readonly parameters: string
  readonly installation?: string
}): Project<State>
