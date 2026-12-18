import type {
  ChargedState, StateValue, ConstructorContext, ConstructorResult, CircuitContext, CircuitResults,
} from '@midnight-ntwrk/compact-runtime'

export type Ledger = { readonly round: bigint }
export declare function ledger(state: ChargedState | StateValue): Ledger
type Circuits<PS> = { increment(context: CircuitContext<PS>): CircuitResults<PS, []> }

export declare class Contract<PS extends { privateCounter: number } = { privateCounter: number }> {
  constructor(witnesses: Record<string, never>)
  readonly witnesses: Record<string, never>
  readonly circuits: Circuits<PS>
  readonly impureCircuits: Circuits<PS>
  /** Throws on access. The archived app uses a different proving system. */
  readonly provableCircuits: Circuits<PS>
  initialState(context: ConstructorContext<PS>): ConstructorResult<PS>
}
