import type {
  ChargedState, StateValue, ConstructorContext, ConstructorResult, CircuitContext, CircuitResults, WitnessContext,
} from '@midnight-ntwrk/compact-runtime'

export declare enum State { VACANT, OCCUPIED }
export type Ledger = {
  readonly state: State
  readonly message: { is_some: boolean, value: string }
  readonly sequence: bigint
  readonly owner: Uint8Array
}
export declare function ledger(state: ChargedState | StateValue): Ledger
export type Witnesses<PS> = {
  localSecretKey(context: WitnessContext<Ledger, PS>): [PS, Uint8Array]
}
export type ImpureCircuits<PS> = {
  post(context: CircuitContext<PS>, message: string): CircuitResults<PS, []>
  takeDown(context: CircuitContext<PS>): CircuitResults<PS, string>
}
export declare const pureCircuits: { publicKey(sk: Uint8Array, sequence: Uint8Array): Uint8Array }
export declare class Contract<PS, W extends Witnesses<PS> = Witnesses<PS>> {
  constructor(witnesses: W)
  readonly witnesses: W
  readonly circuits: ImpureCircuits<PS> & {
    publicKey(context: CircuitContext<PS>, sk: Uint8Array, sequence: Uint8Array): CircuitResults<PS, Uint8Array>
  }
  readonly impureCircuits: ImpureCircuits<PS>
  /** Throws on access. The archived Ledger 8 app cannot prove Ledger 9 circuits. */
  readonly provableCircuits: ImpureCircuits<PS>
  initialState(context: ConstructorContext<PS>): ConstructorResult<PS>
}
