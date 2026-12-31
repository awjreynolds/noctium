import * as sdk from "@noctium/sdk"
export const binding = {"contract":"PrivateReads.WalletReads","entrypoint":"advance","profile":"midnight-ledger-10-zkir-4.0.0-rc.2"} as const
export const schema = {
  public: sdk.record({"expected": sdk.integer(256n)}),
  private: sdk.record({}),
  witnesses: {"private_state.read.PrivateReads.Wallet.first.v1": sdk.provider("private_state.read.v1", "private_state:PrivateReads.Wallet", sdk.record({}), sdk.integer(256n)), "private_state.read.PrivateReads.Wallet.second.v1": sdk.provider("private_state.read.v1", "private_state:PrivateReads.Wallet", sdk.record({}), sdk.integer(256n)), "private_state.read.PrivateReads.Wallet.secret.v1": sdk.provider("private_state.read.v1", "private_state:PrivateReads.Wallet", sdk.record({}), sdk.fixedBytes(32))},
  constructor: sdk.record({}),
  state: sdk.record({"count": sdk.integer(256n)}),
  result: sdk.noResult
} as const
export type Input = sdk.InputOf<typeof schema>
export type State = sdk.ValueOf<typeof schema.state>
export type Constructor = sdk.ValueOf<typeof schema.constructor>
export type Result = sdk.ValueOf<typeof schema.result>
export const client = sdk.entrypoint(binding, schema)
