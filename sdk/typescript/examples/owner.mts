import {SdkError, type HostInfo, type LedgerRuntime, type Receipt, type Transport} from "@noctium/sdk"
import {client, schema, type Input} from "./Mine.mint.ts"

export class ContractRefusal extends Error {
  readonly code = "contract_refused"
}

type MintOutcome =
  | {code: "accepted", receipt: Receipt}
  | {code: "invalid_value"}
  | {code: "contract_refused", message: string}
  | {code: "uncertain", attemptId: string}

function validate(input: Input) {
  try {
    schema.public.encode(input.public)
    schema.private.encode(input.private)
  } catch (error) {
    if (error instanceof SdkError && error.code === "invalid_value") return {code: error.code} as const
    throw error
  }
}

export async function mint(app: {submit(input: Input): Promise<{receipt: Receipt}>},
                           input: Input): Promise<MintOutcome> {
  const invalid = validate(input)
  if (invalid) return invalid
  try {
    const {receipt} = await app.submit(input)
    return {code: "accepted", receipt}
  } catch (error) {
    if (error instanceof ContractRefusal) return {code: error.code, message: error.message}
    if (error instanceof SdkError && error.code === "uncertain" && error.attemptId)
      return {code: error.code, attemptId: error.attemptId}
    throw error
  }
}

export async function runOwner(host: HostInfo, transport: Transport<"transact">,
                               runtime: LedgerRuntime, snapshot: (receipt: Receipt) => Uint8Array,
                               {to, amount}: Input["public"], secret: Uint8Array) {
  const app = client(host, ["transact"], transport)
  const input = {public: {to, amount}, private: {secret}, witnesses: {}}
  const invalid = await mint(app, {...input, public: {to, amount: -1n}})
  if (invalid.code !== "invalid_value") throw Error("Expected an invalid amount")
  const first = await mint(app, input)
  if (first.code !== "accepted") return first

  const {balances} = client.ledger(runtime, snapshot(first.receipt))
  const balance = balances.get(to)
  const other = new Uint8Array(32)
  const missing = balances.get(other)
  const second = await mint(app, {...input, private: {secret: other}})
  return {code: "minted" as const, receipt: first.receipt, balance, missing, invalid: invalid.code, second}
}

if (import.meta.main) {
  const to = new Uint8Array(32)
  console.log(JSON.stringify(validate({public: {to, amount: -1n}, private: {secret: to}, witnesses: {}})))
}
