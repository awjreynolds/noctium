import { protocolVersions, bytes, connect, SdkError, uint } from "./index.js"
import type { Binding, Capability, Client, Connected, HostInfo, Invocation, Operations, Options, Receipt, Request, Witness } from "./index.js"

export interface Codec<T> {
  encode(value: T): unknown
  decode(raw: unknown): T
}

export type ValueOf<C> = C extends Codec<infer T> ? T : never
type Fields = Readonly<Record<string, Codec<unknown>>>
type Values<F extends Fields> = keyof F extends never ? Record<string, never> :
  { readonly [K in keyof F]: ValueOf<F[K]> }

function invalid(): never { throw new SdkError("invalid_value") }
function object(raw: unknown): Record<string, unknown> {
  if (!raw || typeof raw !== "object" || Array.isArray(raw)) invalid()
  return raw as Record<string, unknown>
}

function bool(value: unknown) { return typeof value === "boolean" ? value : invalid() }
export const boolean: Codec<boolean> = { encode: bool, decode: bool }
export const noResult: Codec<void> = {
  encode: () => null,
  decode(raw) { if (raw !== null && raw !== undefined) invalid() }
}

export function integer(bound: bigint): Codec<bigint> {
  return {
    encode: value => String(uint(value, bound)),
    decode(raw) {
      if (typeof raw !== "string" || raw.length > String(bound).length || !/^(0|[1-9][0-9]*)$/.test(raw)) invalid()
      return uint(BigInt(raw), bound)
    }
  }
}

export const nativeField = integer(52435875175126190479447740508185965837690552500527637822603658699938581184513n)

export function fixedBytes(length: number): Codec<Uint8Array> {
  return {
    encode: value => ({ kind: "bytes", values: Array.from(bytes(value, length)) }),
    decode(raw) {
      const {kind, values} = object(raw)
      if (kind !== "bytes" || !Array.isArray(values) || values.length !== length) invalid()
      for (const v of values) if (!Number.isInteger(v) || v < 0 || v > 255) invalid()
      return new Uint8Array(values)
    }
  }
}

// Project only declared keys. An input object may also carry private properties.
export interface RecordCodec<T> extends Codec<T> {
  readonly names: readonly string[]
}

/** A point lookup on a single authenticated snapshot. Missing keys return undefined. */
export interface NativeBoolMap {
  get(key: bigint): boolean | undefined
}

const mapViews = new WeakSet<NativeBoolMap>()
const mapFields = new WeakMap<RecordCodec<unknown>, ReadonlySet<string>>()

export const nativeBoolMap: Codec<NativeBoolMap> = {
  encode: invalid,
  decode(raw) {
    if (!mapViews.has(raw as NativeBoolMap)) invalid()
    return raw as NativeBoolMap
  }
}

export function record<F extends Fields>(fields: F): RecordCodec<Values<F>> {
  const entries = Object.entries(fields)
  function project(raw: unknown, direction: "encode" | "decode") {
    const value = object(raw)
    return Object.fromEntries(entries.map(([key, codec]) => {
      if (!Object.hasOwn(value, key)) invalid()
      return [key, codec[direction](value[key])]
    }))
  }
  const codec: RecordCodec<Values<F>> = {
    names: Object.freeze(entries.map(([key]) => key)),
    encode: input => project(input, "encode"),
    decode: raw => project(raw, "decode") as Values<F>
  }
  const maps = entries.filter(([, field]) => field === nativeBoolMap).map(([name]) => name)
  if (maps.length) mapFields.set(codec, new Set(maps))
  return codec
}

export const structBoolean: Codec<boolean> = {
  encode: value => ({kind: "bool", value: bool(value)}),
  decode: raw => object(raw).kind === "bool" ? bool(object(raw).value) : invalid()
}

export function structInteger(maximum: bigint): Codec<bigint> {
  const scalar = integer(maximum + 1n)
  return {
    encode: value => ({kind: "uint", maximum: String(maximum), value: scalar.encode(value)}),
    decode(raw) {
      const v = object(raw)
      if (v.kind !== "uint" || v.maximum !== String(maximum)) invalid()
      return scalar.decode(v.value)
    }
  }
}

export function structure<F extends Fields>(id: string, fields: F): Codec<Values<F>> {
  const keys = Object.keys(fields)
  const inner = record(fields)
  return {
    encode(value) {
      const data = object(inner.encode(value))
      return {kind: "struct", id, fields: keys.map(name => ({name, value: data[name]}))}
    },
    decode(raw) {
      const v = object(raw)
      const items = v.fields
      if (v.kind !== "struct" || v.id !== id || !Array.isArray(items) || items.length !== keys.length) invalid()
      return inner.decode(Object.fromEntries(keys.map((name, index) => {
        const item = object(items[index])
        if (item.name !== name) invalid()
        return [name, item.value]
      })))
    }
  }
}

export function provider<A, R>(operation: string, capability: string, args: Codec<A>, reply: Codec<R>) {
  return {operation, capability, args, reply}
}

interface Schema {
  public: Codec<unknown>
  private: Codec<unknown>
  witnesses: Record<string, ReturnType<typeof provider>>
  constructor: Codec<unknown>
  result: Codec<unknown>
  state: Codec<unknown>
}
type Providers<S extends Schema> = keyof S["witnesses"] extends never ? Record<string, never> : {
  readonly [K in keyof S["witnesses"]]: Witness<ValueOf<S["witnesses"][K]["args"]>, ValueOf<S["witnesses"][K]["reply"]>>
}
export type InputOf<S extends Schema> = Invocation<ValueOf<S["public"]>, ValueOf<S["private"]>, Providers<S>>

/** Adapters receive separate projections and a checked dispatcher. Callbacks stay on the host. */
export interface EncodedCall {
  readonly public: unknown
  readonly private: unknown
  respond(name: string, args: unknown, request: Request): Promise<unknown>
}
export type Transport<C extends Capability> = Client<EncodedCall, unknown, unknown, unknown, C> & {
  /** A unit-only transaction host must reject incompatible clients before deployment. */
  readonly unitResultOnly?: true
  /** Codec identity pinned by an opt-in named-result transaction host. */
  readonly resultCodec?: Codec<unknown>
}

function prepare(schema: Schema, input: Invocation<unknown, unknown, unknown>): EncodedCall {
  const callbacks = object(input.witnesses)
  const dispatch = new Map<string, Witness<unknown, unknown>>()
  for (const [name, spec] of Object.entries(schema.witnesses)) {
    const callback = callbacks[name]
    if (!Object.hasOwn(callbacks, name) || typeof callback !== "function") invalid()
    dispatch.set(name, async (args, request) => {
      if (request.operation !== spec.operation || request.capability !== spec.capability)
        throw new SdkError("invalid_reply")
      const decoded = spec.args.decode(args)
      let value: unknown
      try { value = await callback(decoded, request) }
      catch { throw new SdkError("provider_failed") }
      return spec.reply.encode(value)
    })
  }
  return {
    public: schema.public.encode(input.public),
    private: schema.private.encode(input.private),
    respond(name, args, request) {
      const reply = dispatch.get(name)
      if (!reply) throw new SdkError("invalid_reply")
      return reply(args, request)
    }
  }
}

function decode<T>(codec: Codec<unknown>, raw: unknown): T {
  try { return codec.decode(raw) as T }
  catch { throw new SdkError("invalid_reply") }
}

// Keep authorization with this read across the await and generated codec.
// A later read must never replace an earlier result's guard.
const readGuards = new WeakMap<object, () => void>()

export function entrypoint<S extends Schema>(binding: Binding, schema: S) {
  type I = InputOf<S>
  type R = ValueOf<S["result"]>
  type State = ValueOf<S["state"]>
  type D = ValueOf<S["constructor"]>
  return function client<const C extends readonly Capability[]>(
    host: HostInfo, capabilities: C, transport: Transport<NoInfer<C[number]>>
  ): Connected<I, R, State, D, C> {
    const selected = connect<EncodedCall, unknown, unknown, unknown, C>(host, binding, capabilities, transport)
    const result = schema.result
    if (capabilities.includes("transact") &&
        ((transport.unitResultOnly && result !== noResult) ||
         (transport.resultCodec && transport.resultCodec !== result)))
      throw new SdkError("artifact_mismatch")
    const raw: Partial<Operations<EncodedCall, unknown, unknown, unknown>> = selected
    const operations: Operations<I, R, State, D> = {
      async read(options) {
        const value = await raw.read!(options)
        const guard = value && typeof value === "object" ? readGuards.get(value) : undefined
        guard?.()
        try { return decode<State>(schema.state, value) }
        finally { guard?.() }
      },
      async prove(input, options) {
        const verified = await raw.prove!(prepare(schema, input), options)
        return {publicIntent: verified.publicIntent, result: decode<R>(result, verified.result)}
      },
      deploy(input, options) { return raw.deploy!(schema.constructor.encode(input), options) },
      async submit(input, options) {
        const submitted = await raw.submit!(prepare(schema, input), options)
        return {receipt: submitted.receipt, result: decode<R>(result, submitted.result)}
      },
      recover(id, options) { return raw.recover!(id, options) }
    }
    return connect<I, R, State, D, C>(host, binding, capabilities, operations)
  }
}

export interface RecoverySource {
  readonly attemptId: string
  readonly transactionId: string
  readonly contractAddress: string
  readonly planSha256: string
  recover(transactionId: string, options?: Options): Promise<Receipt>
  readMap?(request: {
    abiVersion: typeof protocolVersions.abiVersion, name: string, keys: readonly [], key: string,
    planSha256: string, stateSha256: string
  }): unknown
  readCell(request: {
    abiVersion: typeof protocolVersions.abiVersion, name: string, keys: readonly [], planSha256: string, stateSha256: string
  }): unknown
}

/** Use the generated state fields and the state authenticated by the restored Rust client. */
export function recoveryTransport(state: RecordCodec<unknown>, source: RecoverySource): Transport<"recover" | "read"> {
  const {attemptId, transactionId, contractAddress, planSha256} = source
  const digest = (value: string) => typeof value === "string" && /^[a-f0-9]{64}$/.test(value)
  if (![attemptId, transactionId, planSha256].every(digest) ||
      typeof contractAddress !== "string" || !contractAddress) invalid()
  let stateSha256: string | undefined
  let finalized: Receipt | undefined
  let latest: symbol | undefined
  return {
    async recover(id, options) {
      const current = latest = Symbol()
      stateSha256 = undefined
      if (id !== attemptId) invalid()
      const signal = options?.signal
      const requireCurrent = () => {
        const aborted = signal?.aborted
        if (current !== latest || aborted) throw new SdkError("uncertain", attemptId)
      }
      requireCurrent()
      const reply = await source.recover(transactionId, options)
      requireCurrent()
      if (!reply || reply.attemptId !== attemptId || reply.transactionId !== transactionId ||
          reply.contractAddress !== contractAddress) throw new SdkError("invalid_reply")
      const {finalizedHeight, finalizedHash, contractStateSha256} = reply
      if (!digest(contractStateSha256) || !digest(finalizedHash) || typeof finalizedHeight !== "bigint" ||
          finalizedHeight <= 0n || finalizedHeight >= 1n << 64n ||
          (finalized && (finalized.contractStateSha256 !== contractStateSha256 ||
            finalized.finalizedHash !== finalizedHash || finalized.finalizedHeight !== finalizedHeight)))
        throw new SdkError("invalid_reply")
      requireCurrent()
      finalized ??= Object.freeze({attemptId, transactionId, contractAddress,
        finalizedHeight, finalizedHash, contractStateSha256})
      stateSha256 = contractStateSha256
      return finalized
    },
    async read(options) {
      const current = latest
      const pin = stateSha256
      if (!pin) throw new SdkError("unavailable_capability")
      const signal = options?.signal
      const requireActive = () => {
        const aborted = signal?.aborted
        if (current !== latest) throw new SdkError("unavailable_capability")
        if (aborted) throw new SdkError("cancelled")
      }
      function provider<T>(get: () => T): T {
        try { return get() }
        catch { throw new SdkError("provider_failed") }
        finally { requireActive() }
      }
      requireActive()
      const result = Object.fromEntries(state.names.map(name => {
        if (mapFields.get(state)?.has(name)) {
          const readMap = provider(() => source.readMap)
          if (typeof readMap !== "function") throw new SdkError("unavailable_capability")
          const view: NativeBoolMap = Object.freeze({
            get(key: bigint) {
              requireActive()
              const encoded = nativeField.encode(key)
              const reply = provider(() => Reflect.apply(readMap, source, [{
                abiVersion: protocolVersions.abiVersion, name, keys: [], key: encoded,
                planSha256, stateSha256: pin
              }]))
              if (!reply || typeof reply !== "object" || provider(() => Array.isArray(reply)))
                throw new SdkError("invalid_reply")
              const {abiVersion, kind, found, value} = provider(() => ({
                abiVersion: Reflect.get(reply, "abiVersion"), kind: Reflect.get(reply, "kind"),
                found: Reflect.get(reply, "found"), value: Reflect.get(reply, "value")
              }))
              if (abiVersion !== protocolVersions.abiVersion || kind !== "mapLookup")
                throw new SdkError("invalid_reply")
              if (found === false && value === null) return undefined
              if (found === true && typeof value === "boolean") return value
              throw new SdkError("invalid_reply")
            }
          })
          mapViews.add(view)
          return [name, view]
        }
        const readCell = provider(() => source.readCell)
        const cell = provider(() => Reflect.apply(readCell, source,
          [{abiVersion: protocolVersions.abiVersion, name, keys: [], planSha256, stateSha256: pin}]))
        if (!cell || typeof cell !== "object") throw new SdkError("invalid_reply")
        const field = (key: string): unknown => {
          if (!provider(() => Reflect.has(cell, key))) throw new SdkError("invalid_reply")
          return provider(() => Reflect.get(cell, key))
        }
        if (field("kind") !== "cell" || field("abiVersion") !== protocolVersions.abiVersion)
          throw new SdkError("invalid_reply")
        return [name, field("value")]
      }))
      requireActive()
      readGuards.set(result, requireActive)
      return result
    }
  }
}
