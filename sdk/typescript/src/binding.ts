import { checkedIntentDigests, protocolVersions, bytes, connect, SdkError, uint } from "./index.js"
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

type Layout = {token: string, scalar: Codec<unknown>, nested: boolean} |
  {id: string, fields: readonly (readonly [string, Layout])[]}
const layouts = new WeakMap<Codec<unknown>, Layout>()

const atoms = new WeakMap<Codec<unknown>, {
  width: number | undefined, decode(raw: Uint8Array): unknown
}>()

function bool(value: unknown) { return typeof value === "boolean" ? value : invalid() }
export const boolean: Codec<boolean> = { encode: bool, decode: bool }
atoms.set(boolean, {width: 1, decode(raw) {
  if (raw.length && raw[0] !== 1) invalid()
  return raw.length === 1
}})
layouts.set(boolean, {token: "Bool", scalar: boolean, nested: false})
export const noResult: Codec<void> = {
  encode: () => null,
  decode(raw) { if (raw !== null && raw !== undefined) invalid() }
}

export function integer(bound: bigint): Codec<bigint> {
  const codec: Codec<bigint> = {
    encode: value => String(uint(value, bound)),
    decode(raw) {
      if (typeof raw !== "string" || raw.length > String(bound).length || !/^(0|[1-9][0-9]*)$/.test(raw)) invalid()
      return uint(BigInt(raw), bound)
    }
  }
  atoms.set(codec, {
    width: Math.ceil((bound - 1n).toString(2).length / 8),
    decode: raw => uint(raw.reduceRight((n, b) => n * 256n + BigInt(b), 0n), bound)
  })
  layouts.set(codec, {token: `UIntRange<${bound}>`, scalar: codec, nested: false})
  return codec
}

export const nativeField = integer(52435875175126190479447740508185965837690552500527637822603658699938581184513n)

atoms.set(nativeField, {...atoms.get(nativeField)!, width: undefined})
layouts.set(nativeField, {token: "Native", scalar: nativeField, nested: false})

declare const TextEncoder: new () => {encode(text: string): Uint8Array}
declare const TextDecoder: new (label: string, options: {fatal: boolean, ignoreBOM: boolean}) =>
  {decode(raw: Uint8Array): string}

const textLimit = 32764

function textError(reason: string, code: "invalid_value" | "invalid_reply" = "invalid_value") {
  const error = new SdkError(code)
  error.message = "OpaqueString " + reason
  return error
}

function textLength(bytes: number, code: "invalid_value" | "invalid_reply") {
  if (bytes > textLimit) throw textError(`has ${bytes} bytes, the limit is ${textLimit} bytes`, code)
}

function checkedText(value: unknown) {
  if (typeof value !== "string") invalid()
  if (/[\ud800-\udfff]/u.test(value)) throw textError("contains a lone surrogate")
  textLength(new TextEncoder().encode(value).length, "invalid_value")
  if (value.endsWith("\0")) throw textError("ends in a zero byte")
  return value
}

export const constructorString: Codec<string> = {encode: checkedText, decode: checkedText}

export const opaqueString: Codec<string> = {
  encode: value => ({kind: "opaqueString", value: checkedText(value)}),
  decode(raw) {
    const data = object(raw)
    if (Object.keys(data).length !== 2 || data.kind !== "opaqueString") invalid()
    return checkedText(data.value)
  }
}

function storedText(raw: Uint8Array) {
  textLength(raw.length, "invalid_reply")
  if (raw.at(-1) === 0) throw textError("ends in a zero byte", "invalid_reply")
  try { return new TextDecoder("utf-8", {fatal: true, ignoreBOM: true}).decode(raw) }
  catch { throw textError("contains invalid UTF-8", "invalid_reply") }
}

export function fixedBytes(length: number): Codec<Uint8Array> {
  const codec: Codec<Uint8Array> = {
    encode: value => ({ kind: "bytes", values: Array.from(bytes(value, length)) }),
    decode(raw) {
      const {kind, values} = object(raw)
      if (kind !== "bytes" || !Array.isArray(values) || values.length !== length) invalid()
      for (const v of values) if (!Number.isInteger(v) || v < 0 || v > 255) invalid()
      return new Uint8Array(values)
    }
  }
  atoms.set(codec, {width: length, decode(raw) {
    const result = new Uint8Array(length)
    result.set(raw)
    return result
  }})
  layouts.set(codec, {token: `Bytes<${length}>`, scalar: codec, nested: false})
  return codec
}

// Project only declared keys. An input object may also carry private properties.
export interface RecordCodec<T> extends Codec<T> {
  readonly names: readonly string[]
  field<K extends keyof T & string>(name: K): Codec<T[K]>
}

type Alignment = {tag: string, value: {tag?: string, length?: number} | unknown[]}
type Aligned = {alignment: Alignment[], value: Uint8Array[]}
interface Slot {
  type(): string
  asArray(): Slot[] | undefined
  asCell(): Aligned
  asMap(): {keys(): Aligned[], get(key: Aligned): Slot | undefined} | undefined
}

export interface LedgerRuntime {
  ContractState: {deserialize(raw: Uint8Array): {data: {state: Slot}, serialize(): Uint8Array}}
}

interface Membership<K> {
  isEmpty(): boolean
  size(): bigint
  member(key: K): boolean
}

export interface LedgerSet<K> extends Membership<K>, Iterable<K> {}

export interface LedgerIndex<K, V> extends Membership<K> {
  get(key: K): V | undefined
  lookup(key: K): V
}

export interface LedgerMap<K, V> extends LedgerIndex<K, V>, Iterable<[K, V]> {}

export interface LedgerList<T> extends Iterable<T> {
  isEmpty(): boolean
  length(): bigint
  head(): {is_some: boolean, value: T}
}

export type LedgerState<S> = {
  readonly [K in keyof S]: S[K] extends NativeBoolMap
    ? NativeBoolMap extends S[K] ? LedgerMap<bigint, boolean> : S[K]
    : S[K]
}

const collections = new WeakMap<Codec<unknown>, (slot: Slot) => unknown>()

function collection<T>(read: (slot: Slot) => T): Codec<T> {
  const codec = {encode: invalid, decode: invalid}
  collections.set(codec, read)
  return codec
}

function arity(given: number, expected = 0) {
  if (given !== expected) invalid()
}

function readAligned<T>(codec: Codec<T>, cell?: Aligned): T {
  let offset = 0
  function next(field: Codec<unknown> | Layout): unknown {
    if ("names" in field) {
      const fields = field as RecordCodec<Record<string, unknown>>
      return Object.fromEntries(fields.names.map(name => [name, next(fields.field(name))]))
    }
    if (field === opaqueString) {
      if (!cell) return ""
      const segment = cell.alignment[offset]
      const raw = cell.value[offset++]
      if (segment?.tag !== "atom" || Array.isArray(segment.value) || segment.value.tag !== "compress" || !raw) invalid()
      return storedText(raw)
    }
    const layout = "decode" in field ? layouts.get(field) : field
    if (!layout) invalid()
    if ("fields" in layout)
      return Object.fromEntries(layout.fields.map(([name, child]) => [name, next(child)]))
    const scalar = atoms.get(layout.scalar)
    if (!scalar) invalid()
    if (!cell) return scalar.decode(new Uint8Array())
    const segment = cell.alignment[offset]
    const raw = cell.value[offset++]
    if (segment?.tag !== "atom" || Array.isArray(segment.value) || !raw ||
        (scalar.width === undefined ? segment.value.tag !== "field" :
          segment.value.tag !== "bytes" || segment.value.length !== scalar.width) ||
        raw.length > (scalar.width ?? 32) || raw.at(-1) === 0) invalid()
    return scalar.decode(raw)
  }
  const result = next(codec)
  if (cell && (offset !== cell.alignment.length || offset !== cell.value.length)) invalid()
  return result as T
}

function cellOf(slot: Slot) {
  if (slot.type() !== "cell") invalid()
  return slot.asCell()
}

function readSlot<T>(codec: Codec<T>, slot: Slot): T {
  const collection = collections.get(codec)
  if (collection) return collection(slot) as T
  return readAligned(codec, cellOf(slot))
}

function keyed<K, V>(slot: Slot, key: Codec<K>, read: (value: Slot) => V) {
  const map = slot.asMap()
  if (!map) invalid()
  const encode = (k: K) => JSON.stringify(key.encode(k))
  const index = new Map<string, V>()
  const keys = map.keys()
  for (const raw of keys) {
    const k = encode(readAligned(key, raw))
    const item = map.get(raw)
    if (!item || index.has(k)) invalid()
    index.set(k, read(item))
  }
  const queries = {
    isEmpty() { arity(arguments.length); return index.size === 0 },
    size() { arity(arguments.length); return BigInt(index.size) },
    member(k: K) { arity(arguments.length, 1); return index.has(encode(k)) }
  }
  const get = (k: K) => index.get(encode(k))
  return {queries, get, keys: () => keys.map(raw => readAligned(key, raw))}
}

export function ledgerSet<K>(key: Codec<K>): Codec<LedgerSet<K>> {
  return collection(slot => {
    const {queries, keys} = keyed(slot, key, item => {
      if (item.type() !== "null") invalid()
      return true
    })
    return Object.freeze({...queries, [Symbol.iterator]() {
      arity(arguments.length)
      return keys()[Symbol.iterator]()
    }})
  })
}

function mapView<K, V>(slot: Slot, key: Codec<K>, value: Codec<V>) {
  const {queries, keys, get} = keyed(slot, key, item => {
    if (collections.has(value)) {
      const view = readSlot(value, item)
      return () => view
    }
    const raw = cellOf(item)
    readAligned(value, raw)
    return () => readAligned(value, raw)
  })
  const methods = {
    ...queries,
    get(k: K) { arity(arguments.length, 1); return get(k)?.() },
    lookup(k: K) {
      arity(arguments.length, 1)
      const read = get(k)
      if (!read) throw Error(collections.has(value) ?
        `Map value undefined for ${k}` : "Error: expected a cell, received null")
      return read()
    }
  }
  return {methods, keys}
}

export function ledgerIndex<K, V>(key: Codec<K>, value: Codec<V>): Codec<LedgerIndex<K, V>> {
  return collection(slot => Object.freeze(mapView(slot, key, value).methods))
}

function readMap<K, V>(slot: Slot, key: Codec<K>, value: Codec<V>): LedgerMap<K, V> {
  const {methods, keys} = mapView(slot, key, value)
  return Object.freeze({...methods, [Symbol.iterator]() {
    arity(arguments.length)
    return keys().map((k): [K, V] => [k, methods.lookup(k)])[Symbol.iterator]()
  }})
}

export function ledgerMap<K, V>(key: Codec<K>, value: Codec<V>): Codec<LedgerMap<K, V>> {
  return collection(slot => readMap(slot, key, value))
}

const countCodec = integer(1n << 64n)
export const ledgerCounter = collection(slot => {
  const value = readSlot(countCodec, slot)
  return Object.freeze({read() { arity(arguments.length); return value }})
})

export function ledgerList<T>(value: Codec<T>): Codec<LedgerList<T>> {
  return collection(slot => {
    const items: Aligned[] = []
    let remaining: bigint | undefined
    for (;;) {
      const node = slot.asArray()
      if (node?.length !== 3) invalid()
      const count = readSlot(countCodec, node[2]!)
      if (remaining !== undefined && remaining !== count) invalid()
      const head = node[0]!
      slot = node[1]!
      if (!count) {
        if (head.type() !== "null" || slot.type() !== "null") invalid()
        break
      }
      const cell = cellOf(head)
      readAligned(value, cell)
      items.push(cell)
      remaining = count - 1n
    }
    return Object.freeze({
      isEmpty() { arity(arguments.length); return !items.length },
      length() { arity(arguments.length); return BigInt(items.length) },
      head() {
        arity(arguments.length)
        return {is_some: !!items.length, value: readAligned(value, items[0])}
      },
      [Symbol.iterator]() {
        arity(arguments.length)
        return items.map(item => readAligned(value, item))[Symbol.iterator]()
      }
    })
  })
}

function slots(root: Slot, count: number): Slot[] {
  if (count > 15) {
    const groups = slots(root, Math.ceil(count / 15))
    return groups.flatMap((group, i) => slots(group, i === 0 ? count % 15 || 15 : 15))
  }
  const fields = root.asArray()
  if (fields?.length !== count) invalid()
  return fields
}

function ledger<S>(runtime: LedgerRuntime, raw: Uint8Array, state: Codec<unknown>): LedgerState<S> {
  try {
    const snapshot = runtime.ContractState.deserialize(bytes(raw, raw.length))
    const encoded = snapshot.serialize()
    if (encoded.length !== raw.length || !encoded.every((b, i) => b === raw[i])) invalid()
    const schema = state as RecordCodec<Record<string, unknown>>
    const fields = slots(snapshot.data.state, schema.names.length)
    return Object.fromEntries(schema.names.map((name, i) =>
      [name, readSlot(schema.field(name), fields[i]!)])) as LedgerState<S>
  } catch (error) {
    if (error instanceof SdkError && error.code === "invalid_reply") throw error
    throw new SdkError("invalid_reply")
  }
}

/** A point lookup on a single authenticated snapshot. Missing keys return undefined. */
export interface NativeBoolMap {
  get(key: bigint): boolean | undefined
}

const mapViews = new WeakSet<NativeBoolMap>()
const collectionFields = new WeakMap<RecordCodec<unknown>, ReadonlyMap<string, Codec<unknown>>>()

export const nativeBoolMap: Codec<NativeBoolMap> = {
  encode: invalid,
  decode(raw) {
    if (!mapViews.has(raw as NativeBoolMap)) invalid()
    return raw as NativeBoolMap
  }
}

collections.set(nativeBoolMap, slot => readMap(slot, nativeField, boolean))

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
    field<K extends keyof Values<F> & string>(name: K) {
      const entry = entries.find(([key]) => key === name)
      if (!entry) invalid()
      return entry[1] as Codec<Values<F>[K]>
    },
    names: Object.freeze(entries.map(([key]) => key)),
    encode: input => project(input, "encode"),
    decode: raw => project(raw, "decode") as Values<F>
  }
  const stored = entries.filter(([, field]) => collections.has(field))
  if (stored.length) collectionFields.set(codec, new Map(stored))
  return codec
}

export const structBoolean: Codec<boolean> = {
  encode: value => ({kind: "bool", value: bool(value)}),
  decode: raw => object(raw).kind === "bool" ? bool(object(raw).value) : invalid()
}

layouts.set(structBoolean, {token: "Bool", scalar: boolean, nested: true})

export function structInteger(maximum: bigint): Codec<bigint> {
  const scalar = integer(maximum + 1n)
  const codec: Codec<bigint> = {
    encode: value => ({kind: "uint", maximum: String(maximum), value: scalar.encode(value)}),
    decode(raw) {
      const v = object(raw)
      if (v.kind !== "uint" || v.maximum !== String(maximum)) invalid()
      return scalar.decode(v.value)
    }
  }
  layouts.set(codec, {token: `UIntRange<${maximum + 1n}>`, scalar, nested: true})
  return codec
}

export function structure<F extends Fields>(id: string, fields: F): Codec<Values<F>> {
  const keys = Object.keys(fields)
  const inner = record(fields)
  const codec: Codec<Values<F>> = {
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
  const members = keys.map(key => [key, layouts.get(fields[key]!)] as const)
  if (members.every((pair): pair is readonly [string, Layout] =>
    !!pair[1] && (!("token" in pair[1]) || pair[1].nested))) layouts.set(codec, {id, fields: members})
  return codec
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
  /** The result codec of a transaction host, which refuses another client before deployment. */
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

type ProjectView = {
  readonly address: string
  readonly source: string
  readonly equalSource?: string | null
  readonly state: unknown
  readonly managed: boolean
  readonly latestTransaction: string
  readonly approvedTransaction?: string
}

export type ProjectRequest = { binding: Binding, source: string } & (
  | { action: "deploy", inputs: unknown }
  | { action: "call", address: string, callId: string, inputs: unknown }
  | { action: "read", address: string, callId?: string }
)

export type ProjectHost = (request: ProjectRequest) => Promise<ProjectView>

function projectClient<S extends Schema>(binding: Binding, schema: S, host: ProjectHost, source: string) {
  if (collectionFields.has(schema.state as RecordCodec<unknown>))
    throw Error("Choose a project without maps, sets, lists or counters.")
  if (Object.keys(schema.witnesses).length || !("names" in schema.private) ||
      !Array.isArray(schema.private.names) || schema.private.names.length || schema.result !== noResult)
    throw Error("Choose a public project operation without witnesses or return values.")
  if (!/^[0-9a-f]{64}$/.test(source)) throw Error("Rebuild the generated project client.")

  type State = ValueOf<S["state"]>
  function checked(view: ProjectView, address?: string) {
    if (view.managed !== true) throw Error("Run noctium node start and read the original project.")
    if (view.source !== source && view.equalSource !== source) throw Error("Restore Contract.lean and rebuild the client for the deployed revision.")
    if (typeof view.address !== "string" || !/^[0-9a-f]{64}$/.test(view.address) ||
        (address !== undefined && view.address !== address))
      throw Error("Wrong contract address. Use the address from deployment and read again.")
    return { address: view.address, state: decode<State>(schema.state, view.state) }
  }

  async function read(address: string, callId?: string, pending = "") {
    const request = { binding, source, action: "read", address, ...(callId ? {callId} : {}) } as const
    const timers = globalThis as typeof globalThis & {
      setTimeout(callback: () => void, ms: number): unknown
      clearTimeout(id: unknown): void
    }
    let expired = false
    let timer: unknown
    const timeout = new Promise<never>((_, reject) => {
      if (callId) timer = timers.setTimeout(() => {
        expired = true
        reject(Error("Recovery timed out." + pending))
      }, 300_000)
    })
    try {
      if (!callId) return await host(request)
      for (;;) {
        try { return await Promise.race([host(request), timeout]) }
        catch (error) {
          if (!(error instanceof Error) || !error.message.startsWith("Unsettled attempt.")) throw error
          pending = " " + error.message
          await Promise.race([new Promise<void>(resolve => timers.setTimeout(resolve, 1000)), timeout])
          if (expired) throw Error("Recovery timed out." + pending)
        }
      }
    } catch (error) {
      const reason = error instanceof Error ? error.message : "Read failed."
      const advice = callId ? " This call may have landed. Do not repeat it." : ""
      throw Error(reason + advice + " Run read " + address + ".")
    } finally {
      if (timer !== undefined) timers.clearTimeout(timer)
    }
  }

  return Object.freeze({
    async deploy(input: ValueOf<S["constructor"]>) {
      return checked(await host({ binding, source, action: "deploy", inputs: schema.constructor.encode(input) }))
    },
    async read(address: string) { return checked(await read(address), address) },
    async call(address: string, input: ValueOf<S["public"]>, applied: (state: State) => boolean) {
      const inputs = schema.public.encode(input)
      const {crypto} = globalThis as typeof globalThis & {crypto: {getRandomValues(bytes: Uint8Array): Uint8Array}}
      const callId = Array.from(crypto.getRandomValues(new Uint8Array(16)), n => n.toString(16).padStart(2, "0")).join("")
      let view: ProjectView
      try { view = await host({ binding, source, action: "call", address, callId, inputs }) }
      catch (failure) {
        const reason = failure instanceof Error ? failure.message : "Reply lost."
        const advice = /differs from source|Contract.lean/.test(reason) ? "Restore Contract.lean." : reason
        const observed = await read(address, callId, " " + advice)
        const recovered = checked(observed, address)
        const transaction = observed.approvedTransaction
        if (typeof transaction === "string" && /^[0-9a-f]{64}$/.test(transaction)) {
          const landed = observed.latestTransaction === transaction
          if (landed && applied(recovered.state)) return recovered
          const status = landed ? " landed. Unexpected result." : ". This call may have landed."
          throw Error("Transaction " + transaction + status + " Do not repeat it. Run read " + address + ".")
        }
        throw Error(advice + " No matching approval. Run read " + address + ".")
      }
      const direct = checked(view, address)
      if (!applied(direct.state)) throw Error("Unexpected result. Run read " + address + ".")
      return direct
    }
  })
}

export function entrypoint<S extends Schema>(binding: Binding, schema: S) {
  type I = InputOf<S>
  type R = ValueOf<S["result"]>
  type State = ValueOf<S["state"]>
  type D = ValueOf<S["constructor"]>
  function client<const C extends readonly Capability[]>(
    host: HostInfo, capabilities: C, transport: Transport<NoInfer<C[number]>>
  ): Connected<I, R, State, D, C> {
    const selected = connect<EncodedCall, unknown, unknown, unknown, C>(host, binding, capabilities, transport)
    const result = schema.result
    if (capabilities.includes("transact") && transport.resultCodec && transport.resultCodec !== result)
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
        return {...checkedIntentDigests(verified), publicIntent: verified.publicIntent,
          result: decode<R>(result, verified.result)}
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
  return Object.assign(client, {
    ledger: (runtime: LedgerRuntime, raw: Uint8Array) => ledger<State>(runtime, raw, schema.state),
    project: (host: ProjectHost, source: string) => projectClient(binding, schema, host, source)
  })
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
        const collection = collectionFields.get(state)?.get(name)
        if (collection) {
          if (collection !== nativeBoolMap) throw new SdkError("unavailable_capability")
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

export interface SerializedValue {
  readonly schema: string
  readonly bytes: Uint8Array
}

export function valueWire<T>(runtime: {contractValueWire(request: string): string}, codec: Codec<T>, length: number) {
  const root = layouts.get(codec)
  if (!root || ("token" in root && root.nested) || !Number.isSafeInteger(length) || length < 2 || length > 1024)
    invalid()
  const tokens: string[] = []
  function describe(layout: Layout): unknown {
    if ("token" in layout) {
      tokens.push(layout.token)
      return layout.token
    }
    return [layout.id, layout.fields.map(([name, field]) => [name, describe(field)])]
  }
  const schema = JSON.stringify([length, describe(root)])
  function flatten(layout: Layout, value: unknown, leaves: unknown[]) {
    if ("token" in layout) return void leaves.push(layout.scalar.encode(value))
    const fields = object(value)
    for (const [name, field] of layout.fields) {
      if (!Object.hasOwn(fields, name)) invalid()
      flatten(field, fields[name], leaves)
    }
  }
  function run(data: unknown): unknown {
    try { return JSON.parse(runtime.contractValueWire(JSON.stringify({tokens, length, data}))) }
    catch { return invalid() }
  }
  return Object.freeze({
    schema,
    serialize(value: T): SerializedValue {
      const leaves: unknown[] = []
      flatten(root, value, leaves)
      return {schema, bytes: fixedBytes(length).decode({kind: "bytes", values: run({serialize: leaves})})}
    },
    deserialize(frame: SerializedValue): T {
      if (object(frame).schema !== schema) invalid()
      const leaves = run({deserialize: Array.from(bytes(frame.bytes, length))})
      if (!Array.isArray(leaves) || leaves.length !== tokens.length) invalid()
      let index = 0
      const read = (layout: Layout): unknown => {
        if ("token" in layout) return layout.scalar.decode(leaves[index++])
        return Object.fromEntries(layout.fields.map(([name, field]) => [name, read(field)]))
      }
      return read(root) as T
    }
  })
}
