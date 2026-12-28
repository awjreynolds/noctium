import { valueWire } from "@noctium/sdk"
import * as runtime from "@noctium/sdk/noctium_witness.js"
import { schema } from "./TypedWitness.ScalarWitness.claim.js"

await runtime.default()
const expected = valueWire(runtime, schema.public.field("expected"), 3)
const frame = expected.serialize(17n)
if (frame.bytes.join(",") !== "0,0,17" || expected.deserialize(frame) !== 17n)
  throw Error("installed value wire mismatch")
