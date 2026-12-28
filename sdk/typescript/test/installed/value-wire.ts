import { valueWire } from "@noctium/sdk"
import { openValueRuntime } from "@noctium/sdk/host"
import { schema } from "./TypedWitness.ScalarWitness.claim.js"

const expected = valueWire(await openValueRuntime(), schema.public.field("expected"), 3)
const frame = expected.serialize(17n)
if (frame.bytes.join(",") !== "0,0,17" || expected.deserialize(frame) !== 17n)
  throw Error("installed value wire mismatch")
